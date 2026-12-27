import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
import Mathlib
namespace Q7.Orbit112466
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit112466
namespace Q7.Orbit112466
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit112466
namespace Cert112466
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert112466
namespace Q7.Orbit112466
open Cert112466
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s38271 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3277089) (lf 990869989521752078) (lf 90119)) (node (lf 11745452171) (lf 125353251864666) (lf 8191327243009885143088) (lf 11745452171)) (node (lf 6107553867) (lf 113261777895476) (lf 6107553867) (lf 6107553867)) (node (lf 1941731) (lf 1022424879364341808) (lf 1941731) (lf 1941731))) (node (node (lf 11476787339) (lf 3424599) (lf 8191210135125922136086) (lf 11476787339)) (node (lf 11215841098488869093392) (lf 17046683676) (lf 8560289153779092930622) (lf 11215841098488869093392)) (node (lf 1761491) (lf 16107044954) (lf 1761491) (lf 1761491)) (node (lf 141303419363561) (lf 140752723837016) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 204823) (lf 3539327) (lf 140751985131608) (lf 204823)) (node (lf 12013854871) (lf 13825064990) (lf 12013854871) (lf 12013854871)) (node (lf 16711884953) (lf 9298194958719975735382) (lf 16711884953) (lf 16711884953)) (node (lf 17114800375) (lf 999889283538255884) (lf 17114800375) (lf 17114800375))) (node (node (lf 1351717) (lf 1026916381478387758) (lf 8560289137286418513952) (lf 1351717)) (node (lf 69823216705567) (lf 138550008840236) (lf 69823216705567) (lf 69823216705567)) (node (lf 128108474179749) (lf 1130525562327777302) (lf 128108474179749) (lf 128108474179749)) (node (lf 14093884496544902529086) (lf 8191029986742780477454) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1204359) (lf 3457325) (lf 855768601662570518) (lf 1204359)) (node (lf 103915728511147) (lf 1080990363332509798) (lf 8191210153817619808312) (lf 103915728511147)) (node (lf 51132727140365) (lf 9372062981116543303732) (lf 51132727140365) (lf 51132727140365)) (node (lf 8389533805) (lf 1022435875017654328) (lf 8389533805) (lf 8389533805))) (node (node (lf 81604190059559036492267526) (lf 3375461) (lf 1153049058022850582) (lf 81604190059559036492267526)) (node (lf 1080961229026328720) (lf 1135020364117164060) (lf 999907975236288582) (lf 1080961229026328720)) (node (lf 134155184259268) (lf 138555109113976) (lf 134155184259268) (lf 134155184259268)) (node (lf 958515) (lf 78070694395916) (lf 958515) (lf 958515))) (node (node (lf 972878685320454294) (lf 125353251864604) (lf 8117360113933724549152) (lf 972878685320454294)) (node (lf 1405189058262794264) (lf 1144026463994478622) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 52232909938767) (lf 9298194966416557129828) (lf 52232909938767) (lf 52232909938767)) (node (lf 13872496542763149099064) (lf 855785088431357964) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 8412526037914533249156) (lf 1144013269854748679) (lf 1153024869706203172) (lf 8412526037914533249156)) (node (lf 1613893) (lf 810743596478529582) (lf 1613893) (lf 1613893)) (node (lf 128108608413863) (lf 124809469182046) (lf 128108608413863) (lf 128108608413863)) (node (lf 17249067261) (lf 6936696425724523053070) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1237127) (lf 3440955) (lf 8191075027137100775446) (lf 1237127)) (node (lf 34637904994343) (lf 125351036698652) (lf 7305766440476973973564) (lf 34637904994343)) (node (lf 52232238784527) (lf 8855401027962940342330) (lf 52232238784527) (lf 52232238784527)) (node (lf 16980484301) (lf 1044959920737026108) (lf 16980484301) (lf 16980484301))) (node (node (lf 5435957263) (lf 3539307) (lf 855775199000772646) (lf 5435957263)) (node (lf 12550824099) (lf 1135032458745249820) (lf 1044957166320730192) (lf 12550824099)) (node (lf 119311441649815) (lf 1135019264605634636) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023603) (lf 140747554865164) (lf 2023603) (lf 2023603))) (node (node (lf 51131384569869) (lf 8926216222) (lf 8191201133424225517600) (lf 51131384569869)) (node (lf 103916399648923) (lf 136347495645214) (lf 103916399648923) (lf 103916399648923)) (node (lf 17248805085) (lf 103360737280012) (lf 17248805085) (lf 17248805085)) (node (lf 9445854497302812360920) (lf 990896377800671244) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 2751782949) (lf 16912523388) (lf 1153025969352065062) (lf 2751782949)) (node (lf 98531217821735768226848774) (lf 9371864819434403758126) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454227497) (lf 1130525562998865952) (lf 62129454227497) (lf 62129454227497)) (node (lf 3227913) (lf 7305658328797149446158) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1253511) (lf 3260743) (lf 6936804516513626652694) (lf 1253511)) (node (lf 131403519221903) (lf 12080021532) (lf 1153042463503122492) (lf 131403519221903)) (node (lf 1071978770998050958) (lf 117661569302606) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 17114734831) (lf 1022435875957178438) (lf 17114734831) (lf 17114734831))) (node (node (lf 12013756563) (lf 3473785) (lf 990895282450038844) (lf 12013756563)) (node (lf 9002857885867424759972) (lf 11677319198) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1549287205854838808) (lf 8486529207877977800782) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 16712114405) (lf 792721498568917004) (lf 16712114405) (lf 16712114405))) (node (node (lf 10625473221738958618640) (lf 11543814188) (lf 8117459193125526880288) (lf 10625473221738958618640)) (node (lf 33538661785629) (lf 783720899202629676) (lf 33538661785629) (lf 33538661785629)) (node (lf 843875) (lf 1022424877082640398) (lf 843875) (lf 843875)) (node (lf 14020088513050675347516) (lf 140751984590860) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 15637749925) (lf 1144026464464650316) (lf 8560136023695180660784) (lf 15637749925)) (node (lf 7047028807) (lf 8486529190285791756334) (lf 7047028807) (lf 7047028807)) (node (lf 8855486620552901755048) (lf 140754334023716) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3227925) (lf 1153022669206519822) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 155659) (lf 3195173) (lf 8191327224318187470862) (lf 155659)) (node (lf 1417261) (lf 138547391594586) (lf 1153042462697816112) (lf 1417261)) (node (lf 13758980291) (lf 136351522422836) (lf 13758980291) (lf 13758980291)) (node (lf 1958115) (lf 1022438073504071728) (lf 1958115) (lf 1958115))) (node (node (lf 909820593553129611) (lf 3227993) (lf 891795194960723990) (lf 909820593553129611)) (node (lf 11216124826914795094032) (lf 1026932871938015260) (lf 8191246189211708604484) (lf 11216124826914795094032)) (node (lf 14430134419) (lf 126459138850916) (lf 14430134419) (lf 14430134419)) (node (lf 132507057856689) (lf 140754334482524) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 270361) (lf 95666437472284) (lf 1044957169676255326) (lf 270361)) (node (lf 855785096216887446) (lf 15435874334) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 12765696388745191374922) (lf 9298276023513268551766) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 17114783975) (lf 140748628738060) (lf 17114783975) (lf 17114783975))) (node (node (lf 55528894341157) (lf 12080685108) (lf 6789194542823244169252) (lf 55528894341157)) (node (lf 12819325103) (lf 9371864818334892130348) (lf 12819325103) (lf 12819325103)) (node (lf 9003074085041039229092) (lf 137999447965728) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 141304358953183) (lf 747682210068611086) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1597579) (lf 3178801) (lf 999883789738688534) (lf 1597579)) (node (lf 130304812916909) (lf 1135043454465704056) (lf 8191246182614638837816) (lf 130304812916909)) (node (lf 100344827939109294114947084) (lf 12482986042) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315693645) (lf 1044959920468590648) (lf 7315693645) (lf 7315693645))) (node (node (lf 113809185431691) (lf 3506533) (lf 846764701211131936) (lf 113809185431691)) (node (lf 3959857203) (lf 1080981565829988380) (lf 8191327255104513048646) (lf 3959857203)) (node (lf 52232775720983) (lf 927853679464792140) (lf 52232775720983) (lf 52232775720983)) (node (lf 811091) (lf 140747017928716) (lf 811091) (lf 811091))) (node (node (lf 12483518602) (lf 139646903238684) (lf 6936804522011184791584) (lf 12483518602)) (node (lf 16711622825) (lf 1080977167783411742) (lf 16711622825) (lf 16711622825)) (node (lf 52232909873183) (lf 9298240003512342544486) (lf 52232909873183) (lf 52232909873183)) (node (lf 136905775456473) (lf 999900278654697484) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 56628003266595) (lf 13691297868) (lf 8191246171619522560036) (lf 56628003266595)) (node (lf 1459221259681833026) (lf 9297996778346138517550) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 9076870068535266394278) (lf 1022407286104293408) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141304224751857) (lf 720654011073822734) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 204807) (lf 3309887) (lf 6936714444521079078934) (lf 204807)) (node (lf 34637770711055) (lf 139646432690204) (lf 1153025970828460092) (lf 34637770711055)) (node (lf 100949364644900102929465358) (lf 8855464078357723643962) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 104460249071678) (lf 1957999) (lf 1957999))) (node (node (lf 3288604689) (lf 3441009) (lf 846773497304154160) (lf 3288604689)) (node (lf 33538661834789) (lf 1135033558256893980) (lf 1153042465382170712) (lf 33538661834789)) (node (lf 135804653068487) (lf 9298276018015710412876) (lf 135804653068487) (lf 135804653068487)) (node (lf 1859795) (lf 101165404979212) (lf 1859795) (lf 1859795))) (node (node (lf 52229017165847) (lf 125353386082334) (lf 7305766425083811184672) (lf 52229017165847)) (node (lf 9224227824150620029098) (lf 1117018059967332382) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17248805025) (lf 15234367500) (lf 17248805025) (lf 17248805025)) (node (lf 9445854497302006923448) (lf 999906875724562444) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 3288670245) (lf 17046683655) (lf 7010591507102250238000) (lf 3288670245)) (node (lf 127007486173379) (lf 8855364992568851546158) (lf 127007486173379) (lf 127007486173379)) (node (lf 108807751456828358694338600) (lf 1022408385884373028) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3195149) (lf 8560036925811680657422) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1384581) (lf 3391821) (lf 8560117995003019984918) (lf 1384581)) (node (lf 131403384938639) (lf 918836583665713180) (lf 891817185193279550) (lf 131403384938639)) (node (lf 62127843434569) (lf 131955220676686) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040911055) (lf 1044959921408114758) (lf 16040911055) (lf 16040911055))) (node (node (lf 151734483877906) (lf 3391869) (lf 999903581216423998) (lf 151734483877906)) (node (lf 1098981675520925860) (lf 1135002771930857502) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1777879) (lf 8855473096552094679118) (lf 1777879) (lf 1777879)) (node (lf 2072821) (lf 882793492458504204) (lf 2072821) (lf 2072821))) (node (node (lf 1297054836638023696) (lf 963864887183458348) (lf 972865486348484640) (lf 1297054836638023696)) (node (lf 103916399665325) (lf 9371729710346070769708) (lf 103916399665325) (lf 103916399665325)) (node (lf 1892579) (lf 140754333843470) (lf 1892579) (lf 1892579)) (node (lf 141304224719037) (lf 140752387293196) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1400875) (lf 1035941172919189582) (lf 1153025970023153712) (lf 1400875)) (node (lf 5973352521) (lf 9371972905825460846638) (lf 5973352521) (lf 5973352521)) (node (lf 909421) (lf 1022421580158320678) (lf 909421) (lf 909421)) (node (lf 3162391) (lf 1153024868229808142) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548883) (lf 3326245) (lf 1153042460416114702) (lf 548883)) (node (lf 33538393350181) (lf 1035953267547095140) (lf 8191201146618365050936) (lf 33538393350181)) (node (lf 927853687049044106) (lf 9150512901047276126260) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1859787) (lf 140754334122032) (lf 1859787) (lf 1859787))) (node (node (lf 9887652997286160605194) (lf 3359067) (lf 140747555340310) (lf 9887652997286160605194)) (node (lf 132503030849709) (lf 1135019264605519900) (lf 1044942872669454404) (lf 132503030849709)) (node (lf 14832836805) (lf 139653278580836) (lf 14832836805) (lf 14832836805)) (node (lf 9445818464107210014896) (lf 140753059471464) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 5972959257) (lf 98965106622492) (lf 8191093047033168429088) (lf 5972959257)) (node (lf 1107989974287171734) (lf 17046683678) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 51133398229021) (lf 1144039658134208602) (lf 51133398229021) (lf 51133398229021)) (node (lf 2023655) (lf 882802288551657484) (lf 2023655) (lf 2023655))) (node (node (lf 10773348927599370633253) (lf 98964972716084) (lf 8560081973902582349860) (lf 10773348927599370633253)) (node (lf 139650796044462) (lf 1080958476085837868) (lf 139650796044462) (lf 139650796044462)) (node (lf 1892455) (lf 138001461231678) (lf 1892455) (lf 1892455)) (node (lf 141304358756543) (lf 855768601125699598) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 7158066364012550996100) (lf 3375413) (lf 6789122477532624715798) (lf 7158066364012550996100)) (node (lf 1062946280693907620) (lf 95660598870044) (lf 8191327247407931654200) (lf 1062946280693907620)) (node (lf 120960038027460) (lf 136351925076026) (lf 120960038027460) (lf 120960038027460)) (node (lf 7315497005) (lf 882808887701962812) (lf 7315497005) (lf 7315497005))) (node (node (lf 927820697673220230) (lf 3457383) (lf 972865490777735200) (lf 927820697673220230)) (node (lf 3959840787) (lf 126450683035676) (lf 1153049061244076102) (lf 3959840787)) (node (lf 103367511432038939215151126) (lf 9371873843126332932172) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023669) (lf 828744798566531084) (lf 2023669) (lf 2023669))) (node (node (lf 4093911069) (lf 1089566) (lf 828750297735561248) (lf 4093911069)) (node (lf 1531963) (lf 117653784674334) (lf 1531963) (lf 1531963)) (node (lf 69825364418591) (lf 138001326563388) (lf 69825364418591) (lf 69825364418591)) (node (lf 141303956283609) (lf 103359462211596) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10847144907794660253702) (lf 1089626) (lf 1153043561404153892) (lf 10847144907794660253702)) (node (lf 15369576645) (lf 11677679662) (lf 15369576645) (lf 15369576645)) (node (lf 62129454243941) (lf 846764697520144416) (lf 62129454243941) (lf 62129454243941)) (node (lf 1157564759124410608) (lf 1153009475066789902) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 335889) (lf 3195205) (lf 6789194535126662774806) (lf 335889)) (node (lf 97318524510375) (lf 927836086473162780) (lf 1153030368875036732) (lf 97318524510375)) (node (lf 122609439694991) (lf 117661435084876) (lf 122609439694991) (lf 122609439694991)) (node (lf 7584210991) (lf 124807723745348) (lf 7584210991) (lf 7584210991))) (node (node (lf 11879456911) (lf 3391859) (lf 999895884635029552) (lf 11879456911)) (node (lf 4094074917) (lf 1135043453861691420) (lf 1153049062720471132) (lf 4094074917)) (node (lf 9076798002144061571270) (lf 8486466157483194499150) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007157) (lf 108861986488332) (lf 2007157) (lf 2007157))) (node (node (lf 34636696838159) (lf 136348368306206) (lf 8191210140623480274976) (lf 34636696838159)) (node (lf 9224227823600260169882) (lf 1144040757645852702) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17248755873) (lf 127558583386124) (lf 17248755873) (lf 17248755873)) (node (lf 1040507) (lf 140750776483852) (lf 1040507) (lf 1040507))) (node (node (lf 7046832169) (lf 112159112249420) (lf 8560118009296671146032) (lf 7046832169)) (node (lf 8486430125394151096454) (lf 9150548926545760272430) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803303) (lf 1022420480512458788) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326221) (lf 792711605111881742) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1646737) (lf 3408207) (lf 846759198686937110) (lf 1646737)) (node (lf 8781505959783715651726) (lf 13825064988) (lf 999903577189777470) (lf 8781505959783715651726)) (node (lf 12396576851988690042896) (lf 14362034262) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16040714415) (lf 124809468690512) (lf 16040714415) (lf 16040714415))) (node (node (lf 10256524826167014998022) (lf 3506557) (lf 140750642954308) (lf 10256524826167014998022)) (node (lf 12819308711) (lf 1116991671687872542) (lf 12819308711) (lf 12819308711)) (node (lf 16711885015) (lf 9372081009808703979598) (lf 16711885015) (lf 16711885015)) (node (lf 2007221) (lf 990879885126008844) (lf 2007221) (lf 2007221))) (node (node (lf 2617548835) (lf 1080958477495304236) (lf 140748226428960) (lf 2617548835)) (node (lf 103916332548268) (lf 102266124582956) (lf 103916332548268) (lf 103916332548268)) (node (lf 57731139018789) (lf 1022408384944848918) (lf 57731139018789) (lf 57731139018789)) (node (lf 9445872513900345131228) (lf 6051207674188580175886) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3959808043) (lf 117656804606038) (lf 1153029268558086192) (lf 3959808043)) (node (lf 14564270279) (lf 9298239972726016966702) (lf 14564270279) (lf 14564270279)) (node (lf 892971) (lf 124805710479398) (lf 892971) (lf 892971)) (node (lf 3293463) (lf 8117423154432903200782) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 720660612841209878) (lf 1204357)) (node (lf 90673421238059478307651620) (lf 1117018059967332359) (lf 7305766438277950718008) (lf 90673421238059478307651620)) (node (lf 42336231399437) (lf 1116991671688183860) (lf 42336231399437) (lf 42336231399437)) (node (lf 1663147) (lf 1022424879901212728) (lf 1663147) (lf 1663147))) (node (node (lf 1171471) (lf 3490139) (lf 8560280124589605617686) (lf 1171471)) (node (lf 132503030833297) (lf 1026933971449659420) (lf 1153042464039993412) (lf 132503030833297)) (node (lf 1098999269854691524) (lf 139653412798566) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 1153054011597586608) (lf 738668406630367244) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 14563877015) (lf 1105948) (lf 1153012774809681952) (lf 14563877015)) (node (lf 66524279119897) (lf 1035940071326973982) (lf 66524279119897) (lf 66524279119897)) (node (lf 2072797) (lf 1135043453861691482) (lf 2072797) (lf 2072797)) (node (lf 13872496543863466164312) (lf 999895880608120844) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 99517413531813) (lf 1080962875541815348) (lf 8560118002699601379364) (lf 99517413531813)) (node (lf 14161584323) (lf 8855464070661142249516) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563297027211302) (lf 16845586512) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 9445881521099733975230) (lf 140747824283662) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 188423) (lf 3309881) (lf 7305631311597431685142) (lf 188423)) (node (lf 1433647) (lf 112155286552604) (lf 1153042463234687032) (lf 1433647)) (node (lf 129757137707204) (lf 8855355991966666555450) (lf 129757137707204) (lf 129757137707204)) (node (lf 16175177901) (lf 972880880249536572) (lf 16175177901) (lf 16175177901))) (node (node (lf 1187857) (lf 3359083) (lf 140748227035168) (lf 1187857)) (node (lf 12148170899) (lf 139646433181724) (lf 140751984590928) (lf 12148170899)) (node (lf 122610110881991) (lf 9298122895628379537484) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007219) (lf 82468740972556) (lf 2007219) (lf 2007219))) (node (node (lf 51131384602653) (lf 113258757996574) (lf 7010609512704666730528) (lf 51131384602653)) (node (lf 11585104750433446281258) (lf 1135024762163740702) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 17114587343) (lf 124805307432972) (lf 17114587343) (lf 17114587343)) (node (lf 141303956185305) (lf 140750105313292) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 15503515811) (lf 16107217008) (lf 1153018272770555942) (lf 15503515811)) (node (lf 56630687883331) (lf 136351119769646) (lf 56630687883331) (lf 56630687883331)) (node (lf 62129454243913) (lf 124805307826208) (lf 62129454243913) (lf 62129454243913)) (node (lf 3514795) (lf 8117306060842591354894) (lf 3514795) (lf 3514795)))) (node (node (node (lf 598057) (lf 3342661) (lf 792716003158392854) (lf 598057)) (node (lf 97318524477583) (lf 927837185984806940) (lf 8191327249606954909756) (lf 97318524477583)) (node (lf 131406606491791) (lf 131955086458956) (lf 131406606491791) (lf 131406606491791)) (node (lf 8523735119) (lf 1044959921273897028) (lf 8523735119) (lf 8523735119))) (node (node (lf 188435) (lf 3375481) (lf 990893083426783288) (lf 188435)) (node (lf 103915996995749) (lf 11543085086) (lf 103915996995749) (lf 103915996995749)) (node (lf 9076798002144061472918) (lf 1080977167783510094) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389566565) (lf 122056126218252) (lf 8389566565) (lf 8389566565))) (node (node (lf 10551960982613844549646) (lf 139646432690183) (lf 882793493264105504) (lf 10551960982613844549646)) (node (lf 68723570860085) (lf 1144050653250650142) (lf 68723570860085) (lf 68723570860085)) (node (lf 140752388325536) (lf 1022405085873045518) (lf 140752388325536) (lf 140752388325536)) (node (lf 2089211) (lf 127550328799244) (lf 2089211) (lf 2089211))) (node (node (lf 12416524455) (lf 1080976069681348684) (lf 846773492338098224) (lf 12416524455)) (node (lf 1646665) (lf 1080959575597465646) (lf 1646665) (lf 1646665)) (node (lf 136905372803273) (lf 90166597910564) (lf 136905372803273) (lf 136905372803273)) (node (lf 3260687) (lf 7010591488410552565774) (lf 3260687) (lf 3260687)))) (node (node (node (lf 7379454317793767374980) (lf 3244369) (lf 8560136009401529499670) (lf 7379454317793767374980)) (node (lf 26941189365801) (lf 15435874332) (lf 8560262132181328658494) (lf 26941189365801)) (node (lf 1728595) (lf 138552827412566) (lf 1728595) (lf 1728595)) (node (lf 62129454063665) (lf 17181925456) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14429659287) (lf 3408255) (lf 122056126218320) (lf 14429659287)) (node (lf 16577405095) (lf 963872580610506782) (lf 16577405095) (lf 16577405095)) (node (lf 2040025) (lf 1117010363385856086) (lf 2040025) (lf 2040025)) (node (lf 8121147479) (lf 792723697592205324) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013838499) (lf 11678031918) (lf 1153040262600785952) (lf 12013838499)) (node (lf 138551150149804) (lf 11543461932) (lf 138551150149804) (lf 138551150149804)) (node (lf 130307766132933) (lf 1022424877619511318) (lf 130307766132933) (lf 130307766132933)) (node (lf 9335178535360133824700) (lf 7305586271203111387150) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12550774955) (lf 1117010364258517078) (lf 999895880608383024) (lf 12550774955)) (node (lf 15638143177) (lf 9372080992216517935150) (lf 15638143177) (lf 15638143177)) (node (lf 811051) (lf 1022418282294476848) (lf 811051) (lf 811051)) (node (lf 3490079) (lf 1153029266276384782) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 155655) (lf 3326241) (lf 999877188910710798) (lf 155655)) (node (lf 12550758563) (lf 126452763508826) (lf 1153040263674527792) (lf 12550758563)) (node (lf 6107521091) (lf 117659824472116) (lf 6107521091) (lf 6107521091)) (node (lf 2056429) (lf 1022425978875985968) (lf 2056429) (lf 2056429))) (node (node (lf 13624270987) (lf 3473751) (lf 8560145016600784257046) (lf 13624270987)) (node (lf 11216124826914795126824) (lf 927853678659469340) (lf 1153043563148984382) (lf 11216124826914795126824)) (node (lf 1728707) (lf 16643981402) (lf 1728707) (lf 1728707)) (node (lf 132507192074417) (lf 140754334449752) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2214797335) (lf 1089543) (lf 999920073890840668) (lf 2214797335)) (node (lf 12819161239) (lf 14362001438) (lf 12819161239) (lf 12819161239)) (node (lf 104576584825608357357961290) (lf 9371981935014948159574) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16712130791) (lf 140748494503948) (lf 16712130791) (lf 16712130791))) (node (node (lf 55528894275619) (lf 1080959577006932014) (lf 1153043561135718432) (lf 55528894275619)) (node (lf 69823216607263) (lf 139649520484396) (lf 69823216607263) (lf 69823216607263)) (node (lf 130307497435301) (lf 1044959918186889238) (lf 130307497435301) (lf 130307497435301)) (node (lf 14093884496544902398014) (lf 8559964868217642598414) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1335431) (lf 3522861) (lf 891797398681600022) (lf 1335431)) (node (lf 103915460059301) (lf 1135033558861054054) (lf 1153025970560024632) (lf 103915460059301)) (node (lf 51132458639373) (lf 112162668904506) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584194637) (lf 1022438074040942648) (lf 7584194637) (lf 7584194637))) (node (node (lf 81605370651179753903570950) (lf 3391845) (lf 747685509408800800) (lf 81605370651179753903570950)) (node (lf 1080961229026295952) (lf 1144027563506122780) (lf 1044943972181082182) (lf 1080961229026295952)) (node (lf 134155184308420) (lf 139654620758136) (lf 134155184308420) (lf 134155184308420)) (node (lf 974947) (lf 972855590743293964) (lf 974947) (lf 974947))) (node (node (lf 102264984453258) (lf 131948911755271) (lf 8191147090228696973344) (lf 102264984453258)) (node (lf 12416622761) (lf 963883575726948382) (lf 12416622761) (lf 12416622761)) (node (lf 69825364451415) (lf 9371981942711529554020) (lf 69825364451415) (lf 69825364451415)) (node (lf 141303956300009) (lf 101160438923276) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 8412526040113556504708) (lf 12483338298) (lf 7969849213937586257956) (lf 8412526040113556504708)) (node (lf 55530505183301) (lf 9297969756748374245422) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143297191) (lf 138003608715358) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304358969585) (lf 7010483402019495477262) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1368199) (lf 3473723) (lf 8560009908611962896406) (lf 1368199)) (node (lf 26941189316623) (lf 126450682544156) (lf 855787288662622268) (lf 26941189316623)) (node (lf 52232104501263) (lf 1026922976333479994) (lf 52232104501263) (lf 52232104501263)) (node (lf 16980484269) (lf 140750105632828) (lf 16980484269) (lf 16980484269))) (node (node (lf 2214731789) (lf 3285391) (lf 990883187822133286) (lf 2214731789)) (node (lf 12550824083) (lf 1144039658134208540) (lf 140752387293264) (lf 12550824083)) (node (lf 122609976631495) (lf 1144026463994593356) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056419) (lf 87971265249292) (lf 2056419) (lf 2056419))) (node (node (lf 10478164998020239958028) (lf 6040043527) (lf 8560136014899087638560) (lf 10478164998020239958028)) (node (lf 103916399583387) (lf 138546787336222) (lf 103916399583387) (lf 103916399583387)) (node (lf 14967087265) (lf 124807186710540) (lf 14967087265) (lf 14967087265)) (node (lf 9445854497302812360888) (lf 999903577189629964) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3288670247) (lf 16912449543) (lf 8191246172719034187814) (lf 3288670247)) (node (lf 118211393167559) (lf 7896134300734210031662) (lf 118211393167559) (lf 118211393167559)) (node (lf 66527500738601) (lf 1044959918857977888) (lf 66527500738601) (lf 66527500738601)) (node (lf 3260681) (lf 747675608838094862) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1384583) (lf 3293511) (lf 7010591492808599076886) (lf 1384583)) (node (lf 96218744414351) (lf 1035926877187244060) (lf 1153043563014766652) (lf 96218744414351)) (node (lf 1071978770998018190) (lf 13825163342) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194319) (lf 1022438074980466758) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161240211) (lf 3187075) (lf 999902481704796220) (lf 14161240211)) (node (lf 1098981675520925874) (lf 927837185984806942) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 12691900403601495359512) (lf 8855464089352839921742) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2040053) (lf 828750296124751884) (lf 2040053) (lf 2040053))) (node (node (lf 10625473221738958618640) (lf 918828890909671468) (lf 8191246169420499304480) (lf 10625473221738958618640)) (node (lf 68723570810925) (lf 8855220876281263800364) (lf 68723570810925) (lf 68723570810925)) (node (lf 811075) (lf 78071970005006) (lf 811075) (lf 811075)) (node (lf 14020088513050675216444) (lf 999920069864292364) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12416589993) (lf 963883579015348302) (lf 1153024870511509552) (lf 12416589993)) (node (lf 5436416069) (lf 8855464071760653877294) (lf 5436416069) (lf 5436416069)) (node (lf 9150634525732254580904) (lf 1022413883576811558) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3277077) (lf 8117414147233648443406) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 286731) (lf 3227941) (lf 1153040261392826382) (lf 286731)) (node (lf 26941055131685) (lf 139646903238746) (lf 1153043562209460272) (lf 26941055131685)) (node (lf 13758980235) (lf 138550545711156) (lf 13758980235) (lf 13758980235)) (node (lf 2056431) (lf 1022439173015715888) (lf 2056431) (lf 2056431))) (node (node (lf 42333143932939) (lf 3277145) (lf 8191246163922941165590) (lf 42333143932939)) (node (lf 11216124826914660876304) (lf 1035940071326973980) (lf 8560181070686570725444) (lf 11216124826914660876304)) (node (lf 14832836819) (lf 131956697071716) (lf 14832836819) (lf 14832836819)) (node (lf 141303419347121) (lf 1044959923018727518) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 466969) (lf 95666571690012) (lf 140752387784798) (lf 466969)) (node (lf 1107989974287270054) (lf 16107044894) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 12765696389844703002698) (lf 9372081014206750490710) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 17114783959) (lf 828759092217905164) (lf 17114783959) (lf 17114783959))) (node (node (lf 10773132750418941878306) (lf 12080021511) (lf 6936768495413189017636) (lf 10773132750418941878306)) (node (lf 17114325179) (lf 963864884297777196) (lf 17114325179) (lf 17114325179)) (node (lf 8707908163813707907236) (lf 124805711085606) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 141304358953151) (lf 792718206342397966) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1335443) (lf 3211569) (lf 1044919786012475414) (lf 1335443)) (node (lf 130304812884133) (lf 1144050653720461432) (lf 990893079265935416) (lf 130304812884133)) (node (lf 100344827939107644646129676) (lf 125356808634426) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315693613) (lf 140752723574840) (lf 7315693613) (lf 7315693613))) (node (node (lf 113811198713999) (lf 3359079) (lf 855771900465889312) (lf 113811198713999)) (node (lf 3557187619) (lf 1117010363385823260) (lf 8191345269503022563398) (lf 3557187619)) (node (lf 48934106488855) (lf 8855365009061525962828) (lf 48934106488855) (lf 48934106488855)) (node (lf 811059) (lf 84672461848588) (lf 811059) (lf 811059))) (node (node (lf 102264984453258) (lf 94566925828126) (lf 7010591498306157215776) (lf 102264984453258)) (node (lf 16711622809) (lf 1117005965339246622) (lf 16711622809) (lf 16711622809)) (node (lf 69825364451359) (lf 9372063008604333998182) (lf 69825364451359) (lf 69825364451359)) (node (lf 136905775456441) (lf 1044936275599491084) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10846892702916925472774) (lf 13690830855) (lf 990882084149657636) (lf 10846892702916925472774)) (node (lf 1459221259950293061) (lf 112161863598126) (lf 1459221259950293061) (lf 1459221259950293061)) (node (lf 8781695141208057757862) (lf 1022408385615937568) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 17249050873) (lf 7969714093854136991758) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 335879) (lf 3350935) (lf 8191093041535610290198) (lf 335879)) (node (lf 91277957943850287122169894) (lf 783720896249823260) (lf 1153029269363392572) (lf 91277957943850287122169894)) (node (lf 100949364644899552838074382) (lf 9298239979323086733370) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584211047) (lf 1044959920871243838) (lf 7584211047) (lf 7584211047))) (node (node (lf 5436088337) (lf 3457393) (lf 855780696558911536) (lf 5436088337)) (node (lf 4094107701) (lf 1117024657037197340) (lf 1153043564893814872) (lf 4094107701)) (node (lf 122609976533143) (lf 9372062994310682837068) (lf 122609976533143) (lf 122609976533143)) (node (lf 1859763) (lf 103364428267532) (lf 1859763) (lf 1859763))) (node (node (lf 34636831121423) (lf 126452763508766) (lf 855771895499833376) (lf 34636831121423)) (node (lf 9224227824150620029082) (lf 1080990361923141662) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17248788697) (lf 124809065988108) (lf 17248788697) (lf 17248788697)) (node (lf 9445854496202495295672) (lf 140750642249740) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 3825541157) (lf 17046757502) (lf 7231952435987167510576) (lf 3825541157)) (node (lf 127008023044291) (lf 9298086850338686091310) (lf 127008023044291) (lf 127008023044291)) (node (lf 132506789404901) (lf 1022413883442593828) (lf 132506789404901) (lf 132506789404901)) (node (lf 3244301) (lf 1153012773601722382) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1646725) (lf 3457357) (lf 1153022669743390742) (lf 1646725)) (node (lf 7010555477762724118670) (lf 1080966172666970140) (lf 8191246185913173721150) (lf 7010555477762724118670)) (node (lf 62127843434513) (lf 136353267253326) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040911023) (lf 140752723689542) (lf 16040911023) (lf 16040911023))) (node (node (lf 151736094490642) (lf 3416479) (lf 140750240301118) (lf 151736094490642)) (node (lf 12819308723) (lf 1144009971319816222) (lf 12819308723) (lf 12819308723)) (node (lf 16711885015) (lf 9371981930616901648462) (lf 16711885015) (lf 16711885015)) (node (lf 16980549813) (lf 891800691847462924) (lf 16980549813) (lf 16980549813))) (node (node (lf 1297054836503805968) (lf 94566926204972) (lf 990879885126402080) (lf 1297054836503805968)) (node (lf 139100906021045) (lf 98967589650476) (lf 139100906021045) (lf 139100906021045)) (node (lf 1859779) (lf 137999045279766) (lf 1859779) (lf 1859779)) (node (lf 141304224653501) (lf 140753058463756) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 3154485291) (lf 1080977169192976462) (lf 882802289357127728) (lf 3154485291)) (node (lf 7047094345) (lf 9150620984139798331438) (lf 7047094345) (lf 7047094345)) (node (lf 893027) (lf 1022424878693253158) (lf 893027) (lf 893027)) (node (lf 3211543) (lf 7231979438893234110478) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 548899) (lf 3162407) (lf 8560289127390813863950) (lf 548899)) (node (lf 26941055082509) (lf 1080989263820882020) (lf 8560136028093227171896) (lf 26941055082509)) (node (lf 1679437) (lf 9371873829932193398836) (lf 1679437) (lf 1679437)) (node (lf 1859755) (lf 846777891659677752) (lf 1859755) (lf 1859755))) (node (node (lf 9887797112474236461066) (lf 3391835) (lf 8191327228716233981974) (lf 9887797112474236461066)) (node (lf 132503030849705) (lf 1144026463994478620) (lf 140750642348100) (lf 132503030849705)) (node (lf 16443482329) (lf 131956831289446) (lf 16443482329) (lf 16443482329)) (node (lf 1085498367919587504) (lf 675618010907656204) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5973155865) (lf 102263507337244) (lf 6494001599448057430048) (lf 5973155865)) (node (lf 1107989973884518550) (lf 927853678659469342) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 68725718605853) (lf 1080990361923141722) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023639) (lf 96762392346636) (lf 2023639) (lf 2023639))) (node (node (lf 99517413499043) (lf 1026919680013271092) (lf 1153018272636338212) (lf 99517413499043)) (node (lf 4765294659) (lf 1116987273641672748) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 124807724351556) (lf 57731273252903) (lf 57731273252903)) (node (lf 140204310257855) (lf 990876589947060238) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1351813) (lf 3211577) (lf 6936696430122569564182) (lf 1351813)) (node (lf 1062952877965025450) (lf 98959536406556) (lf 1153040264211398712) (lf 1062952877965025450)) (node (lf 129756131049668) (lf 138550948364346) (lf 129756131049668) (lf 129756131049668)) (node (lf 16175177957) (lf 1022424880169648188) (lf 16175177957) (lf 16175177957))) (node (node (lf 7600842263877932630150) (lf 3539303) (lf 990879889287249952) (lf 7600842263877932630150)) (node (lf 1482931) (lf 131948912263196) (lf 990910671452045392) (lf 1482931)) (node (lf 103367511432038389123694614) (lf 963882476483821644) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056437) (lf 846759197344448524) (lf 2056437) (lf 2056437))) (node (node (lf 6241394717) (lf 245767) (lf 7969822190140798730272) (lf 6241394717)) (node (lf 94905178124558541550665770) (lf 1035945568885194782) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825364353055) (lf 124804636262412) (lf 69825364353055) (lf 69825364353055)) (node (lf 141303956283577) (lf 972880879511109644) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10847144907794593103878) (lf 737287) (lf 6789194543922755797030) (lf 10847144907794593103878)) (node (lf 15369609413) (lf 125356003328046) (lf 15369609413) (lf 15369609413)) (node (lf 66527500755045) (lf 1022420480244023328) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162371) (lf 6125057700878335901710) (lf 3162371) (lf 3162371)))) (node (node (node (lf 598033) (lf 3227973) (lf 6936768487716607623190) (lf 598033)) (node (lf 105015240155307) (lf 1080958476085461020) (lf 990895278289190972) (lf 105015240155307)) (node (lf 131406606491847) (lf 13690945612) (lf 131406606491847) (lf 131406606491847)) (node (lf 8523735143) (lf 1022435875822960708) (lf 8523735143) (lf 8523735143))) (node (node (lf 11879587985) (lf 3424627) (lf 140749300777008) (lf 11879587985)) (node (lf 93091568025198314593337380) (lf 1144050653250650140) (lf 1153049062854688862) (lf 93091568025198314593337380)) (node (lf 8191327264458147414166) (lf 8855401038958056620110) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389599349) (lf 10335420428) (lf 8389599349) (lf 8389599349))) (node (node (lf 52228882882575) (lf 136348502523934) (lf 8560145022098342395936) (lf 52228882882575)) (node (lf 1548349) (lf 1135039055815114782) (lf 1548349) (lf 1548349)) (node (lf 140752388325592) (lf 17181728780) (lf 140752388325592) (lf 140752388325592)) (node (lf 1007707) (lf 118753162035212) (lf 1007707) (lf 1007707))) (node (node (lf 7046897705) (lf 1026932874152804428) (lf 1153022671488221232) (lf 7046897705)) (node (lf 8486466154191170060422) (lf 9298122879135705120814) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803301) (lf 1130506871569350692) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162383) (lf 8117360104038119899150) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1384601) (lf 3440975) (lf 7969840199041750106134) (lf 1384601)) (node (lf 8781505959783715618958) (lf 14362001436) (lf 140750239694910) (lf 8781505959783715618958)) (node (lf 101553901283135817486237712) (lf 125358687682646) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9372026984762097385646) (lf 138003608223824) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 84023517438318590189256710) (lf 3539325) (lf 990900780008177734) (lf 84023517438318590189256710)) (node (lf 12819308695) (lf 1144013269854748702) (lf 12819308695) (lf 12819308695)) (node (lf 136903762043081) (lf 1026938369496268886) (lf 136903762043081) (lf 136903762043081)) (node (lf 2023543) (lf 999887084514967564) (lf 2023543) (lf 2023543))) (node (node (lf 87650737709102135901454371) (lf 1080958476085460999) (lf 8117540257918819696672) (lf 87650737709102135901454371)) (node (lf 1135011022429913260) (lf 837764094731173932) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 107598678076773038304280644) (lf 846759199962005526) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 9445872513900345131196) (lf 6493929531958414721038) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3154468875) (lf 1026938371710943318) (lf 8191246178216592326704) (lf 3154468875)) (node (lf 15638012103) (lf 9372026949020989390894) (lf 15638012103) (lf 15638012103)) (node (lf 909387) (lf 1130525563401519142) (lf 909387) (lf 909387)) (node (lf 3326231) (lf 8191210130727875624974) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1335429) (lf 3326247) (lf 792718206879268886) (lf 1335429)) (node (lf 90673421238059478307651596) (lf 1135032459349426276) (lf 855785089639366712) (lf 90673421238059478307651596)) (node (lf 51132458688525) (lf 1135006070466101300) (lf 51132458688525) (lf 51132458688525)) (node (lf 9224444023323630321834) (lf 1022425979412856888) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 25840603766799) (lf 3539291) (lf 1153042460952985622) (lf 25840603766799)) (node (lf 797232803100295312) (lf 1035941170838618140) (lf 1153043563551637572) (lf 797232803100295312)) (node (lf 120960776290500) (lf 136355548954736) (lf 120960776290500) (lf 120960776290500)) (node (lf 974965) (lf 792711602964119564) (lf 974965) (lf 974965))) (node (node (lf 12416458905) (lf 112159112134684) (lf 6936768493214165762080) (lf 12416458905)) (node (lf 1405154423310975000) (lf 1080976068271767582) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 16980353229) (lf 1144050653250650202) (lf 16980353229) (lf 16980353229)) (node (lf 13872496543863466164280) (lf 1044931877552914444) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 125906229502117) (lf 1116991672560844852) (lf 1153022670682914852) (lf 125906229502117)) (node (lf 13624729795) (lf 8855473077860397006892) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777095) (lf 124809066528856) (lf 131407277777095) (lf 131407277777095)) (node (lf 9445881521099197104318) (lf 6051252710184853962766) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 319495) (lf 3326265) (lf 720658409120333846) (lf 319495)) (node (lf 26941189349415) (lf 113254932398108) (lf 1153043562746331192) (lf 26941189349415)) (node (lf 1695823) (lf 9150503897146556252218) (lf 1695823) (lf 1695823)) (node (lf 16980484325) (lf 990895278759051324) (lf 16980484325) (lf 16980484325))) (node (node (lf 1140973581) (lf 3391851) (lf 990882088310505508) (lf 1140973581)) (node (lf 1532083) (lf 1035953265466703900) (lf 999920069864292432) (lf 1532083)) (node (lf 135804653084887) (lf 9371909871923351961676) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056439) (lf 990874387567788044) (lf 2056439) (lf 2056439))) (node (node (lf 4093878285) (lf 117656670355486) (lf 846764696245076000) (lf 4093878285)) (node (lf 11585104751532957909034) (lf 1144031961552699422) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 140202699579599) (lf 124805575901196) (lf 140202699579599) (lf 140202699579599)) (node (lf 141303956185273) (lf 882809985133166604) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 15503581351) (lf 16107044871) (lf 8560118003799113007142) (lf 15503581351)) (node (lf 56630687948871) (lf 138550143057966) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500754985) (lf 1022435873407041568) (lf 66527500754985) (lf 66527500754985)) (node (lf 3383707) (lf 8191093037137563779086) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9740205152083657228294) (lf 3162439) (lf 8191147084731138834454) (lf 9740205152083657228294)) (node (lf 131403519221927) (lf 95663551791132) (lf 1153040264479834172) (lf 131403519221927)) (node (lf 1071978770998051014) (lf 136353133035596) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8523735087) (lf 140752723673156) (lf 8523735087) (lf 8523735087))) (node (node (lf 10403111059) (lf 3408249) (lf 999900282681540664) (lf 10403111059)) (node (lf 103916265447589) (lf 963864884028997662) (lf 103916265447589) (lf 103916265447589)) (node (lf 1777753) (lf 1117005965339344974) (lf 1777753) (lf 1777753)) (node (lf 8389566517) (lf 127553684439052) (lf 8389566517) (lf 8389566517))) (node (node (lf 10551960982613777367054) (lf 139647037456414) (lf 8560172043696106668064) (lf 10551960982613777367054)) (node (lf 33539064438813) (lf 1144052852273938462) (lf 33539064438813) (lf 33539064438813)) (node (lf 140752388292768) (lf 1022407284896333838) (lf 140752388292768) (lf 140752388292768)) (node (lf 2056379) (lf 17180524556) (lf 2056379) (lf 2056379))) (node (node (lf 15637749927) (lf 1080976068271767559) (lf 7969840213335401267248) (lf 15637749927)) (node (lf 4899528773) (lf 1116988373153300526) (lf 4899528773) (lf 4899528773)) (node (lf 136905372803241) (lf 1022439172210409508) (lf 136905372803241) (lf 136905372803241)) (node (lf 3293455) (lf 828740402130911246) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1138699) (lf 3260753) (lf 1153024868766679062) (lf 1138699)) (node (lf 26941189365777) (lf 16107044892) (lf 1153040264614051902) (lf 26941189365777)) (node (lf 6107619411) (lf 139652339056726) (lf 6107619411) (lf 6107619411)) (node (lf 13577312605488510992464) (lf 1022439175700070488) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14429642899) (lf 3441023) (lf 17181130832) (lf 14429642899)) (node (lf 16577405079) (lf 1080966172666970142) (lf 16577405079) (lf 16577405079)) (node (lf 1777817) (lf 1135024762163773526) (lf 1777817) (lf 1777817)) (node (lf 8523800679) (lf 846766893925957644) (lf 8523800679) (lf 8523800679))) (node (node (lf 11476983971) (lf 11677319175) (lf 8191345248612301635616) (lf 11476983971)) (node (lf 1564735) (lf 125355869110316) (lf 1564735) (lf 1564735)) (node (lf 130307766132901) (lf 1022425977131155478) (lf 130307766132901) (lf 130307766132901)) (node (lf 2089087) (lf 675618014800035854) (lf 2089087) (lf 2089087))) (node (node (lf 11611234443) (lf 1135024762768031830) (lf 1044931877553176624) (lf 11611234443)) (node (lf 1663051) (lf 102266661453876) (lf 1663051) (lf 1663051)) (node (lf 614443) (lf 846773493613166640) (lf 614443) (lf 614443)) (node (lf 3178785) (lf 8117459183229922230286) (lf 3178785) (lf 3178785)))))) (node (node (node (node (node (lf 286727) (lf 3522851) (lf 140747018469390) (lf 286727)) (node (lf 12550758539) (lf 131950321729626) (lf 8191345257408394657840) (lf 12550758539)) (node (lf 6107521035) (lf 12080332852) (lf 6107521035) (lf 6107521035)) (node (lf 1941707) (lf 124806381568048) (lf 1941707) (lf 1941707))) (node (node (lf 11476885643) (lf 3178841) (lf 1153025968278323222) (lf 11476885643)) (node (lf 91882494582086001678942224) (lf 963882476215304220) (lf 1153049060707205182) (lf 91882494582086001678942224)) (node (lf 1728659) (lf 16912449626) (lf 1728659) (lf 1728659)) (node (lf 141303419363505) (lf 1022439175968505948) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3825410071) (lf 139646903238663) (lf 1044956070164627548) (lf 3825410071)) (node (lf 16577454231) (lf 737310) (lf 16577454231) (lf 16577454231)) (node (lf 12765696389844770185298) (lf 9298239994716249522262) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 16712130775) (lf 792724797103849484) (lf 16712130775) (lf 16712130775))) (node (node (lf 55528357437477) (lf 1116988374025961518) (lf 1153049058693939232) (lf 55528357437477)) (node (lf 1432179320012783646) (lf 8855355984270085161004) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 134705543946405) (lf 140754333909014) (lf 134705543946405) (lf 134705543946405)) (node (lf 14093884496544365527102) (lf 1153003977508569102) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1204363) (lf 3359023) (lf 84672462323734) (lf 1204363)) (node (lf 103915728511141) (lf 1135039056419192944) (lf 8560172056890246201400) (lf 103915728511141)) (node (lf 100344827939109294114947140) (lf 113262180548666) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584194605) (lf 1022439173552586808) (lf 7584194605) (lf 7584194605))) (node (node (lf 81605370723237347941498886) (lf 3424613) (lf 792721505682587680) (lf 81605370723237347941498886)) (node (lf 1080961228892078224) (lf 117653784674332) (lf 140750776565830) (lf 1080961228892078224)) (node (lf 1761367) (lf 139654889193596) (lf 1761367) (lf 1761367)) (node (lf 974931) (lf 990869989521211404) (lf 974931) (lf 974931))) (node (node (lf 10403070090) (lf 136348368306204) (lf 8560081971703559094304) (lf 10403070090)) (node (lf 12416622745) (lf 113255738097694) (lf 12416622745) (lf 12416622745)) (node (lf 52232909938719) (lf 9372063007504822370404) (lf 52232909938719) (lf 52232909938719)) (node (lf 141303956299993) (lf 972878680487821324) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 8412526040113757855876) (lf 963872580610506759) (lf 8191210142822503530532) (lf 8412526040113757855876)) (node (lf 1459208065542299714) (lf 102266258800686) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 135805189808295) (lf 127558583795816) (lf 135805189808295) (lf 135805189808295)) (node (lf 17249067257) (lf 7231844330904412749838) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1630343) (lf 3506491) (lf 1153009475603660822) (lf 1630343)) (node (lf 34637904994319) (lf 136347495153692) (lf 7969849227131725791292) (lf 34637904994319)) (node (lf 100949364644900102929465414) (lf 1080966172667232314) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906480301) (lf 140754334220348) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288473613) (lf 3375473) (lf 999890387076890662) (lf 3288473613)) (node (lf 1482805) (lf 1080990361923141660) (lf 140753058463824) (lf 1482805)) (node (lf 122609976631447) (lf 9298185946023162839116) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056403) (lf 91269800181772) (lf 2056403) (lf 2056403))) (node (node (lf 18144022421519) (lf 9060433950) (lf 1153024869437767712) (lf 18144022421519)) (node (lf 105015911276699) (lf 139646433181726) (lf 105015911276699) (lf 105015911276699)) (node (lf 17248805081) (lf 124807723646988) (lf 17248805081) (lf 17248805081)) (node (lf 9445854497302812229816) (lf 1044939574134423564) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 3825541159) (lf 16912539772) (lf 999890383050244134) (lf 3825541159)) (node (lf 127007486189767) (lf 927837186790375470) (lf 127007486189767) (lf 127007486189767)) (node (lf 66528037642313) (lf 140752723378208) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293449) (lf 8117315068041846112270) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1187973) (lf 3342663) (lf 828744800177422358) (lf 1187973)) (node (lf 105015105904783) (lf 1080962874132037660) (lf 1153049060572987452) (lf 105015105904783)) (node (lf 44535523156041) (lf 125358150811726) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175194287) (lf 1022439174492110918) (lf 16175194287) (lf 16175194287))) (node (node (lf 945853788618670227) (lf 3219847) (lf 140750106083388) (lf 945853788618670227)) (node (lf 1098979476296319140) (lf 95663551791134) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12691900403601495359512) (lf 9150611994532729618510) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16712114357) (lf 846764694902669324) (lf 16712114357) (lf 16712114357))) (node (node (lf 1297054836638056472) (lf 918828887084204039) (lf 8560181050895361425440) (lf 1297054836638056472)) (node (lf 68723570810909) (lf 9150368781461153497132) (lf 68723570810909) (lf 68723570810909)) (node (lf 811043) (lf 1044959917650018318) (lf 811043) (lf 811043)) (node (lf 14020088513050138345532) (lf 1044956066809085964) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 15637815465) (lf 113258623877198) (lf 8117423173124600873008) (lf 15637815465)) (node (lf 5973286981) (lf 9150611976940543574062) (lf 5973286981) (lf 5973286981)) (node (lf 9150666052579047833768) (lf 1022418281623388198) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3293461) (lf 8191201123528620867598) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 548875) (lf 3260709) (lf 8191345238716696985614) (lf 548875)) (node (lf 26941055131661) (lf 139646433181703) (lf 1153049059767681072) (lf 26941055131661)) (node (lf 13893198019) (lf 139650057355316) (lf 13893198019) (lf 13893198019)) (node (lf 1958091) (lf 1044959919931719728) (lf 1958091) (lf 1958091))) (node (node (lf 24740957921293) (lf 3293529) (lf 999881586957221910) (lf 24740957921293)) (node (lf 97318524526761) (lf 1080976068271767580) (lf 972885277557784644) (lf 97318524526761)) (node (lf 14564352197) (lf 136354743648356) (lf 14564352197) (lf 14564352197)) (node (lf 141303419314353) (lf 140752723886174) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 729113) (lf 98964972404764) (lf 140753058873448) (lf 729113)) (node (lf 1107989974287270038) (lf 16643981342) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1810525) (lf 1117018059967332442) (lf 1810525) (lf 1810525)) (node (lf 2089207) (lf 846773490995822604) (lf 2089207) (lf 2089207))) (node (node (lf 10773348923201055662114) (lf 918833288956182580) (lf 8117360116132747804708) (lf 10773348923201055662114)) (node (lf 140200551866543) (lf 8412679162496524402732) (lf 140200551866543) (lf 140200551866543)) (node (lf 9003056068993060733092) (lf 124806919045176) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 141304358887647) (lf 828747003361427470) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1597587) (lf 3244337) (lf 140747824349206) (lf 1597587)) (node (lf 846773498580123812) (lf 1144052852743716988) (lf 140749837041720) (lf 846773498580123812)) (node (lf 130306960629957) (lf 126456320278586) (lf 130306960629957) (lf 130306960629957)) (node (lf 8389501005) (lf 140754334187576) (lf 8389501005) (lf 8389501005))) (node (node (lf 113811198697611) (lf 3408231) (lf 882793498230161440) (lf 113811198697611)) (node (lf 3557187603) (lf 1135024762163740700) (lf 1153042464174211142) (lf 3557187603)) (node (lf 52232641372183) (lf 9150512914241415659596) (lf 52232641372183) (lf 52232641372183)) (node (lf 679987) (lf 720658405899026444) (lf 679987) (lf 679987))) (node (node (lf 102264984453258) (lf 98959536406535) (lf 7231952427191074488352) (lf 102264984453258)) (node (lf 136901614280873) (lf 1135020364117164062) (lf 136901614280873) (lf 136901614280873)) (node (lf 69825364418639) (lf 9372081023002843512934) (lf 69825364418639) (lf 69825364418639)) (node (lf 136905775325369) (lf 140749836845068) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 88859811084653856798556166) (lf 13825515598) (lf 8191327236412815376420) (lf 88859811084653856798556166)) (node (lf 13758931139) (lf 113261375242286) (lf 13758931139) (lf 13758931139)) (node (lf 9076870067985174806694) (lf 1022413883174158368) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 17249050865) (lf 8117288046444081840142) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 598023) (lf 3547567) (lf 7305658333195195957270) (lf 598023)) (node (lf 91277957943850287122169870) (lf 11543085084) (lf 7969885255928744820796) (lf 91277957943850287122169870)) (node (lf 122609439695047) (lf 9372026955618059157562) (lf 122609439695047) (lf 122609439695047)) (node (lf 8523751535) (lf 140754334236734) (lf 8523751535) (lf 8523751535))) (node (node (lf 5436219409) (lf 3482023) (lf 882802294323183664) (lf 5436219409)) (node (lf 3825639461) (lf 1135039055815114780) (lf 8560289170271767347292) (lf 3825639461)) (node (lf 135804653068439) (lf 9372081008709192351820) (lf 135804653068439) (lf 135804653068439)) (node (lf 1728691) (lf 104463939911692) (lf 1728691) (lf 1728691))) (node (node (lf 52229017165839) (lf 126450682544135) (lf 7969849211738563002400) (lf 52229017165839)) (node (lf 9224227824150619963546) (lf 1117019159478976542) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832836769) (lf 124809334456332) (lf 14832836769) (lf 14832836769)) (node (lf 2056315) (lf 990900775847247884) (lf 2056315) (lf 2056315))) (node (node (lf 7046766629) (lf 927853682350473292) (lf 828759093828583472) (lf 7046766629)) (node (lf 127008023109831) (lf 9371873826633658515502) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835916005) (lf 1022418281489170468) (lf 136904835916005) (lf 136904835916005)) (node (lf 3260685) (lf 6936768483318561112078) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1253521) (lf 3490125) (lf 7231970436092025864214) (lf 1253521)) (node (lf 8781505959783715651750) (lf 1135009369000722460) (lf 1153030369009254462) (lf 8781505959783715651750)) (node (lf 62127843418185) (lf 138552290541646) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114718415) (lf 140754334302278) (lf 17114718415) (lf 17114718415))) (node (node (lf 151736094523416) (lf 3441021) (lf 107762474942532) (lf 151736094523416)) (node (lf 12416606375) (lf 12080021534) (lf 12416606375) (lf 12416606375)) (node (lf 14564384921) (lf 9298239990318203011150) (lf 14564384921) (lf 14564384921)) (node (lf 2007269) (lf 87966299193356) (lf 2007269) (lf 2007269))) (node (node (lf 10805772432) (lf 1026915281966759980) (lf 999887084515360800) (lf 10805772432)) (node (lf 139100906021037) (lf 8412526040109193527340) (lf 139100906021037) (lf 139100906021037)) (node (lf 1859747) (lf 1022405086409916438) (lf 1859747) (lf 1859747)) (node (lf 141304224522429) (lf 693636815516778510) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 3959791659) (lf 1144027563976278094) (lf 8117450194722365145136) (lf 3959791659)) (node (lf 7047159881) (lf 9298194936729743179822) (lf 7047159881) (lf 7047159881)) (node (lf 1007725) (lf 1022425978204897318) (lf 1007725) (lf 1007725)) (node (lf 3227927) (lf 7305766415188206534670) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 9518817198302440800262) (lf 3211559) (lf 1153043559927758862) (lf 9518817198302440800262)) (node (lf 33538393350157) (lf 1080989262411497479) (lf 1153024871048380472) (lf 33538393350157)) (node (lf 44535388921869) (lf 963869282344288308) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056395) (lf 1022420481854636088) (lf 2056395) (lf 2056395))) (node (node (lf 9887797121270329483274) (lf 3440987) (lf 8560262110191096102934) (lf 9887797121270329483274)) (node (lf 132503030849681) (lf 963883575726948380) (lf 8560262135479863541828) (lf 132503030849681)) (node (lf 16443449541) (lf 136354877866086) (lf 16443449541) (lf 16443449541)) (node (lf 1153054011731837104) (lf 84671924912140) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10805780631) (lf 1089564) (lf 6936723457217891975200) (lf 10805780631)) (node (lf 1515577) (lf 963882476215304222) (lf 1515577) (lf 1515577)) (node (lf 68725718491165) (lf 1117019159478976602) (lf 68725718491165) (lf 68725718491165)) (node (lf 2039929) (lf 972874282441244684) (lf 2039929) (lf 2039929))) (node (node (lf 125905692565667) (lf 1026919677798285319) (lf 6936804524210208047140) (lf 125905692565667)) (node (lf 13356277955) (lf 1135001672419590188) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798918) (lf 124807858569286) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 9445881521099734106334) (lf 999883789201817614) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1613957) (lf 3227961) (lf 7010483406417541988374) (lf 1613957)) (node (lf 1062952877763674276) (lf 102258473943068) (lf 8191345261806441168952) (lf 1062952877763674276)) (node (lf 129757137707210) (lf 139650460008506) (lf 129757137707210) (lf 129757137707210)) (node (lf 16980517101) (lf 891816086956720188) (lf 16980517101) (lf 16980517101))) (node (node (lf 927837190414786694) (lf 3211625) (lf 999887088542007328) (lf 927837190414786694)) (node (lf 12550840499) (lf 136347495645212) (lf 999917870841004112) (lf 12550840499)) (node (lf 122610110882003) (lf 8855401037858544992332) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007267) (lf 855766396733407244) (lf 2007267) (lf 2007267))) (node (node (lf 33537319477261) (lf 1105950) (lf 8117396142730743578656) (lf 33537319477261)) (node (lf 11585104751533025091634) (lf 1080981565829988382) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14967038159) (lf 15234973708) (lf 14967038159) (lf 14967038159)) (node (lf 136905641238745) (lf 990895278289027084) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 15503532199) (lf 15301910628) (lf 6936768496512700645414) (lf 15503532199)) (node (lf 8412634141899923931268) (lf 126455514972206) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273498665) (lf 1022424878290599968) (lf 57731273498665) (lf 57731273498665)) (node (lf 3195139) (lf 7010501416418004992014) (lf 3195139) (lf 3195139)))) (node (node (node (lf 335897) (lf 3260741) (lf 7010555464011580047382) (lf 335897)) (node (lf 97318524510351) (lf 1135001672419213340) (lf 140750105477180) (lf 97318524510351)) (node (lf 122609439662223) (lf 125358016593996) (lf 122609439662223) (lf 122609439662223)) (node (lf 7449927759) (lf 1022438074846249028) (lf 7449927759) (lf 7449927759))) (node (node (lf 96767761850510) (lf 3473779) (lf 855785094605422648) (lf 96767761850510)) (node (lf 103916265447603) (lf 1144052852273938460) (lf 103916265447603) (lf 103916265447603)) (node (lf 9076798002144061571222) (lf 9298122896727891165262) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121131109) (lf 118757591285772) (lf 8121131109) (lf 8121131109))) (node (node (lf 52231030431767) (lf 138546786844679) (lf 1153025968949411872) (lf 52231030431767)) (node (lf 33539064504365) (lf 1144046255204073502) (lf 33539064504365) (lf 33539064504365)) (node (lf 122060556402848) (lf 17181925388) (lf 122060556402848) (lf 122060556402848)) (node (lf 1007675) (lf 120952453726220) (lf 1007675) (lf 1007675))) (node (node (lf 11342766245) (lf 1026932871938015239) (lf 7231970450385677025328) (lf 11342766245)) (node (lf 8486466157489772093574) (lf 9371909855430677545006) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 132506789388489) (lf 1022421580024102948) (lf 132506789388489) (lf 132506789388489)) (node (lf 3211535) (lf 8191147080333092323342) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1646745) (lf 3457359) (lf 8117414151631694954518) (lf 1646745)) (node (lf 8781505959233624260750) (lf 737308) (lf 8117540274411494113342) (lf 8781505959233624260750)) (node (lf 12396716465226540187664) (lf 131955757547606) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1974385) (lf 127558583386192) (lf 1974385) (lf 1974385))) (node (node (lf 10256777027746147745798) (lf 3359103) (lf 999907979262935110) (lf 10256777027746147745798)) (node (lf 16577454265) (lf 12482723870) (lf 16577454265) (lf 16577454265)) (node (lf 136903762043033) (lf 1035945568885227606) (lf 136903762043033) (lf 136903762043033)) (node (lf 8523817079) (lf 1044923081459761164) (lf 8523817079) (lf 8523817079))) (node (node (lf 11208532131) (lf 1116987274514333740) (lf 8191327234213792120864) (lf 11208532131)) (node (lf 138551150198964) (lf 112161729380396) (lf 138551150198964) (lf 138551150198964)) (node (lf 107598678076773038304280612) (lf 1022420479572934678) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 9445872513900345000124) (lf 6789077437138304417806) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11745468587) (lf 1035945570965700694) (lf 1153030368069730352) (lf 11745468587)) (node (lf 14564270277) (lf 9298276001523035996206) (lf 14564270277) (lf 14564270277)) (node (lf 909355) (lf 1044959919260631078) (lf 909355) (lf 909355)) (node (lf 3490077) (lf 8560145012202737745934) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597573) (lf 3375405) (lf 828747003898298390) (lf 1597573)) (node (lf 90673421238057828838834188) (lf 1144039658604183652) (lf 7969849224932702535736) (lf 90673421238057828838834188)) (node (lf 51132727140421) (lf 9371981916323250487348) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941613) (lf 101161714188344) (lf 1941613) (lf 1941613))) (node (node (lf 43432789811215) (lf 3318163) (lf 8560289131788860375062) (lf 43432789811215)) (node (lf 1080961229026328744) (lf 1080977167783411740) (lf 1153049061109858372) (lf 1080961229026328744)) (node (lf 134155184308434) (lf 138554572243056) (lf 134155184308434) (lf 134155184308434)) (node (lf 958563) (lf 828740400519954444) (lf 958563) (lf 958563))) (node (node (lf 14563942553) (lf 113258757996572) (lf 7010555469509138186272) (lf 14563942553)) (node (lf 1405189058262892584) (lf 1117004865827602462) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 16980353229) (lf 1144052852273938522) (lf 16980353229) (lf 16980353229)) (node (lf 13872496543863466033208) (lf 140749299908620) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 6641602578041397330052) (lf 1116991671687872519) (lf 8117414159328276348964) (lf 6641602578041397330052)) (node (lf 14161600707) (lf 98967723868206) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777063) (lf 138003474497628) (lf 131407277777063) (lf 131407277777063)) (node (lf 9408965512754617893054) (lf 6493974567954688507918) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 581639) (lf 3359035) (lf 7969714098252183502870) (lf 581639)) (node (lf 34637904994347) (lf 117653515780124) (lf 1153049060304551992) (lf 34637904994347)) (node (lf 52232238784583) (lf 9371864826031473524794) (lf 52232238784583) (lf 52232238784583)) (node (lf 15906676941) (lf 999902478013808700) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214731791) (lf 3457387) (lf 999889287565262884) (lf 2214731791)) (node (lf 1466531) (lf 1080989262411497500) (lf 1044956066809086032) (lf 1466531)) (node (lf 122610110881943) (lf 1080976068271882316) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023651) (lf 999881586956746764) (lf 2023651) (lf 2023651))) (node (node (lf 6241361933) (lf 117653515780103) (lf 7969840204539308245024) (lf 6241361933)) (node (lf 105016045559979) (lf 126450683035678) (lf 105016045559979) (lf 105016045559979)) (node (lf 139652943757518) (lf 124805710135308) (lf 139652943757518) (lf 139652943757518)) (node (lf 141303956054201) (lf 104458973855756) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 8486285992611741450374) (lf 16644087928) (lf 1153022670817132582) (lf 8486285992611741450374)) (node (lf 98530627489893313900199942) (lf 139649654702126) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642341) (lf 1022438072430329888) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178761) (lf 8560027918612425900046) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1106053) (lf 3211591) (lf 8560081966206000955414) (lf 1106053)) (node (lf 105015240155279) (lf 1080959575597105180) (lf 8191345264005464424508) (lf 105015240155279)) (node (lf 999912930287337614) (lf 138552156323916) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7449731119) (lf 140754334285892) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013723795) (lf 3424633) (lf 140749837647928) (lf 12013723795)) (node (lf 134702591025317) (lf 94564040146974) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526426882121) (lf 1135020364117262414) (lf 66526426882121) (lf 66526426882121)) (node (lf 7852564533) (lf 17181130764) (lf 7852564533) (lf 7852564533))) (node (node (lf 1318945) (lf 783720902088310828) (lf 891800692518862880) (lf 1318945)) (node (lf 68723570860077) (lf 6862972516317008347180) (lf 68723570860077) (lf 68723570860077)) (node (lf 140752254075040) (lf 1022408384407977998) (lf 140752254075040) (lf 140752254075040)) (node (lf 2072701) (lf 990910671452045324) (lf 2072701) (lf 2072701))) (node (node (lf 11879653541) (lf 1117004866700378188) (lf 8117414165925346115632) (lf 11879653541)) (node (lf 5436416071) (lf 1135002771931217966) (lf 5436416071) (lf 5436416071)) (node (lf 9150666052579048063176) (lf 1044959919126413348) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3178773) (lf 8117396132835138928654) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1006739467) (lf 3342673) (lf 855766397941694486) (lf 1006739467)) (node (lf 62125695688749) (lf 16643981340) (lf 8191345265104976052286) (lf 62125695688749)) (node (lf 6107586627) (lf 15301640282) (lf 6107586627) (lf 6107586627)) (node (lf 13577312605488510992432) (lf 1130525566756962392) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 963853893275631750) (lf 3473791) (lf 990910675612827736) (lf 963853893275631750)) (node (lf 12819259559) (lf 1135009369000722462) (lf 12819259559) (lf 12819259559)) (node (lf 16711885001) (lf 1144031961552732246) (lf 16711885001) (lf 16711885001)) (node (lf 8523800663) (lf 855774093314916364) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013854883) (lf 918829990421299246) (lf 8560280130087163756576) (lf 12013854883)) (node (lf 34638576082975) (lf 131952938975276) (lf 34638576082975) (lf 34638576082975)) (node (lf 134705812644037) (lf 1022435872735952918) (lf 134705812644037) (lf 134705812644037)) (node (lf 69826438225983) (lf 7969669057857863204878) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 11745452195) (lf 1144031962022789206) (lf 140749300170800) (lf 11745452195)) (node (lf 5302231115) (lf 8855274923874838855732) (lf 5302231115) (lf 5302231115)) (node (lf 109412288176133264657432618) (lf 1022420481317765168) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3211553) (lf 8191246159524894654478) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 548871) (lf 3178789) (lf 8117540248023215046670) (lf 548871)) (node (lf 6862972516324592599178) (lf 136348368306266) (lf 8560280138883256778800) (lf 6862972516324592599178)) (node (lf 13893214411) (lf 131953475846196) (lf 13893214411) (lf 13893214411)) (node (lf 1941675) (lf 1022435874480783408) (lf 1941675) (lf 1941675))) (node (node (lf 13624369291) (lf 3211609) (lf 8191237156723686408214) (lf 13624369291)) (node (lf 11216124826914795126800) (lf 112156226453532) (lf 891820483728162884) (lf 11216124826914795126800)) (node (lf 14430134467) (lf 17046683738) (lf 14430134467) (lf 14430134467)) (node (lf 141303419347177) (lf 1044959922884509788) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5972893719) (lf 94566925828124) (lf 140752253567068) (lf 5972893719)) (node (lf 16577257623) (lf 15301640222) (lf 16577257623) (lf 16577257623)) (node (lf 12765696389844770185290) (lf 9372026971011221946454) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 2040055) (lf 846767993437601804) (lf 2040055) (lf 2040055))) (node (node (lf 55528894308389) (lf 1144009971790233646) (lf 7010510435711887654948) (lf 55528894308389)) (node (lf 11732696719070832476190) (lf 9150503889449974857772) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 9003074085041039229124) (lf 124805308432416) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 115457101795695841518534718) (lf 720660612304338958) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1335435) (lf 3457327) (lf 990876590483931158) (lf 1335435)) (node (lf 130304007577765) (lf 1144046255673950320) (lf 1153029269094957112) (lf 130304007577765)) (node (lf 100344827885064449117683724) (lf 117660227125306) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8389501029) (lf 1130525564609478712) (lf 8389501029) (lf 8389501029))) (node (node (lf 81605370723245044590043142) (lf 3457381) (lf 828750302701617184) (lf 81605370723245044590043142)) (node (lf 1466419) (lf 1035945568885194780) (lf 8117540278809540624454) (lf 1466419)) (node (lf 52232775721031) (lf 7896134317226884448332) (lf 52232775721031) (lf 52232775721031)) (node (lf 974899) (lf 999877188910170124) (lf 974899) (lf 974899))) (node (node (lf 12483518610) (lf 138547391594524) (lf 1153018272367902752) (lf 12483518610)) (node (lf 16711622837) (lf 1035941170838618142) (lf 16711622837) (lf 16711622837)) (node (lf 69825364451407) (lf 9372081021903331885156) (lf 69825364451407) (lf 69825364451407)) (node (lf 141303956299961) (lf 990893079265738764) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1368103) (lf 102260621656071) (lf 882795692287361060) (lf 1368103)) (node (lf 11953940561512800755778) (lf 8855274920576303972398) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 9076870068535266394310) (lf 17181925530) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 17249067249) (lf 7305631307199385174030) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 139271) (lf 3522875) (lf 6789140491931134230550) (lf 139271)) (node (lf 61027123601455) (lf 138546786844700) (lf 8191210156016643063868) (lf 61027123601455)) (node (lf 100949364581849158054887438) (lf 1135009369000984634) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 9298240007367613317292) (lf 1022424880303865918) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5435957261) (lf 3408241) (lf 140748629688358) (lf 5435957261)) (node (lf 31339638579237) (lf 1117019159478976540) (lf 8191345279398627213400) (lf 31339638579237)) (node (lf 118211661586583) (lf 9372026965513663807564) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056371) (lf 96767358402572) (lf 2056371) (lf 2056371))) (node (node (lf 34636831121431) (lf 125353251864606) (lf 7231979448788838760480) (lf 34636831121431)) (node (lf 105015911211163) (lf 1035953265466703902) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967054497) (lf 124807857881100) (lf 14967054497) (lf 14967054497)) (node (lf 9187586568371679461560) (lf 140750239547404) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 7046766631) (lf 17046741118) (lf 6936804530807277813808) (lf 7046766631)) (node (lf 118211393151171) (lf 8486430111093989425198) (lf 118211393151171) (lf 118211393151171)) (node (lf 66528037642281) (lf 140754333990944) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326217) (lf 8191102044336818536462) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1253509) (lf 3375437) (lf 8191183113528157863958) (lf 1253509)) (node (lf 105015105872015) (lf 12482723868) (lf 1153029269497610302) (lf 105015105872015)) (node (lf 62127843434573) (lf 126457662455886) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114718439) (lf 1130525565549002822) (lf 17114718439) (lf 17114718439))) (node (node (lf 1243022086335823890) (lf 3375485) (lf 990896381961666622) (lf 1243022086335823890)) (node (lf 1098981675319574692) (lf 1080959575597105182) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1549304248486395928) (lf 9371972923417646891086) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 16980549861) (lf 855771894291628044) (lf 16980549861) (lf 16980549861))) (node (node (lf 1297054836638056464) (lf 927836090164428844) (lf 1153030366995988512) (lf 1297054836638056464)) (node (lf 68723570745373) (lf 9297942734051098345516) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876195) (lf 140752723230734) (lf 1876195) (lf 1876195)) (node (lf 114852565098911132447113276) (lf 140752253059084) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15637881001) (lf 1026933973664432206) (lf 8191210149419573297200) (lf 15637881001)) (node (lf 7047028805) (lf 9298185929530488422446) (lf 7047028805) (lf 7047028805)) (node (lf 9150666052578913616040) (lf 846767996055027750) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3326229) (lf 8560136005003482988558) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 286739) (lf 3309861) (lf 8560280120191559106574) (lf 286739)) (node (lf 33538124898341) (lf 139647037456474) (lf 8117414170323392626744) (lf 33538124898341)) (node (lf 13893197963) (lf 8486430114392524308532) (lf 13893197963) (lf 13893197963)) (node (lf 1958059) (lf 140752723509296) (lf 1958059) (lf 1958059))) (node (node (lf 42334217805837) (lf 3342681) (lf 1044917583902015510) (lf 42334217805837)) (node (lf 97318524526737) (lf 1117004865827602460) (lf 999906875724660804) (lf 97318524526737)) (node (lf 14832787653) (lf 138553766936676) (lf 14832787653) (lf 14832787653)) (node (lf 1153054011731837160) (lf 140754334498910) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 3825475609) (lf 98959536390151) (lf 7010501426313609642016) (lf 3825475609)) (node (lf 1107986675349635222) (lf 16912449566) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 68725718605901) (lf 1135032458745249882) (lf 68725718605901) (lf 68725718605901)) (node (lf 16577781975) (lf 855780690384781324) (lf 16577781975) (lf 16577781975))) (node (node (lf 10773348927599102173218) (lf 963869285229969460) (lf 8191147092427720228900) (lf 10773348927599102173218)) (node (lf 17114325167) (lf 9371909854331165917228) (lf 17114325167) (lf 17114325167)) (node (lf 9003074083391570215076) (lf 103364428587068) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 141304358887615) (lf 846761401870942222) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1597603) (lf 3309873) (lf 6493974572352735019030) (lf 1597603)) (node (lf 8707709976289488486564) (lf 94560953024540) (lf 8117540271112959230008) (lf 8707709976289488486564)) (node (lf 1062970472097464516) (lf 131953878499386) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8389500973) (lf 855787289937690684) (lf 8389500973) (lf 8389500973))) (node (node (lf 783705509597364358) (lf 3424615) (lf 87971265642528) (lf 783705509597364358)) (node (lf 3959840803) (lf 1144031961552699420) (lf 1153043563685855302) (lf 3959840803)) (node (lf 103367511432038939215151174) (lf 9298086866831360507980) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 111830139851395718072385586) (lf 792716001010696204) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214830093) (lf 102258473943047) (lf 7305739403486046912544) (lf 2214830093)) (node (lf 1116994424494424216) (lf 1144027563506122782) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 52232641437727) (lf 9372081032898448162936) (lf 52232641437727) (lf 52232641437727)) (node (lf 141303956283625) (lf 855787287454646284) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10847144904496058220550) (lf 14362386518) (lf 8560280132286187012132) (lf 10847144904496058220550)) (node (lf 15369543875) (lf 117659421818926) (lf 15369543875) (lf 15369543875)) (node (lf 1908841) (lf 1022418281220735008) (lf 1908841) (lf 1908841)) (node (lf 17249018097) (lf 8560009904213916385294) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 204817) (lf 3178821) (lf 8191102048734865047574) (lf 204817)) (node (lf 91277957943849737030778894) (lf 918828887084204060) (lf 8191246184813662093372) (lf 91277957943849737030778894)) (node (lf 113813078204559) (lf 113263388508236) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211023) (lf 1022425980218163268) (lf 7584211023) (lf 7584211023))) (node (node (lf 10805715087) (lf 3359091) (lf 990888685380272176) (lf 10805715087)) (node (lf 7852204085) (lf 1144046255204073500) (lf 1153043565162250332) (lf 7852204085)) (node (lf 135804116066455) (lf 8412679181188222074958) (lf 135804116066455) (lf 135804116066455)) (node (lf 9224480056518695862450) (lf 107762474844172) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 52231030448159) (lf 126452897726494) (lf 8117423164328507850784) (lf 52231030448159)) (node (lf 9224218816401005428890) (lf 1135033558256893982) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17248788641) (lf 124809468690444) (lf 17248788641) (lf 17248788641)) (node (lf 1024123) (lf 999907975236206604) (lf 1024123) (lf 1024123))) (node (node (lf 3825606697) (lf 963882479369502796) (lf 8117396151526836600880) (lf 3825606697)) (node (lf 7896134315035445444742) (lf 963865983809404974) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108608659625) (lf 846766896543399972) (lf 128108608659625) (lf 128108608659625)) (node (lf 3293453) (lf 7010555459613533536270) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1384593) (lf 3359055) (lf 7305757412386998288406) (lf 1384593)) (node (lf 8781442908838841073806) (lf 13690830876) (lf 990896377800818750) (lf 8781442908838841073806)) (node (lf 62127843418129) (lf 139651802185806) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114718383) (lf 124809065988176) (lf 17114718383) (lf 17114718383))) (node (node (lf 1237015) (lf 3473789) (lf 1044942876025094212) (lf 1237015)) (node (lf 12416606359) (lf 1080962874132037662) (lf 12416606359) (lf 12416606359)) (node (lf 14564384969) (lf 9372062995410194464846) (lf 14564384969) (lf 14564384969)) (node (lf 16443547829) (lf 972865486348091404) (lf 16443547829) (lf 16443547829))) (node (node (lf 1335331) (lf 1035922481221517356) (lf 1044923081460154400) (lf 1335331)) (node (lf 139100905971885) (lf 9297969755648862617644) (lf 139100905971885) (lf 139100905971885)) (node (lf 1876069) (lf 1022407285433204758) (lf 1876069) (lf 1876069)) (node (lf 139104127525053) (lf 5903633721598635327502) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 3154468899) (lf 117656670388310) (lf 8560172052492199690288) (lf 3154468899)) (node (lf 13490512069) (lf 9371981913024715604014) (lf 13490512069) (lf 13490512069)) (node (lf 893003) (lf 91266109538342) (lf 893003) (lf 893003)) (node (lf 3277079) (lf 855761999895183374) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1138821) (lf 3227943) (lf 1153049057485979662) (lf 1138821)) (node (lf 33538124849165) (lf 1117018060839911524) (lf 7231979461982978293816) (lf 33538124849165)) (node (lf 51132458688581) (lf 9371909858729212428340) (lf 51132458688581) (lf 51132458688581)) (node (lf 2056363) (lf 1022421581366280248) (lf 2056363) (lf 2056363))) (node (node (lf 9887797121271134814221) (lf 3473755) (lf 8191345243114743496726) (lf 9887797121271134814221)) (node (lf 132503030833321) (lf 113255738097692) (lf 8191345268403510935620) (lf 132503030833321)) (node (lf 16443482309) (lf 138553901154406) (lf 16443482309) (lf 16443482309)) (node (lf 1153054011731804336) (lf 720654007852449804) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 12416393367) (lf 229383) (lf 8560036935707285307424) (lf 12416393367)) (node (lf 66524279119913) (lf 112156226453534) (lf 66524279119913) (lf 66524279119913)) (node (lf 1810637) (lf 1144046255204073562) (lf 1810637) (lf 1810637)) (node (lf 66527500640313) (lf 990888681219162124) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 125906229436579) (lf 1035926879268028468) (lf 8117396144929766834212) (lf 125906229436579)) (node (lf 13624713411) (lf 1144008871808548908) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798886) (lf 15234973776) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 9445881521099734106302) (lf 1044919785475604494) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 122887) (lf 3277113) (lf 7231844335302459260950) (lf 122887)) (node (lf 1062952877965025444) (lf 245788) (lf 8560280143281303289912) (lf 1062952877965025444)) (node (lf 1062970472097464516) (lf 8412634134196832010298) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175177933) (lf 103360737443900) (lf 16175177933) (lf 16175177933))) (node (node (lf 927837190347636870) (lf 3342697) (lf 1044923084815794208) (lf 927837190347636870)) (node (lf 12148170915) (lf 138546787336220) (lf 1044953867785797712) (lf 12148170915)) (node (lf 119311441748119) (lf 9150548943038434689100) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007251) (lf 891795194289242124) (lf 2007251) (lf 2007251))) (node (node (lf 51129505521677) (lf 113258623778846) (lf 8191183119025716002848) (lf 51129505521677)) (node (lf 11585104751533025091626) (lf 1117010363385823262) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 17114587351) (lf 16845586444) (lf 17114587351) (lf 17114587351)) (node (lf 136905641238713) (lf 999902477677985804) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 11745419427) (lf 15436128358) (lf 8560081975002093977638) (lf 11745419427)) (node (lf 1630279) (lf 131953073193006) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 1022425977802244128) (lf 66528037642343) (lf 66528037642343)) (node (lf 3416479) (lf 7305649321597894688782) (lf 3416479) (lf 3416479)))) (node (node (node (lf 598041) (lf 3293509) (lf 7231916392896497319958) (lf 598041)) (node (lf 105015240155303) (lf 11677319196) (lf 8117540273311982485564) (lf 105015240155303)) (node (lf 131405532684431) (lf 126457528238156) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449927727) (lf 1022439174357893188) (lf 7449927727) (lf 7449927727))) (node (node (lf 1204243) (lf 3252619) (lf 101165405175864) (lf 1204243)) (node (lf 101716973740197) (lf 783720896249823262) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076770979996205891734) (lf 9371909873022863589454) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121131061) (lf 120956614574092) (lf 8121131061) (lf 8121131061))) (node (node (lf 52231030431759) (lf 139646903238686) (lf 7305793446681575456800) (lf 52231030431759)) (node (lf 33539064504349) (lf 1135043453861691422) (lf 33539064504349) (lf 33539064504349)) (node (lf 1153043565163249824) (lf 137999045214222) (lf 1153043565163249824) (lf 1153043565163249824)) (node (lf 2072827) (lf 122052099571724) (lf 2072827) (lf 2072827))) (node (node (lf 11879653543) (lf 1035940073407561804) (lf 7305757426680649449520) (lf 11879653543)) (node (lf 8486466157489704943750) (lf 1026916379263713326) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789388457) (lf 1022424878559035428) (lf 132506789388457) (lf 132506789388457)) (node (lf 3244303) (lf 1153018271159943182) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1646761) (lf 3211601) (lf 8191201127926667378710) (lf 1646761)) (node (lf 1450033) (lf 15301640220) (lf 8191327250706466537534) (lf 1450033)) (node (lf 12396716465226405969936) (lf 136353804124246) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 62129856716849) (lf 17181728848) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10256777031044749778950) (lf 3383707) (lf 120956614574160) (lf 10256777031044749778950)) (node (lf 12416508055) (lf 918836583665713182) (lf 12416508055) (lf 12416508055)) (node (lf 1777865) (lf 1080981565830021206) (lf 1777865) (lf 1777865)) (node (lf 8121147495) (lf 140748226035724) (lf 8121147495) (lf 8121147495))) (node (node (lf 11476967587) (lf 810743599364210734) (lf 8560262115688654241824) (lf 11476967587)) (node (lf 138551150198956) (lf 117659287601196) (lf 138551150198956) (lf 138551150198956)) (node (lf 107598678076771388835266596) (lf 1130506870629826582) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 9445872513899808129212) (lf 6936651389728249266190) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 11611234467) (lf 1080981567239487574) (lf 990888681219424304) (lf 11611234467)) (node (lf 15638012101) (lf 9372062977818008420398) (lf 15638012101) (lf 15638012101)) (node (lf 811083) (lf 140754334040102) (lf 811083) (lf 811083)) (node (lf 3408159) (lf 1153025967741452302) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138823) (lf 3440941) (lf 846761402407813142) (lf 1138823)) (node (lf 97318390292645) (lf 1144039658738401380) (lf 8117423177522647384120) (lf 97318390292645)) (node (lf 44535388872717) (lf 9298239976024551850036) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194661) (lf 124806918438968) (lf 7584194661) (lf 7584194661))) (node (node (lf 43433863667727) (lf 3514795) (lf 1153043560464629782) (lf 43433863667727)) (node (lf 8855234388183685070992) (lf 1117005965339246620) (lf 990900775847329862) (lf 8855234388183685070992)) (node (lf 134154915823812) (lf 139654083887216) (lf 134154915823812) (lf 134154915823812)) (node (lf 958547) (lf 855761998686830604) (lf 958547) (lf 958547))) (node (node (lf 14564139161) (lf 8926216220) (lf 792721500716531744) (lf 14564139161)) (node (lf 11511308765289616048152) (lf 1135019264605519902) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1826911) (lf 9150621013826612281444) (lf 1826911) (lf 1826911)) (node (lf 13872496543862660726840) (lf 846777889042399244) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 8412490009117514285188) (lf 1135006071070359604) (lf 8191201135623248773156) (lf 8412490009117514285188)) (node (lf 14161633475) (lf 7600869301964008489006) (lf 14161633475) (lf 14161633475)) (node (lf 135805324288199) (lf 122056126259294) (lf 135805324288199) (lf 135805324288199)) (node (lf 141304359002361) (lf 6789122473134578204686) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1171591) (lf 3391803) (lf 8117288050842128351254) (lf 1171591)) (node (lf 26941189349391) (lf 6040043548) (lf 7231979464182001549372) (lf 26941189349391)) (node (lf 44535523106831) (lf 8855364999165921312826) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906676909) (lf 1044938474623098940) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288473615) (lf 3506539) (lf 140748495470628) (lf 3288473615)) (node (lf 1466515) (lf 1117018059967332380) (lf 140752253059152) (lf 1466515)) (node (lf 135804250415303) (lf 1117004865827717196) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023635) (lf 1044917583901540364) (lf 2023635) (lf 2023635))) (node (node (lf 6241624093) (lf 117656804573214) (lf 8117414157129253093408) (lf 6241624093)) (node (lf 105016045559963) (lf 131948912263198) (lf 105016045559963) (lf 105016045559963)) (node (lf 14967087321) (lf 124806918242316) (lf 14967087321) (lf 14967087321)) (node (lf 136904835801273) (lf 972881979022753804) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1384489) (lf 16643981319) (lf 1153024869840420902) (lf 1384489)) (node (lf 98531217821732469624815622) (lf 918829987535618094) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454227529) (lf 1022439171941974048) (lf 62129454227529) (lf 62129454227529)) (node (lf 3211529) (lf 1153011674090078222) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1187975) (lf 3227975) (lf 1153018271696814102) (lf 1187975)) (node (lf 131404458762415) (lf 1135002771930857500) (lf 8560280145480326545468) (lf 131404458762415)) (node (lf 1071970524325265550) (lf 139651667968076) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16175194343) (lf 124807857963078) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161207443) (lf 3449251) (lf 855787293628678204) (lf 14161207443)) (node (lf 846777897163571364) (lf 1144008871808172062) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 66526426882073) (lf 1144027563506221134) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980582645) (lf 738678302235164684) (lf 16980582645) (lf 16980582645))) (node (node (lf 18144022470681) (lf 810742499852582956) (lf 7969885240535582031904) (lf 18144022470681)) (node (lf 68723570860061) (lf 95669054717996) (lf 68723570860061) (lf 68723570860061)) (node (lf 827491) (lf 846754801915494414) (lf 827491) (lf 827491)) (node (lf 14020088513050675347548) (lf 999917870841004044) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12416524453) (lf 1135019265209892940) (lf 8191201142220318539824) (lf 12416524453)) (node (lf 5973286983) (lf 1144009971320176686) (lf 5973286983) (lf 5973286983)) (node (lf 9150666052579048063144) (lf 140752723410980) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3195157) (lf 8191183109130111352846) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10403045515) (lf 3359063) (lf 8117423158830949711894) (lf 10403045515)) (node (lf 62125695672337) (lf 16912449564) (lf 1153042463637340222) (lf 62125695672337)) (node (lf 6107586579) (lf 15435874394) (lf 6107586579) (lf 6107586579)) (node (lf 13577312605488510795824) (lf 1044959922616074328) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1253401) (lf 3506559) (lf 999917874867585112) (lf 1253401)) (node (lf 12819259543) (lf 13690830878) (lf 12819259543) (lf 12819259543)) (node (lf 16711884953) (lf 9371972927815693402198) (lf 16711884953) (lf 16711884953)) (node (lf 7986798679) (lf 90165322481676) (lf 7986798679) (lf 7986798679))) (node (node (lf 8338730055520019054755) (lf 95666437832750) (lf 1153042461624074272) (lf 8338730055520019054755)) (node (lf 69823216705583) (lf 136350985551916) (lf 69823216705583) (lf 69823216705583)) (node (lf 134705812644005) (lf 1022439171270885398) (lf 134705812644005) (lf 134705812644005)) (node (lf 14093884496544902529118) (lf 8117243010447808053262) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12550791339) (lf 1144031962157006934) (lf 8117540266714912718896) (lf 12550791339)) (node (lf 6107537483) (lf 112162266251316) (lf 6107537483) (lf 6107537483)) (node (lf 1958125) (lf 1130506872374657072) (lf 1958125) (lf 1958125)) (node (lf 3244321) (lf 1153030365788028942) (lf 3244321) (lf 3244321)))))))
set_option maxRecDepth 524288 in
private def p38271 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfa41da83951cda00f408687c380b61f0c461888b09cd50866aa8e790c2a10cc72e841f18a9507e73c8615006a10cc72e8d55083e274a50fc60b0d1d202e46b880a943b287450f8078a8371b0c305875b0d66174ca0d86910b1208941b9541d823e01e244cc4eb09a904a637e852308f6141444c889f108a23fc19b85f50f0d049e0948025024d506e36186bb0dca174c3a182db0b1150660f6835d066d505e14894158cca09c2a08c3372822142a251c3130616036c08b80fc8937126c35b84a2a8270e741ca8498a7571d6433793aaa823211c426889aa6fb1d6438486670f2d4d763ab935c9103237c44048b98bfa19ec9be88b89177193c23385fd11761112988c7550a224c42a07c84d108d4fae30185ff27d5503646688b0a8170f342d3540991ea20f43c0c7510f021a9c1995407a616239aa02c67d04ee09b2437c8f710dd4d962b09364a8071bec329877ea803034405853ff877616529c6d3c32719177e2ef93fd83c60cba9fdc4cb06254fe6203842ea7ef0fdc03c53f590024fce9a8805aa7e31ffc41ac8d710694fbe0f085e4917722ec4758870a7db223441cc89d107112c623d84b0a7a313a49e853eb8e1a1e529f4c75b071a1e6a9f3c5a10bc54f9631b868ea7c719349e653e18c9a1dfa9efc6650d294f7645e85fca7b719843ca53d987763ff2474c70b0f291ede3db88e8a6c3119c33f47bb8a261d4c47a88f90f761edc473889326c217bc3b253798ea60ffc3169378a7af1eec4738760a7ab07fc30d53d3876610ba9e6c75327864f349c653d1890213529e7c6b90d9a12729e6c8910efe1eec34d88e70ebd4f2e47b8890a71b1d4c28385050be64e323c2c7510f094f261e69168a78f19643c253c58cc21e6a9e1c74f11ea23e43dd87b711ce224c9e152ed8eb64bb29e1c5070a0a17bc34f875ea783036c09253bf8dd21272150c483090a00c214ec2a100de0a729dec75b07164b529ddc75b07161e729dcc4e909a54ede31c837889b31c4c18944d389b21afc26953b58cc6186a9d9c40f081a00c29d8c7510ebe4dac9d7c7510df6194c3c045998ac216629d6c5690cd20f3438785aca7570e343cb53a9871e1e5a9d3c1db03aa16229d2c5690ada06f29d1c7bb117217f29d0c5fd11ce23dc45c47b98f7222629cfc4fb00f14e76316850f2737149c3a893990ebe239c3dd889111ea4c029ccc527080219643a8869b0d3e1dfc9848502a72f23ac4495395881610240185309a612224a9c9c02d02490e7e043839f01c600c29c8c36d0c8608ba9c7d36911f54e36352877ea71715ac2b68030a7131d6c15d8350a70f1bf4296877e90d7233443553858cfa4e0e47488eb118d4e0696e88c4a6ff120426b537d91ee23129bdc645265d4de647c87b7112623d43dd88e70a1e1d7c34f8502a6ef19349bac7510f014dce2b386e70c7616229b8d155025e3d1a9b7c1ff04e14db62b3863f265d4dae9ac88f4a6d3237c457536783d609f412552e1a5c217f29b2c3bb0b314d8e2fe8897119a22f29b0c7530a26140c34f8762a6bf17c42fd867f047e11223bfc7510efd4d7628c86e90ee1219e2818429112223dc433535b91224d6647b88e6904f23344135357816e02d4012806d01f94d56190935380b620dc9a8c8c30f854d3e15f86cf01be0c329a6c39507a10ba601981d502ea068216fc2df0d720ba29a5c7df11ca1ff29a4c2b506914d1e38980fca5b30acc18651698e224b6225dc5490d2912d625a84bb0d9d457e9a3915f07ba45a29a3c3df07d245729a2c5690b46186a9a1c175033e067437782e2a68305d40cf533f85c60b7c37286ef03c2178a99ec6f105c54cee022839b080e0f3a99ad33522b60f8c8b75157a2ae0f741ed9158a2af45741f19156a67336dc1ee8db8a66f11341cd83cea66b0fac1f39158a6634cc499983d3072a10ba999c3ef085d4cc622692d6a65f1d6c0fc861aa65b047c1fc9326a65719a4203861aa64707d49915329801a0e9288bc1c303a2445a993c04303b201e2264c1cf0635130e26484c30d9d4c9608d816ca64719ac1375321808a0fcc03c531fa30a19e48b8531d81c6049298dc5690eb21c24367480991ca202298cc00d0002016c1de87bd10b7238c42d53178e9e4c54283833511221a843dd88e70ecd4c563a7883d108a1eec3dc88e711321414283869f0bde1d9a989c37d013e0562988c3390d5a1422987c1f9046921063ab863b0dce1dca2f5c5eb0be21abc19988d311be2102986c75107024bfc97b878689e71c1427984d0a61723dc41e53098f6e23e2978c63125e14bae2af86dd0c564baa983c2b505cd4c162b385868fdb1fb446b87d6a6071c4c36753018ea21964200877f0d4a140a97fc75107020d6c0f68336a5fb0aec36752fb83364be62b383b30b1d4bce36d862f06c61d82974c75b05760d2241fc75125e61eec47392e9107e1edc47c87830f0a1a6c2f48760a5d30cd435092e8a5ef23e497ac8eb107d4bce3a8883d11ea0cd43538782a5e3023c10e52ef85520cca976c2bb03fe0d22975c1890aed4ba619b85f10ec14b9e1fb85e4a5cb1d4444888930f761edc47388f90ebe17a43bf52e38bfa23e4970c8eb11754b7e3a98336a5bb23dc47a52db8dd21de296cc5690cd606ec2d652d787360f5a96ac70d0f393386325864f19c1177e0368073054917762ee80770bbd) (ReplayFast.packedGroup 6 0x262240fc66308c51d8e3a787628d2307c4977441b8ba21c0c726401da21e007220bc2210c35007601a8587003a26d2169c1a704ee092a00ec70713820b14032806902de0b4c14d841b003a0dcc019896106c606248d0401d80ca01a414d86270abe1b6c16282bb082e271c4b08363031225e44db865b03d61bec00e837b28ae183c34885af0aea228445288f711be22ac40f85970482086200ec6270e9e007202ec6630d2900764db86fb12f2196c034805d003606f42af8065002e02bc498801d0b5e15d445088f711ea22443c3401d936e017400e803300d61a4433189ad07a2027c74c441b8ba2197c3484417871639b2169c9c102de105c20d82d3106225e41bf89a29063189c2af86db0e9e00d44bc89a30cb60d640f882a9066620f442188f7119a228447388bd28be15da169c16f0e0e3bf40b789c1082e106c313855f0db61d3c032801700ba1c541bd890312f2268c1ac81f1055202bc1998e5d107a23dc45088310aee15d416983e70216074c9aa441b8e0e00cc0fc823508363bf44bc891528d222c277ece6d138d22c60198efc88370cfc20d48918a5626c220dc033217d105e4e086270abe1c1c36d874f006a05bc4588e6d138e25e432d889113460d640f882a906fe0ccc41e884311ee233447388bd0ece17f428683fb086e26a420d84171e75224631387070e9e017400d803300d20aec0fc834904620d4c48a91470ba21a0c0de932f28ce0c2c1fd87670e6e239c36788f708f2224428489b0a28f25e48a39469870624c2a04c47b0a4614129acc76126b2502243ac8cd10e95186291877ea28f451c2b88f459e8a04bc8a95147806a451c0978f3a9163371c2e889b71b8e16bc1bd89c10c4e157c36d874f006a25e432b88b113460d640f882a928c20cca458c9790cae16bc1bd86270abe1d3c032801700ba00cc0fc838b046208d44e380af12621a0c1a986fb122a519c3b388ef11ce233447b88b111ea1f4c3c383b70a3e14cc23189aca8cf00d42868515087226a2a32d0a928c704bc76553d7a7ae20f2a30c83d108623dc46688a111ce22f42b9945f8ece17f4286841707f610dc4d4545d8dc63782887c06700ca05b277ed10f025e3bf2a2dc3732341516615d838928af0de41a4545580660a440fa8230a8a70864a28c8a511be207a7dbc6e51f6d513e3078694a84f1b3424f541f904e210a7dbc03305663eda412c8f710493ede19382e49f6706246e84f9b838237d26e3c6e31b8d3b7e12a825d06a13a667d98fbd0b263eda741c66503fe0e2413a4e5d9cba00cc74c80c31f3539760198e5c9cdb19843cb4e5d817a02ec76f4e4d8cbe16a2716c6630d1d37de27887409bc313e43a04dc789f21c1c3a045878ace161a457c8af11be21ca6c2c2bb0615161e37085d30b0d1ace193837882df1acc0b74d5589d61342359c0350d8a1acc4f148a7919a229a50fc03513c713e424f49c58eb21d6c12e83908fa7194c2ca47c191ae1f0402d474d88ea1406a13805a89eb2b841bf8af482df140435986bb283e287c2ed860b0d2a37dc4e289e3289617442d7856f0e9a1b1c33a8e791b8e397439f87d300f213d408c8e831cda0f74a248d85007238b40878e790196182c34a8e4d04120a446aa816f289e37840e582cd2837016ca0d818aa89f1b1c35d82e9061d512636c86270abe0b94171818106a615d43b09443914a237c4764e4d8eb63932741c6c70eb61acc1e9802f1aaa0a440cf82e51c9b0dcca228e449aab1b1c35d81bd061d1f4e716810f1cf2032c06882951aaa35a403e80371c9a028c3e988e30ff605a2726c7590eb6052c1c88e4c9cbb39e435986bb2896371c06587151d060fa4088847510f2222646b888909cd140635986bb283e287c2ed860b0d2a278ca2585d10cea1c5421d8e791b8e032c28087451d06044472e83d528920344a214e5d9cf23a0c1f4843b0d8a1aec25284e51112235c43c84771cba512426b80d11d1f045c03c4e5da69a397420f8d548a0339e428084f500f203446b49449088212e4747450188760f54a2480d10a01513612b81bca897508ca108744a88f22143f4c8e30fd114062808078a877503444b5421823650824f1c60b0c2a00fc022845f28761cfca23944913c5234647588d10d5d512673c8e6d087e35a24f1c6c50082011435d84d713c63a0c2558e6ca88f01046c25445a88a2dc41ac8b6aa88b0d741b18bfaa8870cac03c5441910e1f7e47287de9ba7374c0b5543f8ffe05aaa1ec82f113a1f6aa1dc04300821aec363830e938b182c4e28694a87320d4416543786fe2eeaa1ac04100860c4aa19c6dd11a7237c46986aea863235c444542f8ff650b647187d29ba7222446b87fe938b287c6fb941f0d761acc27c87450656176c35d86b30e8a0c9c6e989c500f1374e2b7875b05320694619875b06e62e0460583550312374aa15c8770f9323943e45423823a508606980789bef182c6fb85d30d1d507e30585d90d1d37de6fb8e45283e1d6c615541f991e0d7c53b4df79bee1aec35984f90e89506e40487be9bef287c2ec941b0eb65084a118e11283e0c9c1b98299044a37840e08df706564c9aa11c1c3039237dc6f082db05d14d4602d935111155086a0d8a1f283e1cfc7418e790bb2185438a8d552842508c28b8434a84f509c3e054299112509e46b8878a84b0a6403c5423818e)) (q (ReplayFast.packedGroup 6 0x51c93c54cd80fe02daa65c7bf105e0a22a64c19b05c1531e84284ab24f5531628b855ca9874d6c3b354c1802a1f52a5fc6e505c552f607a87e90f6952ee3769304a9731b9c98254b78a2e0ecc24084e90dda12629e9c4070c7a145c9e954b58c7a4f4aa59c6410ee152c603f80b0a95f07b499854ad880e116aa55c66f0e021e52a54c66f11d11e6e337879aa94f18b43af54a58c7a1bb41d99304a9474d6c3b154a18c764d72a4fc6d3293b18b4287947326b61d7aa4dd407066d524e43a8896a92319b447454838c8214743b8547388f6143ca33c3ff0a05518e33694578a721e52a26cfb1028e3e12a24c1cf26a950d60f285e0a843100428154198f7e20bc14554118c4e1d9aa04c1f106754ffe0f285e4a7bb19b43ca44af90e6220425753a981a202d29b3c1eb116d1176306845ca6bf0e541e95357807a524a9a1c74f28914cc63aa941091770ff445d53118cba4d7a433c75310cd4c0601f94909dbf159ca3948f7857e515a475c3ff2621128ea1a84a282531d5409445ed80664d0a2f5c5ed0bd5239637f93fe91c7011499848df8a4e4c0246ec5612905235e3ac93a891ab04cca3348cf8eb63b7a466c13128c51a463aa86908fa715843e948cb80865132461c1e3284123063a89408917f1d54a0c48ab8ca24d9a451c04126ad0cde3aa83368ae7157c2b945958ac2165207ac03901e903ce01c80f281ef00e407b40f1807203c2050c0370141029601b80a4814700dc05140a7806e029a0d6c03b035906be01d81ae835700ec0d541b3807606ca0d8c03b03610efe01e83be877b00f41de43c1807a0f023c1c7510f05165e2b0859690d323ac434489f91d6228a3e3c8f70f8d21fe47b88aa90f723dc43f485591862152406c8c310191f3646187cc8fb3230c3ec4861918621ea42fc8c310c1214e46b8852902f235c40b47e191ae1f82426c8d710bd05ce426817290472134411486d913e21b23fcc89f0ff11fd644f87f4916f23349ee48a5919a232a44ec8df11b9216646f88a49097212c42c488f909622da43ec84b111d2196425887c90a3212c4324849913a2122417c89d105d206644e8818901f2274407401591ca0052409c8e510a11ece47187b2900b238c40946af91aa1aba3e3c8cf0d5d17f646085fc8f8b22fc2fe4173900a05ca02dc7c700b51efe3e2805a8f7b1efc02d47b58f7a016a00ac7b50029211e423884d12021e1aa4cc52b07020cd43568751066e17ec35385f50f0e525e47c889391d6224c28553c78ea24f1a199c75506650cee3aa833a866b1d5419a43398eaa0ce23afc74f0ebd1d9e3a787668ecb1d3c3b247878ea21e1a283c7530a0d142e3a9850a8a071d4c28145058ea61412284c7530a1115d62af85748aef157c2bb5481808a5202a3fc03f28fd51c631c947091631d644584e6d8eb239b2a00c03f280139362b48e4ca92b18dc02e483d8c6e20f20b7c75702dd505e0fa9416a78b1d649e253db8eb24f6a9f4c66f27d123a63ac88e8a68f01049a352db8eae4b6a9d3c567274d4d36022934ca72307e49c853878cb24e1a9a4c75b26914cde0229336a68307549a041bd808606f21e9c04507a50f5e02283d687a301141e843cf808a0f3a1eac04507a94b5e02292d68f331d643cc47978eb21e5a3cdc7590f351e563ac87948f3b1d643ce52d58eb24b520cfc033033d0d463ad83508eeb1d5c3ba417f8ada05fa059c03f016502de01f80b68b5b15a42d640fd808203f205ac03f016902be01f80ae816300fc05845898ace16222c6c5670b1916ae2b485aa8b5315a42d445a78ad2169a0cec0330339069601981a4834300cc0d041a38066068a1dac03507690d263ad834886971d6c1a5434d8eb60d321a7c75b069d4bce3a792f28b17159c2c5458f8ace163a3bcc7570ef11dde3ab87768ee71d5c3b947718eae1dc2623c74f188d51d63a79474804700cc01145878c66161aa2ac63928a94e9602193a49e0708541088f028f671ecc00a5493819a0f743a65491815e0204a47c0830c35523664e8bbb04fa2e02a45c3d30ad60e743675489890e122401854878c261844044938aa90b00b40128410a907194c2cb548187360f42a3fc083016151f60ff838904e1106e2b481bb0835311e3a98755188d51ee2988cd4a8f31b842e98740a8ef18ac0c48218a8eb1d4c3a88d1ca8171c1433185690ba2502aa35d46b008a134aa39c56d0c2606841184d218abe1584690547185320172680c6fb0dfa34028e0cff7048647029ebc32b27ad51be38286e328db13ac3a2546b8e0a134c26a839d07a1278e240849e8e971b8c4f147498e921ac43a54f419e8204bc8a75467825e3b5aa2fc119022e1d12a2dc6e3091e1b3aa2cc40708c1515ea1a802b01b606f418953d7865201e29acc133025e3d8a977c7070bb60ca43a1402380c6008c0d0526b9dce04f48a751499fe649c421f926aa28f45247d1843f2295443e00f802102493cee3a793d69dfb4b744504e5d8db207c41bf8e5c9d3314344814e5d8cb6287e3a79358920700d444848f591ee23d49d748bd8db2189c3b0c74f0ec120c60fc8230803b007441848b18e0239b200ec01d28aa270401a858700660b144da896106c60624458945a9043233441048b1803a07fc162945502de5162448c4f9093520f601a8438803b007436486b5143d007600e88319f6e) (q (ReplayFast.packedGroup 6 0x1b6c1ac8760a7034e043bf55598766128239ac63f2ab11ca639a87290d9d59fe12481aaab930b340c5533b87a60f3c99d95c88e5b1cfc39682f70b5159f606f80dd0d9d590620386712c8159ee01380cf036e02bab3cc0cf02d959a6b3487b4acef046426080fcaceb036407555658bfe183421944398bc255942f344318872181421856738582080c1a7567181ce59be18d88390fc959b631f8588acd7030c08480ed0fc61f349f98001012559a640281ab047202bab33c0c70f6912fe2cf84bf07a5599630386190869598e08d80cf27ed598609780e8acbf1cec1974dd380b201540288dd309c158c61fb86372c61597631985e2acb7152c34a56598c7a18dcb1b56578dde163a231c3930749117622e8462acab00f401c908aaca7199c3ce42858f7e20bc1425651874a1f4642587d0ab7301ccadc564f91ae0a72b26c2a303c607943a4564b8e1a1e62b24c3f307a951663369458ac8f1ac435f849cac8b17fc3068434ac871c349ee56418c8a55eab1fc67925a558f639f85e4a70b18849c2563b856657fab1cc7110cd606ec2d443118c861bac3bc430986221b04184563783ce0fe439f85e6ac6b043406c84ab01e958ce24684950d9d58c62bc83b4ac5f0384367562d8cd21c442d4562b81b203a2b14c2b30d9d589e0bc81a0ac4b15fc0d056238b02179a3e7c05700a601640c5880f0fca1f3cb10c0e72c3f0024048561780ae014c005800f2c2d58762cf85e2ac370bec17786ceac330c04367561781225856add80e8ac270214092561180fa028c049960f8f921f52b06c2bf0061582e03e80a4ac131b2c35e830e8f031d54b0488b7108623f43c056098d461aacb03d3752c0b4bdc199560383ba06829c2d3850ebd58069d995c8abff1c1c18553f7806a4fdaafed3f300b61fbc42880f500220ef2afdc3e901961d32afcc89d0e3554a62919528abef1bc4150849eabeb510c2b955f3817e02f488f55f1819603047ce55ef8e2216b2af6c3e91ce957ae068825d138a4c02af4d48909a9579e36684d4849b07c4126535f87de4d7aaf2c6fb275e5364af1c89d11f557860b8818aabbf0d6c53055ddabba0d541ab8a4cabbb2dc41b08a66abb70974068829a971b189c3178b8cabb30d9452655d7876e12caaeac62f0ec9573e0fc95cf2b51574e3ad82bb260557460fc834cab9f1ae41a755b7857656daae6c0cf0169572e3ef87eaab9319a430d55c780fe0492ae2c65b0f0d570e15d830cab8307349f95563aac63202adfc6d30ec5566e15d838b2b365672adec2bb07160d2aaddc7cd0fc556e603682a2ab6f0e24adac1ff06a156ce1ff842aab5b4fccad655b1a88e138aad7c6f50f0556b644584e2ab571b7c3a055a98c860db43b955a783760c4aad2c0c708ee50ac04a55a38c5a1d92ad0c0db01f923de47b81bd004e0492acfc1eb2a9952fe19394beab3b1c341c58796ab37183c1a8559983e24b7aab1c5192ac5565e3218772aac714fc2a08c9d0a1a145c53d8c590c5a0ffc28387b911e253c460395812ac6326aac0c6f10e0e5602acac6f52ad9564e37886ceab1b226c3dc940f11fe5632ac8c6690e1e0f342d346dd83121b742ba558f87061e0aac6c3810f0a1e0c2fa86a70675562e1c19586ab130d6434855878cb61e12a5fc2b3297d5616375877291af1c3433788d6ab070df4a045581864e1d12abfc1f5046555f60fa8270aaf707d430d55798c4e18bc5cc4de18e023782abbc66f071a1e72abac4010cba112aab9c3410d9d55c69848506aadf4ecc30d54c98dde5322ab6c75f26d61e0a60fc35f183d55ae20395178cd2545aab4c7010f31559e317875eaacb1c0c2d655638da61d7aa78c6db29e155861af93152931557e31694c2aabb1b6caadd2e5271955660cd8588aaaf0ad41a55555a7861e0a9b3c65d26cd554e2d785a8a5f71bb497d55518336163aaa7c3650db61d8aaa6c09f0cba09329fad3f502c1552e30c82329897100404f865d0891307e98a833497fb2ff460f835718952ff61b2835f17f955262d78588aa8f127424d86ed0769551624084d0aa87120424e5541a6b6141a1d6c3ad09310a2ea1c828aaa7f0ad4171553d867e049a849d093028a4022a9dc22b0c3554e63ef87bcaa6f066ca9ac63f0b1d54ce1b58778aa6307b419b552f8ce2186aa96c1f90691140615a86ce88e71404239552b8f7223fc3c155298dea1b4ca8955278c4e1b643af5525810202daa91c1f926915486101951f840a0a82a8ec193045d546e2888506aa331fd40a15517879a116aa8ac7090cce1e52a89d2e50a0617bc2f9875f26d61dfaa88c8a70ae552be1ff94aeaa1f16bc1db85a6aa1b136c38c550ba6d61d82a84c1790339541e1ca83ceaa0b1d84a038334aa07199c38483f107f2169aa80c6670e1216b42d394ff83b6179aa7ec481093153ee8b89167087e3ec2a7cc813074d53de06d9346a9eb1ee447f9402a9e74e5c28154f186ca1d9aa77c3a51096016aa76c63b0dce1dc2a75c6d50ae553a6472871929cf21fc46c5179a2f2459c2559044a9cb234447c54e3862a0b82a5cc63b2971538603f80aea9bf1b8c27e8744a9bb1edc46d54db83ce1782a6cc6d50b661c6aa6bc1e70bc9224e200847b112622b2a6ac7bf103206aaa69c5190939534641787bea99f07fc1a45279a986141a423c381108e526284ad177212a) (ReplayFast.packedGroup 6 0x38a409997192e425c5e2db85bd15750b3e3219737059e5cf4b8b971d2e5a5cd43b68d4cae3b18243d6868eae2f5cdcb8b87ad2e395c5e321935d0eda1eacb8b573d859e37143b687ab0f5a36f4b9c973b827a34e2b9cd72d2e310b3eb9b8e912e6e0dbc3b687ad0f420b3a743d42d014123d60eb830e859f3a1c6e186bd0d96159c2b4813314c20b3cb8d82cd05d229dc53c8a8114f6187c2ba830b11420dec47a57378ace15a4b9a87ab0f5a1772b9ac64326b95cce2b3856903ce178c03a832eae63159c2b681eeae3b190cb8e572f8d921ad424c572d8ad25c84b95c5b714f15ca61749608ae4f21543f75725807a00e46bd572387f2178ab90c5670ad22b142d98abcae3f159c2b681e1034124461218284921b24344888078921724244858078ae3b1824347571b9bba0b3471457198ace15a4565cabf159616c456357178ad2159c2ee8c9514fa323464d85b12e1d5c4647c92f506695c3e9f68dc29a9b04cc0978d4cae1b1f04b8754d1a9a20a02b0cc2e904d956c60ef823083df077c0d041a99b5e0b346d441839cca39ec2558d7e82e707bc0d48183055605caa6fc6c90d6a12729f6c1331d0d4f9e2b3856900ea01cc2f04edf80de034c76f53518dce1de27fcc64d0dea4dd239ac6ef0e693efe1f993e69ad30cbc38a95b101e91cb601c872d1f0928669a884e089c70c849f684e2933b1efc41c84c8932b17fc30382709077217c445472d807a00ec7ff8fcb143216842d185a51ff220ec3a0872d0e8520ee6b38d6900763f2c01e8fff143216947fc85a12c32265441d900b060206d4b1993050b1a18fcb83483b932a15bc01d8fcb05ee3f8401e8fff1432168480b85910092013402587170b92223c41d8320932b586401d8fcb05ee3f8401e8fff1432168480b82e91f7e26544ce900a932b00ec7e5961905d23efc6b38d69007a3ffc50c85a50b42405c18089949ff300f47ff803b1f9628642d090170b4a58646b48d670d721bb417b82e91fc23efcb86900b132b58cc4ca8ff89433586401d8fcb007a3ffc0208d691ace0c1c18082f71fc2286426084cf28de402c37682e929be3efcb86901694333f8401d8fcb007a3ffc9af8ff914321b8c37682e91f7e537c80b89958ae20b344ca54df83b65c4250cc03d1ffe4d7c7f0803b1f9635a4a45807707e20fcca6f900b14320ba4b8397138c7e4c1250cd0171ff23efc2c68a18ae230fcc2f1570d8dc6267638b82cd1339586601d8fcb007a3ffc6b48d670de25864378803b1f9600f47ff8d691ace5c44b89811702325c347f0900b0b421c5c80b57138de200ec7e58d691ace0c0c18382f7269e03f2b88c9bf2e221bc4162803b1f9600f47ff8003009235a438a80eb0fce21f4b89803d1ffe012402684a50982138c805571180763f2cb88803d1ffe0fcc80b83f120160b14024804d00961c5cb8ac31f107621f427353e783b64f9a50cc7170ae22862b89c041060e0c0417b87430b42522ab88c2f71fc1133e26384cf0d9d586626384cf2c315c3e3ff8168ae1b01d41e9839d060e5862b85c5a10b4a1d02b84d3472c315c1e0ba819cae0b1ba4a41570385761c44186570183420ba40f085a8adff0b041018348adfb163c0f09304adf7191411a56898daa5a22b7ccf37233e084c8ef56f78e4e1ccc36756f58c6e10d2b79c0cf29c15bc623d850aaddf079cb2fc11b2cbd5bb615a875b2b255bae36f95a8add315a43879592ab0b18d41b59584ab271204ac956e78e0e0c32aafd4730a1e557ab72d50b0efd1a6637487708d2f1a642ff869691cb158447256e38cc25672b70c11501f95b7e9ad8508adbb1d7c9ad9420ad8f1c24b6356db8ebe537438c53bb8cda14e49dd54578cda1e94a2b56d98e1a4bf2b6bc5950e320edc26d84d0a9d3193c2b085b729d15b5633692d4ada721fc47356d191de229433d43cd879a1c3c26854618dfa5182a1fc7c1287d5b3e38392fcad9b18fc11956cb8b7a1c62b64c6410a3a4b6ab63c38b2ca55b1637196c38902574a995c56926554bf63ad92fcad8323ec44e8718a5f31bb497c56bf8de20b82b5ec6610f4e5672b43d6870ae95aee0ee829aad731bc4ae956b7818a0a04048882b8f9220aab5ad6870e315ace38c94e70b295ac615c82e6ad5f1c6c44e88c8ad5b14643bc56ab8c6a4d72b54c5cb0cbe1a3ab53c66111d15a969d1881c8d5f22dc35756a3abc64dd2454c5392a2921b62b9842510da22a2b50c1e103495a7e35f84830e825a761fb83b4ad371eb49ae56998b9a1d1ab4bc3bb270e14b447e887508895a561c58376ad271d643869628ad2307b4199568f8b5e5292aa8c7110d9d547e3d0935ca5f71b34b39951f069d2efe32292fa974318845d086d9177e1d7aa71c8fd11f6229c44e85750e360604a714ba1974255441af8ba4aaa318843b28bbf8a262ec25d0c62117420d4c3b287610a1a144c28a8bbe97431884b47850d0a2614545d08761177f1b4c5eb8bbf076622445ed4ba18a2a144c1b3836517422ecc5d586ef076618f4aa88b60ad1f18843b2875f2a9e0d9c368869b173a2d7c310864d03f24d241bd937511fa2294b4785af0cfa09dc5d9819b0c7e08bab47d68f03362ecab47d66d1765227e44f88c6ad1b57e447d568b8b7a15d4b43871aad1316f42b95687913e236aa88d51111c15a1635f8746ad071c1c19392d8ad03)))) (q (q (ReplayFast.packedGroup 6 0x58748ea816907c647620b4c169267d5c9ebb28fcd2f6e03c299fcdff1bfa1ca48eb961d23aa476c99f856f020200e416b97270756204cbe887bcafa7129407a57d181e63c32be4ce2322355c9e786841f23b14cfe39491d707e6040401c80ef05ae035c01581a1058a0ae4b3a87dd0fc61fa440293f301725c9c99f82e30b22168435b91b501ca03d407881b10952026cbe491deae4f006405c932102365eb488d55f7804a008400c802b2bed58761f980250042006401585810542068415c86f1267a1b3c395961c81e7031c8ec409d895600e416b80d7004a1f743f1885b0fd24fcc1de80f3017210ec04e97c08e535c9c1ef83db23b61ca48ea5727ae4e5f1e0b491da8e530fe40128021003200ac6fe8dff0b020a840d082b92c661ca438885e2ae4f040406b802b2c6a1fac3ef972723aa1604be381a0ae4f58d43f587df02025c9cb3a856f058a0682be7c10100720b5c8ec97cdacce3c32b93c3932c6a5c9c1d442d785ae5f3415c933caf9b008400c802b004a0a8416b91c703a647840e5918b037e0684b12858102d2127aaa8c02b037a0afcaa8459d8b3a06f433285e4af9716042f157c9aebe3f32711c12f1e19118e08f97a085af37fc6fe82d7231607048da82f9057e00940158019004200b40e691e108c61684be194890d9e1cdc3768fbe88c705a48eb846320a6016402a80d723b612ac71180f4af8b21f427042d788c6414c02a80d7005a0b5c38882f90e2646d40e391e102d2476cbe191d7095603d43f587df10265f14be3c2c501d55f1602c81bf005606842b7858123aa0e4c1d457c387e60f4a16bc2bf037e00ac6fe8dff090a0b5c36797bf8dda0682bdcc19d2e260682231c1bf1bfa37fc23191c705ee0bec8da81c703824784bdc918a88c7118c6fe8dff038a072c0e991b523164784183976b2cf9118e23180dd26794d2e9a5816088c75efc8f08463037e37f46ff82f70e2246d4bdc81c12315118e23191e12f7f071c0e991b505ee471a231c2c500b201540df80d71bfa37fcbdf967d0dde1b9423185e2af8302c47e657bf81ba5ef635882fb05c5118e1f983f723ae47648ea80eb0fc6215423197bb883e3c32bdcc0df005659f416b9624af6f0514bdad0532f67036c86457b1818e107c049495b821205244ad579d8e1614ecbb9484d90f221dc42687c92f3a5c861ee83bcab970404ae59720af5f01f405d80a2af4f59f407e57a585fe0c1436748b18f4622c2bd1c3f1079d05a60b491df0a8a478abacc7fd02d5256e06c975882d35e94bd1911b09d25e9c8ec80cb12b6446c0b487fb0fd25c82bd6c0cb23b15eae17a82eb0d9d5ea60f09320af4f05244ad579f8f92204cbcf57a5af46042488d495ba0a65de4864495792b6255c03c57a38aa2478abd0c1e7065d5e7e2118137074a5e760068092af370064010807885bb005c00f807885af0b7416b86ceaca30f7421e84709cc71f24731401180220024211965101255e662118092af2f00e40809734af2b0e5c1da579391a222b42cc5617807a0e4ca77418d80b2084cb0b818d101620343e587e301220024074579185ae0682bc7c1e70bc55e361ca935f079e5e2e33485a88257038c0955789897a5de2bc3c16b0ffa1ffc3ef87c1000603a2bc2c58107695c1e0ea9706af0710fc0515781821a0fa4b9a577f84520a72bbec5192ef71ba43ba577982325682bbbca3b147e149c524577587b60e4c1de83a510bb204c42e57738cda1e72a48c53b29210c461b78310aee318cc7164261889e115c30d425584aa098430d40f3895603cabb7c07300ea16842f2576d87e61684a40562387ee588abb5c57f05d15da608680e928821382bb3c4c501be03f2bb2c455079d5d8e0de8027015d5d860f381df0b115d7e22a94b0aebb120427586e3093d572eae580e8aeb7020412a80b2aeb304ccbabc163269603a2baac3ef08aa541aba9c6eb0dce0682ba8c4ab1b054e2e03f938a9c2b0344151825d04b257fa6e8cdd11b9a0b4470a574f8cf236e2ba6c3272e615d2e36486b50742127aba4c1012e4303640784f9bae4239641f18e749b9337247cd8ddcae8f0b44af057458d1a1772b9ad3f30fc603a2b99c0330469580e2b3856d2c055cb628e83b49ba30b2c1668dd09b9307340e38dc8ae430fac1f38e50a83705c4a0d56218186511e0658d48a6af1f043de87cb1cc71f7cb104e0981a209741514d43826204bc6a14df585e255f2167c643059e1ad4b5649118cf22442400c8011c1a070c6fa480183a2071c6f142cf8ad215ac1b782cf2e42511c08f97350eda1cf43d687a10a8a5cccb9b832f037e078c0ec880109d20f4a400d72d0c22182422d8e63007a38246e1970f1cea383408480c9087a0f749f98aa3152e200429581629c135ce47048d4d1b7219e49ab57438fde03ca704cdad026638229abc43d0ad25d0c6d58de302124d5a731ce631b6d5d0e21e859319d15cb66df8e852e5a3a2aba0c67529b55cfeb9c8e90ae7b01bc036832eae6f01d403b832e9cc7398c734972d82665ce2b86c0c92e1932262db8c88ae430b3c1b7864302363b7c0b6571d820e2862167c6b50c860b3ca2385510a9a1dc2a23c643288e4d72b4dc11502d93b7e0328edea88f1db4a6f4e2b81e6388ea2384e0859f190cb4d82cf1b5e388c71557198b623252711c5670ad21db43d58e230bba) (q (ReplayFast.packedGroup 6 0x237637d88dc81ef040407b47d38df61f4a465c1d711953a1e05f82891d0e20a267ec7ab19f95aae3d696aaaeb70344bad472d806e1cb2b29c7092ca554de3779536aa0f0fbca83416f8c0605ba9a6c3ef26994d0601993409fbf05140a48fdeafd30e2c97457bb85725eeaabfc2912afd312e2948c4aafcf503c4798762af371c04bcd57e5a6160ccabf1c5270a0d5f863868796afbf4c243c357dd8bd217c4b0353fba2d206ec9fd541d83c65072bedc1e50bcd5f661f480cd0f695f5e376858cafab19043bc57cb87ee5f2a3e8c0c7083e0eac3e880969077129cbea883b09c15f56253843d077957f601e84ab2bf95f4603b807105455f3e3708588af9b198c151548f81a202ccbad948e874f1f441d357c9840209a4a4757c78b420f42be0c6630d265ede3028460acb313c4269561f8b020682838c6390d2500860898020874b214c3e08007074941b606894e0831b063483683e320e1587607482092c3d41e6a8085dc80a7160402b87df00a60824b5082c501d9014e3e481e10b02015c02983d91cc6025c1628413034200bcbc24d778bfe183c117418d831a41bc1ee90709aeb021c042861a897f021c208418d9d6635dc83883e920e60e541ec83eb20f212fc6ba96592c66407c070849120ea0ed42bc856f2c3a4124022803500ae014c09e8421057a06340189053010e01fc04281e528463ddc30d90332f6e166c83b84b926bd596683883e920e61244b2c57bb856e00c2bdbc441029a5842b2cd61d2cca41d4759907107d241cc8248395006a0f646bb8d75076604f4b2c84e92675596620983eb20f20fa4839805700a60f6431b965920c20b3407687e30f9a1cc404b8f770426414c06881e5264213fc2f3561d872a011401a83d91aee35d483883e907d641cc83c97850b02078425f9633092205e4b0e96452cca067c9ca86450c355ed6017819eaf67198c20386370c355eb631683ff0a1e1092bcdc7a327b514063ad8500af2f0adc15c93b2af070954b93c0d12601520e1fe842499fb1b7ca414cd78d6e1afc3a24b2f84e62cec5978521168909ce1398cd70a5233f2139c52f0a4a337a135c2730c1e09aab90c5610c964e8ab2fc5cd2c714d4631d9350ac5f4d24375962b8c0e1de2804c52f013e3e0480484ab1ff957860ca817ea7eb23bc453857682b34fd40ac55cb819e52c29fac7f911fd4d1e35c830ca67f0d5c19a5319827a3d0a97cc6212d014ad636996e4a3c307ec04451dba0124ad421f92a8a3ab0364ae551c7820258aa8dad3472ece1b3a8c5c4cb01f92136b28843d1099388e31985888e531ac424f4013af6a1ca400942d7857e0392009c0132f8d06461e7978b07a50276071962e802702742528039002601dc16b80d7005a12ac25491d723be5f44bb28fcd23b20fa49f987c10fde1f2c07897b70322446a6ffc421027a1cc603e87309bfb17743f2c63d25f11cc605d8092813b476404e8729820e5f1a04ec03900260b5c06b8731013a1ca49f987eb07d61f7c8f081e103ce471c8c582cd01d51cc63f7872981ae03d20c8c54323ba3c34210813d00fa024a079c171035502361f8807880275ecc00940218e2e139a009c01323c202348ed83ed1bfa0b5c06b905300720084be897348043414c04691db0042475c25591d90026478404691db1bfa0fb416b80f28043414c01083ef23b24754bdd809d011a476c01c801323c20fb46fe82d700564fcc3de87e3102659d41d582c50ade15c40d0918a81e700e450c809d818e3c32010d0530072004c8f0808d23b60fb46fe802500420064015809d094a03cc88d87290e2657a2079c2d72f5a286204ed053005a03cc04e819123be5d947e697b722361ca62a18725a3ba08de09e8f0c832302348ed8dfd01ae12a407a40f3805a00e400991e1011a476c1f68dfd05ae008400c87ef0fe64fcc43e80b900f203cc8ef84a923b20fb4065911b09ca046c38b91c681e75d948ec80c11f9902768298dfd01e50236046911b1c46004c8f091d907d6023488d809d23ae0fc46fe82d7046e5ed406591d705ae035c01680390f6a1fa40c8972723bd06460658190846f032c26084b920a6477c0c8c03902924fd204ec09d23b105a639887252cf903ce06b80f0813b5ed400991e107c2023488d80cb05ae035c7119796811b02342a391de811b02348eb97b320a600e400991e123b20fac08e8dfd05ae12b421e809d07ea47541c983bd10b65f3204ec43d095a00e416b8021003201e478680b9019e599c98c8fcd285a054cbc1408daf66414c01c801323c247641f5811d1bfa0b5c010801907e201e478680b9019e599c7e6942d00fa151c8ef81530882028a009cf0d01e6004c06b808d05ae5f1cbc091d8811b00e4394905280275f246ff97b320a605a48c58f0d027a4774009979b011a15348ed408da3b202e4080803905ae035c1f493f30fc603ac16282cd238e597c8f1401382d25ecc8298f0d020200e48c582d701ae047408d91db238e0b3407587e30fca203441c808d03160644af080130ade46d404e91d71f7e1c5418f409d87be0272046c2d7011a4fcc1f491d8845b08b430382369bff5ed41fc91db07ee47541f991d7072647641ec8071004a12acbe7885b2e4210ec21f97c082d305a4bda4dfd821a5f1a394c02d007a00ec8eb91b501f60fcc2d083d282d337f46ff872923ae) (ReplayFast.packedGroup 6 0x1c2c367590585b21b3a82ac03305cd3f3e88e9055028a3f3ac81c8f1294d640632d9374b1ff159c37392fcafcf1934310950a8d235f9c34853d58cca4f52c7ec07d01760252bfcc6652ff163ee26a84d3090e0f42c7cc1d7053563de3ac866f27a963d68bf812f1ecd63ce9318fe902a641eac68d8d106a163c61a1861ab1df172c34958ed8c6e622a8a7cff120fe05148a758eb880e10cac74c36d2ff5621e6ba9886b1cf04ec76158e58cce169aabdc643059e55eac71c6e70c76163ac70c0350066163ac6fc70b09a163760679300a29b3cfc097914cb1b705d411858d981f6122407247e18fc221e28cec11727f93cd679a82132339635e9ad9526b1ab4c2cc6658d387da56b2c68c1f906f16216c428338b19f19a42d358cd8bf21aac19958cb8b5e1b92c64c5b13025631e33c92808dcb1c1c37283270e8d0d361a8834d056a0de2b42c6b72d0963161f587c0b18719c423058c18b5e0e8498258bf8e06169abe7c63d2f9d62f632e88b6b177010c02285acb1731864118586b8c9661aac5bc077037955de38585372aed1bbe3778500a85750ac23858b582ea06f2c59c64b0b6e1bdc2cb58b1a576153c8b6542fa85e058ac57c5b70dee1c6ac56c63d0b15619e15d9866b0630e2cc1858ab86f6594ac54c37b25a95fa60fc97e8b08f2394c23867ca907119ca4142d38e220b4ac53c65f20e1629628485fb066d628e327989ab1431c440dd830eb04758e4c119168b13f19c422d589d80ea01cc2f3589b88ce19eac4cd689113f227c33d5553904e2294125867d034e554ac07c2b7301d625e33387090b510cee3aa88951136234ca0785f90675224e44988e4b12b14e4bb95893a3023ebc0a99042b01f07dcc0758918c0a186411a588f806608b2c46c66f071e4b5220ac4150cfd62260149888998b188c30f8cc4b117101c21a5889805a04b2c43c09d0259621635588b6b1070da497658818cc61a4ac3fd73d264961f60478631043561ee039806d053544fe79a812f227d61e631888b6b0ef40f40a98faab0eb3e848198153228161ce09d813d227d0e5e1cb84109eef61cc83b814d1eed61ce0a481451fc93f7e7ef91372062054c7cf4fdf9fbe419c0a68f74b0e307e415a8369069d548e1b49522b0df100428553618c9e4d82c36c14d1ee561ae2db867cb0d319b49de586787160d44adac60f27790e361c695b4b0cb56e4c21568b8c3e5a2ac31c3ff0a11583eb07960ab0c307e4bf8585f8c3e16f4b44889f0cf961762ff860d085d616e32093f8b0b321ac215562bac560d3ac2bd0cf30ab04cc85258538ca219f2c28c7030b5141d67f1913f028a41d2976c38925d94e4e0149392b09f016c4328470a4d701c403a816c9e833d04099926ab09b07640de584ba6c61422c24d34104da09d40ee9828b08f21fc4625845823203f2c21c0d302d9569e38895a6b08316dc691583f810e10d2b52c08f2d495006136940104e960f601480b085830b04bf78350b07717942c45839836e09aac1bd6fd0bca4c12c19d82700ee0fdcc195835a74e06f2c19c19d0b1160c6974982f8c1e4b52a73c6f70c9616dc2cb94e70e3560b632a83bb11261662c15d3a70b124b9c2c7582981a20a92c13c58f2dfa0672c12d40d0b3117f61ff85fd116e503c44b88eaa9e7518423d852329e623e2beac51b2fa9608e0f383f30bcd393631c869485a7197c34982d31c9954760fb951cb043229c4528575042219f2c0ac2b303266052c0fc1bb2fea0c4c185802d303b045c07e581b83761c44b1c830b0b5e0c5438d58198b5e19f2c0bc1ff269152a629b94a8b02b07f40db817eb027189c36c8574b02306e40bf554187fe143caa09526b01f064c0bf580d8c3e16f445388a52d12107433d580b8a56144c9c658098c7207e41175807afde59cac02c5bd30075a347fc580183ce179abffd59d0c1e5fa2bfec7a50e021e5aa02c66b2c7206ec2d79404afcb239c2fa97e4aff707e497457f983ea18e430d57f78a561e143c185f50be61a9499857f5a2d258e4bf9c3f3079d056632d8533013e05643c357f185760d3abf7c0270056049293cc3ff0a1e49e2bf6c7510cb607c41bf88b71086225c19d86ad0a115a9613e81eb2d4a086ab57d6af0cf95fae0fb82349df7023c1b08efa91e7578c7fc482386c607ac13e92f328ee208c479550baa164dd2b48d681280e562299fc2a9267d0d5615483552d215e4e2b09792af0f0424bc3571582265c52271c11309c558062b49600abfb0f7cafe575782125d5a426c0c71099585e1ed9616ad3f1234b4f566b825e59aab38c10b2ce153a637f94e8abf70444afd48938a52224aa45c045291522ee31188ba90cf0ffc43347d187c61f42aa8d3a52aa14ad637a92b4af3f030cbcf56978cb25a5a60fc513183d211e29588468bdb07542f6402187da00822cec1db0b395e361f7978cae8f0704ba341738abe05cab30c1092cc1584605d9610acc7079cb3155c983965722b1ec1e72c79558e28f9562abbf0d54aef55d986c65762a6cc6f729b137863d28de0af970784be557c787e65f1ab0fc1e12c3d58be1b5962eac4b0784b1251e188164782bc8c1df2f21588e0f09622af0b0fdcbc24edf8c023b7ab44c61f2d1158ee193963a91cb195447256a98c665aa2ae7c36d2b9d582e05d960aabe70304af955f1819a57c2abcc6212af1))) (q (ReplayFast.packedGroup 6 0x1bf4a8957e388025f8ad15c6ed013964de28a862d29e154aea958506afcb0e0429987868bd31ab434f85f50bd23cec19957ddafba64dcbf28760b4531bc401982e4b44f065cd12d341344716b4cf985a8b4431e9c9ed59878f4e661a7d5cfab02a240f2d0fc5bd0b66324a989c7552625687661681f1176939b63d38e6cb4370ce43568504b433229cc0948bf86ba22fccfed407117964bea8a99fca62714a498954098abe64bc462989aa6271004d008843112e560c356850a8fef100498987f7272e4bd428586ad2811685e37c83bb0caa5acac4dc64f3135195e32b8594a6cf157c9b3557f8c7255fac97c755325d68562ff845aadaf1bdcb6b5a1386be2a02c7cc0d104b263e29c2c5bd0ca209f49c248f38dea23cad08c3b7341f16cc3e95a0d86a622f2479c8f32d955ace2d996b2b243196cc90589b8b7a626acdfc50d337d682e10e80c5043160360e59812aad76034a7953678c564d9a5e9cbcb17a655ac5f643c7878e116a9f8c10f02d64fc418d55e38dea64acaf196cab413562c5865a078dfa2aaad02c37d066d680e09381f904652cae2938b2ab40307c4c5e58d7b1ae141219dc33b0a1535de31c8d770d2967fe4068836b04b6094259550586be542c3539504969b16c45a659fd8bba4b4acfdc64d0f0967e623d96dcb3ef16c447259f58a4a51cacf9c3f303c2179acf8c6890c3567be31b93d4b3db1bdc31085b72db55b4e31098b32da61d7acf5c0cf015d67a632c85270efd5f7e29197df1181672e20099caad1b1bd4b46992ab3cf193c3288bccb3cb320c2de8c7cb3c713e4cf0c6e30e89677e2e98696b3bb19b422d59db8c9a14c437e877eb3b3116ccebc3f107a567563828746b3a70e8424c59d181a60a92addd5bb238d04b606d807f0259673e1d98430b39b40540a2909eb3931444ce459cb8cb253cace4c631011e219ace3c6fd27c167163838746b387144cccd59c18a425272cdfc7b72a4d66f6291949cb3771ebca3c59b98dea1dfacdbc17b061d66d6233852921f1226624088988247009c09159b388c21034be159b1abc65182a0dc1c1283566be03e80a0b35b00ec9f957cd81a25c9cbe680b4b3571b7c3b8541d87ea00d401f80d128395446a6c85b32a2166a61b69988b34f0ffc318808f08520f8cad959a58c6e1a4acd1c13d1dc5668643595b290770f7c41d599f8c9e4e12ccec525293954be0ff952eb2071ee4c81599b88f61484a105443b026510ca9355b38a2256cacccc3b30935665e4728c98b32b18dc34a59938936120c1da599181b25cd2cc7c3ff116d648e1ac8c0c802b11f400a54dda9ba22f2bfbc3812fed61ce2b39922a7ab1d6c9ea42c1825e61ca101c203058163ae29a9952aadf18ccab746ef8ace1bba2ccc6fb0b31604631b98eaaaf71d5cabd4cc58c423312bc8c2bd30211b7631586dcacc700fcb31563d87f258f26f0c6e31bc105e60bc9790b31b4c8403c803f08b959a601d96689ad3041c6b454e38daa538acc5c06f0bcd662632192daa6b30424b9a517ba6b245ec09e8ef291d317fc47458e58a6e23a2a59c70931c917e644a889b11a6503c2fc83388dd71baca5959878cc24f92cc2c7a10f4e3272cc1c25731f166063d38c74b2ff18ecc7056a78f4e5a9acbecb4f0b6e2d4acbdc5350aa965e664885bd193d5a9e29b96a6a6c3188c9b05977a8861d7acbac29120e11dde31a87ad0eed65ce1ca83b4ae271bb4b8958ef8cc6117ac60c64d0cf520ae4158280aadf197cc774a898c5a189c544550d8dda52941d985af2a1a12629cfc6632add38ae0838e2a884f19ecc60842687631bb4250849d07624e7acb8c6f1093965be24e84a132db13dc1da596b8b5e41c2cb4c1752c3d659e3aa865b03e222dacb2c6eb0ee9658e236846f14316586b4496cb0742136c24c56cb8daa5b2ac9ac7573269657e1fa84a0b2bb13a429a8552b2b719c4abe57f7a9324bdcbfb4cfb8a6233ea480d40f120221143dc847b0a461e1ccacc5f30a151c3e26a870f2699655e9a6849eb2ab16dc47259538902654627483ccb29f0cec28458638a22618aca6c52d18e1652e32c85270f0d652606687bcb28f07d41375519aa322112ca2c35b14bd650e10f82270c3516ae32f85aaaad714d4ab5559f84fa567ab66c1f92d9965061db84d2b27f027c2998ff2b27b0d840f5827d30f964ee04f9574b27307e414d5937afba542ac99c1f1326564d6338957ab2670ccca038766b13316f4c4c550f8c421d7a0b3c035086d048e015812282cb0ff433d950f0889013e0b2804f02cd6096c128882b2631eccbec592f83e24e8ab5ac5bd2d6a5a22c3cc3fd30f153d629194f5118164b62db8594b2571bd49f059299182649e9849460b24b1934a3047c58c561f12c42c35b03da1894c4259238ad2177474854518c3e09f436e945128ed633e38898ceb2430e0c9ba560786fe196c0f89606ae230e04b889374858f15d4163871ab23f026413a591da61622829d1c65d07fa4e8ac5ec4013179646e3868e6cb233183c11953058c664c12c8bc639046106de0db830ab22b1964299877eb22718e411945998ca61662c88c3a130bd526ea4d8762933b073c4ce469186b21a4298ad3152b3160ee30f88b6b0670674c19983ab21f0df4b48590d819e02c2c85c1d7053d56661be9598ac1b0af4b065909a4b6499438b9214b20f) (q (ReplayFast.packedGroup 6 0x159c2ee86bd33c513ce13f8d230e8615a42b385dd0e2a4f9c64f873919ce1eac2a789051c0e37e46d68e050226032c1f484e7111613cc2f081bf03b666b46f144f38a821eac2d786090c220fcc22d84f2920b153c6938d2d019214342d785670ad2324464c8ca50c3e1b64325952711de229c45298130ae619ec0e483e3120a27240878ce09a5b36e46d78dbb07d2073cb8a4d278a9e15042d782c52e3e349a695c1db274924167108daf1c3e04441f484e711164fcc01e803b120a386c6f281db2641349e162850d0c26159c3008c91194a549c47788a70dba2e0c11783751622349c6d78e25029e385c19f8d8c9a4f3244166981299cf09fc67385690ace1eac2ee4d238ace15a467fc07100de1782673c5690ace09fc2ee87390b5e1b2c2b686b519ce68cc652957919222e0c36c972f074215cc42c88ed25e622f4606835305c1339e6528c9f04fe1d0c2b485670bba1ce436486b50c42324424c86d90b5e184c2b386010ad20e841fb85730bc221640f088ed341a08ba670cc91301a4d523a1c5690ace09fc2ee85af193e1af430486110d921ad413b81e5286a6a8c03883f307ee0fe4152845f0e8a0b3c24c84f38d92159c2b4850d0a8213cc3a18d231a4e339c6708cff0c42611a3a1c7431a5a33ac36c999e8e87187c325867d1192231c9b487b72a4e33c44728d0a84ff327c35e86b504fe1d0cc39427f993e3534d4e9a970d9215a435a9aa927da6abc6958e291bba39fc9f88e0d0a3212641d081130396187c64c89c91706328c325827f0312626418d83e926a54fc664f9a970a3209dc2b48c9f35524fb4d5786c90d6a3264651864b33a6617a9f6daa9353a353464f86090c22159c2a8854b0a8a4fb4d53846127e261046738e751d1611046b253f18c12184423085691a5639d47458d65088231ba9f6c5692e9e6abc6958e291bba39d470681cf01962e0c9f6818927e16abe2b38c90b55b159c2b48c910b623262d55cbbd04fa2e0ad54cc9f0f566a5ad53d6ad053934ae2de85b11a5561062b3856930823492707c6791c1d353664f85670ada35340d182cf352f6a5cd52c7b130e7159c2b48c91193216c4c395a9d859e6a74d4b87b0b547034415196ad8d7a1b2c12e82590615353635a8d4d0c026a74d4b96acb5431af436485490aa21342d4fc5670ada0894d4dc1dd033d353635e86b51a9a1d0c64f85670ada6a6c0cf82cf0d96159c35a8c91194632942de9342b5371af435a87430ace01bc039816d1922328c54085bd30ab370c0978d509a9b61542b3856d352e1ec4167876d033e01cc037816d024e361c6a68a80ae9f370cba78dacb52f1af435a9a96b0ab327c35e86cb0ace15b435a9a9b06d20dac0cf934100de01cc0ee830b02da0e2419f9855352e1ec2c2ac6bd0ace1ad43a18c91194632945de8b8315021b549c2827d30a96a6ed4d9a9d8d7a1ad43a185671d2265e46515a9b8d6a1af4d4b86010d6a5ab6b5687b0b5333b7c9925a9789f21d1ad4ac6c90d6a6a4e1fa849cb5230024b305a8f9c96052c6b28da52717036c9c55a8d8e260e2cd445a838ace6a0aa28c1eb28a16a2e24084e929a71ba4a6955ab89e256aad44c5370f312d465ac8b550b6e2d42d43c66528f96a060999a80b50b0ffc2008c4eb507120437695d2afc75f8c47c51b1a362482c1098f68abf368f42de95f911d96a0609e8ef6addb1c4cb765a7f8f62156ad3ecbb104fa2de2c68d8d1069569ee01781b907a169e611897b78bfe5edad3bc36306ce2432d3ac481277d69ce3d5935ca6075834981552988f654a2d38c62d0da616dcb6894a6b4df17642ed8078b4db4aec806843f255569ae8028443254967b636999ecb4d34b0c957843f202966e632c99b8b4cf199c38498bab4cb198c302868eb4c719ac0dd9a372af562fe2e898beb4c30d94d1e57a980665ea2d2fc0eb001e063ad2ec6df2d9d5fae31f81952fd55306a6080a2a7f319149fc5a5b8e1a518ad2cc4030a1505661c18158ac23129c255909eaa631104b08408d808a02320b3c6190c0e059a9c4c20527111de63218778aa330d6c047951906b654c2c8fc1a7323d50eea1d9364a7f70aec0dd95b72b4e4fec1859a57822e5682a8dc3ff2a356956413824eb44f064cd135a3b86ba07b41bf89018cb6287a3bec6fd120117a6d1d87b90a260d6c1ff9a5530c6141c3be85e8b4ab07b41ad875330c618c435485fcb4a7143ca535a518c5e0d9c3b3483f86be20fa42ec85d077d693e200999b2926112abf1d3972fc53cbe0978f2eb49b1b6ca4e5a4b91ce4f2cc315a4988f661bac61c407318523769d7938f11b91e1e37e85310f0d691e1af884311de0ce619c9a458d421d829b2c6ff26c9690e33381b92bdd60ee2948506aa9b157cc1d541f83e25534a0f92deb483034415158d58eaa1d8447788e731aa68029d0c55f0c4e4e8445e4f3b9e760ce2d02c1f1340958162b485670bc5287e50f9a410d425812d20d3750d36287ad1fd37d037968f63108760b4770d7431781ed108a23c428987670d420ce2d1cc6290db2143c3b347c58abe1d540f687c4b46f16b42d4839b2fe568d637685670e1a1d6430381f504020a84b4986cf304e0ebcb065a3383c2067ad18d07b028a3fa2b61c6e92d8568be1d784a0b2b34b749e5847b0a466564a3053658caa4d92aa4c76b2a9219f2d16c47b0a46) (ReplayFast.packedGroup 6 0x2bd4a7083508363391c2b481b1035e09041bf81711c0230b46eb96032a46236a5e1ce571c8e1af43048e5b1bd6184436486130ace15a439d978f2e8a39441f983f91c0209b4727845b09a2394c12084a7087a2f0a6efcddf021204346da85471ca5377e1798e47102a377ca6d970f1cb23efcb8d967f02e2375c01998551ac202ec6a25855808261069c58d92acff59fc0d781ab1ac2164c11c80b508aa393ab87cddf05e6391c08b8041007620540f398411bae05c4b3f81ab1ac208e4057970f05b961060f3803300f25c3e1ec8e512d5f1ef4b0bc0c71a89536e0e181c71c025c3c72c4ddf822e01042b3856900e2585c0e081c3038e375c7008e591bbe536ab0bc0b900e200ec2b385690f7a3efc72c978f0e7e394c1f48e508d8737ac01d87eb0d7a1b2c6bc831302020364ba480f5094a60ec70081c3308e395c3619617308235840a28db48d871af436586c30ad21ad403880b929165abc3de5617b08236d406487bd1b263944baf9616b08f12942b4856b095212b472999d71c9d61062a38e531ca20fa4ca4583bb0763584068825d29c2364ac1dc14502a636d472b98138a92396ac06c1e305e24e9417b82591c8e35e46b0972f82a25d22b8dc03b038e1ef2b8ac03b007237ac17b8d78ae1f159c2b48e5b0e765d12a6ac03b1bae05c4a6a56af9ca2585e1ee8e4eac1316cc72c4fbf87b23efc1f08da59b4a393a171c6cb0d6a6a7c1719602abdb1c542b385692e8a396aabcc1e50d1a1782a6eda9f11b638cc10481350121514e63e818916f150964da86dd12c14fd62d985b119354e0e33e93833479233e4678376a7e301cc0b653ed825e34ea9f3c6d933814d6ed558c9ea6ab4d546db4e6fa6b60fb41f58e6ea6b757b473f53559b56164c6e153538c4e1b649fa95269f7f0f9c1f68e529f6712acad64e1b8c02184cb99860900f20a648384e07986a684c6524d8d86ce2e0a1aac6dd323a0d526a6c3f91395348e0978d8693970794b0248db8ace15b4d4d44f38c22159c300856b2e5a09fe21a83b4845f08bcb55827e845f1b242b385690d6a08bc27981e711b6178c76f8e0691b7236c1a98ca50ace324431389c7139613cc1178d2304fe18243008327065669bc39d8c0d0d2a09dc14c829517062ef40c486dd03d6514a46dc9c7194a272c2b38c9109e608bc13f88db2e9a0c9c1959a6f181a353414c8d8c9a9b08bc46d84f30e76386a46dcca50ace324436c86270ad2326411784f303ce0c5436486b51946178c76f83f929b2236c3db8d4d0ebd13ce6528fb3045e348c2b38c9117063efcb9884f29f7f15a464c856719223ecc11783150d9615b435a83270646328c0cf82e729b20d4ca6e4fb39a46159c35a8c911f662a047df8369260e39040c0813f28853efe1178a811a466a64c2a4fb3845e0c5469186cb0ace15a435a8c9119323ecc1938ca329b2238446d88a70f6e604c45e818106a60b9a7d9cc351a46648c1ba8e409dbf159c2b481e707ee178a745c7af00393a1669c8dad042636a218ec19f05b608ca117c31d0d961ad4172822e9197076c0de422f863a232c11786130c023746118837899cf1b74170c85911da4bca117c6cb0ace1ad41708c91045e3292465c31d11961ad436582e11ba23032465c8cb063a348c13f8e85052e339c1b48c0d03525c6c54081330d92159c35a8c91194a189c36c94f111de229c2b983a1093e1d2c1fc960499cf09fc742831d19cd3a1618e86cb0d6a0b941bc4e7b822628626f2d35b34a1232e6f288cb1c4b0454c214e1f84de0e42705c07102d9379613f86090c22159c2b48e1b1c3e37942a885490a9e1ebc0ed8fbf0bc66a8422d83f7165e39ec7058e711d0a389472b8e650226073c20e80cd2c2d387e70d827f0f5e1b2c35e830f022a09fc6f2816d00e201bcb024e1b84fe18243008694863b09fc18e96032e3e379270bc40130750c76691831c9c0f0fe424f4de58c121804349431d8d96159c35a8c9126863292141cdaf1b5a0c74a1c8282845f184c300822f181a36366c68b829bc71b2435a84a09bbf159c2b6803303ba50940cf4da58ad215ac26083d299cf1af43658291052e4e94673830a9b1b0d8c7d94d4d8a1a1262691cd230ace32442b48c990b66328a696c6c90ace15ac35a93fd2e6e047c24f849d1a4f145c1da4d2384fe16bc3d786090c021a3a465c6bd0d9615a42b6830d11965822673c6130c0208c4148839099c31bfc2cb443987f210e23a1d9770ae509fe13f8315193e159c2b4856d355a1d0c19383230bba6a9465182cf033e37741678b830ad2326437b856719221b54325861f355a5abc1098d508e87327cd5689c91396271c2b38c9104fe5cc46068743059e3294d5287150656338439d873d1bba39fc0c38d23162234b469393d72bda339a693daad1a4e39d2696c6bd0d926a8426b8dc305e66a3a693daad1cfe0fa425289c907de0f0cb978c6f0a9e11ac6e181112b59348ed568e7f0ad232643258567192231ec37f8d231cd216549af88ad337e5cba691cc7b0956360cad08da499cf1af436586c30ad21ad403880b91dbe370c08895ad287e1294b87948b0a8239a42538e8a99c3327cd568e9104fe159c2b494db07ee327c3a182cf354a2416364874a8e873034b989aad0ace32442b48b83031237742ee873b1bbd13ce60681891bb909fe13f84f30ad2))))) (q (q (q (ReplayFast.packedGroup 6 0x13cc2868a50923b0264304861303ca076c7018ded04de090c52c418581321824308818508be39a430485670c0215a448e4ccf8f9a02420c2c6090c2215a446d41838b6a026400786090c22159c3008569076e060c6dc818508be39d448eca9b199e2a6241bc101332106160c280bb1a9106160c2807d1a9106160c285670ad60fdc1da8413014a1f543e480931a9106161fb8035047234ac6f88243106e38120c1c3b70b6a0264304861108be338c0c1800f1b7a12441db85670ad62a6448e81850b5e0fdcb968a518e862a8248ecdbb076e1af43648d6d09ae12ac54a41858ad22a6c2b38a990d7a1ad46e193550b662a7c17b87468307003c2da8ce30c220edc304809908be061448e84910a861af436484d1105e060c54a491d8ace1844300856b086a244470583b4830b18440078601030a06ae21a8d44830b003c1db86110c12026422f891d006a521c0d580d7018200dc2488d9b001e12442a18a510ace2a641db86bd0d9215b42688a95094e5e040df8185033e376a0d5c6110c12117c2b38a99059e2a8436c86270ad22a6c304860103560d4c3b388ef114e15cc2d78cce83570b3c55085671532184c30081ab0469338e2da8ce29a8b1b242b3856b0d6a6a4c1da4ce38a1a18441db86090132117c00785670c0215a42b58a99153610d41da8a8307ee10846a88ccf8b6216cc54e8a9f0f5e1a3a2dac5b51b0e16d46674cd59d22383c73b4ccf801e026466780350c12184436486cb0ad201149a6935f290e118426580e4999f003c13f8d970132365421f8d950c22003c304845f0922366c35e86c90a8613446d08a63894e318213fda950c22159c300856b04fd272e08384ab1431244608e94de91b74d349af853508c11b0e3618caf0a2632a2361c5110a2a33722c9c56908764d342c986c30a9239da361c56908764d3421f85491cd516d636185b5001e18442b386010ad6236cd4a827e91b7026400786090c2215a4230934d11b6164e2c98e71087e399246dc00f092215a49a686c90d7a1344417818318c11d0e36c86270e85060e0c188db094e12a46bd48db9cc212b46be482f822a56822dac6c3006e026400786bd0c12184436485670ad236fc2308db9269a03042208db7267220bc28684911b76134408684a7199e33442ad8d39027636cc3b68cd50c4e1b64a9388ef114e15cc2d885b50e9920beb9d8dbc8d871b0c36486b50a8e20ba41bc6bd0ace15a435a81e5286a272c346944b00c2610a417c54309391b0e69c813d1b7a15046e245938882110c72f431fa7ea338a0d5c18126a5003e6a281ab001e04bc09e8db5105e39520d5c1ab1c32073c0e58e0105c6375a007cd45001e35e406c8e51035638640858567018e0c7c07382c5059a5ca46eb431f81b200e472881ab1c32042c2b4856b0fba1f8c3f493f307b20f7472797d307a5003e72881ab1c32042c36585690d6a164c36188370fc6585c46d8d61006e1ef440489111bae0b9416680e7001e062c0c78d4504263804531831f2bda5822488ce512c2e164c0d58e190216236c6b080370f7a1f2436187e30c12184c2b386010ada0b8c7008911058a039c0048d4501220824d1993411cb21a4c6f5826f0cf2090c52e491183560b8c70080371c32042c2b3856d05d25c7c0d18deb1cb2082448848db8082236c6eb80333081236e36187e311b6380472896170b2606ac70c810b059a039c001800f0f7a20246a282130315236e0d58d932d5a41b2361c6c311b52f0e0eb890f84b24e9246dce510b2606ac70c810b27e600ec6f58003035638642b388db05d2375c166890e91b70b14b38459387b20fa41ee8da51ca50a1e3ff88350383042c0e582cd063506c612e94e08357364c0e08e01050e37ac01d81ab0d86070c46d8db5021206c41218d61007e08e43ef856d0ad6538403f80650062351406b9660836339440d88593299506c60d88e5a812f108404b48db8d921ad4250882f8a9e396a3f8c0cf264907060e087eb1b6907063f88d611a8a01f40d582871bd61b0c01d85930f920424a6e812f1bae07043e087ff02c6052c723983b05e635e23f8c2871bd606ac36187f10b261fac6da81090fbe1f246a2812f2c3a375c0e080d103c60a6c11c94d48fe300fc0f181ab0ace15b40199731033e0b6c16282091a8a38cc09d8e630202364c9c58d788fd7046cc2146c3ac2e3942143c5931ca207649d28287019a030470082591ac1164e1ec8592850f0a1c17b8d7901b204041788e472e2a4fcca5e87ef308e5d2472b8147302636d2143c1d9274a08e41788e4705ee35e436187f10fde20bc3ec82871c0209646b08151335e3512143c1d9274a08e42b385690ada07240e88dd71cb25d340cf85dd041219d414346c385e2391c17b8d7903b24e943048613301a5d24700827102aa051c0e481d11cae36d46c98dd71cb2033cbaf80331c9e4cb4b1a8e5283571b2435a87eb03560bdc1788d791c8e5d240aa81471cae36d42a184a08b27159c2b48e5107d23e6c729873f2f1d06c62b385690cea19e472c873b0bb906ae6f5803b102a1af430485670ada1b0c02082f3022e377c3ce822f1cb62f0c72c8fbf038e06c42c98e4f11b606ac0b88dd72e9a5cc40ef819f05b60b3c3d88e1b07e23944729810d2d5d236e72386bd0c121e7411786130d9608e4124824107060dfc6b08e0101a2) (q (ReplayFast.packedGroup 6 0x3e0401d904f03b615e42bd90872096107c4b2821320b6034414f483590163af44b989db011e248a400c80b1d7a00ec827965526821fb4825909d0b2628544ed8571100265cc843480b9d7a098c01d904f2caa191431c863f0fda42744058801211a164c4ed480b84c618fc322965532e6421c84696550076413c13186390c7e1fb484e86451d7a164c20f89da8fdb076c1f985a10bc1001675e800504121fb401b8f810076413c12c905b04c6001c0018049009a012c109904b2e0e4d0416282db0ade160c8339087099259c4419808f29f1001675e87ed006e3e0401d904f04b2416c11c8263000a0004023804900960a04b5b882d106a202c0979041019e4c9483384c92b920b14825822b2e0d20061f7908d083e421a3f6c03b209e00dc7c0825920b608e4000804b20ee1fb475e813b2d6d1fb610a8ebc8f7b421c364c3ef32e5098e01b8f810076413cb2a8d811afe1ef403887ed04c609a405586c90c351fb63f680371f021ef403780710076413cb2a8d811afe0984d3d81bd268a020c05b47ed806e3e043de80d1211a01bc01d904f2caa183c0bd81bd0b424274349859313751ef601b8f810076413cb2a8d811afe1ef43f684572601164e2c9867920b51fb60598029004e02040419345316e0f423dec0371f0200ec82796551b0235fc13197c904c202c2364d76d2c7252022c9c6750076413c01b8f8104b2075cd20456d8cf20faca6544e3977a0c761c08ba485c74f74a8a83d485071d5c3ad837484ff1c5c27141b1ae9600220c2c833063505c600483a11bc5003ebac87c90fbe0a0a004c00f04fe002204ac1090042471a028c0ed00431f7cbac4009801e537c46d809502e2071c0108009030a002404a8171039a00840df81d105c60c7402882f703610c766a19a9f27d90b8e30985670c0215b46e5831d2e6106c62b4856d037a08e41788009178606c469d8dd51ade356c0a399af0fda5d220d8c5670ada067cd4f974d2afe5ce20c2c18500aa01440df85670ada200469e8dc91ae204bcb98819f058a082473187fd1b16058c0a281471aba060c6f4418580aa01440df85670ada0bdc69e8dc92e62067c1628209025e06120b8c09500aa01440df80210012159c2b681712e62067c16282db041239040988d51030b398cbac418381a206c20b8c051001237240b88ddd05e208e40e482f71c9638346c1814717865d246b287ef0fb266bc6a84095812a164c6a540958042003c7378183012a00242b3856b05c6104c1da86c9030a04443e187bd0fbe286403a84a50222243c432812f1a8e12acad08d3290cb1c54304860110c9243e38a86090c0234d40978865ae7203b434982c51a591b26b10800885c70024b1082e28d6b0344a5842e3a9be39bc0108183030a002408887bd00b61f243ef886505c635246a396511a9e15046a942e3801204bc141da910125061614182f72e49060e007818529bd02560048111001e159c2b4856b1cea032c04a934d07de4d7c21d83b5094a104c1424095801204446a88e75019639bc734803d0f7a1f7c0108a19094a0254b30811701ae03f2010c2e30b26354417185931a7e0b8c2c98009030639bc35a8009288e008235ac2e30b261af435a87471a961c5c4df402180b621f40108d4a85c71b240e881d3039a37e41718dcc8d9338a40e781cb1c1a0b8c6ee45938012030c7379787025e00220c2c5670ad60612196c1e727ed0a161f4847128521382141c03d007637b20d5c6d52a2106a62108730830704440878e2082e306fc9d28dc8812b39fcba88e688013164c004854f0d921ad42a8849c8013164c0c1800f1ab205c41fb809500121cec76f40958ace15a4abc4009801e164c0c18d591b5e042c6dc85670ad605c41fb83b5082616bc36485690d6a36b406681cf035258142f087150e721ea433a8dbb093a0fa469c89110a1a06ac6d4971f058a0a0c6d5803b0f7a1f243ef8095001203aa141cdaf1b5a073c6958239050506ae30986cb0ace180435a8181059a0b941188b6f0e862db20d4cdaf1b72042c2b5856707ee0ed4308860103b607846d58da9035206ac6dd8491086906ae01d8dad019a0fa4488941a82e3370c6dc83eb1a72031c1428171021604346d7941d1b7505c60d58da9178636ac0b88dc3039a361c5e18dab01a201fcb3442859b7234e40638dc307d606ac6d481cd007e00d435e86090c26159c30085690ada1ad46d6974f0d263a141188b9912e62e6c9fa890f271635b40808285047220dc09e813b1b7a36cc248876d0e8e0de4162832d283606f46d5490f9a72348c52941ab8c2218040d58dc3121e36bc35e86b5092236ec3a3871705c61824300974f0d26326a487cdc31b72159c2b681df2e62067c16282db04fe36ec0868db304120fac30986011a7208cc063813b1cc65c6c4878daa8b27060c2c98dc49223159c2b6820934663a122c9c00f0b2609fc304800f0d7a150c30886c90ace15ac28b83b507de134422d8e6b1cee3a04746843d14c5236e2b3856b07ee349a2c9cd67122259e213fc49104fd06161f78d268307003c0c18593030916d630f98988b27164c00744f380fa3a1a0c2c56908764d346db843f1b71060e2da81830132003c30486110ad2236c04c86090c22159c22f8a990c22182404c845f001e061448e800f07ee159c2b485e10ad60ed42d786112dea) (ReplayFast.packedGroup 6 0x239c96e841912d226344b54419806a5d744ba892b0dea648210ec923006a08744c992f311ce4b7420c86f50dfa285cbae89f2883364844a3421d80ce0194034806b34ee07ac32d89970ea2019c032806900d622f49d088ef114e0874047841925d6243210ec8bd11de20844cb81eb0cb61d449d083ff0c5a08740c489909247263c5b689d70eba248a4ebc6f100664c1c1a989970ea20a9c4da896112f207ac32d93a107fe26c24c7c033131e1bc44eb8369260d275e4c789d7134600d4a9b89970c5a0a9c4da8e5d12f1275e1a98800931f265c31689d7133e263cb488988931f18e44c783532e6607e44d1498f93b2267c32d89d70c72265c316875d0ec2542c47386f50dfa263c74589f8931f4b744c789bc93b31b6436d899293af0a9ca34897893ab26bc46c89b0939b197cc5f490183e224024cfc2a712f126661ae8a1e932f26e45b789a893272db44c9498f931e1bec498d9211261263e498958b0a5614cc501940b13c925be1bf958892cb18dc00e480bb02226b2344c033006a18f42c745e98c9a19f220dc6d92abd0a9e4cf89c10d1200d4153975d131e1b8c2f4862108363edc405835325da51140fa97330c7e26d2405ce990ec91a264c782a7006a5d74313880b083701a4033806500d61a244b288ef11ce229496e940312de106c32699c733f625a41bd81f52809106e153841b137125be4b2896f13ea5154ce38a20931f0a9c01a975d1f6e01a4033806500d61a244b2898f1332500c4fa89970dfa4e1cce386db0efe27a4510981113ae52744e64999854e3edc47c87b725e626224c7c62f054e3edc034806700ca01ac34489650836597cb1c85af131e23f447c87b725e626644c9864d0db2608445e498f93aa339c4cc99c7131d275650999c713e5273615389650c9a194c502841b1405267e15389718a32240a2f4c2a7006600d42f485870b1e18fc4b84837807220da4b3c7030ba21d02405c2a712ca00d4bae89030e96143428b85190d7e549c50489fb13be0ffca79864d0ca6289451185d112c5164e3bd806700ca01a40358593101614c44f749638dc613e43d787408b1718cc2c5490786ca241a493c64d0c425b922f4ca5112d90a9e4b389630bd2267c37689cd143606243788209054e00cc49389d186f23bea2f4c9d1054e259c4d88965122a17a44d149d192c61bc435c8967041227341bc81ff0032005c092834e92c725944b182a7139e27444d8850f2a5226ba4e8c9cd1381273e01a848109d2127a4b3c06900d625944b189cd139e0a9c4d8896128aa179c3bd87b1138225949ce850f2a522e6c4e885b30b7a28844fb959112cd274650989e713e616dcc758a10939f00cc01a86ed0b1e18fc4b049cd806a146424d84db00d201ac39896ab0bce6a2c4b189cf136a259437a86d5139a27dc2919639144216ccb609402939b2594033806500d201ac4e649cf92ca019c032806900d6280450289cd8d12578a4c6c5232abd258e1538965006a258c2868519140e28a4492898d13f21204274849f0da2694c47393cb301625424c6c6fd08f6148c46c95130c9a1b6464d8b6d142d258e1538965106a27e44c68a170e622db44b18a28931b20d44fc82a712ca263451496ab1936281c32683ff29e61444492498d854e20d44fc89650db266f450349639936193450388d987fe143ca7942a7806a0a9c25889dc854f2594019803500d201ac15387c713a61cc4beb86ed16da277c2d785e5142a2764369864d10f614344e895292736273cc7589cc90f71bd401a849b106a136c4e78719336227423e3c03509610a9e01a82a70963145c21842a78daa157c4b286f519c6136c27482a711b2239cb65871d13b20c54a2a96ab12c6277c315875f25e614344ea898c854f273c4b2875125ba21ec4e8886508f612c43c194030f8e03bc1bd89d7054e569a671c6d5006a126c286851913a2277ca9486270ebe273c9cd88ef09022734a06849f31d614d435889d7342213425e1c03929792e6e01a8f6b253a107c962499f8de21ba44cf49ebab6e0aec9e481bb0e22128a4b3c9eb28aa259a4b2c965138d2e660338065006600d4034806b0b5e16f4beb8a1c96df145c41e4b6d806600d437686330b1d2a662af943294c7062477d4a59842a463a528d4551425285630e86270c4263845094a0f8c421d924ffc6d313e318b493c49db8a7e152c3ca496592ca62342a088d692cb2594c4649d5806a1bc4d1489738d9a12824b2c0350936151446b4945806a250635886bf0941246e48f892712360ffc98b493b8f3e235a491c377100124761599a289223189c317896c921f1b54b5948db93e6148c5004865939e148c4e84835806a13a424d480b8b2614ac29289fc8e631b9ccbf46898d1201e439889b090031bc415990548f7b1eacad547318d1201e4398852b12611cc628f988d138d1a2628f988d008201143448a0f12ae14949dc89fe8d130114020851f27721a24298852b13e11a2649f85231289164e4ab89410a4624ea131c731087e50aa002c03b006e59548278f8104c6001475e880b0d1218dc31e93410fda412c84e87bd20b6084c4b9859321191ef6068990a8d13098cb2a88010c661ef4846803b209e202c13188010c664d048258ebd083e25944ea82130ae2416c344909c90034234400909d0b2620d2400c80110163af40028263006e))) (q (ReplayFast.packedGroup 6 0x9b638286e31bed086631281eb04fa086211fc12f1e71080637896b082cf0804056808881e70e2433281ff04d902ce321822d046605dc0d0406b879e06441e9859b08c1019e00b80411d1d01960e484410486582c3eb881701e500d65478513197d00ce20f83e329dd00662ff860f0469005e00b891d02ce271c3ac8019137a005c40080330ade1bc403582d50e1a00d435386f70df2019c4db89af06f622c42b495010cce130c96a4035862a006400b880106a626f41b980330db200d4afc89b8806b059c4e3870d002e20041a9806513460a9c4bc81f106e600cc36c8627006a1d9c47393cb261668844d8851f343500d6286803506e5019e00b880106a601944d182a712f207c41b9803333fa0cca01ac83d1362143c4d4403380ca268c00b8035006654dc4da4033802e00cc01a80672cae26d2033c96100ce005c7db837306ba267c1b980170de226d44de86330da626e43b0865104fa163447740698a720f3a033c373002e00cc01a861d2cae2442032c167138e26c41b980171f6e26f436982a712f21bc4019930706d225840f5862f122a01941a9874f006a144c3b388ef104261f44d48689136a157c9c298bd101626e2032c38b002e1c343788033260e0da4153897912c209f473689b880333edc00bc29f1382005c4d4806512c20a9c4bc8989003216bc3e38925104626d200cc0191372267c00b8989053e19444e089a90db61884032896106c609f49c14065854e0194034801905460a7c2c982e080371b6c1ac9932802f248c4d6899f124a0dcc2338623131200cc01a874f0db6005c3b0875f0036108c16891a6803700cc1688efe802f119c311865d07fa01944918067002e0a9c0598989003601a447788e710ea229433f867b0b5e08fc2238d63076e4e8ca59823b037a3f0a11fc4670c4600cc122823f04864e8c6f78e491bb20bc41668e1c80cf059c00c8a27124627b44c4892911de23b443a889d053e059c51686db054e261c033806500d201ac41a851713c2282c2338c4b12ad20d60b38035120620d424d8a2b13fa136c5cc86f90e3124a60b38019144e0a7c51689890db6698449449378db6543a491c1671246271a498c38b06e924ae310990e924b00644dc4923803226e41b9891b13120a9c4bc862106f65a441c589a29243064422f491b8e1a6252489c14b02a240ba418c70128ad162e38693ba85c30dd4c4740199312059c00c89c6803b11ec284401980d2019c00e832f06e600645b689b4803300642d7806900d615bc2f1858b13465b8c3468687106225841709424906300cc418458b8e12244a00cc0190b16268a00cc70d0cc2019c00c891b136e169c1c593bd0576462c186491b854e006c0348591037a1e8a2c5c70d0b1626d4489c627054e25e4b4888b186f639b22c5c033006a162a3d1c70d071636121b9c29f1381007614f89c1003a0a7c0b389c713521e8c4b2401d8c5a104c14f89210f460074b718639288a0dccbcd851f11620dec14f8017006a1d2c481812b0a1a150ca32891b122524860b389c6923f478c78e8217232524360978ec692171dc432183709213187ca04490785760c4a43dc2cd05a2484a432c1eb03120d84978429f92e25aac14f47318de25a4a14fc73110f62484153898102ce01a4033806500d628744328a13120e274c9ae8519128a190ca31829f12da279c13e808f08ce3c4a483c8652e0921ee4328731054e019c032806900d621ec4c2890b2d56179c483970512f9241e15396ab130616f44bf851126ba14643218f65011e257243dd6ab10f6157c64d861f0ca2281c3a9892510ca5c149ae977d13ba190c1a983ff2d4a25d243dc865122a5c14034806b0e625aac2f38865054e01944d889a913720a8c28885bd26ba1464903864304fa25822fec7530bf921960b387a1138d0dbe787812f2239059e0b3897110c9059e4de86f5120e23f445282a700ca01a40b382a310ca1cc44cf865b006626e44da861f0b7a19f413e896106de623c9c8898913460d4c43d49079262267a2c6c8a5006600d4c70858d0c3a6062480c42123d5236e378930682cf059cb5589c090f70aa4b03486582ce27021b7c2a700ca01a41b782a3311d1f1e01980353159164e1538065006601a432281f9054608c211ec37f120108761a9822c82cf00d42c98431006a164c24d84db047a059c4e7886512060874326803313ba1b4c43d95e30b5e5f5c4e94593847a145c4d44167847a1b8c37681670a2e124c4ee8ce313a5059e37686e30de21b4411e821d006600d424d883509b6164cd1e835310ca1f1c4ee899b02ce4bccb7d89748f8f1bb4af187c713a5219601a843110c9164e10e88ed11ce227496e85930dea5b2c46d992a8b27087432689f928c2281a11ec21d047a241c368950f34a6145448f423d9362164c48386ed07fe242447392dd11de229410e86210c9a1d44153806700ca01a4035890b12422494aa685bd1ff208f433e4909843a239c9e5980b0c9a23649ce89070dda1adc358859311de50344d784e9126e63ac29a84d1076e25444a39a0f1295241e10e864d139e27522c9c0352eba1d2c48184790a1a26c447393cb07fe164c281421d843a26e220cc6d9131908765b68923131e265c153821d12ee25744c08189054e25744bb875d00662744484421d931e248c4ec8997043a25b44af8907117a) (q (ReplayFast.packedGroup 6 0x47dc10688669a7b2ecc1ff8d3d09d22ebc69c8bbd34b654545d68bb50a42119c2614d3d8a32154a69cc3ff0c9a34e4a304d3b97662edc38a85dd11522ef432698eb2e0a2ebc5d88bab28c20ffc69cd56b11f934d662c827d175534ce3d594ec93c31a6c352851313c134b644b889b281e260a2b6c1d10ad9349e22080a69a4702eca1789909a330dfcae24c6787fe14442814c0f83ba5afa4a3c6ad0669093e4a3824f0a3e1c3464b87a12a3e17fc3ca4947849e147c38689470a4a14a46339a21192a62343d288312ad233445e38ce906f60e2c2788621185a5604b488c0e98cf251c294824f0a3e623468c93bd0cda319a68cc6d3185a2ed4d0e837d078a29e24a3cb09049f147cc4686672a2a594c9de837b1a32348c127852515c22bd43d281f1161a1b4c51b83c58a26251a127da672a2a594c693837b0cce4ef42b4988d175e309ccc086212d22300c39884852ca6699ca8a8d270cce4ef461387a518ee1b4c2b4988d175e0deccc086212d22300c39884791a56314415986510f4e093cc4b95ef0b5e0f149e98c73300225f2695c3ff34a6143cb6f424f9a4e0dec0d381b913fa07c42308099049e209cd238a729a4f4eb4ca88489037227f4a8b4d239a32147ca8a8d230a4a1e84ca98c789a33147ca8a8d191a4614a43d08c6c9a471e845874d198a3e594c1bd95150cce4ef4c468d191a462c0457087a50f4e2c3458586d30c4263541af8a369a47147c33393bd2ca634641bd95150ad262343ac85250a5231845d687a718d21884b4887b518013466612852915e934560ea98b499cf09f4c294ce38ea6663a664c3ff29e52e6e38284f133752e660ca843709312dbe37184f90f4a1c043a24b6da80e68f2528c6390f5e51c45108e2c945b23949c793869457174cbb8498d8db62632514c35f3409289e28c8310944b18fc0fc8369033608d2511cc2306b22ffa406d74705a220343f180e6895f1bfc1dd86550a42100423d84af0889005e00b9a349443005cd37408d802e023250fc01726050ec600b83b0943b005ccc64a1b802e4e7a50bc0172c19285600b97969427005cbdd4a11802e5482505c01725f5282600b9600940f005caf44a05802e52221cfc017073d280e00b93d69403005ca1148c3802e230a4fec017276527ee00b93948543005c15049f9802e4c9a4fbc017264100c600b803080f3005c03c49f58eb6049a4dec65b137927ce3d79580920327cc48091f7083e47b2480c423120127ce78b8f13083a3c424f7c50f14e927b68ec91d7087e3f324f5cf39042646824f4c33f06e9279e36c941093cb1d64c8349e1a94614124efc66f0cce06f24eec8d7347d2766ba9877293af51340a8814b20890ce6317833880370aa400d49d58a42693a4e9c71134c527463a793a0939f0df4a0f47f786fa1fda4e3c61f3135270636a9a16937b1bf4bef49b98ea66802353c03d0d4d26de3ad952e863b0e0c18e49b58c1a68da4d8c6db34c126be32c97e4935b1444cd349a98da65b4a4b6c6d512d9039e08080e682cf103c0b349a3871227aa4cfc70b3511266e23e9a58932f146cc2d49938c9a679a4c8c0bb335d263e15f98d893131bc4a9f45018de21402173c6f105cd001601c8004930f1bc4b1249858de2538a4c1c7553109260630f982092ff1c44c0f497d8de24d0a4bcc383327d25de36a96b48d231b6c34849758daa5a2a4b8c6f5300525b637a980492d7041cafe49698d6e5a7a4b2c6232905258600b83f903ca508a4afc1cf2e19039e06c80e68067107c1d287cb01260004006803292bb255c2d0948a92af1bc4bb5495182a6040406c84ad01465d0a4a5c94b22aa460c0ab8fb09297252c941814b2029252e0a7814d1fed0ef61de836706ca2daa4a3c35f293525163db92f505525a042f8833291070e3c337957c886f005c1d98485272a10da259c47b096655d443a88828c270aec3ad83130616128c494961b0c260d42494c3130616037cc0e492586d64bb2491d2eb19152476c958efd2d11245624084eb084d244621f90389207052c0a8903a91631454a5348af86d64d4242fc6f52d82645241ed08b087e423241ac09f27b1205e1fb83b30bc5202eb2294ac867307b41ae833888b31164228861a900308ac111826080d7005c02283cf276601aa3ecc37706f20d04172c6f105c91f1e08b97672c351ed615987132b251a9e1f095c0806b00d45688d190a22332201ac0350a2a143c55a43bdabb22982051c7d910be028c00683bc8d130e4c1ed83a88b3702ec3da459389021c146aa458d80e201bc2f244c38df2193c1dd85b70b2a22bc22244478dea1bec68a44278dc61272212c3e307d64a2a1b9c3270de20aeca5f82e506d24d021b1c47b0a42144cb6e42e196062c2c3278aff07fa119c311836316221d442969697270e2c2447e88f910ea22949cb82e10e0605943358ae1262222dc354850b16090b865858aff0c46119c3278b11270e23f4452867b0b5e21ac1fe8b0d0f62626c583863b0dce52e421383a1084a14349a882e106da2b640478a3685c32c2c57f862308ce193c588938711fa229433d85af07fa5a5c584963905c10d8e58187a10f4a2c3c58686d333822c12170cae115ea07c43aa8b0b15fe188c23383fd0c9e2c441c8938706fe23f472488b682cb193c452887508ce0592153c1c307d20a7e08980cd1431) (ReplayFast.packedGroup 6 0xfc6c14f9b817202ec01f80789f1747ec1f391ea9bdb37b40a581471ed93de646b9a5b2b993dc67b892c507c24a927b8c3eb07ba4ac27a5c3eb03a620da788cf110186032c7894f119dc2031c88f40bb9e223cbc05d4f019e023ea2797c0c701823a5a05dceed01763ea2788c0c3019602f47504f0fa23e449481783eb106d3c0e81d815322d9387601b8ead208640fc8188dff02163872780c903229539760a281491fa9392e80281452121256e7cf8fa91ede3ebc085803901ce074c1f5953888d3042472e80ed1fbe1f743f1942d08d2256c78081491d4e403472590129e033a4c7bf8f831c9710840e983eb2cd5256e7bd900112b6400a234c0371c9e392c0a6814503a60294846846927e53bf625697749df71d6407e8e6b0e1a4d3a76fd5f32be23f42028c10900a13b360ee81e305c92446052914702a2244448146a79ee23e0c3538f789d3303b435387e29d233e74817815322450b861708b009d1f2c342de8b069d1730b461288e5184d3a1e6368c97112632122e6c3f7072a1b242e683d09d0b22f436c95f49d0309f45dc4e7f9e463f6c6ef90649cf71afcd339a2705411b0636083f73176284c1ca83af29fe16b2323c5790c8d39260848e489cef064c1504e75817e3ea2738c5e534ce01e2737c04507de01e2735c75901fa1e2cb3e40979d7e025c84c4e69a57a4b044ad908e82c304240b04e659cba398688481492055397e01b8f7881eb036407a4e5d82124d2c076417f82fe0a8272dc3e1106d3966a8383cf1caf0e7425049cb8072272a72acb7b04fa2eca728d04322863ebc77a80bf1ca1394e8508145202d394610a8ddf80fa377a727c14d028a4272725c07d029a051475e4e49821a040481e4e47848a5ada720c1471f0538ce0a2814b210505a60b480fc9c53042cb3780ec9c4320dc8214e1d9bf21f2a70dc6c70d760c3270cc7e92e91383e36286bb1c1b045408e84d49c17180430884329c0b38148e781c9232d38160e581cf2319380e7018e0503a2070c8dd4e059c0646cc0e391d09c0707140e981cf236d38068de81c323a537e60e998c48ce711743394df7811e56ca1aac5bd06a937c61ff93309bdf57745304deda04242ac0a28f9092a33aac7688e951d9e3b641ed844312a137ae13295249bd33e1c80c81532169378e75b843f1d25377eadd80909b6f110c6db4ddd8a321e7c38086df0ee21dd42ff86432ffa1e542a38745064e377a6edcddb1bba3d9c20e8f4a9bbf0e2c1b84ddd883e108494c4ddba5263d6c21192be9bb33f5c21f91f49baf69a4220843d1ffd27ae1f18032923f247c78189ea828345fc0a08ef69bab0d740f6862f348a0cca6e6c6f10ad21c44b144dcb93f64dea6e4c47b0a4a14126e1c1f51b7f159c31f861a93df27bc537499983da26624e8c4010c9e27426dec6f1320936ee335957a9b7318bcd1d4db781762542075c10501b20b2c0754877883a0f8c063847110f221dc42987c926525e626dacb031622148c5824db3804a02ba042c07f010a09c26d7c10b059a697a6d6c5812f6a5e126d5c0cf2eca1154c1e4da9acfa5b826d2c6f12a65354624086e909d235426d0cf8b214a051480d4d9ba67e4bdc3c34d978dfa14c49864d95a15604bc7664d93a16605147c94d8ba1b60b3485e48918a3222426c3c3fd26cd36161f484e69b07034403c4d818b025a825e3ced9027a440a4c1c04100860c2233bc897113621ac410940f085261f433b898294b3010c0ed807892bf043c4af42178ca2193c3258bc684235be452c8211042e3c6252cca591e0135febbb852b0a662a5a6becd7d1dce04ec89c4d7d82623cba6bdcf37025e45026bcc03901b252f22b8c2170ae22dea44cc705113135c686990fb1adf19e48864d6386b6358a6b6c3bb13a9359e3268cc89acb40a40a28f949ac707b431885fc9ac30e8423c84989abb1bc415a836b2c55356e2899a2c9ab31bc41bc4d558716592a6a8c6cf09320e840044d4f85660c9c1724d4b8daa216444e85750e36060418a96be9a930b348cf4d4782763b8a6a2c7533095350e28891069a7f19ac0ff8389037656dc4d1940100fe09d269ec1e103ce0b9269dc3e507510a3e055828f328d271e1548a9892f7172c9824977b2be12724a2c1f72bc122ee389871126bd21b60f181df0459219e06982252d751b2e1da85b58dda127220ac623114a105445b446b869e59cc36582c314350e8e2b083bb117508361ac8944841716f430f86d50abe25ec1d1864f041a2ef43a886f517621004cf4852711fa578cb4688a7114a22dc08985730aea63042f483e50392082c23594d0841b1e841068bb087472eb41d18bbd0f42696a1d1cbad0b7a1b5437a864d17621ba428c83a31756265c1d089770b6a5a24c2f80cd1142229c96e88e128c21c6c08982848747193437a861f12f634e45d7848109d263ac24c8bb5074206ac4bb85b530be044c0e79962841b15bc106970517550836106851114ad08365d985bd0c3e1b544bd820d1776694ca21874311de23b41d188a5113a271c5d69a5b177a1bd469c98c10bd21c6cb65846f039239ea106cbb30b7a187c33a86d50a324d743218b5f053a34f428f820d10ce119c5d68d3b25a1219e37483ff10da0e8424c84793392295a106c51f07fe187c3a9855f09b613a4af18baf177a11ec29c8503175a225c327846730f2)))) (q (q (ReplayFast.packedGroup 6 0x1bb431f98868447088ca9d4033884a00cc88f47d1ac6610c21cdc1191cd50b566f48ec30fa204f485940838f42020a10bc6751bda0b82095c759312e52cc1cd9344810705c427b87590cea020c09584632c7a600416a87092c6654da095c08302e213ec10b871f06d204ac49cc48d0e6124063228434825713dc3788e590e6a154427d8431094212140958127296603f464484119cc224fa095c6f109ee3964a59873509f604ac2088721a15e19e485b44118862615c48091252e2e2a3a095c6f10942121472c94b3025601fc208471f86ea0cbc0fc93bd03be423a10bc083062a05c427b84fb06a61d6426d827727fa1bc439a836905aa1c34c468e592c6652cc21882168823104409380fd1bd1085e6628217191219f446488c726d222743db8e8b0e3e3f046358ca1190632340f889d08e3f1c7c34d87208b7304bc0998ea4882332247d7408382e213dc3ac867521121e3c3c580830546018c84686f11cb254040cd863f2a6e0b9411881fb0d810b762a88de9127d018e2ee87390bca1bb431f953520ae018c11883af2c664cbc0fd8a1306e90a8e0b884f709f61d6475782252fb640e4376953505fa58ca041c2a321121e2c3c781710aa213dc27d87590b72088c115861b211a36f40cc8483091a10c4208808301aa0b722dcd08d08d30acc17242b9884a42bc71085b90cf2615a151d0890f1e3cac0b8855109ee13ec3ac84db044a08a4110861b211a05c433a82c50de21cd41728e6b05720adc4b9979513f6018c01f805f1f360a8c49c82391bd22354234508f8bfe08c2844d089091a05c4398908d9e56619c1ba50899e5625cc4a0879d0c1e0d441ba82e5032606644ef830a9e5713dc79585ff045618fc32292d513d20cfc1729889076a25ca795c17109ee19d4844897312824234b298f2b0e72423a846c75913d21e3c19f82e51b7a35d40954f2ba1125c4c4a084310aa213dc27d86752ca61e7430790992ef2413464482e11e5642327d7d15b22fa3bd48c08faf22de107409e9530a13325044b98231024e0da481e830aa11f594c9ff982f0461422624681710eb242241a0870d2c6542368be8ef5208616fc09e91d4a11704f4770508982e2421e39883748b7316e4841d17d027a3bd283ec177034541a630f86d52d0e5b2a105c20b17653a067408b7ea0cf1bb4d178030a0cb1bb4b36506193fa117a82ec67924bd41661c595c2a0af1814c5c505587ce0f849435051af7e5ee239cc7391fcd413e166922aa08f0b34714487b991221ec1659198a0831884b68902b8db668f27e0cbab17762ec4d1c8bb29bbf00f401d80371f811f468ea8ddf1d5a1f4481d4f7ba05619e47bd8e6112665c32426d043084221327f3c3f927dd3c4631d98269cbf1bb4c1b81950942699c15045b99c4210967889040874b16e421292a307b64a42082c147028a3fba049c03d1cbd00ce019915722ba45648b58eed226240ec1c98423039e0414a774033807a00e4844400da0563c441d28093001a00cc8e64c899fce32246464f2b9c9e411c80943ab875627ac7955047829e05248414033a0563c448238032812f471c04b504d81a2360c14680af016a00a404183d333b941264fe845a909b12b4426502ba09240aa019d1cb00663c2a7bdc09307c63dea824c103021e414433c9068a08f3c441d2800c9e23032478850419e2203340628eec9f5310c449f4837817638748b7913103a620da7c5cae104fa2b62738cd3516e936866d08e711a3f19e44a74b4d88ba0fc47de4b4780fe11822dfcfaf0b7e410a2e2cb4d169216dc5a345bf82a2454a212c3dd084916e62df85c50b72347a7a5cf4b0396074c8d74ded9bda3e2a5a6c5bd169925ce35c89729e073c0c7d4502b8206043c8324fe78b7a5c627cbce4f1fcd39c67278f9682c305843fe87df238e40aa49cc06334ce24e473894a487570eac8e5418d82d61ff43ef91c7031a03b281ed7072e260ba281cc06f0b1a179c38486670b5a1bb472c42d1a38e0b42817ce592a6a41e27e4c14d1ed93dee877867921d9240e7bd890320f93ef63368f6f88c2254e22e840d07a520367278fc91f063ef44068fe6929f43e40a49024929300e47b7493f8cea0b8249cc94f127e254c49c89c112913b7e0648edea00718842de8e849f1742ac7c38151203139d673a8ede9c433884787418d85960634bc340bd819602f47ed4e5b828e052487442d185a203b2710ce2122ba40ec72d916e9c4319e47104e75819a39d2757c1e51ce10eae33c9224874b024c01c80011d5e416482e83ab20ad024e8018f8a801b043c48090cd074a53bc3e5800d205e024c789502f821e00cc7634e219c420f748b2500387c60fac8f74fdf8396074c8c8439b87360f3a7e8c38f06113f362cd942d2c1520de99a883720753f0e364839526753dbe01e803b20993d2e8cb81cd246d1e460a48147028a3a7c3c88ea68087010c0eb807885a33f0c82382d120c1387605d8e1d238e1f8c3e68f6f1e9644d477181a91f3d3dbe8be8faf03523bd270ec0bb1c3a3dba7e1c2cb059a41227bacfd9028e3dd2429d1271fae051482f45c193ae3fdc8aa814521090eae20f97b100661f2c2e0885307553efe085810d24653c3e8899125038e3c3a7dbc0c701963bda7d2c10b021204048184ee987c60ea26efd0371dd2377c7d2495b9dda256c6ef903a9b07) (q (ReplayFast.packedGroup 6 0x29843488a7e812700e404946c18292404a2c4cd93204d105e7308d1f075f406c0a490d0873708a420b400d8a96003204bc119012d0e5e46698e728c906660978ec880c72bd41af8b0e803304dc765400d80320034019c645311500362a284f709f600642a88589001a00cccee80630e124d7c4a040638cea13ec27b84f9006667740cc989500c603f4016830303210666041822d33e6588cbd4863f0152397a041c1e51b05018e01999dd007e05c433687590cea136c03186c912e6020c37882e703321284a458079031b02a473d40838582020c6c193fd11e9020e116818105d2625c5658a77010629f2031d713075e36fc66296328067113c1cd884c801b05c43d0854509f6006400680fd00661ac404b40338cda1d64b3e86f103190036386858902e21e842a284f909ee13ec00c866d0eb219d4006803300c6677411183c927760dd41cb969d2c6e25cc17243979b7e54dc0fd86c12c65018e302840f089e54042e78d831cd6415a019d3ff00c5003600c98950b1205c43d08759001a52cc1e4978b10024eec1ba86f10e6a65bc36682f105c9003600c98950f42151427b8759001a67749af89730f1e522a006c589007e151427b84fb00321544227800d209a415a006c40f02e21e8427b8759072e5e5400683751cee36f2006c225084a62543d0854509f213ec1b4833f05d21c7c4a48e0300660ae40068acb1ef639a22c4c0190a8a13e427b866d0cea3ef422e84610e12699cb298605081e1624c4887392f1605d417889fd05420c0c82c812705ad16262a284f700323ef43d084f90b111e3e37889308e73588c72f99f28b1319b4230840f0c32699c33a85890de2285498d82a11cf65e422c4c9312ca504d609a8ed6882304bc75d43a59dda04f48b5439bb3ba1174c4881dd1b0500ce8bd98571d1619e482a90250066435c0a4895e872f05c439a9713032a256c1ba82c32c650b7658485b1160d006627c801885ab0d5c1b28c3285a304bc0998f4c844f422c890421780860c220c6d3bd06e900662a28018810741a437c86f7154d008e290949e8033020c33a84f700321bb431f8e5900460634a598233045a07ec735418d8046006431f8083031a08cc0fa9524831b05c427d80190dda06342a8809709ee18fc33a98370766008c72c8083058208b439c816105ba368440640978eb203f4386967c804713dc00c86ed1cb215bc0c6855109f605c404182090eb219d401180970e12699c33396532966173c2d680791b0602e416097eb05e23e9417e963326360b54150816b00f61ff43e4809112a1025e3768e590c7e05c41048675306e4ffc1d987350b124ff40ee8fa50582360c7cd879d02d61ff43e487df042e025c734421784121d6410b9943072e01ec048880d129e1e446f18a70842f1e3c6f6880c80470e6cb2993ff0e6a4ff477d40219486290451e8a3b1382291200cc55109ee13ec04186750582006438486672a023964a8383cf0de200b4017970101fa08b4bed93fd312e3e940eb8d831f36089c41b40198aa2020c160818d09f619d41f885dd15960064116802102c2008c03780fd004a02c20b0c42505820eac7308160804705c4168402181060064426890110f61544212822d05822b2c33a85dd07e2063427b84fb02e2035485b8109004201e40df81d51bbe085c6d0893e8043010401182c51cc9006627b84fb209a00642a8808305822b2c33a85dd07e2063427d8171017642dc01081bf03ae07746ef98911202042420882178cea177496a839b01fa125406b83a52e6900862a8818d0cea177404182c1159642dc27d817100425994b7d82d11cc228da010c551031a19d42ee808305822b2c85b84110aa2063433a85dd01060b0456590b7017613ec07e80d70212008407440198aa2020c0c684f709f605c43c780192c8a07746c1821705a303f401584850e620682113c16b0ffa1f7c168418d89ee05c40418675044e21ec0c687092fd227420c6c083044e213443d97790aa208b433a8739031a4db4093418d909a24041608acb03192136302954a831b08b427b84fb2fde06349c9807f007e0a84cb786f1034201bca5843aba3023bd48b7917d109a45920c6c425045a0b0406a8e1d1cd23abc1608e51037e077c7d2818d0755394688780789c3b3944892487b8bfe6462113c4f702e2020c3ac8675044e1c24d33866710f61bb431f809d1aea5fac4adc2a120cd21eea809393079d089e04184f702e21d6433a93ff044e1cd4376863f306e52942c497eb03ba21ecca18d75072d2036b958a448f3b0b0470e913b1cfe0b2c4ad42c1901a0b043ce487b89f64ff43c789df2ef20c22406c131026644fa160c13f05823bc23cec2c11dc9089e0b8879d044e10c4246873103ba5fbc0d042278f3a077411381710eb22034ca187591aea5214092480d8f1e049cbf7952303411e7627b867527fe154427d808304120064c4889012ef23a94565887b00863abc4b9894105ce1e749fe8183106e20347d4487b8106154427b867527fe62444808ea509f65de443d8eafa7260ed243dc0d1159625cc17393fd106e3ea47cb887b14c13a966448ea5228604ec77a4ea58266497c09a8f64810715140414acb8cea2b2a745c8d5216d2b2eb8b8aca9cd7588c72f4e218c7e1bb42c782312c660ebc662c1fb142d0fc61f883d493a31d64c4483cf2a02) (ReplayFast.packedGroup 6 0x4bc39c43af875e42922b8d1dd231a15c48f6495b86b60d7c5c04793b46245120b0c1710dda0274832819512b5006600c8161001a14e450a47399d720514750416192be13e400c87590cea14e429f93932c8a10c4bd183a107ea00240b0893120f212542bc873882c314e400c93932f46257c29f812709f2151cbc48759146a28743c98160943b52cc00684db0b82171450e8020946b52944af47398e1235d439c4a339ed604bc8c24161868a05824afc95f024e0062517c12f0451257e1c580190a7e151c29c84f92f12003426d937d142a257ca7686750bba170425785c5143b6a04968495f89b617044af4a1591ae53324afc4af004663d2429c1b51ca6214c33c895e938304fc8a24973825e3c724afce4b22e1253e4af914a927f45c40978f5a92630fe42f281e11bf90d3609f81332151006600c853f0a72151c218950707ea003433a84f9076624fc83c82d90699243633c9016906f04c487248018202042c8354691921a4292170c2e121710eae09e813f1d950bf6322823285c304bc76e42d7a142417c33c9090857319e494242a39dbe39d2095c6df0ee9008e170851505c214445a140198a7e13e4095800d2ef614e400c8022828309749d440198a8e04ac006801902824512146c207217108a678e8f6b0cf23d6a110d0b919120eaa103d0eb028e40b2095c53f05720034095935d0cea235cbbf412b89ee13ec29c817105720034348812b2eb64ea412e8d83051a081a095c67509f2003415c854709ee147c29c82d7100237b43c982fd044a08a411082a320ca04ac1a64801801a0b623e8c6ed012d0b5e16c82d6869b2b2c88642b989f2003415c86e929da19d4006853909ee396483c8d7085731c3415c42d7948a28fc51c8a3d293e291a15cc4f709f6151c29c817109f2003434887d1001a0b6440082b905ae12341a642b9801a1bbc6f5803f02e21d6433a82b90de2396441b95010336388241bc6f11cb2003433a8d711fce41e4817857904610ae600682b89003441c51f8a390a1e291a3e8c00d0f2e4df42ff860f040e19d41188fe71ae112be51d8931147e28f42578a428f174afc904867925a1103e20790ae8ddf42e47cc814520591a46bb3959b210d103e09990f686ab413c8d542d9b5020b621a6cddb14dd0bf614e93ab06ed0b5e33a837906ee1bbc28082b50ad20b5a175c8d521650b6646a917e85af335469e85e08573566c1ba4207869a0dda0dad31f224d06360cd8d4e82c30584249848b0922382c367416182e21f4206ac2d92a11003600689c1057219b49de812681535fbc8878013824a27f45a3400d8f4227040068675100215444e082b90cda003433a854b09f605c405480fd012e1bc424a988d30ce4b541bc843106f60e5c3488def002627bca4640a9801a0ae44e084f90a9615443368675081e0ddc1cb80a9080e52d4a56988b086218741d08495091a4d7cb29931b06f605842d79637106e37bc06a894f311a52347428e5481ab035451a4161a6be1c2417e978c8153154400682b91382103c1bb839709f213dc2a5867501521ac435c86f10dda299cbb98def02c20dec85480d5082e118c2ee817f8b420c3a06aca45145e28cc1aa8a40815300342078377057227042a5817109f213ec27b85510cda1d6433a80d502fe06d43c5988d01525e840f394d72f560bac50e818d05cd02a601f8973040e1b341878a59037202a41504207807e05c425086cf05ae191c15e9301141202a410349738bca25cc0ed86cd061d06d615c89c12da9035615c89c10aa213e4207800d06ee0e5cb6a84fb09ee035401f8a15312e0bf40dc81b526360a840548078942b136c49c497382e2128436782d726be0af482440d581aa11745a6808d036a625a207c2b9138261a20bfc17109f613dc336875901aa11742308b4d011a2964bd480450c0a1864206840f0b9e3f0ccb7897302fd274681f81511f59270629c82b892bf04bc79e46138c26446c09d8ee0927329fc53c89ef33da29f20b0c3970cea41e4a808acb02c12036203864108691b0672786c11f05184e09781311e19081e10382bd336d02262058088826b192c3278a9a8047008c53a4019826a00648704135827204d2170cb1f0a262c5a15cc613057219d427c82e10a8a594c2a586670e12540c3788e59296616b41788836857319d427c855105c21bc400683f10a9615140b880970c261e4440086752c7a152c1608545084a6234c18832305660b9c0938161159620340cb8417037a3c3c88b82b88c2724e4170800d0f420ddc378854512be1afc1c58323277a184c10189de92bf0b842a581710e6124e6170800d0f420ddc378854b02e2025c49c894120b124e617083a1001224e24a8c133025e3d92011ca7f14fa29c4539802314dd20de16f933d2c4625ca113c227026620da49fd507076654021d5c12f1db50b863d084f90aa20b84006867509b60de42a584f70a8a05c41608431092a541c1d9809720f25404565802107563984c18812685c300342a2867510021514c46854b0aa200343d083790582151433a82e1127e295a4a7d1df22360524829493f86f229fc5388a73149a0ef4297827d23bd24c651d8467147123d60978ed2906f04bc78b4801b11a0a723e4c33f06ed1e7613e8a4c8f230acc99e478fae0e542418547398eb20274092471f94264cf2348ca6714ae))) (q (ReplayFast.packedGroup 6 0x52c8595067807a00dc7fe5059a0b242d2832c5d111953bf631b8efc81bb1c1c06e87449fcf0fdc52c4e199c3249d27d5cfe71f55416e874814b1f29416672d902920ab053c81050538e6e1cac36747278e4e1ccc08b97a6a09f4a0c0a3909e9fe73fcc840814522a141361f9845ca0930364715498591f6227447e88a70b7a261436699609e9b16f44c249d19e9a27448a740218c7e00826cbc64d1b2d40fe7dd904b028a444281cc6c92ade4d7a565c5af159540be04b813122fd4096358934697fb19c46e14a6597fa2994566835914d5406e038998a989b06ec1844ba7974e3132809c6f12c513f9e0a3814b1ef93866803814b22e52ea670c87fa95fb50dc5d48afc9fbf1b4caca4ba987062ea27e7c60704dd3f2e36a871a9f935a743494fc18c9a649c28549c78eaa271a7d7c64d32512daeaee95df16d53eb61de8a7f17020d84605495b9f5a256c5b8836718653eb65338a4d06ba29fa7d4c6b70d7e1d027d2cba517760d7c52b41f783ee00c27cec6e307593e6e200949732953e5e91082cd23493e2631c93b49f0b1814306869488bf198c22f94949eff3da409791828823104481f4f7b82821a522dcc5b91f593cae7bd90b4974f3cac1c08ba684833dfc12082451f113dfe7c8824321813dee0978ed89ecb0aec7b2830c9eef19847264f73823e4ff27b2c11f2e7a5cdc4fc89069ea31b24ab7934c9e9b3d340a381451fe13d3683f814b1efd0fe61fc86969df718dc77d445faf06117a7a4c03f008a1172797c1b900610a5614c837885270a4c14a807885330a5c14c80789e572bec1bf8ae69e1f2eec69f9403192d3c361c08c329e071d4437d94e528053bf6b2286929df7559434a48dfa7321d8c47393cb25ba237a00dc62d003513ce12284f2974f0e0c5d34c4d989a2d541be8bf29b07360c82248e983e217f212fc8e90ee10956a3f825484af097c12b85ac9deb18849f1425384a6097c30d4ef18d720c2a776d1c1048209147e54ee582aa055c7c24ee1a1d63e640a8902c9bd327f4c4f4d659bd235940a48fc89dbf101ca3f4b57b2fa2d5a051c0f701461fba486c90d20093b6e0e681d31c060ba48c44ecb825e3d42729ce531b1124c609e8f5a895f24c42574acb8b4e2b2a498c93133993b068e387dd1d771fa407a4eb9a4fe426c0a8901093d7285c186453b8a766542494c0c713d5098e366892883fb0f74131401783fa005a487c6f7121d3abe7bb98749d0b189c7424ea58a5264ea693c0c11a4d339e3128ce68b3700dc2cd4e918dfe60b2745c38927f51fde29487f69cff0404b3a4e7b8a72516207ac10101e939de38690589ceb073c7ef44638e7e118a735c0cb1e5d36b60f08dac94571ebc51547bd8e0a1ef2734c6512aa5399601c971c9cc31b9caa44e5f87025412131c0c704c515b6066856c9cbb192cd384e539b46053c6c849139f9e244c7b981471f390ae615c92729ca305347c94e219c42049a271c4e3063a0df461a4e418b7e38cc7204e4f807a00dc7fd4e4ba1ee11047c940a7848a02fc053943d050138863ad95729c3b04f47564e0b827a3a5a6fed2c32c7e482a308c61120ae68526f7c78b027a08a26f5c13d1ed1227e44f85749baf1bb4aac442388464aec7b1841f252d184682b82310c1e116a2e7c6c90b9e4d7a2b5c56b0ad2184430499d89b7b49c4c6391e68847108c7a4841d1ead108e2108423251d1c8639090a49b6f04240744d939502331653a852314e50d36662834d026242ca662c34d21c12356881813321690bae17588d5027a3b0a1d2c3a5025e04cc7aa4b4da70219fa522d0b322060524813495f92be42e251ad2bf21364b3c9569299087a3bf250ecddb036a2a0a4e0cd55024d254651a929e8ae3481c2b88f16926305340a48f84836b375cd359a6881bb1ae4187409782662702010c1950b1d006606080cd1fad003600c800d0eb206d401098450e1a03743ca8609012e1824b19849330b900860da8517001a00642ac811d308606d433a84f9001a0064a8a8931023a153421894a5148a4d7ca5684db04521e2c09e95150cea05b40108acb019e405c8508153325d24e628b85588fa32544841479bb50263d2360c6c1312512be822918302a63ec2110cfd72416055c8f441b5803200343e881b50e1a1e542578558836b00640069643001a00640da822102821e6c9d44221801a0064a8a84f9036a19d427b93ff1b2612443e884db198a049c11097132c9d08861108a1c90a7398485b41b5801a696c3e881b51b2613e400680192a2a136c33a88530b1a1464a5882e11271214e0068019036a35c409393e9299906d600680191b2606d43868795095f18242498096836b364c00680192a2a13e433a81b507f217942ee849109264facb7e41b5801a1f440da80192a2a2d3426d8853095d364e00680190fa21562517c0c5018e47f23e8c54d02e213e408e800d0032545433a816d3086033c2c682290f1604f400680192a2a2d341f884f9145e4b146c987d1159528be6eb8421150508fe11f9144836b28bc0da4da192161ba41ba490b92160dd26c9cf7121223d6c95292c31b6e40126c1c12f1d81347e31086231521331600c800d1aa92d1e6aa8374948329047484a458a9a5912520ce5d30da416a51ac44320012876257895f1bd128562338a7092bf40b40a4910a91eb23d485747399e06) (q (ReplayFast.packedGroup 6 0x4c7e0369319ab4239da8eec5b91e82052c0a88e1d13a1382e12285b98b7204cc7055179a1be4774854401f804e007c01281fb1435028e8bc80a2a2a73fd47199152a3bb051c80f505da0ba477288bc6972cba1a52775c6950d2e197c2f142d1a22e0b4409e8eeaa62f551c1fb849aa32b073c0e4919488bf6044203935f08bd4636389830ea2ef1ac48c6505da0ba494a2ebc5d72e0d410e37a96a30e39296652c9042a2bf042408691769f6304bc8a840a3a2be3ec482294fb0146459a860c37521814c4638286df28d94c3692984411fc527ae38989eaa60b48e409e8f2c9ecf3d9c09f9304a60f439409f9106a60b04f479c50c185aa430289dcf31025e44ea41bc83721714c0e11f9295826204ec77b50b1a52a42c297dc133241146e677691e9237209247eb52f7825e3d7a77dcefb25e3181ca2752d18cc65edc34a4efb8d2e18e477d97cb04614b1639e8f7282f705ecc6d52c18b42232a907c13d1e413c7e78f813d241d4aee09d8f6289e7073c27952b7a1b2550a8fdc6372253102c21a5115883e0a126a3d1fb0262351c8944f079e0e04bc88a50a3806e428a958c75b31e14a9eb0f8230a1470914a654ec59d8a428a740ce81193505fe0bf99c4940f134c0228a06a1b31ac435b84d49d93436409e8ec89ff70fa41ee92a692a33fec4a85293826643ca7fdc43d08823fea948c71731a54a369499291256e0f9c946472989021ca49e84a59825e3afa2c6ca590b42163294ac12f1da93b160978ec4a5270fa494950338212043494a4eb39d6640ca94ac10b22654a4e1f183eb25294a1e1ef83e5250d4a461f283ed252144f6949913ca4b33004606852718092daeaee8b6a9d6704bc75942cf859e4962949c12f1e650b5616a9292a26f1204cab98de9e5344dc0978f28a55b0fa450c4b6b96d62fea92cc1f90c8621ec426861aa0ef49642559076a39719548e58896a54b0db4b644eef827a3bba951c6670e12059294fd173025e3d72239c3dd08e54a76d3e8c80a533332461448e98ca223a294bc9e12ab94a4e5fd835f181541ce25384ad20e5227e30f889e9e5f3cbc6524fc188f63f02947c39d07ad4a2e631846718a549f68a08c7ca4f34c6493e52719e5204f491a452d8a5a149c2918cd28a5b33642968cf6a4bf1214aa85211a422493e293852318c1493674096891ca948de853813321b14896099912aa427484c89a812f1e4d484e09999a2a423653463149f986260c34b9b89f89a6b34d45c251fb9e3e04bc89451ef85d60cfc7a051ed8a3266228f5c5132dbe2e1a8efc02f07a54766d2599369e5f0d9460643c98e22633cbc583c91e5d475e36d8c08a2970aec8a551d5a28e141a8e8c6d32a1d473e1b28c02a2fb0eec8be4e8b8e223a2a8e6c65523970eec43a940d0896647c9b251c185221994cca4b87abaa56fcad18b8697331b8c27c85170fca0ecc5cc51bdab7e553c60c408b81161eca85bc6e3216d46ee36991b798421b6c69751b3818e613a40ec1ed30fa20749e5930b11d546be14e935b1e2d19de31281ed224a14441ff808f0ced46ae1ff8d6306b614228d3c20b176d467e13e8bae8417082c5dc421b8c4a09f40f5821aa33318d43d68770a0d316f4834499d86ae2672781c5611e05448e36f9122933b1be44ce478183e20dfc3c045098d3a14227b3cf67027649828c8cf47027a49fa8c7d64508624d7ca56518d8d7e127a8c4c5130a2a314a8a5d1692296569a8c2c70733c527561dd847b0a222754633517da6ca17e612495748a131aa435186ab0bf214220cac7e52a1a065421b5171a2da320a8b7c52d22db66e49b595bea2cb4ccc1ea515d8f7223c4adf506fa49e4934254906ea28f4c24c9549d5912e2754a06824926c944e628988de97431484d244a9991f21edc5d0499d88f6148489c9a48886f191421b42c7913a1b5c30f85bd058e2a62470d4e9115a4da4a0684df09ba1edc46488e125f219f433d98af019a267279dc165112d251e4a398a48d5b144c2fd85ef0a0d18f631e91468bf71d8447393cb0a26141c28285fb0d5a3cea8adc66930a145662fc850aa2af10049b1999aa29f1b6c4f843ad89060eb28a3c3b3228d452e07795d6a28f1bb4c135143b09a0c4a8a0c5bd0db944fe92d907b0952498a0b2c62302c944e615486d70bf31d542fc512588f6618a891c90b0255448645e87610c5e2dea88fc7030dc25a620ccc199214d4476369955ea237113c96b511785a24582876d0ed05c1444e0ff9938a2231994877c2911c9943b6175876d072d33262888cc8a1af0db43bc480d8a3a20326a4cd49242143360e6874c856f0dd41bb82b703260b92817cf57025e45b26bdcef31af5025e04b902f24c13bce09d81311de5430641b91449f9b00dc7e650bd85765b9a85bc2a12d9d3c6678c813d24094296302860d0d1d42864ca93de9db76994c774e759cea3b6c8cc81c923a10ae615c91e89caf675c9af8e56a03342ac0aa9018a13b260c4f5509b838a073c8dc50998dc65b3c848c2bb212129661f9976f14b13b6e0e88edaa12328441a8508fb3264efa846cc891916687c64d508b83be0c22844c3952f09421e5878b03160a2bfcd268aec8e3f2624c44871ea107159cd1545d79b8607d4b0c45d58bae175403c504d82ee6a6a4a9c953209a5f0283cc6050c1a1a4a4a9c66308c25f042e88952a0d7) (ReplayFast.packedGroup 6 0x1fc36087390cf2290400481e3024e1afc3628479064e3cbc5078eaf11ce0cfc1bc93cb04c60e6c12d88f70cd217820ccc85311ea396c33c841703c61a42035c6210f4a1d2c24284830d7e1b3436284790dc6278c39d90330332049cb09931d00fe139403595ff06920d4c50788ef11ce22949e5846d1a7e5f0c22e85e1965e1414643446d81765fbc2d78715258211744c98b2f18be19f433d8f2920ce11b4a24406b81fa01d4bf7953d060635ec035845d165d139639d87232dce1174a9e8b2f1af5066639d87a50e96121436686c50dc6278c0cc84e501fa191c03a8073072e17844e5c4e31b29139639d8f2b072e396c59782b707221c8c4e541998e96121435f86cd0d8a1b8c4f1909109ca03f4adb95b9084a0662194c009090a1afc36284790dc61434cf1855b0e824a543e3851f0b5e184c1948b5b16862c7c418862318ce2cb444b88a531450ca63108a0f11de239c45293cb0651184e17081272b8e4c0c19f85c086530ca441886132842319c5894613962e628c5924329968a319c590431d8e961b8c4f1850d13d6156c194831d0c9a3214c948c78863b00243a586c50ab61b8c4f187272d0a121407e807300ea1dec58c8613024e191c1cb85e1063a3652323c74b2d0a1b8c4f1848501fa01cc03a8391072e17862418375056e0ddc150953702ce5fd42f046138d9a284467d861316660d22309d7ef00e60e24a9e95b9297e35ec32386130a5669f267dca0b16670d4c50788e727964b74c0599db18e12c66366847911ba28447ce834906a62c6246ec77b268e283c47393cb25ba237459948d98a5633ea194c64d0dc6278c46c8fb120aa5a1437283291e92049c16a8375082e45e27a4c0092d0a0ca4372928d1c921afc36686c50dc6278c38a8a11209a5fbc98e97b9073e01fc39c80bb0d823d1433c84e71482222c80c834904c60de41cd825b2286168c33480931e9257046cd904b02a23eea80cc4830d7e0bc480c83892fa2064282ac6bf0d9a1b1437189e30e761c8cb7384e520334c74a9e807f1af611747a448d98dc6278c28688d92d0a1b9480c812720470dd41cb501980120ca435f86cd0d8a1434811904d2fde4c741cf807f0e721b0433c8a4120320d4c19f8379141e098c1cd88e704b64f2c8a1980b0cd24a2a826c4172121408e23c8d531633283c47393cb25ba2c64599cb1530c62cc258cc77b11bb36d4ce348d98c9a1dec35f86cd0d8a1b8c4f185af0e761c8cb73830f06f6069c46e9023024e0e448b482671aca2ccc58c88d91679408e36696e70d7e1b1437189e31f3a139498e953d00fe52fc80ccd7b1d5e3f0629891ce9f3b0dec3bd8f9d2a7a3e866da8d7a9f3b19343bd8a0b06a6283c47392dd1b6a1e124f5c74b0d7e1b1437189e30a82678c3a089eb0c9a121428695811f423e747d882e12b8e4c0c4f485c09f632d0c59c8cc9163d3e8609390c09f3b0024310851f0c9a121494a8a0f11ce4b743c299c706f64264ae393cd0b822cc27bec64b32593d167a2814db0ee05340a48f7c9e8b424c8ba4e158e5e2a0252cce151af51c867a28a5902aa051c8c044179aca382420b87209f0f0d7c6174f498a6651ea762d19f16ed3a5e8548149203d3a36adf8b1c9cb7416480c8e5b20a938560a781571c29399637a9a069c2b3a5c7d04bd1b256671c5e8488d8dea1bf459b4839907222340a781571f0d223682d90b4907320e4855814d1f2120e682d91508e5f28dc1c08a668e471c8c39d872f1071066647a90b107d2156c39d819920661c8c397871509ca0c0c762803b038a1f0a272c19921623cac8198715061e35940ed8e1509ca129c254902310730fcc0bf948a89cb23d41f484e5111a20e434881cf064137a600497a49b5f0024b674d9b9f623d0a6a9cb0f06ca2bb26a6c37f14cd27ae00487370f8d260e4c189ea8e5313a43944cd58a463f0233bc35b0ced2e663228b988f03196c3c049dba5ae45924e5cf491bd1266628b99ce90030c54400495d89063e72131c6bf04c524463d59310843f087c82648778a1e4de49f0869b07fe1a94c8185028d7b02644884571845a15c2304c4a91cc9180616a8a7888d71d6c23544b38a4212ca2b5c6ff304915a61f9895c8acf0f7c4e5452d8c5e266223bc13d10ed08be0e58dae82e30e046cd4009801205c20d8c41d08ed00260d8822f0a9600246a6854d0c12180434780091aa65cfa117c1b10a9600242b485670c121804b2d85dd19aa1af44ed822f0a7e13a4746856b0a594d1e0318a36a68b29d453c8a3714e6224c5384905870628da004c0090742241240ec35b103911ce0608472a6872ef45d78bb129ea2ed274bc13b1d2d3f26093961326913716ab78fc89aa737140978d52a68331fc6318c711902130c641533185664b649988308a677198488b45d5ad52445a090cd3d02420b942ea819e88e710fc23944cd9f0a63ba228c4510cc65e0c34a44c5899a13142804f09a23204bc784533986ee1f64b818d1506111a0e34199f0a66b43ec1f49100a6631c44c5a82e4a65b18cc9a05287ac621a5a18dc3e9250d0a260e7828928720c6a84dc2a109393bee77d865f1c99380684d8e00a65342e40a58f989f173e2c585464790f608b4426936d034110b62168646a03b40740a390a68edf1dbc9db5143a2860c3283cd079130e08c2993c08702494c8618497030379)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cda309c61305c1163e2c7982706f2601a2c7c0090dda18cc2c7875b2bee065c50d8a11093d184e30983792605184e00a855b0a7a1d6cbf79393121e198c28295f72b8e418446d89b1161e57dcae3853d0cc6147c2868ca50c264dbc4f9c9d71909184eafb939313e63a2c1e980750c2527cec3d861381fa184a4ebc8c10f7223fc5dd8383137a563c37a8d089363236c7e483530a3e14344eb8853170e239c9e5938d1609214e4298b4491b75fbca9e89b10d2e68cc46d49b1afde6a6c4d849d7856a5fbc4eb869734660b94d2b861293af0024ae382b50de25fbc3ad9a9b136217043e382e483cf239c9e581e693871d9c4f386d31a4926c6a9e88da9183141c46083ff197126a66608d0f1836298c5ca490f8012198c31996a92ee21bb4c1384512f8657dc8304505aeba1412459d5f702491a963d786e312ce5fbc9c9874b0d7e12141cf89632b8e5f0cc774505802a141409389f32045141600480150f5e156c29e86630dc6259cac087072d9e258ccf18483090a176419583d314a20de4c038a0b216e01fc830447fa8062cf2127c24f02e767b42538a4880d72a4ca948a84803b1b4ca8788ed113a23bc452862133da26a472e986b315e00ec0e1846f13ad005600a8c9d002a32040358015003a2c2c64d956302e6278c376847f1166316464d86d334a634ac47786a5281a1412459c52918d114164f186ed0902637c1db83cd1926423432b988d176d11fe62c9541191505ce0b9852518e905ce63a949f18b1007603580150f62558c2ad401580d6005453f8a75003a29f451b8a6f0a1a1b4ca8788ef281a11fc282848131be0edc524824f02e51416369950f11ce4f2ccfa8a7288ff143428f8172803b1ec400e855a82e71b4ca8788e7279628ea00ec50d0a3e0074369950f11ce4f2c96e992b14762a4a00eca8f10ee2b4a00ac06b003a321400e8b0f1362141400e850d138631741ff8a5d157a1294240870b31be0edc24f86f10dda302c647988d1776005464b824f079a199c2838f3b18d9005632885bd0abe0ffc31187530b221bdc7be890f0bba22b4459928d22be4e5c970817309c2618c0f9888708fe005255ec62318f214946e48897311a2eec3288abd192e199c9de81271866367c0f88ce2957b1944452940d0c4615842db8ce130d608ec6714a5d87fe143428f85410a72141c636889708ce21d462588d7177526c6282801d0a1a1ec42ad851f0d23317465283ff23a91416650801d803a14145828c830d221434369950f11de2294a06862118a626c424098df076e29244f18c7f0dda0f34cf298a318c526c628686d32a1e239c985870d311a2ec45148c2930ce0e2c15d84a32ca6069c4d48c7e8d231434369950f11de147c29c853718c6314c94583fd25464d02282c50d0f62156c28f8c830da6543c47392dd08fb64ac643401d8a1a26c4369950f11de503434885410f6211f400e848131be0edc52489e30de2354c57f86d3049e27c200ec47d0da6543c47393cb11de503452e8b1533362c4c23d801d0a0a0feccee83b71492093a52ec47d07fe1b4ca8788e7279628fe00e8b0288fb1b4ca8788e7279623bca068e1708fa1204c6f83b7147e292462783cd18ad292637b8f7c947f637c1db86d32a1e239c9e588ef281a0ffcc3185070d4a3df4127447d8da6543c47393cb1b923144369950f11ce4f2c1ff98630a0e1a9423e824f0da6543c476889d11de5034cf68e5d1efa62bc089883a8d231b4ca8788e725ba4f2c310855b0a3e64ac51f85390a6e292451d86909493372470b850707fe329a51fc51f141e2c8451dc3ff0a0d283e28f8dc91c2e141c1ff8cb10a6a32ea4d8c50d141e15043d88b0d1362278c36886f12a1e239c9858a3b024e0b541ba90e32152053c6048a3da67e30c251dd50f11ce4f2c70b838b2f3a31aa4d8cc5b1362149463b4a0f8ab6147c62d89b187fe550428387b911e2283c4d8836718123234a9b8b7e8e53036c39449eb8d72278a4eed0ad215e107c76142a7854e19ea4ebc1132559264e2958ef491eb2d6c3268fb091bb049c87d8cc308ce337a429cb591642527c59d4691963a2c5458986d333f101ae03586908e4f0ffc291949d29e61b6432d8653157a2974b2f8ac48d2329ec2868691193a1c8e6408b0b0a56602c9e187b92806562c34fc8f12a4e324c5db965f191504a61c081288d23558c2ad87a5193d19f62958b0a8c8f4e6c43b8a828bc3237434f86a51b6a5b92272ccc915fd0ca62338d98851b3ab481d841f206d079e5888c7b190e67d462f406b8dc6278c03581e70f4a0a3418e8a8114ea29bc43b8a7e863b0c74557852515710c76295853115490a3651f8a39148e28f4524852310ed079e00486e313c601ac2ad874b0d7e1d0436299e30f8e121438a855b0a3e16bc194846d2fde049c72481e708f20a3418e8a8088db392487d91011b0a221c3ef91c72059105e9d58a56851b147c286877b0c9a14f414695c713ae1e1447c93970a0a29d2146d0fb0dde0a34880933508aa0bc47048d851f6e252486994310f861ffc0e1816b22310ca668f8a3f1472291c51e947310ee225c52488a51062628c51d4255a75200240688254863b0e2c4ee826283332d1459091d915e501ae3a5831d06521e9465280090e960c7419485410f4a2c4436286e313c6143403596850e4e0664bf7931d073e) (ReplayFast.packedGroup 6 0xef431c81f91c9a286c98781dd2bee06821dec353077a57dc15a8a7d1fbe0dec7e4834a8b1f198c3ad86ed11b61ab4505849e8b0f14f428f84190c661bb446d858e8a0b2a3c55a94731555106ebae841b0dc6259c2c3851f0a0a2b546908a91156e2b045648aad14da11ec1ff86290ca6140c44b87b932ce1f1452f911114a9141620d86e312ce161c28f8a89083229dc4ad8e070db24444ac0860114ae1bec6a6956c88d7686447e441baeba29fc2c3851f0a7a10641a995810d4a11ac1de4419883629d45398a6f083229da20dca9315722b0c20d8aae829b290c5538ab133ea2a2a0a1c0090286053428293472dda354a282c14d0286141400a873906a614346528c851942317437a852b07fe141c3dc88ff2b1e2eeca95837b1e1a27aca674739890214341af873911d622cc32b8c28916700242868a3b06ca1d6c52887b524b222cc6024a5180121d6c1a986630e5211ac3da8fac94771bd4369851f0a6a22cc6318c5314a26452475c0091e5e5ae4703473980120d941af8c312dda30220a1c143029a141400a88eb0e71283e1db871309a123ae24094750a1a2c3c57f8b0d160a44e431695a307fe1b4c58088ef11da198c29a83cd281a22743948b090ac2194c9d888b706f607a44758af5047a358c3898ae115b25b5c148996a91d727ac1a8473982862c422fac6330d25050e0a180150a0a053439c850d0bea1fd66428ca118ba14acbfb83ff0dea141c619952b0f720e0c47f8f0e8beb17d46298c5b0caf14ac45945f5890218b4ad188e727964b74c058c830dea1b4cc9099151762318c33883cd0e5231fc3298e5f2b6e30a20a1cc870a0a050c6528c6f18be328c29489fe8287143400a8505029a1ce40a186630e52329424083cd0cc618e462f8ca31932568c36987130dee23bc47688e727a21344a06889d27964c2c07c83b707860a6434985af2dae195c2fa8bbd11d656dc61a414382863292394c7290025050e5c388e72796321c70b8c6f170e23c43fa86630285233606382848287317c5c18713011e4f440a180fb0026278c6ac88cc8e73143428f85410a6a1ce45078af92222321465086f51476385c3dc88ff2b1e2eea57ccc85001231b470b889b0f72503c47f949919421bd4ac78c3317761d6c97687b506f1283657c88b3227228346564a0f941e2be68b88c62941f22cc89c8c6a91671bd436992e530151ce639c8ca51166321c4e1d15d141d22ce28f8d1b1996283c31687b913e223c48db953713851ce665287390da622cc316876711ce4f2c5078c8694a34dac4584a3b99ba32bc5e583ff2ae2563a506ccdb141a453ca9b8c10941b336c67286d913e122ce6618b891bca283a39cc51f1a3634bc66589f10da2278a390cb01161e2c0c8b78b0c8c272b641b38b0e8b872ddc1b38c7883df2ef4d028c348327070c0e49186829b07bc4eb80150a0a184c2a088b303de0534286819306a611ac2e1934688d718e40fc846a8b87381c51d88d88327005428286130a8222cc0f7814d0a1a064c6da41e796762d6c5ac8b45164211ec3698d2a8327079c00486390de257dc24f86c50d9a120c00f8031301e064c17282f705e2396a0f3ca8503ce0a3668585251a3905364eb8009024e07e44fa97ef0c72007c50d931d01b6127c376814d1b69066659d8b5b168a11ec0cc414d8012049c0fc89f51f12198c21d97ef0012392431c867520f20a443469727251a053405d86c10e7211d443c943109c2139c2988525095234446618a0d051a170cafd41ef9166005430985410e423cac0048639024e4e4c25f932f0d021a14b89812703f25fbc6bd82312a7a0d041b4903d03de414403984a329ee0c22390c0151166184c2a0872114a126c647c87b70f7646f20f3d1bb03ce1d8a390c66300261214afb80db093e421c00480051c92198c31c8127265e07e44fa97ef087619d46bd902f20f254f411282910d1a5c9c390928d0176433481f48b3916626a61bb8127072d22ce00a86130a82141428689a9136222cc1a9839691672af44594af39672148c5a14abd9b6a2a16295853118e122ce4598d0b1a3a14945ad4a518a823caa4d8c0150a0a184c2a08f2b13531d6c28689a91362275e9088b2e9363294428689b1024a3bcc4eb4a639b1a32924ebc00928ea243c5318d750d162a144eb8b2d1672672c5a149d780fe35eca9e808513ae33744bc8bdc950b2e1c47393cb25ba4e345428b25270e2cc2542d58b1af654f40428bc5270e2f3a531c6490cca197c52e8fb11a02275c3bf8cc119ba343c5ca8bdd1b0e23f252ecb8711ce4f2c96e938d088e1dfa528c6330d5a1a04a5d49a9afde1d6c33186ad002657dc4d8837903463eb44878a51135223642918b3894a32e1c47393cb1b6a602c2988cb319e62e2c5318c1480275fbc00949b1abee0de46bd490f994a22ce0f38b868d5b0024bf786330dda609c6ba88b28c27141400a850d0ab6147c29e86630c2643bc487812713621ab49a38e0713e628ee1af8c27185254a461846ad8a3e14344e58853161e1ab4582485390a62d6a4e5c391139526c6a9b9022921f002429e86631c9a0a5c31c875b03f24cbc22888db05c2147cbf793272bee036c0d082352a7a170484348db801218e43ad801f0dda0084150849e8c27184c0938377106d1ab644688db0da654a497286ad15f1236e5a48b1d0836)) (q (ReplayFast.packedGroup 6 0x24fc9818fb70686388445d81990d2e3b6c5198f7131f2571c23a8f0901b621e401d81c71c921f020ccc009127e3edc981843b0cea27d46d696310fb2114450d87c70146035c078ce491b063b2c07883dd0a0e1fba0c9c0090c2627d428f8daf26060d041bc8e210de60664b74819314662d5c5c388e727964b745a8938d27c22cfa0ccc61310a637340c98a3316ae297432686531695064e69e92e6828723d40cc89b127c1004e0a1847d0ab61ebc00a8013024e23644e581f50522064c33290711ea2272c14881f50c7208c48b497ca832718e433190710326422411841938cc641c431c845b081a064a009c015092e123c23e801300123cacae980f3957a321c2928c7a8027005424b848f08fa050c286939301e618e40fc80130cca0a448388193af0a08c2009c0090286143400a847d091e125c07986392726156c00984bf299a4cbc34086851ea20a8cae980090c724e4c25f932f0cbe1924a66875b092e123c33a850d13ae419c0c997a526860be46cd8c7b190e31bc62f89d51931064ea6682091c923d143608a4107da0744a0c4013801207e43ad855b0f5e198c7c48013013a198c38888bb103e41b483897cb20ad03ce00495d300124e4c2ad87af074203cc25f819327aa1a2c31983b500e252c4d4341938012533497e86f3032606aa17cc36f1b3506aea66812106a6243c90885aa832754f418282f51af63abc4c4828d1f822cba090ca591af903ce00497ef0eb6156c3d783a10cc6004c070809d01b61bcc0c981ff084a18142d2935f103e0e2497680ab06f206ac34980f305f204820d5c37906a61a3412c8309062a0b6c711890f0b560a34295853119e633e467a8b8d035516ae2f987f48b4b181433193931b8a1a342e185a5089e09642d545a58cc6207c2d282748b8754f40c18d7b1d5e0a341b385c30a622e0a212c0090cc6116c30d868b2071064e331801301b6392407080d7004a5fbc2ad87af11e218141fd86190e2222ec40f906d29c21a4c212819311963eb41bc973d1e0e44ec89e8eb31af6351c0e283e909522f0a0c9c7111c925fbc38f834906a64ce416d984d129226bc0c9836f87064d0a0c9c425129e366c8a6836f0a62064c95649af994a321c8f5847b18f523c6331845b08c241b481c471faa7a0bd438f447d88fa23c246cc377072d11f60048143002a123c24b847d0d22574c24b848f0a82147c2868ca511b244444f948d9801214f497e88d905c2147c1d093932d3a38b430e8c851182225c4358b811bee317246cc0090eb6147c31997710b0211444f995b71d064bb417c87d88d2300241de80148a0f218423a447d8012005424b848f2ba6005424b848f0a82050c2868daf05c24a5400493932fde141c29e86630eb6147c1d0847d0be618e40fc8e2d08a2186c50d978501b66244a9e85c088fb1a6c37a86fd08f917ce2f986570d2231da2f9cc5319062de431686d3170e5b9404788ef0be66162348d5291b92316c5bf88970c5a023ccd0450780121d6c6438ca313860d4c7978a632ff65eac4c4447d996e27c467c414382860054286847d18ba32146528c330a560ffcac6850688fb0024348847c851b23641464691aac6147c286842b19421a4464245cd801214d4382946f04da1f1c2e684d688fb156c1de87b083df345c2928d06828726bc2ad87b1135e050c00a850d091e125c0f78c81193e30bc7c397f683df18840f789930c9a30a41af8e5f0d361a84b8841ef8012049c1d08c8718be381c61a99b52b4611f463788e70a4a4f2c9858c7b03de251c2c9837b072a059c7298a1e935f050c478c12711d71504170414382860052458d403176e34fc6494143891e125c0a18daf34fd11f61ff862d0a0e225c3dc886b11e256cc09d95a28287050c2158c532ac6188428f850d1162239c96e847d190522c6a7895272b4622c41b386d3172634345128c18885700241dec497091e5b3a0a1d5630a82147c2868ef518be18841d0850d07fe21dc28388970f7221ac478842b326e023c6068b8306d24c0a00ac3bd14fe0ef453783bd0286005447587a70ab6147cb538a7d14ea527c53948eb8f4e156c29c96a70dc637844b385af26891ca60a590628d4b3a1c63c43bd828600543d396bd024e0b820a1c143077a29fa2c7c6530b665b5a1dec58f002a0ef42ad87af02861a94394872f14fa29bc286862d0f8a3f7a46dca75273a29c2394c9eb0a1a29f43e2872891672a1c2958a388f8b28dc39cc52b14e91ca653786d30dea18b4a538fdf11da239c1bd8905113a4b7452b99b928061994adb981b0e522a6a352c1431501163e0a18a7f002a0ef42ad87af02861434540858794fa29d4a948a7288372a0466286a4829b2a0453e86d300d6529c47393cb25ba3314cdc858f0da618b4a538fdf11ce241496e8a571346500c0a643bd8286005428685410836161c29a83bd14fd1ab6bf189ae877b147c1de86290c0318043978fdf0c5a29ba314ce0715a62a4c4ff8ab8877b2a0430083bd2222295c4828fdf35062a221dec629077a45b45384587828629fc28680150286150420d851f0b0e1a96352872f14fa3f7c316806a8d4b381c5698a9315724474557406b80d62a1a314c62f0c5a293a300ca8f156a4e7454f458f952e2a54a4f8a828b0f00243ad850d002a050c2a0841b0a3e14f43318a810b0e0d4cc03858f1512) (q (ReplayFast.packedGroup 6 0x13ec28b8493091613dc20d84970de627640a681210e42354c0cc88e725ba4c0c3b782950d2a017432489d70efe214a390c9af0a2e106c286814d260626bc29f851709ee106c3ae84fb09162764090850d092205341a983790ede0a5402e89d7141a46ec64389f118bd0486286814d0926122c24b871102424c0c15d875b0eba0d4c1b489b713ae1c844294121892e1c4415d875b13c21e4417a97fb269226dca92812093c3125c38882bb0eb60da44db89d71efd26de33184c5136e0344766829a93b31d6c332911125da0a4c4db83788837145c4d7850d024e0b843ae841a936f26dc34b49d58a7e253a0c6c66308c101ae3ae8d9300d606324dbc2b31b9a34f488b43218642257a0f7c9b703dd006e5778ae715f6006c58d49c3936e270c59a49cb8a4a14bc66c49c38a62148c59f49b78a5614c467b49b1a50645540a49084935f13e44a744c58cc63dba139c4c504e526a69278b2e87df18e41f7455b8f4e156a1e3c9fd078e00c24c6d32328d518c6311863116f9156e29c855a929f14640094949ab1e07ac971493fa5da2eda487d8070c8607e4ae7823513b223d60ee9a0291e307c4ac186ab19c523ae837907320ed236624098de918314948854321a9c212ba145c1cf05160c82262c5310a663182004c0090989007e004801e8d070024341445f8012117a45dc00931b922ce00492b0911b002485b48798012414a3fac0091f111fbe00490128f8f0024b7b47c580126972129c00904a51ed600497a6873700241cd473180123f0a111c00904451c9e0048dca82d300240b44723801236a238fc0090f8d1b3e00487b488b3002422c46c1801226da356c00933dd1a46004961a8c8f00244f2462980125b0a30dc0092f9918160048a1a8c0300246ba45fb801263da2f9c0092c81178600497f88b870024a4745ab80125eca280c0090a010276004809c84c3002413045a580125eaa2c3c0092369133e00484ce8a0f0024ac94505801259f225ac0092e11125e00492fc88ff0024398447d801258ca236c0092ba5114600495ea8857002498044258012516a20cc009269d0fde00484b487df002499743cd8012186a1dec0090d9d0dbe501918486570024b6240138a2e004a194c3bb1d490be607d8a0683eb14ac32b81f52ac24f0cd048bb91a7e30c20fac52b0cae4f0ca018c9483cf0d7c61440f186be17ea051c6571326326a00ac9e12aa9004e00480f10eb200542478497002614dc38580a32f4a4f42009c01303ce29fc5398a75146e1494537949f14f9079e00480f116de1d6400a84970f4a156c3e381e700261e94093871508d9079e00a8497091e03c40d5c0092db103c60098015091e06ac07881e703ea2a0453f850d14fa1cbc36982f9150e18b47ef93b11afe0f3455842f98da61cbc17c8d7f116614ac1e6862d2762290a17cc6f52aa907d6286851f0a6a07d43008ab715a229b45508a470dea1ab20fac51f0c522b520f3c0f100261434540858714fd03c60d58015092e123c00981f501e2226454084a5024e1cbc3e2800921d20c0cbd282f31be6389c6e08e7d1ce640cc01d81c501964ab2078c5410a6a03c40b782f903ce2a4455083291599079e2a0816f03ce2a1c5598a970653119c73c41e78a3e14340f38a8d1a3e191a17cc12715262a8c1948ace83eb004c53f80131502143417c855b0f5e364c5378a7510ee07d217cc009002a004c24b81ab091e147c2a082f902de1c1cac092ef0e8a258ca3c86cf06ea589c19583f70832256c14c8d7685f31504540958114ea079c5348a232fee28e20f3c51f10ee29ea035ce6503ce01ac47c93e083eb1c9c55441e79566326c5669529155106ae0048015092e123c009850d0856574c0048d93031a06ac47c940325fa1c4453c41ab831a4e5c03588c1156d01ae3db93970a0a01ac36994a683270fa42739441238d06365578ad515262ae4a4f8ad28287181c307868e8147594cbce91368027002400a848f0026028c09387312045028e0048015092e123cb6c80138286028c00980150a1a123c0c68b0f1352156c3d88063033223bca06819316221c4c26893d1076e0fbc36480f905323d44ab7866320e216bc3e98b088327018c0cc88e72796079c0fa8b1d1682449459b418d802a125c24781430146004c286818d0326354c004855b0f6206ac5ad82f92ba63ec217cc0090c72192432d86590ca64cbc5748b2d169e10341488dc4835700240c995d3162207d40d542a38cca65d20facb032a522c120d5cb1d15e22d044c68b368333568c746419380120ad4a9183690a020bd499e418d802a125c24780a30026063400483792ba63e820c6c015092e123c0a180130a1a0024ae986130eb606346e681931f62194c5a74193970e239c9e592dd1b6a4e3423f418d96422d6c5a28b3b07fe11ec8f54143802a028c2ad87af00261434348812711b2050c2c986c9031a408a0a1cb11028623d45a9414380c61c8c310864d0bc103c62a0848f092e173429e40a391d600242a08013002a123c24b81270326050cae980090c7219d40fc97ef13ea14f421d8f8908a2286c22680bb01ae036c49f80f10145050e0048127092e123c2a081992ba6049c28f8853111a147c2869303252a0da40a19562833300241de8126832700240938015092e123c2a080130a1a064cae980090cea4e4cbf7853d0876) (ReplayFast.packedGroup 6 0x3640808e111e3a28bcae5867109da47c48fe803908aa0e54227920b04221b24a508dc3011a153409392030d8212a49569287085a160c90681cd2325023651791fd2412154ccae813d023a023407481bf0b9e1f8c9f983eb2419084678e85172412657409e82111b2513b606c810123fa270c4f28f1d145e11dc90485430a9a482c276920293cb10ecae58fd70882482c2a1920913c33c744ecc13d2c2a37fa4e1c41f1e391ff689392fb012a28da3cbc35914cd02564b98094850f00bcb0f4095850e417c3fe80948973115425c9506850f057414380410f2d1ff606591fc850f270c8f489d921a6036cb3b83031e3a030c70091d31e3a25cc8fa803d021205aca1f87fd050e0f841ed9193241a014c8f849d993860bcc8f449c3829e434cbc4920a803f18e400f44ed89520a1226ac0f90e2613b426a483d907a3e024dbc1eb04fa39a22e6c589067e41d22c9cc510a4a2c82177c2ef09a90dbe5cd84f100c21ebc0b786e309025d7436485cd0b25018603087af19fa26dc28b806112c617643d796f51f0a034c1b740619386017e030805f02d9270e3d784f9298926de27c8013802615724b1c70712c526a653f899386b2298249cc4eb33a923ce338866b2699237629b855691a313c40064557929e155a034c53700d12306a2f87b4917f150c29f8012917311e423f48539a2a353a2f5c6ff0bd520fe31198a290172104acb8b7a87931d6c3674045b19e01141e448018f8a25a44484797929e15723bec6d30dea5f9a3bac6f51e9a3fe2357c94f0aa917e638286e309020ef22f5c3bb0ac21d5423d840111a25e4c35788710bf217aa3b7c5b711251d762af85bd11711cc63ab86ce8e431db42a580128cdb18bc3b041ef938607bc5aa4649985630c448e8c3489631924374851909621dd4336836b0ee2190cb8294a12d5613dc27d84f909d21e6c2a3984302da1c8403780b92e7a033c80d8ddb034a1cb473a83b50d924c140169393036a3dc4b7090fb1ae220043a647218c921ba428c84b10eea19b41b587710c865c14a5096ab09f613e4274879b0a8e610c0b6806f019e406c0d297b70e42275c0068cbd163614a465547219bfa46c45c2466d8c9213a409385190dd212c43b886432e0a5284b5584fb09f219b439082d90a8e610c0b680cf20365edc3b7875d0e611dbe0068dfd13522372398ccb5197a230458d47218e621c845c2800d17111cc65c8800d172d19b632485190dd212c43b886432e0a5284b5584f909b619b45ba87210e622e42390c1271a8519b632481270dd21464258877506a65c14a5096ab09f2136c3ae8c5315fe1dec390866d18711c863bd97f70e411d760478edc8e632b745b98b9316f60e04479472195ee30dc61e8c3b0a56578a336d7f7220e144466346498a321ba425887710c8617fc3ba97052d5613a4324800d15662aa45468a5306a619b4ace8a6a8cdb11ec0f6870d0f2e1e541bd851f1be112c625887a10c935aac28c84f909d2136c53a8a7b14fa2a045398d9319aa578c1fd83ff14ee52d453744b18f4215442a2851909d20d76137917a842314e4454918e8147145c9e982112e0a657452b835d0a3e14e420389012dea10c41d080a309623d9cac08378814719240518bba8963084452b835d0a8e145c3cd435d8a2e65742a9893909f659e42d842118a2e084429a84e932f60a54c4596792f6d0a5608a92b6842308443d396ab27a62ec45de8bb3052a2eea108c21117764f4c67e91a68423084441893d317622ef45d98295852a2eba108c75d06ba4f4c28b84070f6214e4cee84b100662ec41088ae10a4a2eba108c29d0eba1ec429c866d26be1c24b299a2504224ef45ae42118eba5a54108464997ae2f645ef891d17b5028e28980a317d22fcc5fb85bd0e85028e28980a30c922b5a379c513132519261b385130f76028c5e88ae68b634f4c28b840710161184bdb93330c16183c398985c852b0a5452b441b93ea369a1aed3d30a2e101c21d835d083607b42d886f317ce2f745f88649328a20c429c8bf533ba0edc21883a12d12228443f930b14924b7cc558bec8de716c420d820906625c14b6487a106a60a741c886f315d64d6c271812721951bce57097f7176119261988bdd15d22fc45fc864d15fa6514a4c88470efa1bec5e945b186ba5aac5dd441b86ba145c2038901101a2d9a1aec35d27a6145c203841b17d216c44808b688b632bac19884e3117d106e20d838115c1106e20d85b10a562b822d8c83f1462106c3ae83311f4a5fda1aec41b27a6145c203866d106214e422d83b7120210c4b7a83a10c920d745f198a9117d0d760f6835d0de62f9474288bf0b620decb298bea8de71b4c89088ef11ce229ca06930b2d1229245f098ab25bd19265b18b7b16ca16f43a185131495106e28b84070c92106c1ae890116c119265ef8ae527a62f5c36c86270c922f6420385172de919263268e5f14b5106e9e98bd70a2e101c4188bdb08625bd41d0900317b10a5636c8d5a83ef07ec0fb41218da65b6a035c5290a5633ba00dc06b129e006c29f8d55024e14fc885401b8a7e592c1bd8d5511ae1c3429f9a21001a1d643ae850d024e13ec28b849309161ed423f837514ca3a5c00d406b8a2e04844a7853f135e14340358f7f04df03cc6da41218242253a0ccd2f104dd0536388830e824314fc4d7875d0a1a)))) (q (q (ReplayFast.packedGroup 6 0x18a46ae99a9253a4d6c2958a6918ea29ec5db8c0716fa1bf446a83832b1e26f420588fd0a22248e4538d35132e4f4c1d0892294d356dccd4929d0dd2285c9ad852b0c5219343ce8ec511aa102c2588a69199265644508e71132e4f4c543c3a1249929b6adb96ab33523e2ccd496ab2b6e0a74c2b8a368b63147c2d889d6942f0e2c50b4a698f561572161c48505860ef250bca170355298ec3d984291eb07e411a980711ea068252fc2bb2b6e0e2469f97ef306601cc9d39761061253dc1854407880e1b0252ed2bb24b9296e1f1870e947b498c508c13b1ed117d62e985f493a712744b4849a938f0ed424d490f8b6616dc624461f9532676a2f4c5131b91163e389858e8a3712043718de911310f2e23d85231e050db68f781878b72055c8bd41718c3e29da035d6c906da289c28d835319fa104c1e5817100d617a41a9890f030e30942008cd5133b6a2c6134187afee24cc5808527133a66e40c38b03296e2c1a487cbfb2fee2bb22f4cc050dea19346148b0505525c42035cc091906243c03585e8921f2c341c08c308bd367ec47c92f5147901ae0358b2a8a370db41a985e8879705c41e592a51502289c5888c87024e102c67e8675186a146c60e8c13184216dc44985292212305ca5b85dc8a37328c637899d351631ea205da8b0a790f2e1e592a518690f2e0b88331024e146c1e584b134ea275c29e890e879705c428d87110eae274c8b48dbb0796102c5088d50921f0cc41c884f521d105c640681708edb439c09990aa8bd3270c51b4171944e05c432185e906da07e411a81df121e601cba9854121ad17a653781710bd219c4093876d21d90a3e338828e8edb046c9929843019e37d4ca345e9872213d42f493252e7a1eac09390ea8bd33d046be876d26e115d625894d282e305c45138bfe82e305c41b691ec82e305c45378357184505c662f864d0c8615d40b89a73151d05c6321817134e630ea0b8c17134e62c720b8d7f702e231444888cbe8aeb193437a8c2305525c4457f44d18a6a134214fc9193269061e36a85bd0c3e1bd447e88fb114e229444e89c72d1215d4c6085e92d963f2c23d83e5030e0a7a33ec67d190113d627184f5162107560ea908a94b30acc37897bd0f69295638987ee94a74a744bb44ebb11a152446b416989d605a2457c36b115e210642085418a8226162a7854b0d5d240e3788984807f00fc481432d807e0cb22abc03f0aad004e01f8012832b00fc0ca46af807e1aba45fc03f117d237601f88dc8e4300fc39041f7807e07da1e3c03f078d006e01f801a929f00fc4a749af807e26ba511c03f2135288601f8b98911b00fc4464a17807e4242149c03f05250a6601f829882c300fc0b04727807e1c9a21bc03f086d258601f8960802f00fc00b4a13807e28821d8c03f0761181601f8604942300fc50b4a0b807e284a504c03f1421281601f8a0a940700fc9fb4a01807e28224fec03f14090e7e01f839e93f700fc5014935807e2802461c03f1185246601f89fc870f00fc4fd42a1807e0a82018c03f006101e601f807880bf00fc5088500808321241c3403f926a288c01f854100be246488782ea807f017c01f8041221e1bba528c2eb05820cfc8ee4a2380be00fc0208a22949f05448144a4ba5ee45d2523c1491f45290e1f4874c948319345a64a3ba59658449574a398dea5f72519d273087e49b2518c1471f4d06663328198945f3f1c21f91c49447443c6b24a1f8cbe57ba50dd6472a86126c26886c98dda1b224a8c95134d928363d09514940f3f5421f91f893ff0a749ad801893e729f4650835f18611e763ce8a5692fb3f2c18a897c93ab3a044bb446785aa119c53f47978cb61e1a233c2d50f2e2752224c64f07fa119c22449eb92ae0ef24eac2d514c11d061f896490e8117ae0f885ea9207150c4ea470f883e46ca269c4d321b2120438794fc820b3c04082890293cb41fc09e8eb493c31464374919914f5270e5408a752fee299a4bbc29d003113fe2408713077905a627f816892e716943488e5a9113080c31e47ff8a2246aa3fec5050fc312dcc2244fd87fe3352196c6e309fa25dc24d8fa9065a335a26cc4cf09b1173e1f4966688a7036409993588443114ca8341039afe5ddc55c8529154502361f992c10b42477a00cd0d30032043490184e9011a417c081882f0ff9006608187fd0032480c27482208033136c046905f21a6173c41787ff0a6a1f848fe95cb00311ffe08185528fc3023482f882f094a045406d81032412462c29a91fd2b96376414284211e39173e08184db0ab913b63ff83171111040e081920309d2040c901808d20be5de48694103811a417c02084db129e040c2528221811a417c41790d28207023482f804109b6253c8fe8543022a3c745179679021a482c046905f0e5a3f5c22081032f5e088417983031c024ab2256c10d09c1040e08683e9012b10b43eb408da3fa023489380cb020602544b984719752058a046c08d21a510b6a1884e0811b10b490491fd011a3f5c08080d913c110b60468fd723fa150c2a6920b2406054c108c4a907d24122046d1fd2b963c7421d8a2f0202036404691f507ba10b41089208885b108409e84710fc203a2108d1fd011a47d41ee96f301b23c7407785430a9a049c905920309a64fa42568d931c5604ec0aa91e3067e47a2046d6f3019e) (q (ReplayFast.packedGroup 6 0xb346e7804f035e0efc6f399691c7d013e09988050ff6363cbc48e3d029e013a02bc02f1b6234c42b285610abe38c4084837f00ae0bdc3488de7092638ec0998177035e20543ef88131b6e1a2406b96771c69015e718837f021200bc6d885650ac2157c70983db00ae1bb42498e3b02660e8c6f381af102a204c3448d8f1c6a1304bbc43a385d2411c6e740579c620dfc1ed8d310aca15841d185630abe2054409805687b734c40e281d30396379c71f8dcf06020c1c4f5437f81be1f820bbc1c31bf64b147214109805e36c402a8d310aca158c2b0855f058a1bc43c882f70d22379c2458e3b026603b43ee87e3100a21540d78059075100be08c8d31005e1b3c52c402f80aa34c42b2855f02ee38fc4b08dfb06fe212c0848e31092a123401786911b9e465470982cd031e67fc264437f82ee38fc698855f0fce20446c7882f096e0dfc7188495005e1a446e7822f1c250dfe06d96771c6a20bc25285630ac204241ed885c82ef0dfc1df8e310212213c42d8176877f34c42b28561092a12343488e1303a60e8e0d78de706020c1c1de437f9a62157c40a881b0fbe20244098851021238c424a848d0d22384c1178dcf005e38fc0bbc177105e363a0bbc5630ac212942608e3507c20efa017c9612c3e3604017817705fa5e12084c5630abe015e7748e3680ab01540848db080ab01540868e3880ab01540808d7280ab015406d8d8e80ab015c02a85650ac61584b709677094a38d41df8863103206bc6f382f70216384a19bcee71e86052475a427b84b241b2125c10100720f7c7d94247a1d208ee7c88153204108d6853814b1f190876b0798fc840307dc288863107fe08741ad8b5f04024d6cbf6837f0d521a7435186ab329d08060fb821d06b62df45af833116d61bc44ad83530c6208043d0880a843b07dc10787ff043a194432686770c9e192c5de8ec5175a2ed4240853a843b07dc10787ff03da023c1ff86310a2226ec5db827904f6197412383372a32210c585886b02be10a44d6874c841f14441ff85090c622df44748b5e840307c432883ff0a220cc42af85fd1a8a22e45b541f78f3a29ea0cdd83524be28020b2d38714e5039e0b28a8101ce236c53f416582ca37843118a710b5e628c0cd816511a2039c100853703ed0806463939707fa2ab40fb851f2de22ada0cdc16511a229c40cd81f78dc61c045b787a50aa6253ca5595152ad2573417981b511321d020cdc16511a229c450a86231bc216bcc5188c7272e21a428f86e307fa00fc53a850f2f5a3584281416583ee039c568819b0a3e29c450a816514ae14dc555820f10e24e5c100420f8a3e0ff43278445076e0eec8b48ac682cb059429b8aaa82cb1d3c28f83fd0c9e188c0b28ac707460eec222887310de4da44629365047619fa0b2c51f0e12199c0b28897040351cc55a41f78336039c5388a1503ee295c100851f07fa083c56484c30a6e2ab2107c66f0a3e0ff43848165112e14dc55b8a370aea2ab2100ca1514e2147c1fe864f0c4614dc51b820111de239c43a88a52796111433d83b70b5e16dca598aa733ea2ac2100c6d3040107de0cd851f14e207dc3698a37013e112443887b70403694c53a41f781ce29fa0cdca1514e2039c0cd841314fe29f44f78e5c8337066cb638a788337299c3e78a790472188c38486672ca60dec0fb82770f3a29fc53e96910da624245308a770e6a066c2d798a3118e1edc10e9a3c83ef07c43aa83fd0c9e188c9b08e69118e231442192e1104a157cc66824b14ee0d4c4d4895b034e18fca9b819b0b5a0e5410081f70469039e07384170f425df2073c79f14fa105c3cf8a71142a1464073875126a21ba43bc83fd0c9e188c53b8781149a1b542de875d041e227a073c0e72ef9105e374851904bf0d4c3cf8a7107fa285453e87811276105c3d08a0d04be29e42618a72882f29d41a9878114fa0ff43d085370ee253b4539864314ee130c23d8a4d0b7a29e4384937d06f6105c1b594af14cd105e1a98a611216514420b493b942a29c43cf83530f0229d428f852114e61e8412f478195021e042938a748f0329f454086f507fa188ccdc8a4111fa1e0445298c10b5e16dcb1c8a788f031e7452b90d70f02299a3cfda730a321eac3cf84f90aa51e7e3cf89150a791e7e3cf86430cea29b449d879d003129b63cf964e8f9f623452b4529929e1572073c7a11501002e01c81cb059a4d5c07387cf0fc6002c667433b86fa100429493130d521a7435186ab0675286e2408a1a94d318e427d84f705321a4a491d807034119ae33581ff071206eca0045758a4a5bc2217c575140a102eb5599a90dd218a4adb8a17081610bc7c5829d1b6a29a2217c40b2b6e5aaccd48a6d085e4a723e2c7c51a661eac4488cfd12d110beadb86e9142e66a49ad852b02ba18a46ae842f18ea29ec5db8c0716fa1bf41c189bd2b1e056428888fd124631a2400c3a125d510beadb86e9142e66a49ad86290f3a3b142179705294220047388e551a723a02217c64d0ed61eac664995919aa39c445083fb085e52d45434a6d88161ba450b96ab335256dc14e862901e629a600c854921a12006b82880088171ba450b96ab335256dc14e86291aba29b4205985714ae0d4c53d8a4d14c229cc540864d070607ac312878711fa20844529477043229dc0c08e6129d9102e3748a172b6e) (ReplayFast.packedGroup 6 0x55480f40e98c8a14e44c2988a806b14dc01a40d59416141a064c2592751030e3f485ce81171204323405b8f8e5cf202cc2eb019e05b41758ed70186046c764813b21c2022c02c805a81870bac08e90fd022a409c03a84a5095212ac8818dab21e5016603981cf038a072c0e990cf218642ec882895700b1022e06390f680b703fc1758115204e036408e90fd17860fa487b4059844a0354c14987b2332233a028c06f27e1002e02d800b00a2022c89f8059007e3d9a045c08b0016496c028907b0202138475d88848117002c064925a80b301640288ec120f50166005925b00a241ec06c803900b25e0492a405980a241ec06c810101d21f9c43e87e310c2002c92d84ab24a244fc2528e4500b2139c38a808b228a030c90a9909039e07141f991e3237e4cdc046858d04a21a0a061c059037e046c061926503a2171c8f180d31cde150c925925503624982061c05120f6036408083f324aa36ac7f48f3913b2150c930408b80a241ec06c975702ba002c92d805120f612ac928913f0f26051c22a90e52492030ca66400b80a241ec080800b228a022c07b8471001608fa07bc00b228a022c028907b00721e4c0a3814921ca492493181830a7e006493080f708a6002c8a2805120f649540a492630f260f741f192510972492a005c05120f6040401c811d0a8e153492a926324c20424c798155019e439492496f32b96060c1338f391ece10ec00c91bf018e108423b81c3309e492c1ee83eb24a24994b3197a9242a468448f800a821328dc2a68f6681ef070c0e791bf05e24852061c14104ce042400c405781865e7cbac405181ee0144bbc90e480a3015c028812d89d2155a07bc05700a2155a02bd25500a2498c07b8fe90882015a07bc12d21c9015e07b925b021a49541f4811502da610c06780191fd23ce40b19249048a3f340e781c300ae48520b1c01905e60c0c8df8e0104863f32096d6f325da04b2084c1c3237d03de274882f21c9016e79c80c724a901468728051105e3ce4265925101ee4854bc4810b24b612942a1926124aa108402d88cc81ef391438f86b905e603dc08480db024e043eb098348821301442a1930681ef03dc7f48051022a0bcc92482f7237e092452b984304d503de02880d7822a59e2028c0d701ee042492880d7228a022c9819215021e058c92d80c902d65d5492592551e720144025892882d7058c92d80c9228a022c981872d00a104260848163af124392084d25b07be451401e80d701164c0c02880f7b4ae4392028d25b228a0444a1f9215228a04440b584ed00a1035e98191450116129425e84cb24a200f492d83df228a496c0888dd3143103261f492548117032c92a405b887610fcae58fe880af0bdc8df40558af668ca027c17503b606f436681a12e0e0fcc2b4839d07a2122448c8bfc806b1c2c9e8402f9c6e00d46d880cb005e35cc6a0804f01b204bcbab404f806a36c40178d73029238f40278e390a8a390a01acd8f1a82013c71c80351c62124471d802f1ae6036408e83f51c6e00e402a85650ac2031c09e89d901d2357c3ee80cf2de6201403c8239037e06b4b9a8de707d63f9c71f404f805e35cc06c805b1b62013c0178d730116357c0a98056811738dc02d8db10192363c02a8d412b9610ec0178d730072031c1f485650ac61384bb4828501162212027c04f1c6d032602d8db1005e35cc2548056809f00d4718802f1ae600e406c80d71c7a032425284ab009e38d46af9507018210ec07b807d1a8103de2b28563298103260178d7307d2032206bc02f042235ca02dce3707d200bc6b980cb00b638f4254814901ad016e02d8d4081af00bc6b980c981ee03243f9405b805e35cc097805b01ae05146af804f0191035e097802f1ae6036401c80550aca158c0b187fb0fd21ecc07b807d009e357a02dc0551006016c0b140c980aa5f12027c0351c6200bc6b984a509565d5471a40359c6e00d42b1855f1dd100d6027884b006a36c402d884f0fd200bcba48d7280b700bc6b9803900aa05140a38d8f1abe38bc0c18dfb0192016c0e781c31c260bc46f34035806a013e1f18e36806b00d40278e38806b00d402bce3d0a92390a01ac813110e00bc6b9805509521382017c055006a379c06b811705e638bc02b8e31005e06fc0e381c31c7e37ec50180d301a236c46af8d41025e052c1248d22805f00d46f3803b005e38e402a85650ac206bc4028e3707d2599c6a04057805e38e41f280d705e638bc01a8de70aca158402b8857103206bc0d981c3047209246fd8d5f01a253846c740d7806a379c0178e390aca158470981c5035e2054409810901ae38c2084ce13006a379c0e285650ac206bc40a802f1c72206c44781091c7e1e4440481771b9e587c0158027024a363a0bbc5650abe0b340c740d78ac6157c69d403585ee384c1838301005e38e43c88035106622d406b8e31021238fccb481c11b9d04262b0855f0e2e074c1f685c881af00bc17b83011c260c0c71c85630abe0f941d488571096203c3f3822f1b9e17b4bfd81271b1d00d67098e391a62158c2af87df1012204c1178dcf05d21bb41de80351a7638c201ac6ed1c2638e41d9848f0b0238ec9a88e3f0e8e1c5c01a40578ac6157c1d4404f8aa2390a017cd310aca15840178db100ae1254248848d0d2237a471d8e130f2238bc09983db1c52))) (q (ReplayFast.packedGroup 6 0x4ba4102888c858703643d784630d2d08a6114813b001505e65548cf70a263412062c17909f20312116c4f113ad05e635782c32d9a08b4062832702f10b0e357898903c308b4b66817980a2248a062c179131203120c2c67d193d03de07b85931985031611696cd05d207e40c2991310f603140f0962333e610e48bb40c584125b340fc991302f2061416197e90f6208b41748e010e2203120c2c1792fd207e4c8982c310f65b34116820913120ba4d1185dd1c061ec4062d08d0032002c91e8f6b0596031409d810b1cc60612171c00b02763cb2165c2cb001505e60fc96cd045a05e41a4991310f60b8c17a81f902f20d241789a2285c75fa40fc991305861ec4b66822d02f20d3c1a4886d109a21ec3ad85dd05ea0b8c08d92ed065e5bcc37882ed05e649ac23098fb2916275c0da8a3b1bfa334a176d7e903f2644c16187b105fa213443d96cd08c249ac2a693931ece0ed41e88a1c85c75b340fc99132fd208b40bc8349069e0bcc16182f5109a21ec97687b126061d6c51b84af06425334038973d08b61bc4367948a851b423463a8c69161632044498c9284972fdc5ef8bc117aa527c5fc41ad851a2bcc5ad4199acda415c48083b4820f0314122882b31f904067b38107093613a427c8547020225040cc8127105e0cfc7b241078936151c4a08107024e13a408081998862441c0cc8bc6820f3d9c1b4849b023a25042a384e909ee06b49678e89020e10c437884a10f6a376c7b39107263a28d407b953d00fe0b8c75c8b20835b126c2748547020225046f584310333376c628802301ee14942978cc328c632a2083c10106f23d9a080c4b1093503de62885310a462c5a06cc4910f5e01841b780d914564c9406980cf0d2e254c39b803f13a50366248811b01b2284c4b140d9892211dc06980cf01b20dbc3d7803f2f361a5c2e8964913ae1cdc0b7872b118206d43d7836f14762c8a06cc0d90922034c3d780cf08ee03dc0cc86970e6e0dbc0b7872b11821c542e89649017200fcbcd810113ae024c2d7803f23b620f408381ad05da0c6c503824b038628ba18dd1f32542470c0e183e92b590bb632a83bb11ca3ff49b4815111f61e1a0d6c03f18f620d45de410188ee00fcbcd836f13ae124406987af08ee1a5c39b836f02de1cac46085d12c92318401f87af1475036624880d30f5e033c23b80f703321a5c39b836f02de1cac46085d12c92677c05c806f007e5e6c08d80610202036467581ad19a1036606c8bef2012340a06cc0930e2a14cc8ed883d01b2041c17683270b4a25a418d87c31ad212ac8f981c323850bb64bc8bb481ef124423b87af01a61a5c1b7816f0e561744b2480cf00de00fc176842501ed04060da8b2681ef05bc34b85d105da1cdc39588c133be4bc4bcd832705e20ba4850991711ee0d441b88b6b11d6040407b837f167511de24887af00c211dc06999df0d2e1cdc4e944778922046c3d78a1308ed12463d7852888ef3ea4213447189f214343d7806108e2591ca3c44718dc6274a22fc9ef14fd115674f8eb5028a3b9a009c4f900250be6012802b0e260be2229c3910ce2628418782671edd111622284530a5614c45c54453972e14945c7444595be2b742918ada875b13e428b8427090a1b8c1d68031024a245429e8453006613e428b849b076633f4222895b06ee0422229c51719fa601c01986b2889301fcbf78a2284cf099cbb1444589f2145c24d8a4d0a2e33f44ad8a7f0c5e0ddc27c83a114ee22f436c88ef114e4bac2bb8a6103024f3c17341fb8c8a1bc4a8e82fd03f6288a214d647093a126c36485a6882f18dc22f43fd9522039c56643f58f4e66521f9c5ad2fe616a21f6c63900ba3ddc29e425f841e190c34c420f841e05743cd420f84be023c1078ef687c73b3c20e8ed284bf097c2888b78862304a4bbd842f1b41097e8bf820f88260806a76926b0962423a094c20f04be1bc43b8863532ca0d4c1b586eb062231646408c2f16fa144440e87ff0402235c64f86530cb2324c63493c9185e31d40948b0a841f1d5c367820f29da1bc4375996506d6097c09387710c6a0d4c1f18aff1846314c628852507ca317c1f688a90a7220c42ee908d22110fb6d428c4f0aea193c69643e58c9a1bf442343e384be65941b5820f024e023c76b83e30a2230a21f1c25f32ca0dac10781271a862c1463883e31b2e321a1f1c25f32ca0dac25886eb024e083c04785531da614e4945420f84be1bc43b8863532ca0d4c1b586eb06222dd45b88b79041e2b643988b77224a226ca07949911ae2e0a12fc3e332ca0d4c1b58a3714ce29d4bfb825e87c71bc43b8863514f5097ecb286eb0de229bc5409a5b04bd0f8614e81f700310f7e37885a50f210f6e05a866308550efe1d18e0b044d0eae4d1866a87533b1463a432d80e20cb21d1d1ef05810e4e02c8f9286ff1dec27a42cf86be264a14ac11d05290b1e289865685871d6c16742bf8eb60b0a128c48109a908fe15f802b01b6450a117c6bd014105fe381817e8423044c94841db8712452a0e3c859058d070602c8e4a837f17d42ea41b38a4245f20d8c75322ad06be4b085528203040492341ad8a6228ea0c7c6b9284d05de35b86c50d9a1afc2408723061905ae240826282c7127c4f18262828f1ac4778410987564382080d2452486490491f810d072620ea07bd0e321be) (q (ReplayFast.packedGroup 6 0x153c2a8816d019e02e4011984302d602cc176416b827a3d5a059c03724e23c640e7810b178e04f47af813f07d25f640448a190fd254f425292792b425cbc75e40958a92153c0b1804f02da008cc218095246a02e40ae85493162153c2a892c707d2044c7b19205039e033c80680370f8220b42cd942d00fa49ac5e38a5d272654f493c8245214615b41408991014a19d4966820902a210ec4a8816b0f62406c2cf8371212e5fcc26398fe812b153c2a8816302da033c05c8023308602cc13784a5012a49d490f8ff124de4794085803704590256c21802324d601440b680b9019e013c0b185510a9e152405981c104de12944fa822901b653dc04a810b0422055c7e990072002073c956803b1c9e26fc4c58fc5098e1c5c16684b5201e255c7dc4211812a042c1088fd3200e40040e783e912662862108c095006e08ac8fb8f552566073c12284f315c2084433a826b0376179495e422b806e042c1158f171eba08b60e792ac8457110401b89f52f5e1f5c3ed942d1bf2212409397ef2c26049419892e906820c2c11691ff240e173c2ce8e050c0208ac3c7422d848a0e1204ad22b1fba3c9c917844107d2055c08680952f5d08a638995e7061907060e0826f0726433c87381ef848a055c50d8b0131862b82059c5490a9e15440b1804f02da033c05c8023308602cc0e08ec921fa0e4c86790f7021600dc0e783e903de275c50d8413309d07be2a785510a925edcc458a1b04dd069626989d6816715242a78551019e014493593932a7a08a40b580b30eee040498640b38f624d44059901b03de06942b8963926b614cc7c5422984523c9c09d8f1e84534e4c05c810b045219d43bb81010e4a494c7f19257039e00dc52142298f624d4424d81efad920ed20b5c43b07a225420b1c1630a9205ac0288023024e5fbc0cdd3bd13be1e8a0b5c1630f4215242a7816a83233e4c0a9902682c749ac0c8803f0a8e058c0ccd70529da423a0b1c1910a6e00fc01181632632049a0b1d59b02c506460c885530a32013cc21926b00a20664027984324d60144a8a933b0bca008c64d8d5503350786a8a94911f79066e1ba82d532110666a8a933b0bca2d1c1144191896215344e0816bb0ce058a027c02316de013a095c13d1e6104067d680c505a9022652e813d1e6d013e0b680cf0046610c383804f0eae1b7c3d58cfd12221d14391854d0a8e4664095912304be42f41c496eb1ce20cfc08090d0809f1c1c01199e3004605b402780cf0aa2153c2a487af01121b84ce289f50e0e027488f939324d6049c0929613092e021c24d8579122a05dc1e683d3071219ca044c04f0a9e4e4c2a89843004605b493589c70e0e0224cf1851709f2109c24285492c8a02a2044c06113ea1c1c067926b33c615442a785490dc6109c48a84850b6205dc72c97ef024e1c8c78c89e92c8a1c9ca3e8fad0321013e383816d019e008cc21804f0a9e678a027c70702c6013c5e399e30aa21b8c24d8427122a120c5048a050b6267144eb83792f0a69e2027c7070a92678a011d84300a205b419782c3004602240b5854d0a9e013c383926b11ae55a4acd879534b63774a8a82f30bfe183c1ba82d528d60f5411990c9032323ac1d4404f8a9e00640f0854f03221c1c2a680cf033208dc0f0819b131e153c161926b0eae1ef40f78425045a013a11bc6cd05dd013e36f87570e0e0ef402784d90482117411b84e321d508de5888ae30a4e2b92027c7bd0dbe1d5c38382f72cb21fb4b85804f31c508b636f826b037660e417b946b19fe0a7c78841ef8dbe033c93582f305e20e440f7877306e20a3c4c641ef8bfe3f3a0f0c32b0331066e2a7910a8333153c137910a83230dd40f0416b8112008c0b680cf00a20cbcc218bc70202058c15d98d105e2619c3ad926b02d65bbc3e3851b13ae11748ad839d07a505ae5e382c30aa6118c2788d7103dd04066ee87ab3356154cbdb822c81131524011984300a20cbc383945d01121b8c2a4803f0622151c080842713a616042bc8163140a28246e8408980a20cbc383854928ba1b8c2a3803f0046610c0b682c3019e49acb32899912ba022467f8a23075a01a4d21416386ea0b540844023b0860144197926b0322049c9c997ef0046152401f8101007e0d0c38387c50dc60afca2e8379264e587c48082310c7e0ed2011c051065e064427c816d019e02e4c2181632fde4e4c093833f06820d0c4fa870700a249ac11b87330f4a153cb7787ab0f8e0de41cf81991202088c0d0822b0bf205ac417819b32b623cc011419b9a2a066c2d1802393ae3c6401186c3258e4aac966909703a225aa011c951107a4524011815105db04f47534237884a154a0b1c051065e05b40c8984324d6033c11b81010a9a049c19f956927260d044fa87070172224437185f902c651741bc882f05ea023422e82ec85eb02e4cad83cf05db275c0da8f6925864b2c51d929b021a445211bc73d0a9e126a0c8c191024d078616a800a8323610c028832f02da064439d81e1046d0b2ea468513253908de17685190255064697682cb05e20bcc161870724d60bd411485490a9e1cf43d580c527263eb482e82fd032223ac1d4823685fb27d428d42f5a5da033c16582f105e627d4161870724d6371c2a4873d0f5603149c98fad0a36064422e88eb075227b466942ed9f5a002a165c1272dfe) (ReplayFast.packedGroup 6 0x2c0c0068b0d2a522c4200ecb0503922c3c0558b03003a2c44326946111f24e5c09d8b0102e7670c51b413b803a2c440e48b0f160a02ac137887715fe2c0c9e98b070db200d66ad8a36803b00d4462801d161a37844188b6f0f4a16bc580883f15fe145c294813b0aa502ae00e8b0d0e0a120401a88e703922c3c31080ab038a1d92055c1c9011500d60e4803501172c140e88b0e806b4b749e5801d161a2c1401a8b03324a666c5888831160100d600e8b0d0dc607245878621160a12040458b0127362c443ac8b6f0d2200d2045c01d161a1c14240887f25ba1b8c0e48b0f0c422c143a9883131d613445888b09076e0f0c9d785990fa60dec0d385af05ba24e49e98aff04220ffc27a972113f619c40f480ab04e900760e481ef11ce072c98593cb11da227447788a5281a2c3c3698621160a24cc00e8af5146e4d1c28980f1128e147c1bd965316121bdc2db864b0b2e61acc5799ed02e60a9a00ec1c903de23b45878715160a28dc289801d0a2e022c576820f160652dc5838e8f09360e843a1420f8da61884582875308f60d8c37c8b01038e4f4c583408b803a07245878b05146e07bc47381cb11da227438a86d30c421bc415a808b16060d8c37c8b0127a62c1c747897c803b07245878b05146e144c0f788e703964f2c57f83ff003a1bc415a808b147d00760e48b0f03de239c0e58aff02d62c1451b8513041e129400e8a1b16121504a8a4211890211b2107cb05161e2bfc28781ef11de5034581824f210d07be58786d30c422c143af81d18a2628da0e5cb110dea2c1496e887f325667a428f826f16021204c758b09141e29220e4c519039228dcd3987ab19fa190c1078afe83931d5c5828b0d0392072c57f851d2e0a5b243d08b1100d60dc43679999160609bc5838cd5123a10041d089971601072e51b8b050a22146412f87a103962c420e4c1c90a3210ba0e4ca37024e072458887a10dd25c14ad48aff0a32083a0e4ca373516072458141cb960a3ebcd458b02839319345828cc919aa2bfc200880d1601071651b8d530a024d1a011c11b0045013e08d9581009d07062e9896283331ebc06c874882d7147c29b8b05293e2c0a09dc03f0a8e126c1d080632c8e1524196945d122a03640cc85af160a2c0c5858b0f146e144c09d8aff07661d0c583413b8a3e51cc43b8897162221ac29c89651601018e01f8547146e01d42a4819900c64b2409d8b0e80c700fc2a38a3700ea15240cc8b0f00c604ee2898b0480c728dc2a4803f0a3e046c08e807502d6126c1d08199161e018c09d83b3160e189c4f388ef114e53ac38b9238827701d408e8199161e1b4c08d8a3700c6126c036807315fe18b43b388ef11ce229c9e5813b076211e4a338b0482770e8451b811b160e53ac38b930480c70d4c03189891aa502fe05f81cf027506de143978482d72c34b2399e282571bc4aa14107938a576c704825d0c72186a080c441087a3fb206fc2bd036d025604a807d0a325c14100407d812a058c027816d0046610c03e40a797f2027c678407d819e0064095807d260a0b8c9168fe11e5a00fc2a68fbf06f227a491d92330412488c22083e9048a08747e6841f1c0207440e49227247a65a48cd407d82560064067872d0172073c0b580a701be01f401f854d25960404961810b07d20de44f4820902764a0a03ec07d039e3d9c1bc89e9041246441228281020e20a4a1680a50382108449841c1839e4afc085846529a1037e80a813d007e4042053c0b9019e05ac00c81cf0e5a0144935851f02020dd41bc89e9068608240539005021604f4808854d20160fa4bec94d12832216c77686750cf2405c2f2858d0b223ffc0da84a70781029e28f810106f20d4c00c80a7126249cc95f815709e615345888b0d15da2c3c32692b90e2e4102053c2090032073c067872d0882029c08580df23220fa42a6927a81bf02e43a6870f0cea0ae406f9266814f073c053416b80321cb47ad8ea902d63da422081c10203040400541c1839e0de44f482091e8e029e0ab80a682d7042c0e7803f0a8e3d9c7b0837913d20fa41048f4702770914a68412ba1ba00640e790fb019e1cb405c8f991dba04ec085813d0016441c1ba8379007e15340fc910b220211041f4874d0e1e19d46b890f101bf406cb11863f046102ce11d815502ae3db204ac0b3012a153c2a8804f02da033c011984301be04f47918f531d423c4c09f8ed3025654f479e824502ae2c345768ae10e2e0b34c1c849b1eb2587c77f40df812a04f4c21802302da02e40678163012a02cc0b5854f0aa204fc06f8ec91e3e3c2c792953d07d2483c12281571a4e1f5ca1884ad094a12a4ad08eb081bf02540599843004649ac0b680b9019e058c0b58441006e153c2a8810b03823b1c76a81cf07d22864304984f094a129c755841307c63b44b70839501be1b2a0e0d8430a9e15440e081d3039e07140e58f051e363be4cb4849a838315242a7939313ea042c04a813f0166610c011926b02da02e4067804f02c605ac22080370aa20704ad081ef07d2286430487c30e9a129c75b87170cea0f3c1e98ebf203619a42cf9083015107be2a785511e6654f48128177093907062208037094a4ab47998f152a7a07bc79f416b8aa204f474e8ea31d36042c1f481cf1d2a1824749882f094a4ab44e489330a5626ca059c0950a92))))) (q (q (q (ReplayFast.packedGroup 6 0xa741138a3680bf01040df805f010b62342c594cc80e30ad4172405f808207140df82b507161e9c2a087a100be0b943ac9a5703621aba02fd88d2a4606d2020c1c5037e0e2ca9186f1058a0cc43d385410f421e943ac877b0a8a14e43c485370f1a027402f934927260494ae3807b0392072c11c808504ea075c1528071079e028402040ed9eea051439440a193a201c411c80bb0fb239248ee8d3f29ae02840e88fab01da1f743f187e90d4e58d451841d19fea3ed474c8fec8143041405d80ed0fba1f8ca1687cd045e02940d481451bc5010604e8125017601ec51b8f410b72028402087da83970a740da8a371f16089a0e4da570fb106d614e89d1036a244a02fc78900bd07160df82b50716548c37887a70a821e943ac81c52ca6199c3849a27263668942a2809d073e584c1e68583093507161c581bf038234540e287890a6e098c28041c59a2a56d49a482db0f450706c46838b2a461e9c0ff866f3092065c2a085450f1214041cf849b0b0617ea0dfc38b056a0d441c695230de21e9c2a08759037e07042c5952483830a7441c8ded0e3e48dc11a81f7239106fe15a838d053a28dc7c59856836b0b2c0fb41b1896e29520a4d1472a35051e0a48eaa82872bec04f8c3e82631c243ac838f22d206ecb1c98231fa2051cc4e8419231504865de812102622ebc2918bb082634ebc5da812131d62eb42938bb082434ebc5da99fb2b5e1e0c9e38bb717721bf45d6940b175d047e3408687079902ae055852881cf04c400540ab856a02ac34b8d3d07f24bc49a482e70eb613a4bff83df091615641f6853d0cc606fc07340abadc602aa073d807033d02ae15a82e7267a02ac1a5987101ce0e5c17986ef146d02ae15a82e7267a0484ac286f10eb6047ca919349302e0a6c0a1821f01a216045048691094200fc055411f8a520ad499e81b10eb61bc40c183f7023e0bccac284ef053202aa0d8c2b5267a1bc43ad85290b4a06c42458558836314f433180e30d7e060c1a3875b05e24c9c9c984f70d062482055c4af015505ae01f9a20815702ac00541298eb61814102803080f301e48c6412183c6303a073c1dd2bb501e6191832500f1022e090811b0e2a1dec18a808b01ce0cbcbd081df26e629dc4b689e081cf039c09085190251039e090811b0e2a1dec18a808b0a821eb453d896d1ff229dc47c86e70c76039c97a976106a60cbc5138da505b62934533937303da16bc19986a112e1048638a987f0ef629fc09086d30dea0c54045816b14ae640447d889d0e3616bc47c87b70cb6410c08d815d03620bc451b9843036a056453841b5ac5a29e4a6c98af14ee29ec319988083631bc426d8a7f0da6548c526866d2ace0d4c28693492dfe0814511416b8da61c540b588f90f6e4bb41a9987f0cda620c526416b8dea4ebc9ba8a790cb2268c53841218ef6022c37a831514ce048452b816b0f064ebc9ba8a790cb229c40c7d8eb04dd05ae36988fb11f2227497a87b7041a1c6c6ea8a610b5e2934b1c873514f2536453b41218ef6022c3f58a670da61bd418a99011b7223ec47c8a4d113a083438d8a610b5e1cd453b896d2bca29ecc538a7881cf21049a8408b95021cbc08d984302360dec04581ff2cf25054073837b0242022cc0b836b05b600646a787b082432a04090890514ad048613b8a8101ce1bc41bd8315302e0dac16d8a37264a34fc067832702426a1c53d8a7f14e209ac4ca982b191229f429986d32d1904ee1bb800a8243046c3389843264a033c9b740e79c2a022c0ff837b0236610c992987f1a7e033c1618a7b04e22654306867101ce29c45378433086a4d342a0803f0369022e52b89051501020e13591b914ad018e99490ea806b0a5404a401d946e020c0318035003a2c2c582808b0dc6048458199cb160204ec4b3816f1612105c32984e48277007458587af01150486582801d1616018c045813b146e020c240870502d61ea458781c511be1eec0908b0082d7022c3828481010600d400e8b0b28de09b40b7947910f216bc583818f07421d0cd458b0e82771dec1b7826e8117018c3bd8035003a2c2c5828b0d0dea04ec28f852704de2c04b55808b31d62c3c3578b0716121b4c31993d30ca62bfcd2988ef281a05ac2a08e2d00ba16bcc218595022a65020b5c6ed006a550a09dc063161a1bd40418b0502762c3c369955a82770074b558b0a8243502ca018b088117007458596ab161e020c0318b050db2549cd1688ef11da2c0ca06889d09020dbc29a98eb161a163c5844083946e00745858b050a26020a031cb11003a2c2c0318083ad562c3a031c08b0a3e020c580801d16162c14b538b0300c62bfca4f93e7161a07045834063803a2c2c3d38661006a53141fa80633085022e0418b01003a2c2c582979b161a1b4cb5387a71606545429099c116122bfc1dd86370a2e276c9574083806a007458588310f4e156c29c88a9278a49ac02881e1020e4cea01ac01d16162c1426d84f72d5613a427c84fb161e2c0c58686f90da600d458887a70116020c57f816b0c5a6704a8a812116022c242d797710b662c1a01ac01d16165aac58784f9161a1b4c2748b03006a2c12055c613146d020e00e8b0b0cc22c14cca93e505320a4c0418ad915c239ec31781eb1602266432e8b070abe06c200ec01d09622c3c58281d1161e007458284e909f2) (q (ReplayFast.packedGroup 6 0x3c63d68a7b001e061464f87ab19361bd4640801d2a360ffc28887b92a5623fc1c188b081db102c1a540e98f5a29ec00781850f56326c64f837b2b5e23e49cb80e918b2546c64040e98a8203a420596c881d31eb400781850f56326c64f837b2b5e23f44108389176e03046038541067e03a4b648c5881d34d446458a7b10ca66a45be40c1801e1eb464f87510f56326c37a85410de2289c1b58da5115e2494bea8b7d0c3a322c8d38c59003a06142af865b12920ffc64040bd8eb60aec1a786070c1e18642158460816b003c3d840a3a99a0162050c5132986372204ec37d0776027c7f64093905e450a034d26b00a21792033c95b0275017e02f904f2305017e0aa814f2089015e5e3854905d5009e80d989d02d9005e274800c801f015c00e870d001e1e9c2a087a500be326ccc28c2f18ea1b4c640852500ce2edc337838f311a62542a28c69004e10041468c932de2005c8e54067990207c41be83c514f5017e02f8057003a1c3400787a70a821e94033989506f601a46418c771862149404986a1183e29f2034c7a50a821e9c007805700be019c29c988d003a1b4c03486510126309c614999d18464f4c0748c2b16e210c413e99108127007402b805f0f4a1e842a087a7001e019c29c988d00d21944310809314ea027447788e726165664478895b01d229ba04ec00f0f4268f4a87895b01d2117a049c35f16da28a2034c0a3175e2ec4cce8baa80cf188400e870d00d219440428093185231c4631990f03e20df404f852f180a019c23f8667090629d41f99a47034e6952049c6d30c4200740498c27184a0d8c53340938c4207c41be833b078a29c2042cc8318620cec63540698c421d3c006801d00d2320c63b8bb918d61494337838f311a009c3278401192a15d42b08897116e07a48e64069801a1b4c034988d004e147c03340698c422eb45d78bb106c6295a033c6d30c42019c6168c7f01e229e2033c6d30c42192c2db8067185226cc6388c6311c26552033c5b70da618840338c2701e229ca033c621003a224c61280f12689017e02b800d003a1c343d385410f421e94650805f17760e3cc469895004e325c2db86a480bf1e8402b8c79001e30cc00e85410ca2049c53f8c850a4a017cd02895b00ce31b404f87f702720e4a033c5410f4214e407491030a22317202fc01d0f42015c63c8525001e30cc1be82390f4e210c42288270f722e84a8d8c6d18ba39ec0748099291a093202bc01d001e1e843d287590a6e623402b86cf09d223641db805f00ce32845dd8c0b05523214ac1884310ea50347528a4918da63ac64b40678a6e13a446c83b700ce2ee45ce82a925f20d6447788e7281a4c2c5248bb52ca60dec19a406792563024369837d03e230141e28a6080bf1d6436787a7001e015c29b988d003a66145db8c07321e18b43138c59296e322a02bc5370eb21b3c12884e914ce02543574031912616bca52890e804f5fd48b481310dda504a007c7a10a820e2c0078315004e39dc15d87a70f4a1d6402b96530cce151401898d101b656849c99613264e01d40348349079a540431f837880631d6473b87a30372162c38686f10f6a01d450b86670062126a02bc7a10716003c18a80270f4639dc15d870d0eb2015c3c6805f00e234540e0838c80bf0aecc6880db0082571c99394cf28fa0e6c1bc40578f420e2c0078315004e1e8c73b870d311a619c020d5a100e623da013c7a31cee55dc29b80fb0406594c9de98673062584c0cd8d150bfe075c11887d88023091c5278f94801f004415a838b001e1524b2987590e1a11fc27598670082450c013931c80830ad4283882e8023003c2a487a70f421e9427593bd306217fc028987f30ca0de40cd817b0f45003e042838b001e594c020988d002207e438687a3277a34542ff823103ae23da008c05f001f1514033804107161504042801d0a6e003c89a8f9f226244ac89980c102a20fa481895a100ea03fc9098ee3084227640fe8011225e024c896400f8a6e03b405e95a100ea03fc02b921302963f7474e8fdb0842003a02bcfd9243e486c90e922507d23c8421081fd00ae486490b8093872a01a2042c06700820e2c00e823521a9019e020838b0126021429c853711465334033801c810b0214c334093b11a56dcabb80410a724c7ca584067a03a4352020c0410f4a5cf415d858b00ce02d4a58838c80cf01043d082bb0716634402087a50f4e024c2ef838b00ce1e349b785370a8a162c15d870d2e6e128c0ec80a111ee06e4018c70d0eb2541ca8094b30af215f430081ab013a0e6401840a18a82126a049c0670f1a14dc2a287a70f4a01042c582bb0e1a5cf4b9b838b0a821d640fc97e906a24e4ca589a5709460f3c4fc8e49034e028413b95b9073634fc9938087097e535c04e841308621b441d081610126051451b8135159604140da85bf212a539c71981931f0506d655d985f158d05163e891dd0b89024e0498c9b028a2d2c8ee8ac4828b051451b8ab3153a3a4455441458fa20b442dc83a50b7611ca050c5370f4a5cdc3d3858b05760e2c0fc835127260f3c38684a32e7a52c4101878d0eb2220cc2695011b7e420c99340678082017c3d2838b25aa183c2ff9653311a619c15d870d2e7a5cdcbf79143233a56c4033405f808260c43d083788083010402f988d0716548c3d385411f16) (ReplayFast.packedGroup 6 0x22fc28f80a30b7200242c4906b0996103c1a68353002a10fc9499160802b009c5e28bcb002a2f32004c027117e01f42a48535014616e404d85370a3e049c0af84cb00120b441d282c1087e0d4c5e28bcb179a4a5c5cf415f804e049c45f807d0a9214d405189d102670dec1d1409b804e01f42a48535117e04cc051809b0b71052e9e1958a8137009c04d80370a6a22fc09980a300fa15242a284a50902071c209814b22d645cc85981272fde4e4c213954309364c5c365810d0de21bb43e8807500ee4ab41df81cd03a606849fe91968297009c04d809f117e04cc03e85490a8a12940af814b037e07141f484e11116218423a8675039507464fa8d9c8397009c24084270169071e013809b013e04cc03e85490a8a22fc25281c702be052c0df8285038b071487b41bf804e14d445f8133014601f42a48545037e38620e3d16b22e604341424133804e01f445f851f00ae009c45f807d0a9204cc1bd81c58746049a0e0c027194906fe013837b00fa152429b88bf07460e420dcc07d0a9222fc17541b58d0a1a2c30041af89ea1db2099c02700fa152445f851f035e562c1c188f925ea1edc09985130a2a28a462994b70746079c45e8c428267009c29a807d0a9206bc1c188bf036a04cc7d1809f18d906d6a6682ea835f009c29b8ca50a6e06ae2898c86834757342ae419b85760e24186418982663bba03ec027117e05ec3cd85471ece009c093879b0312002408a807c831354f409580230902409424e409786a6025a0c2c027190905ee01388bf027b441c09e8edc82c3144c0fa4149801e002a0a2c45d098212ba09dce0d0129019e0138066826b003cd2d41318a0a6112080c39f07bd03ce8a481011fde110c93440f183d6208420a821a81db009c1bc40e99a7e29e2013c519004e5c140748027040103a601384b10a51030671699b3103d023e2ac8f85035e4292035d3092a35009e01380c10f5a150400787ab00d61ba431499a901d2328c6438b8301da317c1ff80f1192218ec5408511011e297c8d740f198f61be4643847b0ea630340e3889504de142a076d9a9170618a463d8c0d0c825b241a9840b2fde18f4cbc8c9128a245045de88a1080e34fc43f999718dd03a60358541335218a401380c1001e1eac21780e9180631dc5bb80ed18a209bcc9588fd2fde229c31e914118e503b6638826f029229ca074c0c10c9a01ac3d68541335218a43748331004e003c3d586fd01d2301464189b316f21b5c0768c5301e2679463e9453228241a44ba889f1142216426f84dd062e11bc96e88c90f7e4ddcc958ce7109203cc1c240f196f2320c602863b04de29d4c9588fd14be2084c9e8bb081db01ac2a099a916f21eac6418027180a10bc31480c1001e09bcc9588fd2fde229c31e927c81d3150403580c10c9a66a401387ab28c223f445384fd19aa100407680e918b62dfc63593d3132e200464640ed980220345ff40e98dd2030427e875108f61934a3088fb0dfa071c074854126a25f5462a40e98ea211ec060864d28c223ec36b86fd0a8201ac2178cd50bee234c15682ab038e10141fd85ef09fa227447e88a5281a66a4013876b11660cfc0748669101a26ac0788c5681d31004d42888918c901ae03580e901da308a078c6d70dea16dc52498b330d662bcc6087190772070c18c993081db03040078c350c9a30a45338cc9133903a603580270182150400787ab01e203a46518c0d18be321c15486d707fe0074d458c7b0df211ec292915881d3193407686f501d230141549711003903c61a9998916d503b66048c8314fa0d5c074d7f7003901ae01380c10a82003c320806b06e24b6a013c2b3001e289c06087ad0f5603a46518b830c4a009c1b588af124a65e4648820b19ce23246a586290df231ea013c0e9001e321c3d5800f01d2328c3988c7b186a289c5c1801d01821eb42a0852509622a04093867718be6664cbc80ed11aa009c88440ed801e203429e40e9803a289c060875701d203b4078813111f24bd43678c2716ee4bfc53941318dea4ddcc9583810a5630a2078c0e90f561d5c07840ed8182289c3d685410f561d5c1b5962f1b4a22bc492837b0bfe187410580ed01e31b3c63b40ed85661bd47fc88fd1e9a22946398b7b0e26339c4db908c81d30304326801d0566289c37887ad0a821eac37e85310efe23f441388a501d20dacb178da5115e2494bea837b0c3a082c0768f4d16f6567c4558ce718ca069c2d7962d211903b662d84fd190503a607486fd0182193400e85310efe23e497a8a270de203b407892ff16ea5f541a997f716f103c606086f114de29d4bea835307c903b60748c23003a14c40608541001e1eac25899991852192466a83a10802265c61240e981821934074929914cd03a6060801d144e03a427e8a7481d31bf432685310efe23e497a92ff19922de2060c7ad14f61eb40608c2f001e327c00e80ed180e0d5c07440ed803a1eb40608c2f001e327c5138b7d06b603a6bfb8c8081830aec2a080e901da1eb40788c5914f6030460380e931d22df41b0800f030a007464f87ab19361bd44dd8c812fde04c4c90838303d623f447c88a710424e5c4cd84b10c5218f463a8c8b03460624315947725d61b74d0591a304f20f9c26f94ee82631eb40788c590c8203a4c7480c10f562edc49f8d3f080e1da452f86290519))) (q (ReplayFast.packedGroup 6 0x189c36c9527116e26e4469850d080a100c53882b1055e1ecc9fc8807074215cc2bb81cd0315057e0518a810dfa07f42528a6714ea364c0af8a7b324a188443b88f914de1edc97c8a6102c62efc53b88bd2a4e0d4c286890302e752fc53e41638146057c53a8a8114f6649447c87b725ea07f453383391499057e0518a751502299c0af80e102c5057e0518a751502299c0af8163afee28da0afc3532afd028e02080a314f6198451b8a6714ae049c53a8031001e04d4538833b013e18747bd8f98814707f451b8a670c42010452b81350145050eb4781c48247003c091412d801e2a0205cc0b90a6e04b2091c4f1050d027633a809c802f145c00b81fa814729c419d8a7480431bb41d98021086e126204ec0b50372098c005408594fa2ee433a801d016a07b431080850126328c3798c8281330604235408583da093c618823d1946696c0424093871600c2021c675050901061c78031801e235c007991b008200c459f80310082003c9be899f1236010c1478cf717b2344c1dd809f2fc2592c04c95cd0126027204cc09907e214a204ccfff22ce228ca668206808700c4020891b19b100c6020800f26fa267c48d80310e1a1e6401f8043028602640ee80a31539026604f8099038e2b1428981228287076452b80a38a26028c75c9107105e1e6a04cc09f013205e455481238146404204cc09f0dfe0eec74884b3034e03bc4834043801e1c343cc803f00824df44cf891b15ce07945a58b29166a28dc28980a324fe4044124821680630104007937d133e246c3ac81df00622b9c5a58b29166a2bec32e84010a42058c1dd8aef008621c4456844b036628cc947870d0fdd010e9cb81728063246c007899f26fa01040ef803119d22f246698c3f13960df4110928321d6026401f812324fe143c6558143250a232c8dc804302be17020a1c5af294a378418f403180822edc48d800f133e4df402081df0cba027c1108c2d1882050c449850f0b5e308c0188de1193508861be8ff7299a43aa0efc1e503ba077c0ec81c708020ca4a498574813b17fc6228b3f17b2336404e837d013e08844718ff11fde3fac20e8cbc842f50ecccd4143974a30b40a18c3f1ada310204ecc4519ee2cfc5ec8cd9013a344a021c0d3001e267c3ac870d2c9639b42a395b92fa2010c3da88c3042d058e1ac86db055217aa0afc15f024e003cb25803f02be09dc48d95b92ece11fc11d81b9069a28dc54e8a571566273c535415f8e1a39b410195b9001e1c349be899f0576566cad0914280830074007899f001a246c0d1815f00c61704093800f133e695c386937d00821e8a021c6f10d725f44b26804327fa0c2a0afc00f133e0034049870d1236068c3ac81271dc21c8c08a86f10372058c0af800a81271c34007937d133e080c15d80932b350a3e007803f2c95068e0d195cd129d0a36399871e850f02e446e4285816a27520ffc1ff299a0d42140c0ed048e002a0cac517032903ee12f81b90015013e02799e0804b00b401280fb213909f622e97b71402675a13cd02d02a63e6213ac22d12ed09c60a98a4683ff07fca92426384c6299a112c22501d9072674b90e2804f009c0e441ad804e06b2009c027002509b6013845e8497009c1254179804e05e2053c027014d09ae01383fc84c7009c4d4425f804e119a127c02713e509360138f2e848f009c7d64245804e0ada120c0271f4908ee0138a64846f009c3e44235804e6342119c02713d108be01386c2845b009ca46422b804e311a10fc02712a902d601380b4843b009c1bb421b804e2e02108c02718b9083e0138bba841b009c5d1420b804e2b42102c027156d08060138aac83fb009c53f41f7804e2b220fac027154107be0138a9083db009c65041eb804e325a0f4c02715a9079e0138c6c83cb009c5a941e3804e2fe20f0c02718f1077e0138d0483bb009c67641d9804e2fc20e9c0271999072e0138c9c838f009c69441c5804e2b020a3cec3028e3b620dcc02706e9045e875910b029e42e206ac1c501aa072c0dc9557072e385487440d5804e396c7298397039606e4aab81c51c2a071c37894bf0f22045c17d897312b643ac52c848701aa007c05a41cba1c6437c0a790a8838f07141cb8102838b003cb2541b9872e057e01389a91f5a5744533412b89d2253a070c02712b502e600796a731ca52a42ff860f0902038423f802706ea02e2070c00f351902e6c32823300cd02964f280a5210242140078551256e0c72052c33720fe40d409b90810aaa1564274800f1b2501f633083f503ca661a02dd10b0a82440a004c0090039005600a8d888013009c0dc815f0012009c29a86c3082601f42a48545117e129448a805b01b639241d28189050a02e4a588e6a80b7009c09291fb01690026013815f001208e403e85490a8a22fc252805b0996036c1d2929f024a571c7358ffb00f616e405287d7021a10b202dc0270012049c03e8549117e14d42a280e100b60e244e840e1804e01f42a288bf0255016e4fa84a52962571c35a80b901c212241138e49074a104494f805b07d2484c0e78d78837f17344e8415f804e22fc03e854902be0024093939313ea01f42a285350e263a2c0cd86cf06564dfcb9b83d082bf132c06d82d1074a571c21f85b8802b04dc69b40098012026c0138bb10a262eea004c027013601f42a485370a6a) (q (ReplayFast.packedGroup 6 0x5fdc54042cf813a0a740514123870228e204ec0a3013a048c533801d03fa0b3c4e14341862a028a19dc0ed25d909660e787c083b3209c12c82d28083076402041d783ae010206cc0d900810b4e169804080ab0154020416b82d6010213ac67504e906d60da804085470a8c0204339943e010203ec07d00810cde33a9864866b19d452940698cea01a2060c0c100810cce7758040811f023c020433188e2010208fc11f008104a60948040815702ac020419983320102197c3db008102b60568040865b0fb40204329b30e0102192c67507c109ae33a826a8647645c020432194d2010218fc3ef00810c6e33a89fe80c30184020431586de0102188c4cd00810c2e2628040831b06340204307a2220102180d6f500810bf69438040803f007c02042fba22e010217ac67531390bbe968804085db4bc402042e99df60102172d91300810b8e8fd804085bb470402042d5a0ca0102168cefd00810b363fa804085330a6402042cb9c9a0102161c67533a10afe5158040857b25ec02042b7b1da0102158c6ad00810abed438040855b388c02042ab939a0102153d57f00810a96cd28040853f1814020429dad4e010214bc5e100810a4ec048040852316ac020428faf820102145d07100810a2633a95b8850f38b4020422d8cea08b2142d4710081017602e804084ff3a0c0204277a82e0102138d3db0081098e25d804084b3172c020424f8f5e0102124c68d008108f634280408477199402042358cc60102115c6610081088632f8040843f18e4020421b8c6e010210bc6330081084e33a829c841b0a4402042078cea179a0fdc6750bb907c614b804083cb1a3c02041d58d2e01020e5c6d323ad071e36b86d3041904861078a99024106ee1c581b3857608d20d3ce4122a5065e31080a08313149c7cd4079856601e20bcc6452251052e2a78720825f062494f40c982aa09c205cc075065902c60078f78804b1c4c01240ad8cc20fd2048c3830f2d010653d8091017202b400e8c810396144c0588c2f262a01045db40918122327a05cc0910126327a056cc81039602b42898a7a815b29ec05680b1803a32042928091193e02e463a40ad83960d9c1b28c81012202b464f8c0716fa1c345128501191611e4c6b40ad9f0e072a048c0911902072c00e8a7b058e326c289852b30164f0c3dc94030d3d024600e8c8114f6072c289852b0295013604f8159038e4032025c615070e55444da40498fca065c6eb8485070e52d2023c8d70e1a0acc1938853061d00f606d80e31c360c2481295508037006c0d6403ba98e49b2003c6f1000d00a63898559034e14a2003c7072d0656040d888c0800b4cc40ea84688007060c062400180760004ae681f08003000426d803b0006643435740038006081c0028307000e129400084db00760134025802900fe5514be390db04fe4422003c207037600ec01e8007005201fc1eb90f4800f001401d80b1321a01b4ad095b702f1000e05682068003081c01d800500920c0c18082f7060e032400084c107e225fc4514001800a00f47339229000600043fe83bc800700f401d8f4f025e43d4ae59162800300f47a78207000e000c0008047009a012cb3882cd23525c1c17482090ade161495080912512107c1d340c9840e001417b923100763d7c06492010092000c000804b036659c416691ad2e0e0824b5b8239299a43fa0d9c03b1496572c87f40498de2081c01d8005007a0c0c18082f7060e06cc02488a303764a3c1f88e7d0fdd06ce3788e67255210640d898448093130473e84ce807700ec02481b3218901260028303009102b617b8004809307ec0d9800505ee0c1cbb980ad009211a410981bb03c9084e10982171b16268210bc039007600f410b8c2d134a269c329847b0ad5085e1c090e8842708ac01d803d125e087c49e894312b224b44a682a90db611ec37e86532f2507960bc80cf1b665b820bccf2b0145012600280ad060e5dcc17b830103f606cc01e90e921ea368c86d8457089e15a4024825909e9012688490f91b4643a4868867900922e9c34990712659012602380490472175c1628288815b00140f284c108ae0bdc183802502f2654cbb981fb042e0f1c0568d15119613d4023804923ce488493b8f43234a4a046de82130e2e0a2a10bc1e52cf6001426086ae83f706ccadb800503f60c0c103c1b3007643120fdc1b303e2033c9c480ae83e306cc795891683cb06cc01e90f4836706cc00240638b825e240314151a50640540a8909e83bf182c30b8e1e83bb260c62683d283b3298c05540b58cea02d20ebd73700ba230c7b98528839b1524005413b80121204aa196470de204ec35741c782ba006a0b7c5172e46205c24d40d981b2176c2ec85d300c205bc27c801319ae034c88986832f2a1d2a06cc73f01b107163ad92ed0be603b202fc05f136106ce03f93c081531c4c054848901b60be42808f648323064410e41a7897a3d920c8c50101d902e600780b88317086c5ba8b792a822dea02ac69700aa1a52078c65101e1028e0518a7282f30324068825903ae654cbb141638322440a0afd0b31ca2440a051c0a314ce07f4540815f14ae058c6dc8a4c82c7028c2528d9314ea057c52b8a6703fa028c54086fd1a3223e497a896f14c21edc9cb88fd114e23ec104865b03e2245c3aa847b28e629bc5df8a770abe) (ReplayFast.packedGroup 6 0xd4c01dc77d03f900a605a8025003a07e43ad85570052000cbf79393095e051406d827c805302d42ab8029004a00743ad895f060a04ac2498130805302d42ac401b816a00941c482bb012e1d6c00d987f012a0cdc0368115018a54f46b8806905ea1c4433499530c7e0c3c215808d08b9006e05a8025012600742ab85590052006c0a2800305c100a68c1910b2a7a039a001c33f0005009601d802904720aec0fc8351003a1d6c01e80250e2663ac29a823f024a01fc00f80b51295009601e8025003a018c01f806b0f3602d404191dc80d700ec0148239004a0aec0fc83510eb6036cad093272b8e0efc14482cc80c700f415d81f906a2018cbbc86ae80c700f401281f925d2024c00e805f02960d7201ec0290472009404b987f00a2025408a809a807700a411c8025057607e41a892e90126007404b803d070601ac13980a102ba61fc9358051059e20bc031830926425c0c6308c011a2a69ec7cb85490075028604b8093004a00a400e81f925d200f403582730706366c01280930245026e101932080d7007415d823903fe01ac04d894b02960db2035c71330fe025407c830c807b024c01e81c080c70aec11c81ff003a027c7d18ff730fe49ac41785492e060f54079403d807a024c0d58024807b025c04981f9003a31bc0e592e906a61d8c47393cb1c2e321a014c029007a083c014803d004a00740b08bb0807b00940fc92e906a6007404b8d3f007a072c0b0806b088e018c493807b8a66318a035c67100d60074012803d02c2025c0e58d3f03f24ba41a982bb06a2111c03d892701522a1203dc2bb03f20d44bf786710eb617cc035801d004a00f40b08d3f25d2025c18382cd04ee0a8c106814b0152446c54286112c3e108c629406b803a009401e8161012e072c69f81f925d20d4c28f8447124e020c13b403d9a7e0094049875b007a061400e81230be601aa01ecd3f004a00743ad803d0be60614035c52b03d608440359402807b061469f801d0a56018c05a81e703d607b43b785b703c24b4cd4181fa8053024c0148bbd007a0702031c2bb03f20d44bf792e90eb6087c183827704760a5c300814b0462049201ec093004a321c15d81f906a24ba41a9801d012e072c289876311ce4f2c70b85e918de31ec33880a8805307e497480250012024c091851f190e0d4c00e80970eb600a401e85f30382072c31089f10142314201ec1e317ee2f540e38196805307e401280090126048c28f875b01060a4413b824a804b024c15d81f906a20074bf7939300f6147c01f8029004a02d454085450a92087c13b8a57120a196cac588fd11fe209c3fc803d00c614f4094823501c6591c98b8429047d018e52b851f057607e41a893932fde4ba41a9801d0eb61c4c29a84bf063e08848a1823f01de03e40ad8587013e1b4454b81f513e22a0a01ec277043e0aec0fc83512fde00743ad820908260a440bc853d024a1c4c4fe80db062608fc08284d70b420b4c0d381f307d6569422a4025805201ec01f8093057607e41a8809700c661fc2a3926b00a20324322983f024a009401e81c50a7903269c980a582ee551a031c01d00c614a2014c07b007e0aec0fc83510126025c04180b5014a14f4ae58028814b01ec04180b5057607e41a895c701c6036c3ad803f2726025c22c86450c7e02942a3926b2a8d02962ae8f6532da2502041c2bb03f20d44ae3803f2fde1d6c10f817108b208c203dc2bb03f20d449c9809325d2025c052987f24d601ec03f96f32b9659e406b812503ba071408e898301c6364c041814b2a8d020e51d8a7280f70294028809730fe0aec0fc83512fde024c10480c9047a389441780830526036c081812500f60952149d95332b606f212ac01924764a0c80a8f69039e391a11ec01d061a1c4c6c9815081930294028809730fe0aec0fc83512fde29849748353012600743ad80b502962a0410f827714ae00f44bc80c8814b0aec0fc83512fde024c04b8a6125d20d4c00e875b047a252c05a814b1502087c13b8a57120a25e405280db0193049414f82e302062a5c0fa914f150502967f980c9014908f615d81f906a25fbc974801d012e01fc09280db00be02d40a585551eca05c43068941043e0d2c95383208463183410f875b012e07e4a428255086208c4b0f82a482e307e43ad82cd052e07fa080d7fb0a82601c0fc97f105260a2c04b89872c3e0c7c1cf875b068a25041de409783f20da404b80b505ca025c05a823d063e07e41b4934930e21d6cbf78100812f0da404b8171040f1fac4c4417186d207e49a4809700a249ac1bd82b5144a031401f820701264bb40b84207843e0cca0b8c00b00a249ac10380850f1604fc0b84097812e0d6c01f835686b7025c1b481f930e24d240c1801d06b200fc257435985e626221abc3690189025e1b492ed0156002c04981f926920dec15a8a25010a025c0b8c17115021dd453b434b89ee13ec14c40cb9896056475280cb07ba50fa154ce5b00390276093809c837338742084187830e3d0204ec1b9013a0aa207dcd6f03a9027607d809d0a820d3207dc1b901f5097e08a809481f703ec12f809d0a9e04221a3c153203d0b3e08e8094805b286caa3802d2dc10aa612f800a8247002429e409d803a299c53082a9013a0d0416781fd0db60d641a38ab502462ae21a3c01d14ce29840fe8359059e)))) (q (q (ReplayFast.packedGroup 6 0x14406787f12b9a02bc040834f01da000c383830f031e099a002c00503660272002c01f003a00443f880cf02da0474114830900620094159879108d2001496c81752b6e09a435f821d01ca088c48c89d6806743ec07d8018804b368c01987590d8e1aec3ad801f24d60144012806d1c1e045408d845313ad00963ad809d0d8a0074c21816d019e00946ab81531ad500ce6d1801f003a36440aa81571ad6035c6ab401f803e00ec6ce8015003e00ec30180330eb2622c0818da2807700ec00f4033806600ee2a08da68067367400a826c803f1abc00e801f1aca20e401d809d008a152c00784f909d2000c1799845060a1414076824700661bb41a6907d14c20c746a44045803a007c41c8d650076027427c80348077046437881b1060a1ed201ac0030501007e00f84e90d5d007e00e801f013a00d41548147007607241cb8045075e031410a8a4c808b050412e80d1017900ee04e801d01da000c01d84f90aa900ee2a0895e806b007c04e801d006a59cc06a839705fe0bcc530834f0c0e183c13281f92a4a10ac123813500de0c740ce8d48806b02740768003135e15640b48554803f00ec2aa803b05d6028c15a86f1006a04c4adb8711060a395c00f8350806b00ec17584f9014661c400e82a9028e2914526804500de03441d7821503920cf401a826d05a20a441718431102e0eac05b404585d60074522803504da3b7c180403b8a8200744af8541129e1bc400e8131060a045a019c6b90de21b8c019834e806b02d44af4033800603b2014c21b00c2145c3ac800f015a08ac014800305ba0d2c2e1855d013a049cc21811b0de2478451182450f2100a603e8329015a003c018875900c2576c73d80290536034c29489990a2e5c8c18084310e12123424a847d136a05f40254029815a01f401895db1cf60ca43ac821b00c2094c20497f3005226640b740298e12095a012c47f0de237a418181de803f183c30c845b2a49004605980108017093c001c003004a0e241bd8093003a025c00f833f299a00a4019800b0a5601ea005c00b012e024c012838900060dec0148123142200d404985410006025c012837b0712007c19f80290246297201ac0930016000c04b802506f60e2409f80288017025c04980250712000c00f833f06f600a4091800b0a820222019c24d0016321c091801d0a8200ec92e8fe50a26029a014c01d14ae040c5408a6114fa562c47d889d11fa21d40148a710dea562c47f87f9013e056c01c81590222562c47c939711fa21d453a840101965bc46e940298dae1bd438e8a7114ea245c18c83170195007e001802507120dec049801d0576025c0fc834f06a600cc01a8a6100520504ae68529003e136c17481d50b5e2a04538804504162ad49ce8a8e808b1b5c42f4029812600d45408033012600d400e80250712295c04b8003057607e41a7810306a62984022853d2b1623e43db8029041622f4d418abe8053562c47c87b711f6227437a8028808b405404f8a70806b00cc0018093012e048c01a8095221609444eb40358126000c01981232216024c001803313ae04ac16c4033857607e41a78003004a0e241bd8093012e15040198123008a275c01a84e90aa9011604b82bb012600941c4800303f20d3c1bd8033024615045e3403b93ae13a409d4033816a087c1a98a57020604b4ac3865b11fa23e43db80330d361bd437d820b158e1d8445e85f103b22afa019c12d0206561c47c87b711f622745308353005329c453e81fd0dae45b445e826d032a29da00fc08500762a0200dc3370189000e01283890126025c001851f0a6a00fc00d803306f6007c136802b0c9a00a2015cc870a2614440e94029a31200a200fc01d003e01140158120808b321c63d8ca30382527c62f402b8ca2562c47c87b70052072ca87402983c206146648210803f298452b8a812b1623e43db8937040208146b381ee8037000c01f81f90eb6087c00f82910036151c2a4802b220e04f4136401b843e006c02e834b0a51006e00d81f900061d6c10f8459007e007c1488545005200941bd83a304d900ae0128097067e4c742da88f48053591c00e80970eb606fc2c48353024a420c47a401b804a0bcc001854520660c0c0fc875b043e116401f837b057602ec1d1801b03f21d6c166840d0522087c01e849b053e2514bca401b804a000c04b8a6103f21d6c10f8459059a11341818ddf060a0bcc2a2840d052200fc29a843b00ea01dc1ec976701fa1ed401593170dda06841368f4b0e9a0d52001c0450d5e13dc049801b008a1abc11a81f90eb60a4404b82bb004a0e2416680290006046418283030a82087c00e829902020a2ca9e806302be0cbc130832300de0ce42f189450afe141414f40638a8213a413688d5035a145407b400381261abc2a0821f004a007404b81f900c6000c2288a45028e0c8c14581b709d209b4795813713ba03da031c025003a359419f834b0201011604b82bb004a0e2400d81f90eb60b3414880290a8208d410f88bb0aa211740228323051e422424d4045812e0aec0128389003607e43ad82cd0052154411a821f117649ac206801f0492610c12885410eb60a441858045007b1214aa34029846a087c02e8285011e07940eb81f108a211741a589f7129e045412880c1011a053200dc02507120dec049801b150200a419b80c5010a) (q (ReplayFast.packedGroup 6 0x48c14680372b42036c1d29033242624641f480bf044e0a2412d839a800b00141b4812700120002023c7130a0d01160d89778807720dc0104031a2f6053c0aa81b8805f017c00e402183fa008401880a3005e000c1988061049e087c183803b00ba0364143402f806200bc66280a30042011c02288f9272e29d49bc8a7314de11ec15883fb0a15011e018802114ae011c0308a7514e60074017809111f24e5ccfa8a6e807700bc00e8a57070600c4662877b0a7a00ec00086fd299a26f40268a96808f00bc00e8383149a18bc0188cc51cca29f47ef8a7514e61434136847b008e0624538404780420ada01dc031005e2a94628939d152900c653a803100420c540018a4d005e00742958045006223e43db92f307922982018c02f004202741a086f114fa1bd4369801d0a56556c274850d2a8500be0108011150100860fe802f0146024c5408031003a14c4ce388f90f6e0124286826d007600bc051835300424bb419280030e0e52fc51099e328ba011c05c9740807740ac45e803b14c1012629899c711f21edc31089370eca4744530835302e500c6539802f805e0cac010802f00060c9453a801d006214ac326802f03fa18849768353256a29f2018c02f01262a02017c09d00421c4c159841b0a0d0086017809301461d643678020805f00c4136802f003a0c740108a7303fa1504024812d338e23e43db88fd0c9a02d427c8a77117a1b6453a8cd507f6240452698cb130100c6017801d063a07f45408ef514e900be05a8a81005e0cac397402f804202d427886e50b5e0c9c540864d003a07f419582b314ce14b453a89c3149a14ac1a994c90f0a0b7c04c8a7680430274017803114ae0084025820100a607dc102809303d2649447e940d00b209ac0fa99f7028628b202cc09303d21d6c2f984fd03dd014e04e8093004207a402582010dfa00c452b8205324a148c23d88fb1102076a025c09d005e012c00140218062295c04e802f0eb600842f9812d14de29d4029887680430274017800300962984010902b11ce4b74096816514e100c60108a61025a07f481588e725ba007439c958a805f02d40fe8a610062295c010902b11de2294410874f149a03b43ce882319ce08640178a770b5e060407897cf14dd00c619d809c804300c4096802103f9014e295801c806300c4025c54112290086010804794e61bf404e824703f21934049875b04de29d43bf887708f623e453793970c8a4cacc378a708043298453986fd048e0274049854100621b6c3268a7904de29d43bf84f910ee0f2c47e8a6f0592229c01098c914ed011600e958b280603a452b403b809229da006c537001a004201cd581050100a604e833f0022048c01482470006087c15f88f4805308d401f9393005200e4167854904c60bf424d4039813a00fc0994029813a0cfc014803f058100a60148039013a0aec04e94cf2a5a298a01cc207024d00a606993250f22073404e802900064bb45314029813a0144069818300520b0ccc1827f14c500a6bf7809d30860474069969b264a00a4005c20d0016066416a80dc8053034c992969b005100d60168067046e02aa019c1511dca3fdc0a990848063027400180b5050100b601a809c8053027438390bd033608cc00d40258006049c0bd401f824e0002008c29d001e08ac049870d0062235c0b580110146049c00f87eb065a08740708108803f02741598469267a087443382ca8023028c09382ea800b0cac04e4001803e001400090ff0aa2442a000c005005a000487c80c71db10006086801f000a000401287c309ce221c3ef8011022a046c81490db1cfe073c07582c51b16434411290e28023001400f801d308605b486880cf039e070c86d90c505e20bdc0084025800a0434014801f004a00ccc21816d21a243e40678f9522163b64000854100ae016c540808b0352436c12c87ca8067136c0008115023640a486d910b0e2e150405a9109256e126c87c824921a2073c3a685670876541c87a402d800a0fa487c4029803e001400087150052154412790ff21f20fa401690d1019a19e4884873b21b6044c0e787c2800300dc0008f94805b001400f802921f2154487f85410e2a610c07f81152052015c0c94029800a442a012c005001e442a002c01f24d6007400280d7005215442a0800f004a097c18e810308ba5edc263988b005900960148541003e154400280250d9e1bc400f80252c8e1c8a014c01f000a0454c2180d7003a3e6439690fb003200cc76e8157088243ac179830321ba431c700810b0486019452d960b1f9a42fc87887d507d2014c880854d0279001600f801d0052153c002827880631c341384005803e00a42a6854f000a014406787f1020e05b407f9101003240b476e90dd21f612a401c80f5039e030a014c031000a007c028926b003a00a406780b100760c74081807931d6099a01dc01f019e05b40588059052a00ae00e81ad150a06aa014c03105661bc4012801d02c600ec01484ff0056003ca8a402b803a2a142d8802a80770acc3788025003a13fc18e80a3001e3552014c01d02c600c415986f1004a007c27f8a85005200ac007870d008e13ac1388069066e35c2014c5b1001e011c73d802900d20124644910c8063027400e80310076000c0dd889904dd00ee0768247068e3e3a018c09d057656dc0dd8005003e) (ReplayFast.packedGroup 5 0x4419f8015024a021c0c68019002e0d6412f401994ba04fc0444017824e00342a880930a8200140d24015afde27d400180e305f20f7c123819d0e4a02240158f3508890046006855124d6049c2a09393057600441a496132cca00f2008c00d0006049c2a0800b13ea03b400886cf105d004600180ed0de20d0c2a8926b00a25fbc9c989f526420b6c511808705c6047c15689c6801b002c00297ef024e024c15d89f5001a0cfc1c48011002a5bcc00b83590de2000c53182ef0a9a49ac02883df05ce1afc0cf848f057a63ec4eb8a3c802f000c1404015801a002c00180348023049c006833f1ecd00360028127057627d4001800d0aae004402280db01da043a008c005005e0036093800b000a0074028926b001a00cc03f990d0fe267ac1d58671061209ec17d400d857627d412f8047105d002e0028127012627d4001801d016a005401683891a7e002c02882c300d200646fe82b902aa055c16b80d71219002e00e8557008a017a002c1270126002c0028015024600fc008800c802b000c00e804304ea0c6c16383348023014400182c3134601a46f7400d807e1e6a002c00b024e024c0919393007e27d400182b7001a004407683430de2001422c95c7042e038ccb7400580060024bf781270126048c01f800b001a00441a18005046a0adc9c9879b00a249ac2a3801505f60c440ea87110b42241a00ad26b0fd60292008c2bb00064bb41a482ed14c60b02006c003024e024c01f8123046a002c15b97ef0a3e0cfc1c480290082017402a8217123e062a005c1270126048c01f8009016a15142a497ef0006007416080ed046e0d0c378800508924772002c9f52b42036c0138073053e085c0cf4003800a00540028003024e4bb4006805124d60044062801b300e081c3f5893504be002a008c00d0e0e15242a3804e801b13e44a7800305810016001801f2b7a00140128241013a000400e8011001e00fc09a800d03463e6401d9107013e0cdc00b822e804b000c0a4801f80066184001800509ea0e4486f8005072213d400090eb0a82152487381392155001600195b7013a001400f80032b6e027400094bf0049007ea5f80b4800b0a9c001c003006e000428f803f00ad000e0028003004a007a01bc005002b000c0934005802a00142a48015000a151c383804e800b00540028001003e0cfc4178369004642f200ac0130e0e1504007803706d2007c09381230096012400a81d080970e440d740498fde60540b382a0806f1504175809d05760a0c2a080050e0e007419f84a3009201fc01b8545030d0126bf7888c806f15040978f412fde093c0078005041200740c385b923ba))) (q (ReplayFast.packedGroup 3 0x24000812714a20072004c001024e004400180050002002c1278213024e024c00e8009044e0efc762822d0c3e6aaa005c5592f1214a2000c001007e0014001800b001a003c12780132b6e084cc2b8015800600741169aab0de669f2009c003043a0d32006c00b00260012005c00d000100160028001001600362a4817a80170014000803f05d500160938005001a15040058011803a00441b682c08023007403f81250746036c018400b824e00342a085510016035c03f87f133d6591c0cd400b801a154400181270a82002c4fa8011036a298c09292ed01c665c40764011801a15440288127012615040058005055e) (q (ReplayFast.packedGroup 2 0x4bb4a5f8a63059e008c12f82470e4a0c3c0de800b002a0aaa005c6e302fd00260038005000615042a68038800f00144d78001000a1c1c0018007001201fc09280e303220b02003c0050e0e0004093809313ea000c1c492ed01da064419380072d0658ec06f816900e20dcc008839f0dca15ec36081228013) (ReplayFast.packedGroup 1 0x840008003000e0014383800901da08dc0c8832702ed002600097ef0012000c0038051000a1c1c09380930576)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38271 : (runProg 6 (evenMask 217) (s38271,get4 s38271 0) p38271).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [48] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h10 h13 h32 h64 h70 h74 h78 h79 h91 h96 h104 h106 h109 h112
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R u10 (R u4 (R u1 Z37 1) 4) 10)
  have good : Claims4 f s38271 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3472,(R Z7023 u104 104),(R u1 Z8 1)⟩,⟨(R u117 Z1065 117),(R Z4626 u109 109),Z7679,(R u117 Z1065 117)⟩,⟨(R u53 Z1885 53),(R (R Z5341 u32 32) u96 96),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2738 117),Z6462,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3719,Z7262,(R u65 Z213 65)⟩,⟨(R Z1203 u32 32),(R (R (R Z4837 u32 32) u78 78) u96 96),Z7794,(R Z1203 u32 32)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R (R Z5628 u32 32) u96 96) u109 109),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2890,(R Z6686 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u10 (R u4 Z548 4) 10),Z3886,(R (R Z7391 u13 13) u64 64),(R u10 (R u4 Z548 4) 10)⟩,⟨(R u91 Z1381 91),(R (R (R Z4980 u32 32) u79 79) u96 96),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u112 Z2287 112),Z5809,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u121 Z3026 121),(R Z6803 u70 70),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z864,Z4230,Z7486,Z864⟩,⟨Z1569,(R (R Z5125 u32 32) u96 96),Z1569,Z1569⟩,⟨Z2602,Z6224,Z2602,Z2602⟩,⟨(R Z3233 u64 64),Z6914,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3531,(R Z7179 u13 13),(R u65 Z25 65)⟩,⟨Z1104,Z4694,Z7702,Z1104⟩,⟨Z1939,Z5416,Z1939,Z1939⟩,⟨(R u53 Z2755 53),Z6514,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z302,Z3775,(R Z7292 u64 64),Z302⟩,⟨(R Z1232 u96 96),(R Z4857 u78 78),(R Z7820 u104 104),(R Z1232 u96 96)⟩,⟨(R u106 (R Z2187 u74 74) 106),(R (R Z5650 u32 32) u96 96),(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u57 Z2918 57),(R (R Z6725 u70 70) u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z595 u74 74),(R Z4026 u78 78),Z7430,(R Z595 u74 74)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5001 u79 79),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2412,Z5855,Z2412,Z2412⟩,⟨(R Z3078 u64 64),(R Z6830 u70 70),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z914,Z4311,(R Z7530 u64 64),Z914⟩,⟨Z1712,(R Z5200 u109 109),Z1712,Z1712⟩,⟨Z2649,(R Z6282 u13 13),Z2649,Z2649⟩,⟨(R u112 Z3293 112),Z6936,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3593,Z7199,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1134,(R (R Z4745 u78 78) u79 79),Z7734,Z1134⟩,⟨Z1986,Z5555,Z1986,Z1986⟩,⟨(R u117 Z2787 117),Z6562,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3809,(R Z7323 u13 13),(R u4 Z341 4)⟩,⟨(R u121 Z1279 121),(R Z4892 u78 78),(R Z7840 u104 104),(R u121 Z1279 121)⟩,⟨Z2224,(R Z5685 u109 109),Z2224,Z2224⟩,⟨(R u121 Z2938 121),(R (R Z6763 u64 64) u70 70),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z672,(R (R Z4090 u79 79) u109 109),Z7450,Z672⟩,⟨Z1479,(R (R Z5033 u79 79) u109 109),Z1479,Z1479⟩,⟨(R u112 Z2483 112),(R Z5989 u70 70),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3099,(R Z6852 u70 70),Z3099,Z3099⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z4462 u32 32) u96 96),(R Z7604 u64 64),(R u4 Z973 4)⟩,⟨Z1790,Z5257,Z1790,Z1790⟩,⟨Z2679,Z6340,Z2679,Z2679⟩,⟨Z3353,Z6964,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3647,Z7238,(R u68 Z161 68)⟩,⟨Z1165,(R (R (R Z4786 u32 32) u78 78) u96 96),(R Z7765 u64 64),Z1165⟩,⟨(R Z2027 u104 104),(R (R Z5599 u32 32) u96 96),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u117 Z2834 117),Z6634,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3862,(R Z7358 u13 13),(R u65 Z430 65)⟩,⟨Z1336,(R (R (R Z4924 u32 32) u79 79) u96 96),Z1336,Z1336⟩,⟨(R (R Z2264 u42 42) u48 48),Z5738,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u121 Z2974 121),(R Z6781 u70 70),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z4138 u32 32) u96 96),Z7470,(R Z779 u32 32)⟩,⟨Z1517,(R Z5065 u109 109),Z1517,Z1517⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6070,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R Z3180 u64 64),(R (R Z6877 u64 64) u70 70),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u68 Z1012 68),Z4510,Z7650,(R u68 Z1012 68)⟩,⟨(R u4 Z1828 4),Z5298,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2715,(R Z6400 u64 64),Z2715,Z2715⟩,⟨Z3415,(R Z6991 u64 64),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3489,Z7028,(R u1 Z12 1)⟩,⟨Z1076,(R Z4642 u109 109),(R Z7684 u64 64),Z1076⟩,⟨(R u117 Z1903 117),(R (R Z5349 u32 32) u96 96),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2742 117),Z6478,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z225 u70 70),Z3727,(R Z7272 u104 104),(R Z225 u70 70)⟩,⟨(R Z1207 u32 32),(R Z4843 u78 78),Z7800,(R Z1207 u32 32)⟩,⟨(R u121 Z2125 121),(R (R Z5638 u32 32) u96 96),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2898,(R Z6700 u64 64),Z2898,Z2898⟩⟩,⟨⟨(R u10 (R u4 Z557 4) 10),(R Z3982 u78 78),(R Z7395 u13 13),(R u10 (R u4 Z557 4) 10)⟩,⟨(R u91 Z1388 91),(R (R (R Z4986 u32 32) u79 79) u96 96),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2320 u13 13),Z5814,(R Z2320 u13 13),(R Z2320 u13 13)⟩,⟨(R u121 Z3036 121),(R (R Z6817 u64 64) u70 70),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z882,(R (R Z4262 u32 32) u96 96),Z7501,Z882⟩,⟨(R u91 Z1590 91),Z5137,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2608,(R Z6236 u13 13),Z2608,Z2608⟩,⟨Z3243,(R Z6919 u13 13),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3545,(R Z7185 u13 13),(R u65 Z30 65)⟩,⟨Z1117,Z4722,Z7715,Z1117⟩,⟨Z1948,(R (R (R Z5513 u32 32) u96 96) u109 109),Z1948,Z1948⟩,⟨(R u53 Z2759 53),Z6526,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z311,Z3782,(R Z7297 u13 13),Z311⟩,⟨(R u57 Z1242 57),(R Z4872 u78 78),Z7824,(R u57 Z1242 57)⟩,⟨Z2196,(R Z5655 u109 109),Z2196,Z2196⟩,⟨(R u57 Z2926 57),(R (R Z6730 u64 64) u70 70),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4046 u78 78),Z7434,(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u91 Z1429 91),(R Z5008 u79 79),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2416,Z5864,Z2416,Z2416⟩,⟨Z3086,(R Z6836 u70 70),Z3086,Z3086⟩⟩,⟨⟨Z930,(R (R Z4422 u32 32) u96 96),Z7549,Z930⟩,⟨(R (R Z1736 u2 2) u42 42),Z5233,(R (R Z1736 u2 2) u42 42),(R (R Z1736 u2 2) u42 42)⟩,⟨Z2661,Z6294,Z2661,Z2661⟩,⟨Z3301,(R Z6940 u104 104),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3611,Z7205,(R u4 Z145 4)⟩,⟨Z1146,(R (R Z4750 u78 78) u79 79),(R Z7740 u64 64),Z1146⟩,⟨Z2001,Z5573,Z2001,Z2001⟩,⟨Z2806,(R Z6577 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z351 4),Z3828,(R Z7333 u13 13),(R u4 Z351 4)⟩,⟨Z1293,(R Z4896 u78 78),(R Z7845 u64 64),Z1293⟩,⟨Z2232,Z5705,Z2232,Z2232⟩,⟨(R u121 Z2942 121),(R (R Z6768 u13 13) u70 70),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z712,(R Z4100 u79 79),Z7454,Z712⟩,⟨Z1495,(R Z5044 u79 79),Z1495,Z1495⟩,⟨(R u112 Z2490 112),(R (R Z6006 u70 70) u104 104),(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3103,(R Z6860 u70 70),Z3103,Z3103⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z4467 u32 32) u96 96),Z7634,(R u4 Z982 4)⟩,⟨Z1803,Z5264,Z1803,Z1803⟩,⟨Z2690,Z6350,Z2690,Z2690⟩,⟨Z3373,Z6969,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3672,Z7246,(R u68 Z166 68)⟩,⟨Z1174,(R Z4814 u78 78),(R Z7776 u104 104),Z1174⟩,⟨Z2036,(R (R Z5604 u32 32) u96 96),Z2036,Z2036⟩,⟨(R u117 Z2844 117),Z6646,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R (R u10 (R Z462 u2 2) 10) u42 42),Z3874,(R Z7367 u13 13),(R (R u10 (R Z462 u2 2) 10) u42 42)⟩,⟨(R Z1340 u74 74),(R Z4935 u79 79),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨(R u112 (R u106 Z2269 106) 112),Z5743,(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z6785 u70 70),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R (R Z783 u32 32) u48 48),Z4154,(R Z7474 u104 104),(R (R Z783 u32 32) u48 48)⟩,⟨Z1531,Z5072,Z1531,Z1531⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6100 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3197,(R (R Z6882 u64 64) u70 70),Z3197,Z3197⟩⟩,⟨⟨Z1023,Z4534,(R Z7659 u64 64),Z1023⟩,⟨(R u4 Z1836 4),Z5302,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2721 53),Z6414,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3422,(R Z7000 u64 64),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3496,(R Z7033 u64 64),(R u1 Z16 1)⟩,⟨Z1087,Z4674,Z7694,Z1087⟩,⟨(R Z1919 u109 109),Z5370,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2747 117),(R Z6492 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z249 u2 2),Z3733,(R (R Z7282 u64 64) u104 104),(R Z249 u2 2)⟩,⟨Z1212,(R Z4847 u78 78),(R Z7806 u104 104),Z1212⟩,⟨(R u106 Z2173 106),(R (R Z5642 u32 32) u96 96),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z2907,(R Z6710 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u4 Z564 4),(R Z3988 u78 78),Z7408,(R u4 Z564 4)⟩,⟨(R u91 Z1392 91),(R (R (R Z4990 u32 32) u79 79) u96 96),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2357,(R Z5827 u109 109),Z2357,Z2357⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6821 u70 70),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z890 u2 2),(R Z4282 u109 109),Z7510,(R Z890 u2 2)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5168 u109 109),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2613,(R Z6260 u13 13),Z2613,Z2613⟩,⟨Z3247,(R Z6923 u13 13),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3563,Z7191,(R u65 Z34 65)⟩,⟨(R Z1125 u70 70),(R (R Z4734 u78 78) u79 79),Z7724,(R Z1125 u70 70)⟩,⟨(R (R Z1972 u70 70) u104 104),(R (R Z5518 u32 32) u96 96),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u53 Z2763 53),Z6537,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z329 u79 79),Z3789,(R Z7302 u13 13),(R Z329 u79 79)⟩,⟨(R u57 Z1254 57),(R (R Z4878 u78 78) u109 109),(R Z7832 u64 64),(R u57 Z1254 57)⟩,⟨Z2212,Z5662,Z2212,Z2212⟩,⟨(R u121 Z2930 121),(R Z6753 u70 70),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u10 Z664 10),(R (R (R Z4070 u32 32) u79 79) u96 96),(R Z7438 u104 104),(R u10 Z664 10)⟩,⟨Z1447,(R (R Z5021 u79 79) u109 109),Z1447,Z1447⟩,⟨Z2420,Z5914,Z2420,Z2420⟩,⟨Z3090,(R (R Z6842 u70 70) u104 104),Z3090,Z3090⟩⟩,⟨⟨(R Z942 u27 27),(R (R (R Z4438 u32 32) u96 96) u109 109),(R Z7565 u64 64),(R Z942 u27 27)⟩,⟨(R u106 Z1752 106),(R (R (R Z5239 u32 32) u96 96) u109 109),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2667,Z6309,Z2667,Z2667⟩,⟨(R Z3312 u96 96),(R Z6945 u64 64),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3633,Z7227,(R u4 Z153 4)⟩,⟨Z1156,(R Z4757 u78 78),(R Z7753 u64 64),Z1156⟩,⟨Z2018,(R (R Z5589 u32 32) u96 96),Z2018,Z2018⟩,⟨(R u53 Z2810 53),(R Z6606 u104 104),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3835,(R Z7340 u13 13),(R u68 Z366 68)⟩,⟨(R u10 Z1305 10),(R Z4901 u78 78),(R Z7851 u64 64),(R u10 Z1305 10)⟩,⟨Z2236,Z5720,Z2236,Z2236⟩,⟨Z2946,(R (R Z6772 u13 13) u70 70),Z2946,Z2946⟩⟩,⟨⟨Z722,(R Z4110 u79 79),Z7458,Z722⟩,⟨Z1499,(R Z5050 u79 79),Z1499,Z1499⟩,⟨(R u112 Z2499 112),(R Z6022 u70 70),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z6868 u64 64) u70 70),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z989 4),(R Z4482 u109 109),Z7641,(R u4 Z989 4)⟩,⟨Z1814,Z5282,Z1814,Z1814⟩,⟨Z2697,Z6362,Z2697,Z2697⟩,⟨Z3380,(R Z6976 u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3682,(R Z7251 u104 104),(R u68 Z170 68)⟩,⟨Z1179,(R (R (R Z4827 u32 32) u78 78) u96 96),(R Z7784 u104 104),Z1179⟩,⟨(R Z2052 u48 48),(R (R (R Z5617 u32 32) u96 96) u109 109),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u117 Z2848 117),(R Z6662 u104 104),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z514 u27 27),Z3878,(R (R Z7376 u13 13) u64 64),(R Z514 u27 27)⟩,⟨(R u91 Z1372 91),(R Z4949 u79 79),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u112 Z2274 112),Z5752,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z6789 u70 70),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4174,(R (R Z7478 u64 64) u104 104),(R u1 Z814 1)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5102 u32 32) u96 96),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2576,Z6182,Z2576,Z2576⟩,⟨Z3205,Z6903,Z3205,Z3205⟩⟩,⟨⟨(R u53 Z1038 53),(R Z4592 u109 109),(R Z7666 u64 64),(R u53 Z1038 53)⟩,⟨(R u68 Z1853 68),Z5308,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2725 53),(R Z6426 u104 104),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3428,Z7005,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,(R Z7173 u13 13),(R u65 Z21 65)⟩,⟨Z1098,Z4683,Z7698,Z1098⟩,⟨Z1931,(R Z5394 u109 109),Z1931,Z1931⟩,⟨(R u117 Z2751 117),Z6502,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z281,Z3739,Z7288,Z281⟩,⟨Z1224,(R Z4853 u78 78),(R Z7814 u64 64),Z1224⟩,⟨(R u106 Z2183 106),(R (R Z5646 u32 32) u96 96),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R Z2911 u104 104),(R Z6717 u70 70),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4000 u32 32) u78 78) u96 96),(R Z7422 u64 64),(R u68 Z581 68)⟩,⟨Z1410,(R Z4997 u79 79),Z1410,Z1410⟩,⟨(R u112 (R u106 Z2386 106) 112),(R Z5835 u109 109),(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,⟨(R Z3073 u64 64),(R Z6826 u70 70),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z901,Z4298,Z7520,Z901⟩,⟨(R u65 Z1694 65),Z5179,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2639,(R (R Z6272 u13 13) u104 104),Z2639,Z2639⟩,⟨Z3260,(R (R Z6931 u13 13) u64 64),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3586,Z7195,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1129,(R (R Z4739 u78 78) u79 79),(R Z7729 u64 64),Z1129⟩,⟨(R (R Z1976 u70 70) u104 104),Z5528,(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨(R u117 Z2783 117),Z6549,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z334,Z3801,(R (R Z7306 u13 13) u64 64),Z334⟩,⟨(R u121 Z1271 121),(R (R Z4882 u78 78) u109 109),(R (R Z7836 u64 64) u104 104),(R u121 Z1271 121)⟩,⟨Z2220,Z5678,Z2220,Z2220⟩,⟨(R u121 Z2934 121),(R (R Z6758 u70 70) u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z668,(R Z4080 u79 79),Z7444,Z668⟩,⟨(R Z1472 u13 13),(R Z5027 u79 79),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R u112 Z2435 112),(R Z5970 u70 70),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3095,(R (R Z6847 u64 64) u70 70),Z3095,Z3095⟩⟩,⟨⟨(R u91 Z958 91),(R (R Z4454 u32 32) u96 96),(R Z7577 u64 64),(R u91 Z958 91)⟩,⟨Z1779,(R (R Z5244 u32 32) u96 96),Z1779,Z1779⟩,⟨Z2672,(R Z6326 u104 104),Z2672,Z2672⟩,⟨Z3337,Z6955,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3641,(R Z7232 u104 104),(R u4 Z157 4)⟩,⟨Z1161,(R Z4773 u78 78),Z7760,Z1161⟩,⟨Z2023,(R (R Z5594 u32 32) u96 96),Z2023,Z2023⟩,⟨(R u53 Z2820 53),Z6622,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u10 (R u1 Z389 1) 10),Z3858,(R Z7349 u13 13),(R u10 (R u1 Z389 1) 10)⟩,⟨Z1319,(R (R (R Z4908 u32 32) u79 79) u96 96),Z1319,Z1319⟩,⟨Z2240,(R Z5728 u109 109),Z2240,Z2240⟩,⟨(R u57 Z2951 57),(R (R Z6776 u13 13) u70 70),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z729 u13 13),(R Z4119 u79 79),(R Z7462 u104 104),(R Z729 u13 13)⟩,⟨Z1507,(R Z5055 u79 79),Z1507,Z1507⟩,⟨(R u112 (R Z2504 u104 104) 112),Z6042,(R u112 (R Z2504 u104 104) 112),(R u112 (R Z2504 u104 104) 112)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z6872 u70 70) u104 104),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z1004 68),Z4498,(R Z7646 u104 104),(R u68 Z1004 68)⟩,⟨Z1818,(R Z5288 u109 109),Z1818,Z1818⟩,⟨Z2709,(R Z6377 u104 104),Z2709,Z2709⟩,⟨Z3386,Z6983,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3691,Z7255,(R u68 Z174 68)⟩,⟨Z1183,(R (R (R Z4833 u32 32) u78 78) u96 96),Z7789,Z1183⟩,⟨Z2083,(R (R Z5623 u32 32) u96 96),Z2083,Z2083⟩,⟨Z2878,(R (R Z6672 u64 64) u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u91 Z529 91),Z3882,(R (R Z7385 u13 13) u104 104),(R u91 Z529 91)⟩,⟨(R u91 Z1376 91),(R Z4970 u79 79),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u112 (R u106 Z2280 106) 112),(R Z5793 u109 109),(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨(R u57 Z3002 57),(R Z6794 u70 70),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4202 u32 32) u96 96),(R Z7482 u64 64),(R u65 Z845 65)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R (R Z5119 u32 32) u96 96) u109 109),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2598,Z6202,Z2598,Z2598⟩,⟨Z3209,Z6910,Z3209,Z3209⟩⟩,⟨⟨(R u117 Z1058 117),Z4610,(R Z7675 u104 104),(R u117 Z1058 117)⟩,⟨(R u68 Z1864 68),Z5312,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2732 53),Z6450,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3465,(R Z7015 u64 64),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3475,(R Z7024 u104 104),(R u1 Z9 1)⟩,⟨(R u117 Z1067 117),(R Z4630 u109 109),(R Z7681 u64 64),(R u117 Z1067 117)⟩,⟨(R u53 Z1888 53),(R (R Z5343 u32 32) u96 96),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2739 117),Z6466,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3721,Z7263,(R u65 Z214 65)⟩,⟨(R Z1204 u32 32),(R Z4838 u78 78),(R Z7795 u64 64),(R Z1204 u32 32)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R (R Z5629 u32 32) u96 96) u109 109),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2892,(R Z6688 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z3923 u32 32) u96 96),(R Z7392 u13 13),(R u4 Z551 4)⟩,⟨(R u91 Z1384 91),(R (R (R Z4982 u32 32) u79 79) u96 96),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2316,Z5810,Z2316,Z2316⟩,⟨(R u121 Z3027 121),(R (R Z6805 u64 64) u70 70),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z873,Z4238,(R Z7487 u64 64),Z873⟩,⟨Z1573,(R (R Z5126 u32 32) u96 96),Z1573,Z1573⟩,⟨Z2605,Z6226,Z2605,Z2605⟩,⟨(R Z3234 u64 64),Z6915,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3534,(R Z7181 u13 13),(R u65 Z26 65)⟩,⟨Z1107,Z4702,(R Z7704 u64 64),Z1107⟩,⟨Z1942,(R (R Z5509 u32 32) u96 96),Z1942,Z1942⟩,⟨(R u53 Z2756 53),Z6518,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z303,Z3776,(R Z7294 u13 13),Z303⟩,⟨(R Z1233 u96 96),(R Z4858 u78 78),(R Z7821 u104 104),(R Z1233 u96 96)⟩,⟨(R u106 (R Z2188 u74 74) 106),(R (R Z5651 u32 32) u96 96),(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨(R u57 Z2920 57),(R Z6726 u70 70),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4035 u78 78),Z7431,(R (R Z646 u78 78) u79 79)⟩,⟨(R u91 Z1422 91),(R Z5003 u79 79),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2413,Z5856,Z2413,Z2413⟩,⟨Z3083,(R (R Z6833 u70 70) u104 104),Z3083,Z3083⟩⟩,⟨⟨Z915,(R (R Z4370 u32 32) u96 96),Z7534,Z915⟩,⟨Z1724,Z5206,Z1724,Z1724⟩,⟨Z2658,(R Z6284 u13 13),Z2658,Z2658⟩,⟨Z3295,Z6937,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3594,Z7200,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1135,(R (R Z4746 u78 78) u79 79),(R Z7735 u104 104),Z1135⟩,⟨Z1995,(R Z5560 u109 109),Z1995,Z1995⟩,⟨(R u117 Z2788 117),(R Z6565 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3823,(R Z7328 u13 13),(R u4 Z345 4)⟩,⟨(R u121 Z1280 121),(R Z4893 u78 78),(R (R Z7841 u64 64) u104 104),(R u121 Z1280 121)⟩,⟨Z2226,(R Z5686 u109 109),Z2226,Z2226⟩,⟨(R u121 Z2939 121),(R (R Z6764 u13 13) u70 70),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z676 u13 13),(R (R Z4091 u79 79) u109 109),Z7451,(R Z676 u13 13)⟩,⟨Z1481,(R (R Z5034 u79 79) u109 109),Z1481,Z1481⟩,⟨(R u112 Z2484 112),(R Z5990 u70 70),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3100,(R Z6853 u70 70),Z3100,Z3100⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z4463 u32 32) u96 96),Z7615,(R u4 Z976 4)⟩,⟨Z1796,Z5259,Z1796,Z1796⟩,⟨Z2681,Z6342,Z2681,Z2681⟩,⟨Z3355,(R Z6965 u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3649,Z7239,(R u68 Z162 68)⟩,⟨Z1167,(R Z4794 u78 78),(R Z7767 u64 64),Z1167⟩,⟨(R Z2028 u104 104),(R (R (R Z5600 u32 32) u96 96) u109 109),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u117 Z2835 117),Z6638,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3866,(R Z7359 u13 13),(R u65 Z431 65)⟩,⟨(R Z1337 u74 74),(R Z4926 u79 79),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨(R Z2266 u42 42),Z5739,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z6782 u70 70),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R Z780 u48 48),Z4142,Z7471,(R Z780 u48 48)⟩,⟨Z1518,Z5069,Z1518,Z1518⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6077 u104 104),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R Z3181 u64 64),(R Z6878 u70 70),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u68 Z1013 68),Z4520,(R Z7651 u64 64),(R u68 Z1013 68)⟩,⟨(R u4 Z1831 4),Z5299,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2716,Z6402,Z2716,Z2716⟩,⟨Z3417,Z6997,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3491,(R Z7030 u64 64),(R u1 Z13 1)⟩,⟨Z1077,(R Z4646 u109 109),(R Z7686 u64 64),Z1077⟩,⟨(R u117 Z1907 117),(R (R Z5350 u32 32) u96 96),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2743 117),Z6482,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z237,Z3729,Z7275,Z237⟩,⟨(R Z1208 u32 32),(R Z4844 u78 78),Z7801,(R Z1208 u32 32)⟩,⟨(R u106 Z2163 106),(R (R Z5639 u32 32) u96 96),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z2900,Z6702,Z2900,Z2900⟩⟩,⟨⟨(R u10 (R u4 Z560 4) 10),(R Z3984 u78 78),(R (R Z7396 u13 13) u64 64),(R u10 (R u4 Z560 4) 10)⟩,⟨(R u91 Z1389 91),(R (R (R Z4987 u32 32) u79 79) u96 96),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2321 u13 13),Z5816,(R Z2321 u13 13),(R Z2321 u13 13)⟩,⟨(R u121 Z3037 121),(R Z6818 u70 70),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z885 u2 2),(R (R Z4263 u32 32) u96 96),Z7502,(R Z885 u2 2)⟩,⟨(R u91 Z1592 91),(R Z5157 u109 109),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2609,(R Z6242 u13 13),Z2609,Z2609⟩,⟨Z3244,(R Z6920 u13 13),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3546,(R Z7186 u13 13),(R u65 Z31 65)⟩,⟨Z1120,Z4726,(R Z7719 u104 104),Z1120⟩,⟨Z1949,(R (R Z5515 u32 32) u96 96),Z1949,Z1949⟩,⟨(R u53 Z2760 53),(R Z6530 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z317,Z3784,(R Z7298 u13 13),Z317⟩,⟨(R u57 Z1244 57),(R Z4873 u78 78),Z7827,(R u57 Z1244 57)⟩,⟨Z2198,Z5659,Z2198,Z2198⟩,⟨(R u57 Z2927 57),(R (R Z6748 u13 13) u70 70),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4050 u79 79),Z7435,(R (R Z650 u78 78) u109 109)⟩,⟨(R u91 Z1430 91),(R Z5009 u79 79),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2417,Z5867,Z2417,Z2417⟩,⟨Z3087,(R Z6837 u70 70),Z3087,Z3087⟩⟩,⟨⟨(R Z938 u27 27),(R (R Z4423 u32 32) u96 96),(R Z7553 u104 104),(R Z938 u27 27)⟩,⟨(R (R Z1738 u2 2) u42 42),(R (R Z5235 u32 32) u96 96),(R (R Z1738 u2 2) u42 42),(R (R Z1738 u2 2) u42 42)⟩,⟨Z2662,Z6298,Z2662,Z2662⟩,⟨(R u112 Z3302 112),Z6941,(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3613,Z7212,(R u4 Z146 4)⟩,⟨Z1151,(R Z4751 u78 78),(R Z7747 u64 64),Z1151⟩,⟨Z2003,Z5582,Z2003,Z2003⟩,⟨(R u53 Z2807 53),Z6594,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3829,(R Z7334 u13 13),(R u4 Z352 4)⟩,⟨(R u10 Z1300 10),(R Z4898 u78 78),(R Z7847 u64 64),(R u10 Z1300 10)⟩,⟨Z2233,Z5706,Z2233,Z2233⟩,⟨(R u121 Z2943 121),(R (R Z6769 u13 13) u70 70),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z713,(R Z4102 u79 79),(R Z7455 u104 104),Z713⟩,⟨Z1496,(R Z5047 u79 79),Z1496,Z1496⟩,⟨(R u112 Z2492 112),(R Z6010 u70 70),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3104,(R (R Z6862 u64 64) u70 70),Z3104,Z3104⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z4468 u32 32) u96 96),Z7635,(R u4 Z984 4)⟩,⟨Z1805,Z5266,Z1805,Z1805⟩,⟨Z2693,Z6354,Z2693,Z2693⟩,⟨Z3375,(R Z6970 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3675,(R Z7247 u64 64),(R u68 Z167 68)⟩,⟨Z1176,(R Z4822 u78 78),Z7779,Z1176⟩,⟨Z2040,(R (R Z5605 u32 32) u96 96),Z2040,Z2040⟩,⟨(R u117 Z2845 117),(R Z6650 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R u10 (R Z464 u2 2) 10) u42 42),Z3875,(R (R Z7369 u13 13) u64 64),(R (R u10 (R Z464 u2 2) 10) u42 42)⟩,⟨(R u91 Z1368 91),(R Z4936 u79 79),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u106 Z2271 106),Z5746,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 Z2979 121),(R Z6786 u70 70),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z784 u32 32) u48 48),(R Z4158 u109 109),(R Z7475 u104 104),(R (R Z784 u32 32) u48 48)⟩,⟨Z1533,(R (R Z5075 u32 32) u96 96),Z1533,Z1533⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6172 u13 13),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3199,(R (R Z6883 u64 64) u70 70),Z3199,Z3199⟩⟩,⟨⟨(R u53 Z1027 53),Z4538,(R Z7661 u104 104),(R u53 Z1027 53)⟩,⟨(R u4 Z1837 4),Z5304,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2722 53),Z6418,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3424,Z7001,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3498,Z7034,(R u1 Z17 1)⟩,⟨Z1088,Z4678,Z7695,Z1088⟩,⟨Z1924,Z5372,Z1924,Z1924⟩,⟨(R u117 Z2748 117),Z6493,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z250 u2 2),Z3735,Z7284,(R Z250 u2 2)⟩,⟨Z1215,(R Z4848 u78 78),(R (R Z7807 u64 64) u104 104),Z1215⟩,⟨(R u106 Z2174 106),(R (R Z5643 u32 32) u96 96),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R Z2908 u104 104),(R Z6714 u70 70),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u4 Z566 4),(R Z3994 u78 78),Z7411,(R u4 Z566 4)⟩,⟨(R u91 Z1393 91),(R Z4991 u79 79),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2358,(R Z5828 u109 109),Z2358,Z2358⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6823 u70 70) u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z895,Z4290,(R Z7511 u64 64),Z895⟩,⟨(R u1 Z1663 1),(R Z5169 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,(R Z6262 u13 13),Z2623,Z2623⟩,⟨Z3256,(R Z6928 u13 13),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3582,Z7192,(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1126 u70 70),(R (R Z4735 u78 78) u79 79),(R Z7726 u64 64),(R Z1126 u70 70)⟩,⟨(R (R Z1973 u70 70) u104 104),(R (R Z5519 u32 32) u96 96),(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨(R u117 Z2780 117),Z6538,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z330,Z3792,(R Z7303 u13 13),Z330⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z4879 u78 78) u109 109),(R Z7833 u104 104),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2215,(R Z5672 u109 109),Z2215,Z2215⟩,⟨(R u121 Z2931 121),(R Z6754 u70 70),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u10 Z665 10),(R (R (R Z4071 u32 32) u79 79) u96 96),Z7439,(R u10 Z665 10)⟩,⟨Z1469,(R Z5024 u79 79),Z1469,Z1469⟩,⟨Z2421,(R Z5962 u70 70),Z2421,Z2421⟩,⟨Z3091,(R Z6843 u70 70),Z3091,Z3091⟩⟩,⟨⟨(R Z943 u27 27),(R (R (R Z4439 u32 32) u96 96) u109 109),Z7567,(R Z943 u27 27)⟩,⟨(R u106 Z1755 106),(R (R Z5241 u32 32) u96 96),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2668,Z6310,Z2668,Z2668⟩,⟨Z3317,Z6946,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3635,Z7228,(R u4 Z154 4)⟩,⟨Z1157,(R Z4764 u78 78),(R Z7755 u104 104),Z1157⟩,⟨Z2020,(R (R (R Z5590 u32 32) u96 96) u109 109),Z2020,Z2020⟩,⟨(R u53 Z2817 53),Z6610,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3837,(R (R Z7342 u13 13) u64 64),(R u68 Z377 68)⟩,⟨Z1310,(R Z4902 u78 78),(R Z7852 u64 64),Z1310⟩,⟨Z2237,Z5721,Z2237,Z2237⟩,⟨(R u57 Z2947 57),(R (R (R Z6773 u13 13) u70 70) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z723,(R Z4112 u79 79),Z7459,Z723⟩,⟨Z1500,(R Z5052 u79 79),Z1500,Z1500⟩,⟨(R u112 (R Z2501 u104 104) 112),(R (R Z6026 u64 64) u70 70),(R u112 (R Z2501 u104 104) 112),(R u112 (R Z2501 u104 104) 112)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z6869 u70 70) u104 104),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z990 4),Z4490,(R Z7642 u64 64),(R u4 Z990 4)⟩,⟨Z1815,Z5283,Z1815,Z1815⟩,⟨Z2703,Z6364,Z2703,Z2703⟩,⟨Z3382,Z6978,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3683,Z7252,(R u68 Z171 68)⟩,⟨Z1180,(R (R (R Z4829 u32 32) u78 78) u96 96),(R (R Z7786 u64 64) u104 104),Z1180⟩,⟨Z2053,(R (R Z5619 u32 32) u96 96),Z2053,Z2053⟩,⟨Z2857,(R Z6664 u104 104),Z2857,Z2857⟩⟩,⟨⟨Z515,Z3879,(R Z7379 u13 13),Z515⟩,⟨(R u91 Z1373 91),(R Z4951 u79 79),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2276,(R Z5790 u109 109),Z2276,Z2276⟩,⟨Z2999,(R Z6790 u70 70),Z2999,Z2999⟩⟩,⟨⟨Z833,Z4175,Z7479,Z833⟩,⟨(R Z1548 u96 96),(R Z5107 u109 109),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2581,Z6193,Z2581,Z2581⟩,⟨Z3206,Z6905,Z3206,Z3206⟩⟩,⟨⟨(R u53 Z1039 53),Z4598,Z7670,(R u53 Z1039 53)⟩,⟨(R u68 Z1854 68),Z5309,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2728 53),Z6440,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3430,Z7006,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3506,(R Z7176 u13 13),(R u65 Z22 65)⟩,⟨Z1100,Z4686,(R Z7699 u104 104),Z1100⟩,⟨Z1933,(R Z5395 u109 109),Z1933,Z1933⟩,⟨(R u117 Z2752 117),Z6506,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z289,Z3741,(R Z7289 u64 64),Z289⟩,⟨(R Z1229 u96 96),(R Z4854 u78 78),(R Z7816 u64 64),(R Z1229 u96 96)⟩,⟨(R u106 (R Z2184 u74 74) 106),(R (R Z5647 u32 32) u96 96),(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨(R u57 Z2914 57),(R Z6719 u70 70),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4002 u78 78),Z7424,(R u68 Z589 68)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z4998 u79 79),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u112 Z2388 112),(R Z5836 u109 109),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R Z3074 u64 64),(R Z6827 u70 70),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z908,Z4302,(R Z7521 u64 64),Z908⟩,⟨(R u65 Z1698 65),Z5183,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2645,(R Z6274 u13 13),Z2645,Z2645⟩,⟨Z3261,Z6932,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3587,(R Z7196 u104 104),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1130,(R (R Z4740 u78 78) u79 79),(R Z7731 u64 64),Z1130⟩,⟨Z1977,Z5529,Z1977,Z1977⟩,⟨(R u117 Z2784 117),Z6553,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3803,(R Z7316 u13 13),(R u4 Z335 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4889 u78 78),(R Z7837 u104 104),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2221,Z5679,Z2221,Z2221⟩,⟨(R u121 Z2935 121),(R Z6760 u70 70),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u10 Z669 10),(R Z4086 u79 79),(R Z7447 u104 104),(R u10 Z669 10)⟩,⟨(R Z1473 u13 13),(R Z5028 u79 79),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨Z2444,(R Z5974 u70 70),Z2444,Z2444⟩,⟨Z3096,(R Z6848 u70 70),Z3096,Z3096⟩⟩,⟨⟨(R u91 Z961 91),(R (R Z4455 u32 32) u96 96),Z7586,(R u91 Z961 91)⟩,⟨Z1782,(R (R Z5245 u32 32) u96 96),Z1782,Z1782⟩,⟨Z2675,Z6330,Z2675,Z2675⟩,⟨Z3341,Z6956,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R Z158 u2 2) 4),Z3642,Z7235,(R u4 (R Z158 u2 2) 4)⟩,⟨Z1162,(R (R Z4776 u78 78) u109 109),(R Z7762 u64 64),Z1162⟩,⟨(R Z2024 u104 104),(R (R Z5595 u32 32) u96 96),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u53 Z2821 53),(R Z6626 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3859,(R Z7350 u13 13),(R u65 Z424 65)⟩,⟨Z1325,(R Z4912 u79 79),Z1325,Z1325⟩,⟨Z2242,(R Z5729 u109 109),Z2242,Z2242⟩,⟨(R u57 Z2953 57),(R (R Z6777 u13 13) u70 70),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z731 u13 13),(R Z4120 u79 79),Z7466,(R Z731 u13 13)⟩,⟨Z1508,(R Z5056 u79 79),Z1508,Z1508⟩,⟨(R u112 (R Z2505 u104 104) 112),Z6046,(R u112 (R Z2505 u104 104) 112),(R u112 (R Z2505 u104 104) 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R (R Z6873 u64 64) u70 70) u104 104),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z1006 68),Z4499,Z7647,(R u68 Z1006 68)⟩,⟨(R u4 Z1822 4),(R Z5289 u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2710,Z6390,Z2710,Z2710⟩,⟨Z3388,(R Z6986 u104 104),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z175,Z3692,(R Z7256 u64 64),Z175⟩,⟨Z1185,(R (R (R Z4834 u32 32) u78 78) u96 96),(R Z7790 u64 64),Z1185⟩,⟨(R u57 Z2095 57),(R (R Z5624 u32 32) u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2880 u64 64),Z6678,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u91 Z535 91),Z3883,(R (R (R Z7387 u13 13) u64 64) u104 104),(R u91 Z535 91)⟩,⟨(R u91 Z1377 91),(R Z4975 u79 79),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u112 (R u106 Z2281 106) 112),(R Z5794 u109 109),(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨(R u57 Z3010 57),(R Z6796 u70 70),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4203 u32 32) u96 96),Z7483,(R u65 Z849 65)⟩,⟨Z1553,(R (R Z5121 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2599,Z6206,Z2599,Z2599⟩,⟨Z3211,(R Z6911 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u117 Z1059 117),Z4614,(R Z7676 u104 104),(R u117 Z1059 117)⟩,⟨Z1871,(R (R Z5327 u32 32) u96 96),Z1871,Z1871⟩,⟨(R u53 Z2735 53),Z6453,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3469,Z7018,Z3469,Z3469⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3486,(R (R Z7026 u64 64) u104 104),(R u1 Z10 1)⟩,⟨(R u117 Z1069 117),(R Z4634 u109 109),Z7682,(R u117 Z1069 117)⟩,⟨(R u53 Z1891 53),(R (R (R Z5344 u32 32) u96 96) u109 109),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2740 117),(R Z6470 u104 104),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3725,(R Z7264 u64 64),(R u65 Z218 65)⟩,⟨Z1205,(R Z4840 u78 78),(R Z7796 u64 64),Z1205⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R (R Z5630 u32 32) u96 96) u109 109),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2894,Z6690,Z2894,Z2894⟩⟩,⟨⟨(R u4 Z554 4),Z3971,(R Z7393 u13 13),(R u4 Z554 4)⟩,⟨(R u91 Z1386 91),(R (R (R (R Z4983 u32 32) u79 79) u96 96) u109 109),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2318 u13 13),Z5812,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨(R u121 Z3028 121),(R Z6806 u70 70),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z877,Z4242,(R Z7488 u64 64),Z877⟩,⟨(R (R Z1574 u27 27) u32 32),Z5134,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨Z2606,(R Z6232 u64 64),Z2606,Z2606⟩,⟨(R Z3235 u64 64),(R Z6916 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3536,(R (R Z7182 u13 13) u104 104),(R u65 Z28 65)⟩,⟨Z1113,Z4714,Z7710,Z1113⟩,⟨Z1945,(R (R Z5510 u32 32) u96 96),Z1945,Z1945⟩,⟨(R u53 Z2757 53),Z6522,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z304,Z3778,(R Z7295 u13 13),Z304⟩,⟨(R Z1234 u96 96),(R (R Z4868 u78 78) u109 109),(R (R Z7822 u64 64) u104 104),(R Z1234 u96 96)⟩,⟨Z2189,(R (R Z5652 u32 32) u96 96),Z2189,Z2189⟩,⟨(R u57 Z2921 57),(R Z6727 u70 70),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4038 u78 78),Z7432,(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u91 Z1423 91),(R (R Z5004 u79 79) u109 109),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2414,Z5861,Z2414,Z2414⟩,⟨Z3084,(R Z6834 u70 70),Z3084,Z3084⟩⟩,⟨⟨Z916,Z4387,Z7536,Z916⟩,⟨(R (R Z1734 u2 2) u42 42),(R (R Z5222 u32 32) u96 96),(R (R Z1734 u2 2) u42 42),(R (R Z1734 u2 2) u42 42)⟩,⟨Z2659,(R Z6286 u13 13),Z2659,Z2659⟩,⟨(R u112 Z3296 112),Z6938,(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3595,(R Z7201 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1137,(R (R Z4748 u78 78) u79 79),Z7736,Z1137⟩,⟨Z1998,(R Z5562 u109 109),Z1998,Z1998⟩,⟨(R u117 Z2789 117),(R Z6568 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3826,(R Z7329 u13 13),(R u4 Z346 4)⟩,⟨Z1288,(R Z4894 u78 78),(R (R Z7842 u64 64) u104 104),Z1288⟩,⟨Z2228,Z5696,Z2228,Z2228⟩,⟨(R u121 Z2940 121),(R (R Z6766 u13 13) u70 70),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z710,(R (R Z4092 u79 79) u109 109),(R Z7452 u64 64),Z710⟩,⟨Z1485,(R (R Z5035 u79 79) u109 109),Z1485,Z1485⟩,⟨(R u112 Z2486 112),(R Z5998 u70 70),(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3101,(R Z6854 u70 70),Z3101,Z3101⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4464 u32 32) u96 96),(R Z7620 u104 104),(R u4 Z978 4)⟩,⟨Z1797,(R Z5260 u109 109),Z1797,Z1797⟩,⟨Z2683,(R Z6346 u64 64),Z2683,Z2683⟩,⟨Z3357,Z6967,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3651,(R Z7242 u104 104),(R u68 Z164 68)⟩,⟨Z1169,(R Z4795 u78 78),(R Z7768 u64 64),Z1169⟩,⟨Z2031,(R (R Z5602 u32 32) u96 96),Z2031,Z2031⟩,⟨(R u117 Z2836 117),Z6642,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z436 u74 74),Z3868,(R (R Z7361 u13 13) u64 64),(R Z436 u74 74)⟩,⟨(R Z1338 u74 74),(R (R Z4929 u79 79) u109 109),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R Z2267 u48 48),Z5740,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u121 Z2976 121),(R Z6783 u70 70),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z781 u32 32) u48 48),Z4143,Z7472,(R (R Z781 u32 32) u48 48)⟩,⟨Z1519,Z5070,Z1519,Z1519⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6094,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R Z3182 u64 64),(R Z6879 u70 70),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u68 Z1015 68),(R Z4522 u109 109),Z7656,(R u68 Z1015 68)⟩,⟨(R u4 Z1833 4),Z5300,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2717,Z6406,Z2717,Z2717⟩,⟨Z3418,Z6998,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3493,Z7031,(R u1 Z14 1)⟩,⟨Z1079,(R Z4647 u109 109),(R Z7687 u64 64),Z1079⟩,⟨(R u117 Z1909 117),(R (R Z5351 u32 32) u96 96),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2744 117),Z6486,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z242,Z3730,(R Z7280 u104 104),Z242⟩,⟨Z1209,(R Z4845 u78 78),(R Z7803 u104 104),Z1209⟩,⟨(R u106 Z2164 106),(R (R Z5640 u32 32) u96 96),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2903,(R Z6706 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u10 (R u4 Z561 4) 10),(R Z3986 u78 78),(R (R Z7397 u13 13) u64 64),(R u10 (R u4 Z561 4) 10)⟩,⟨(R u91 Z1390 91),(R (R (R Z4988 u32 32) u79 79) u96 96),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2348,(R Z5825 u109 109),Z2348,Z2348⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6819 u70 70),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z887 u2 2),Z4266,Z7508,(R Z887 u2 2)⟩,⟨Z1594,Z5159,Z1594,Z1594⟩,⟨Z2610,(R Z6250 u13 13),Z2610,Z2610⟩,⟨Z3245,(R Z6921 u13 13),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3547,(R (R Z7187 u13 13) u64 64),(R u65 Z32 65)⟩,⟨(R Z1123 u70 70),Z4730,(R (R Z7722 u64 64) u104 104),(R Z1123 u70 70)⟩,⟨Z1967,(R (R Z5516 u32 32) u96 96),Z1967,Z1967⟩,⟨(R u53 Z2761 53),(R Z6532 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z323,Z3786,(R Z7299 u13 13),Z323⟩,⟨(R u57 Z1245 57),(R Z4874 u78 78),(R Z7829 u64 64),(R u57 Z1245 57)⟩,⟨Z2207,Z5660,Z2207,Z2207⟩,⟨(R u57 Z2928 57),(R Z6749 u70 70),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4059 u79 79),Z7436,(R (R Z651 u79 79) u109 109)⟩,⟨Z1435,(R Z5010 u79 79),Z1435,Z1435⟩,⟨Z2418,Z5868,Z2418,Z2418⟩,⟨Z3088,(R (R Z6838 u64 64) u70 70),Z3088,Z3088⟩⟩,⟨⟨Z940,(R (R Z4426 u32 32) u96 96),Z7558,Z940⟩,⟨(R u106 Z1743 106),(R (R Z5236 u32 32) u96 96),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2665,Z6302,Z2665,Z2665⟩,⟨(R u112 Z3304 112),Z6942,(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3620,Z7220,(R u4 Z147 4)⟩,⟨Z1153,(R (R (R Z4755 u32 32) u78 78) u96 96),Z7749,Z1153⟩,⟨Z2014,Z5583,Z2014,Z2014⟩,⟨(R u53 Z2808 53),(R Z6600 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3830,(R Z7335 u13 13),(R u4 Z353 4)⟩,⟨(R u10 Z1302 10),(R Z4899 u78 78),Z7849,(R u10 Z1302 10)⟩,⟨Z2234,Z5707,Z2234,Z2234⟩,⟨(R u121 Z2944 121),(R (R Z6770 u13 13) u70 70),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z714,(R Z4103 u79 79),Z7456,Z714⟩,⟨Z1497,(R Z5048 u79 79),Z1497,Z1497⟩,⟨(R u112 Z2493 112),(R Z6014 u70 70),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3105,(R Z6865 u70 70),Z3105,Z3105⟩⟩,⟨⟨(R u4 Z986 4),Z4470,(R Z7637 u104 104),(R u4 Z986 4)⟩,⟨Z1808,Z5267,Z1808,Z1808⟩,⟨Z2694,Z6358,Z2694,Z2694⟩,⟨Z3376,Z6972,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3677,Z7249,(R u68 Z168 68)⟩,⟨Z1177,(R Z4824 u78 78),(R Z7781 u64 64),Z1177⟩,⟨Z2042,(R (R Z5606 u32 32) u96 96),Z2042,Z2042⟩,⟨(R u117 Z2846 117),(R Z6652 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R (R u10 (R Z466 u2 2) 10) u42 42),Z3876,(R (R Z7371 u13 13) u104 104),(R (R u10 (R Z466 u2 2) 10) u42 42)⟩,⟨(R u91 Z1369 91),(R (R (R Z4939 u32 32) u79 79) u96 96),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u106 Z2272 106),Z5748,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z6787 u70 70) u104 104),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4166,(R Z7476 u104 104),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1535,Z5082,Z1535,Z1535⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6174,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3200,(R Z6901 u13 13),Z3200,Z3200⟩⟩,⟨⟨(R u53 Z1032 53),Z4550,Z7663,(R u53 Z1032 53)⟩,⟨(R u4 Z1838 4),Z5305,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2723 53),Z6422,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3425,Z7002,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3500,(R Z7035 u64 64),(R (R u1 Z18 1) u2 2)⟩,⟨Z1090,Z4679,(R Z7696 u64 64),Z1090⟩,⟨Z1928,(R Z5382 u109 109),Z1928,Z1928⟩,⟨(R u117 Z2749 117),Z6494,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z251 u2 2),Z3737,Z7285,(R Z251 u2 2)⟩,⟨Z1218,(R Z4850 u78 78),Z7810,Z1218⟩,⟨(R u106 Z2176 106),(R (R Z5644 u32 32) u96 96),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z2909 u104 104),(R (R Z6715 u13 13) u70 70),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z3998 u32 32) u78 78) u96 96),Z7413,(R u68 Z577 68)⟩,⟨Z1394,(R Z4993 u79 79),Z1394,Z1394⟩,⟨Z2368,(R Z5829 u109 109),Z2368,Z2368⟩,⟨Z3052,(R Z6824 u70 70),Z3052,Z3052⟩⟩,⟨⟨Z897,Z4291,Z7512,Z897⟩,⟨(R u65 Z1689 65),(R Z5170 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2634,(R Z6266 u13 13),Z2634,Z2634⟩,⟨Z3258,(R Z6929 u13 13),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3583,Z7193,(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1127 u70 70),(R (R Z4737 u78 78) u79 79),Z7727,(R Z1127 u70 70)⟩,⟨(R (R Z1974 u70 70) u104 104),(R (R Z5520 u32 32) u96 96),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨(R u117 Z2781 117),Z6541,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z332 u79 79),Z3794,(R Z7304 u13 13),(R Z332 u79 79)⟩,⟨(R u121 Z1268 121),(R (R Z4880 u78 78) u109 109),(R Z7834 u104 104),(R u121 Z1268 121)⟩,⟨Z2216,Z5676,Z2216,Z2216⟩,⟨(R u121 Z2932 121),(R Z6755 u70 70),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z666,(R (R (R Z4072 u32 32) u79 79) u96 96),Z7440,Z666⟩,⟨(R Z1470 u13 13),(R Z5025 u79 79),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R u112 Z2432 112),(R (R Z5966 u13 13) u70 70),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3092,(R Z6844 u70 70),Z3092,Z3092⟩⟩,⟨⟨(R u91 Z952 91),(R (R Z4446 u32 32) u96 96),Z7568,(R u91 Z952 91)⟩,⟨Z1761,(R (R Z5242 u32 32) u96 96),Z1761,Z1761⟩,⟨Z2670,Z6318,Z2670,Z2670⟩,⟨Z3319,Z6950,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3637,Z7229,(R u4 Z155 4)⟩,⟨Z1158,(R Z4766 u78 78),(R (R Z7758 u64 64) u104 104),Z1158⟩,⟨Z2021,(R (R Z5592 u32 32) u96 96),Z2021,Z2021⟩,⟨(R u53 Z2818 53),Z6614,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z384 u70 70) u104 104),Z3839,(R Z7344 u13 13),(R (R Z384 u70 70) u104 104)⟩,⟨Z1315,(R Z4903 u78 78),Z1315,Z1315⟩,⟨Z2238,Z5723,Z2238,Z2238⟩,⟨(R u57 Z2948 57),(R (R Z6774 u13 13) u70 70),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z724,(R Z4115 u79 79),(R Z7460 u64 64),Z724⟩,⟨Z1505,(R Z5053 u79 79),Z1505,Z1505⟩,⟨(R u112 (R Z2502 u104 104) 112),(R (R Z6028 u64 64) u70 70),(R u112 (R Z2502 u104 104) 112),(R u112 (R Z2502 u104 104) 112)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z6870 u70 70) u104 104),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z999 68),Z4491,Z7644,(R u68 Z999 68)⟩,⟨Z1816,Z5284,Z1816,Z1816⟩,⟨Z2704,Z6366,Z2704,Z2704⟩,⟨Z3384,Z6979,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3684,Z7253,(R u68 Z172 68)⟩,⟨Z1181,(R (R (R (R Z4830 u32 32) u78 78) u96 96) u109 109),Z7787,Z1181⟩,⟨(R Z2055 u48 48),(R (R Z5621 u32 32) u96 96),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2859,(R Z6666 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R Z517 u27 27),Z3880,(R Z7380 u13 13),(R Z517 u27 27)⟩,⟨(R u91 Z1374 91),(R (R (R Z4966 u32 32) u79 79) u96 96),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2278,(R Z5791 u109 109),Z2278,Z2278⟩,⟨(R u57 Z3000 57),(R Z6791 u70 70),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4178,Z7480,(R u65 Z840 65)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5115 u32 32) u96 96),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2582,Z6194,Z2582,Z2582⟩,⟨Z3207,Z6906,Z3207,Z3207⟩⟩,⟨⟨(R u117 Z1053 117),Z4602,(R Z7672 u64 64),(R u117 Z1053 117)⟩,⟨(R u68 Z1859 68),Z5310,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2729 53),Z6442,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3456,Z7007,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3527,(R Z7177 u13 13),(R u65 Z23 65)⟩,⟨Z1101,Z4690,Z7700,Z1101⟩,⟨Z1935,Z5411,Z1935,Z1935⟩,⟨Z2753,(R Z6509 u104 104),Z2753,Z2753⟩⟩,⟨⟨Z290,Z3756,Z7290,Z290⟩,⟨(R Z1230 u96 96),(R Z4855 u78 78),(R Z7817 u64 64),(R Z1230 u96 96)⟩,⟨(R u106 (R Z2185 u74 74) 106),(R (R Z5648 u32 32) u96 96),(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨(R u57 Z2916 57),(R Z6720 u70 70),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4008 u78 78),Z7425,(R u68 Z590 68)⟩,⟨(R (R Z1416 u27 27) u32 32),(R Z4999 u79 79),(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨(R u106 Z2391 106),(R Z5837 u109 109),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R Z3075 u64 64),(R (R Z6828 u64 64) u70 70),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z911,Z4303,Z7527,Z911⟩,⟨(R u65 Z1700 65),(R (R Z5195 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2646,(R Z6280 u13 13),Z2646,Z2646⟩,⟨Z3263,Z6934,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3589,Z7197,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1131,(R (R Z4742 u78 78) u79 79),(R Z7732 u64 64),Z1131⟩,⟨Z1982,Z5531,Z1982,Z1982⟩,⟨(R u117 Z2785 117),Z6557,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3806,(R Z7317 u13 13),(R u4 Z339 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4890 u78 78),(R Z7838 u104 104),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2222,(R Z5683 u109 109),Z2222,Z2222⟩,⟨(R u121 Z2936 121),(R Z6761 u70 70),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u10 Z670 10),(R Z4087 u79 79),Z7448,(R u10 Z670 10)⟩,⟨Z1475,(R (R Z5031 u79 79) u109 109),Z1475,Z1475⟩,⟨(R (R Z2453 u79 79) u109 109),(R Z5978 u70 70),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3097,(R (R Z6850 u70 70) u104 104),Z3097,Z3097⟩⟩,⟨⟨Z966,(R (R Z4458 u32 32) u96 96),(R Z7587 u64 64),Z966⟩,⟨Z1787,(R (R Z5246 u32 32) u96 96),Z1787,Z1787⟩,⟨Z2677,Z6334,Z2677,Z2677⟩,⟨Z3351,Z6957,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3644,Z7236,(R u68 Z159 68)⟩,⟨Z1163,(R Z4780 u78 78),Z7763,Z1163⟩,⟨(R Z2025 u104 104),(R (R Z5596 u32 32) u96 96),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u53 Z2822 53),(R Z6628 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3860,(R (R Z7352 u13 13) u64 64),(R u65 Z427 65)⟩,⟨Z1329,(R (R Z4913 u79 79) u109 109),Z1329,Z1329⟩,⟨Z2250,(R Z5730 u109 109),Z2250,Z2250⟩,⟨(R u57 Z2955 57),(R (R (R Z6778 u13 13) u64 64) u70 70),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z758,Z4122,(R Z7468 u104 104),Z758⟩,⟨Z1509,Z5059,Z1509,Z1509⟩,⟨(R u112 (R Z2506 u104 104) 112),Z6050,(R u112 (R Z2506 u104 104) 112),(R u112 (R Z2506 u104 104) 112)⟩,⟨Z3158,(R Z6874 u70 70),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z1008 68),Z4502,Z7648,(R u68 Z1008 68)⟩,⟨(R u4 Z1825 4),(R Z5290 u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2713,Z6394,Z2713,Z2713⟩,⟨Z3412,Z6988,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3696,(R Z7259 u104 104),(R u1 Z176 1)⟩,⟨Z1186,(R (R (R Z4835 u32 32) u78 78) u96 96),Z7791,Z1186⟩,⟨(R u57 Z2100 57),(R (R (R Z5626 u32 32) u96 96) u109 109),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z2881 u64 64),Z6680,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z541 u79 79),Z3884,(R Z7388 u13 13),(R Z541 u79 79)⟩,⟨(R u91 Z1378 91),(R Z4977 u79 79),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u106 Z2282 106),(R Z5795 u109 109),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u57 Z3011 57),(R Z6797 u70 70),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z851 65),Z4206,Z7484,(R u65 Z851 65)⟩,⟨Z1567,(R (R Z5123 u32 32) u96 96),Z1567,Z1567⟩,⟨Z2600,Z6214,Z2600,Z2600⟩,⟨Z3231,Z6912,Z3231,Z3231⟩⟩,⟨⟨(R u117 Z1062 117),Z4618,(R (R Z7677 u64 64) u104 104),(R u117 Z1062 117)⟩,⟨(R u53 Z1874 53),Z5336,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2736 53),Z6454,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3470,Z7019,Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3488,Z7027,(R u1 Z11 1)⟩,⟨Z1070,(R Z4638 u109 109),Z7683,Z1070⟩,⟨(R u117 Z1900 117),(R (R Z5348 u32 32) u96 96),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2741 117),Z6474,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3726,Z7269,(R u65 Z219 65)⟩,⟨(R Z1206 u32 32),(R (R Z4841 u78 78) u109 109),(R Z7797 u104 104),(R Z1206 u32 32)⟩,⟨(R u121 Z2123 121),(R (R (R Z5631 u32 32) u96 96) u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2896,Z6694,Z2896,Z2896⟩⟩,⟨⟨(R u4 Z555 4),(R Z3978 u78 78),(R (R Z7394 u13 13) u64 64),(R u4 Z555 4)⟩,⟨(R u91 Z1387 91),(R (R (R Z4985 u32 32) u79 79) u96 96),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2319 u13 13),Z5813,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6808 u70 70),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z879,Z4250,Z7492,Z879⟩,⟨(R Z1579 u27 27),Z5135,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2607,(R Z6234 u13 13),Z2607,Z2607⟩,⟨Z3237,(R Z6917 u13 13),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3540,(R Z7184 u13 13),(R u65 Z29 65)⟩,⟨Z1115,Z4718,(R Z7711 u64 64),Z1115⟩,⟨Z1947,(R (R Z5512 u32 32) u96 96),Z1947,Z1947⟩,⟨(R u53 Z2758 53),Z6524,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z306,Z3780,(R Z7296 u13 13),Z306⟩,⟨Z1235,(R Z4871 u78 78),Z7823,Z1235⟩,⟨Z2194,Z5654,Z2194,Z2194⟩,⟨(R u57 Z2922 57),(R Z6728 u70 70),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4042 u78 78),(R Z7433 u64 64),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u91 Z1424 91),(R Z5007 u79 79),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2415,Z5862,Z2415,Z2415⟩,⟨Z3085,(R Z6835 u70 70),Z3085,Z3085⟩⟩,⟨⟨Z917,(R Z4391 u109 109),(R Z7540 u104 104),Z917⟩,⟨(R Z1735 u2 2),Z5231,(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨Z2660,(R (R Z6292 u13 13) u64 64),Z2660,Z2660⟩,⟨(R u112 Z3298 112),Z6939,(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3596,Z7204,(R u4 Z144 4)⟩,⟨Z1138,(R (R Z4749 u78 78) u79 79),Z7738,Z1138⟩,⟨Z2000,(R Z5564 u109 109),Z2000,Z2000⟩,⟨Z2805,Z6570,Z2805,Z2805⟩⟩,⟨⟨(R u4 Z347 4),Z3827,(R (R Z7331 u13 13) u64 64),(R u4 Z347 4)⟩,⟨Z1290,(R Z4895 u78 78),Z7843,Z1290⟩,⟨Z2230,Z5704,Z2230,Z2230⟩,⟨(R u121 Z2941 121),(R (R Z6767 u13 13) u70 70),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z711,(R Z4098 u79 79),Z7453,Z711⟩,⟨Z1487,(R Z5042 u79 79),Z1487,Z1487⟩,⟨(R u112 Z2487 112),(R Z6002 u70 70),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3102,(R (R Z6855 u64 64) u70 70),Z3102,Z3102⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z4466 u32 32) u96 96),Z7633,(R u4 Z980 4)⟩,⟨Z1802,Z5263,Z1802,Z1802⟩,⟨Z2684,(R Z6348 u64 64),Z2684,Z2684⟩,⟨Z3359,Z6968,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3671,Z7245,(R u68 Z165 68)⟩,⟨Z1172,(R (R (R Z4813 u32 32) u78 78) u96 96),(R Z7775 u64 64),Z1172⟩,⟨Z2033,(R (R Z5603 u32 32) u96 96),Z2033,Z2033⟩,⟨(R u117 Z2843 117),Z6644,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u10 (R Z461 u2 2) 10),Z3873,(R Z7366 u13 13),(R u10 (R Z461 u2 2) 10)⟩,⟨(R Z1339 u74 74),(R Z4933 u79 79),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨(R (R Z2268 u42 42) u48 48),Z5742,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u121 Z2977 121),(R Z6784 u70 70),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z782 u32 32) u48 48),Z4146,(R Z7473 u64 64),(R (R Z782 u32 32) u48 48)⟩,⟨Z1520,Z5071,Z1520,Z1520⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6098 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3183,(R (R Z6880 u64 64) u70 70),Z3183,Z3183⟩⟩,⟨⟨(R u68 Z1016 68),Z4530,Z7657,(R u68 Z1016 68)⟩,⟨(R u4 Z1834 4),Z5301,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2718,Z6409,Z2718,Z2718⟩,⟨Z3420,Z6999,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3495,Z7032,(R u1 Z15 1)⟩,⟨Z1081,(R Z4648 u109 109),Z7693,Z1081⟩,⟨(R u117 Z1913 117),Z5368,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2745 117),(R Z6490 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z248,Z3732,(R Z7281 u104 104),Z248⟩,⟨Z1211,(R Z4846 u78 78),(R Z7805 u104 104),Z1211⟩,⟨(R u106 Z2167 106),(R (R Z5641 u32 32) u96 96),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z2906 u104 104),(R Z6708 u64 64),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u4 Z563 4),(R Z3987 u78 78),Z7402,(R u4 Z563 4)⟩,⟨(R u91 Z1391 91),(R (R (R Z4989 u32 32) u79 79) u96 96),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2356,(R Z5826 u109 109),Z2356,Z2356⟩,⟨(R u121 Z3039 121),(R Z6820 u70 70),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z888 u2 2),Z4278,Z7509,(R Z888 u2 2)⟩,⟨(R u91 Z1597 91),Z5164,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2611,(R Z6253 u13 13),Z2611,Z2611⟩,⟨Z3246,(R Z6922 u13 13),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3550,Z7190,(R u65 Z33 65)⟩,⟨Z1124,(R (R Z4733 u78 78) u79 79),Z7723,Z1124⟩,⟨(R Z1971 u104 104),(R (R Z5517 u32 32) u96 96),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u53 Z2762 53),Z6533,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z328 u79 79),Z3787,(R (R Z7301 u13 13) u104 104),(R Z328 u79 79)⟩,⟨(R u57 Z1253 57),(R Z4875 u78 78),(R Z7831 u64 64),(R u57 Z1253 57)⟩,⟨Z2210,Z5661,Z2210,Z2210⟩,⟨(R u57 Z2929 57),(R Z6752 u70 70),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u10 Z663 10),(R Z4067 u79 79),Z7437,(R u10 Z663 10)⟩,⟨(R Z1446 u96 96),(R Z5011 u79 79),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2419,Z5872,Z2419,Z2419⟩,⟨Z3089,(R Z6839 u70 70),Z3089,Z3089⟩⟩,⟨⟨(R Z941 u27 27),(R (R Z4434 u32 32) u96 96),Z7562,(R Z941 u27 27)⟩,⟨(R u106 Z1746 106),(R (R Z5238 u32 32) u96 96),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2666,Z6306,Z2666,Z2666⟩,⟨(R u112 Z3307 112),Z6944,(R u112 Z3307 112),(R u112 Z3307 112)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3632,Z7224,(R u4 Z152 4)⟩,⟨Z1155,(R Z4756 u78 78),Z7751,Z1155⟩,⟨Z2016,(R (R Z5587 u32 32) u96 96),Z2016,Z2016⟩,⟨(R u53 Z2809 53),Z6602,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3833,(R Z7339 u13 13),(R u68 Z365 68)⟩,⟨(R u10 Z1304 10),(R Z4900 u78 78),(R Z7850 u64 64),(R u10 Z1304 10)⟩,⟨Z2235,Z5719,Z2235,Z2235⟩,⟨(R u121 Z2945 121),(R (R Z6771 u13 13) u70 70),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z715,(R Z4104 u79 79),Z7457,Z715⟩,⟨Z1498,(R Z5049 u79 79),Z1498,Z1498⟩,⟨(R u112 Z2496 112),(R Z6018 u70 70),(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6866 u70 70),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z987 4),Z4478,Z7639,(R u4 Z987 4)⟩,⟨Z1813,(R Z5277 u109 109),Z1813,Z1813⟩,⟨Z2696,Z6361,Z2696,Z2696⟩,⟨Z3378,Z6973,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3680,Z7250,(R u68 Z169 68)⟩,⟨Z1178,(R (R (R Z4826 u32 32) u78 78) u96 96),(R Z7783 u104 104),Z1178⟩,⟨Z2046,(R (R Z5607 u32 32) u96 96),Z2046,Z2046⟩,⟨(R u117 Z2847 117),(R Z6654 u104 104),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z493,Z3877,(R Z7375 u13 13),Z493⟩,⟨(R u91 Z1370 91),(R Z4948 u79 79),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u112 Z2273 112),Z5751,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u121 Z2981 121),(R Z6788 u70 70),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z811,Z4170,(R Z7477 u104 104),Z811⟩,⟨Z1544,Z5086,Z1544,Z1544⟩,⟨Z2560,Z6178,Z2560,Z2560⟩,⟨Z3204,Z6902,Z3204,Z3204⟩⟩,⟨⟨(R u53 Z1036 53),(R Z4590 u109 109),Z7665,(R u53 Z1036 53)⟩,⟨(R u68 Z1848 68),Z5306,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2724 53),(R Z6425 u104 104),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3427,(R Z7003 u104 104),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3501,(R Z7036 u64 64),(R u65 Z20 65)⟩,⟨Z1093,Z4682,Z7697,Z1093⟩,⟨Z1929,Z5389,Z1929,Z1929⟩,⟨(R u117 Z2750 117),Z6498,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z254 u2 2),Z3738,Z7287,(R Z254 u2 2)⟩,⟨Z1221,(R (R Z4851 u78 78) u109 109),Z7812,Z1221⟩,⟨(R u106 Z2179 106),(R (R Z5645 u32 32) u96 96),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R Z2910 u104 104),(R Z6716 u70 70),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z3999 u32 32) u78 78) u96 96),Z7421,(R u68 Z580 68)⟩,⟨Z1409,(R (R Z4994 u79 79) u109 109),Z1409,Z1409⟩,⟨(R u112 (R u106 Z2385 106) 112),(R Z5834 u109 109),(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,⟨Z3072,(R Z6825 u70 70),Z3072,Z3072⟩⟩,⟨⟨Z899,Z4294,Z7518,Z899⟩,⟨(R u65 Z1692 65),(R Z5171 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2635,(R (R Z6270 u13 13) u104 104),Z2635,Z2635⟩,⟨Z3259,(R Z6930 u13 13),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3585,Z7194,(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1128 u70 70),(R (R (R (R Z4738 u32 32) u78 78) u79 79) u96 96),Z7728,(R Z1128 u70 70)⟩,⟨(R Z1975 u70 70),Z5526,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R u117 Z2782 117),(R Z6545 u104 104),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z333 u79 79),Z3800,(R Z7305 u13 13),(R Z333 u79 79)⟩,⟨(R u121 Z1270 121),(R (R Z4881 u78 78) u109 109),(R Z7835 u104 104),(R u121 Z1270 121)⟩,⟨Z2219,Z5677,Z2219,Z2219⟩,⟨(R u121 Z2933 121),(R Z6757 u70 70),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z667,(R Z4078 u79 79),Z7441,Z667⟩,⟨(R Z1471 u13 13),(R Z5026 u79 79),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨(R u112 Z2433 112),(R (R Z5968 u13 13) u70 70),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3093,(R Z6845 u70 70),Z3093,Z3093⟩⟩,⟨⟨(R u91 Z954 91),(R (R Z4450 u32 32) u96 96),Z7576,(R u91 Z954 91)⟩,⟨Z1765,(R (R Z5243 u32 32) u96 96),Z1765,Z1765⟩,⟨Z2671,Z6322,Z2671,Z2671⟩,⟨Z3331,Z6952,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3639,Z7230,(R u4 Z156 4)⟩,⟨Z1160,(R (R (R Z4771 u32 32) u78 78) u96 96),Z7759,Z1160⟩,⟨Z2022,(R (R Z5593 u32 32) u96 96),Z2022,Z2022⟩,⟨(R u53 Z2819 53),Z6618,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z387,Z3854,(R (R Z7347 u13 13) u104 104),Z387⟩,⟨Z1316,(R Z4904 u79 79),Z1316,Z1316⟩,⟨Z2239,Z5724,Z2239,Z2239⟩,⟨(R u57 Z2950 57),(R (R Z6775 u13 13) u70 70),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z725,(R Z4118 u79 79),Z7461,Z725⟩,⟨Z1506,(R Z5054 u79 79),Z1506,Z1506⟩,⟨(R u112 Z2503 112),(R Z6040 u13 13),(R u112 Z2503 112),(R u112 Z2503 112)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z6871 u70 70) u104 104),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z1002 68),Z4494,Z7645,(R u68 Z1002 68)⟩,⟨Z1817,(R Z5286 u109 109),Z1817,Z1817⟩,⟨Z2705,Z6370,Z2705,Z2705⟩,⟨Z3385,(R Z6981 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3690,Z7254,(R u68 Z173 68)⟩,⟨Z1182,(R (R (R Z4832 u32 32) u78 78) u96 96),Z7788,Z1182⟩,⟨(R Z2056 u48 48),(R (R Z5622 u32 32) u96 96),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2869,(R (R Z6670 u64 64) u104 104),Z2869,Z2869⟩⟩,⟨⟨(R Z518 u27 27),Z3881,(R (R Z7384 u13 13) u104 104),(R Z518 u27 27)⟩,⟨(R u91 Z1375 91),(R Z4967 u79 79),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u112 (R u106 Z2279 106) 112),(R Z5792 u109 109),(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨(R u57 Z3001 57),(R (R Z6792 u64 64) u70 70),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4190,Z7481,(R u65 Z843 65)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5118 u32 32) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2585,Z6196,Z2585,Z2585⟩,⟨Z3208,Z6907,Z3208,Z3208⟩⟩,⟨⟨(R u117 Z1056 117),Z4606,(R Z7674 u104 104),(R u117 Z1056 117)⟩,⟨(R u68 Z1860 68),Z5311,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2731 53),(R Z6448 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3462,(R Z7008 u64 64),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3530,(R Z7178 u13 13),(R u65 Z24 65)⟩,⟨Z1103,Z4692,Z7701,Z1103⟩,⟨Z1937,Z5413,Z1937,Z1937⟩,⟨(R u53 Z2754 53),(R Z6510 u104 104),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z301,Z3763,(R Z7291 u64 64),Z301⟩,⟨Z1231,(R Z4856 u78 78),(R Z7819 u104 104),Z1231⟩,⟨(R u106 (R Z2186 u74 74) 106),(R (R Z5649 u32 32) u96 96),(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R u57 Z2917 57),(R Z6722 u70 70),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4018 u78 78) u109 109),(R Z7428 u104 104),(R u68 Z592 68)⟩,⟨(R Z1418 u27 27),(R Z5000 u79 79),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2401,Z5854,Z2401,Z2401⟩,⟨(R Z3077 u64 64),(R Z6829 u70 70),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z913,Z4306,Z7528,Z913⟩,⟨(R u65 Z1703 65),Z5197,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2647,(R Z6281 u13 13),Z2647,Z2647⟩,⟨Z3291,Z6935,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3591,Z7198,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1132,(R (R (R Z4743 u78 78) u79 79) u109 109),Z7733,Z1132⟩,⟨Z1984,Z5538,Z1984,Z1984⟩,⟨(R u117 Z2786 117),Z6561,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3808,(R (R Z7319 u13 13) u64 64),(R u4 Z340 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4891 u78 78),(R (R Z7839 u64 64) u104 104),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2223,(R Z5684 u109 109),Z2223,Z2223⟩,⟨(R u121 Z2937 121),(R Z6762 u70 70),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u10 Z671 10),(R Z4088 u79 79),Z7449,(R u10 Z671 10)⟩,⟨Z1476,(R (R Z5032 u79 79) u109 109),Z1476,Z1476⟩,⟨(R u112 Z2481 112),(R Z5986 u70 70),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3098,(R Z6851 u70 70),Z3098,Z3098⟩⟩,⟨⟨Z970,(R (R Z4459 u32 32) u96 96),(R Z7596 u64 64),Z970⟩,⟨Z1789,(R Z5250 u109 109),Z1789,Z1789⟩,⟨Z2678,Z6338,Z2678,Z2678⟩,⟨Z3352,(R Z6958 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3645,(R Z7237 u64 64),(R u68 Z160 68)⟩,⟨Z1164,(R Z4782 u78 78),Z7764,Z1164⟩,⟨(R Z2026 u104 104),(R (R Z5597 u32 32) u96 96),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u117 Z2833 117),(R Z6630 u104 104),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3861,(R Z7353 u13 13),(R u65 Z428 65)⟩,⟨(R Z1335 u74 74),(R Z4920 u79 79),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨Z2252,(R Z5731 u109 109),Z2252,Z2252⟩,⟨(R u121 Z2973 121),(R Z6779 u70 70),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z759,Z4126,Z7469,Z759⟩,⟨Z1510,(R (R Z5060 u32 32) u96 96),Z1510,Z1510⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6061,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R Z3179 u64 64),(R Z6875 u70 70),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u68 Z1010 68),Z4506,Z7649,(R u68 Z1010 68)⟩,⟨(R u4 Z1827 4),(R Z5291 u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2714,(R Z6398 u64 64),Z2714,Z2714⟩,⟨Z3413,Z6989,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3716,Z7261,(R u65 Z212 65)⟩,⟨Z1198,(R (R (R Z4836 u32 32) u78 78) u96 96),(R Z7793 u64 64),Z1198⟩,⟨(R u57 Z2102 57),(R (R (R Z5627 u32 32) u96 96) u109 109),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z2883 u64 64),Z6682,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z546,Z3885,(R Z7389 u13 13),Z546⟩,⟨(R u91 Z1379 91),(R (R (R Z4979 u32 32) u79 79) u96 96),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u106 Z2284 106),Z5806,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u57 Z3013 57),(R (R Z6800 u70 70) u104 104),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z859,(R Z4222 u109 109),(R Z7485 u64 64),Z859⟩,⟨Z1568,(R (R Z5124 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2601,Z6222,Z2601,Z2601⟩,⟨(R Z3232 u64 64),Z6913,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u117 Z1064 117),Z4620,Z7678,(R u117 Z1064 117)⟩,⟨(R u53 Z1879 53),(R (R Z5340 u32 32) u96 96),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2737 117),Z6456,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3471,(R Z7021 u64 64),Z3471,Z3471⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38271 ok38271)
