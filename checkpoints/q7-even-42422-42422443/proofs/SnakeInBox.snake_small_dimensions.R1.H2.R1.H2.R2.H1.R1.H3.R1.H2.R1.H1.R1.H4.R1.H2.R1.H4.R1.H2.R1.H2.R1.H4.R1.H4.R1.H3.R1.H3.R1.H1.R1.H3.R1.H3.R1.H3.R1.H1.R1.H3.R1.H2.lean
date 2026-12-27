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
private def s30341 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3342697) (lf 155655) (lf 155655)) (node (lf 26941189316623) (lf 139649520484396) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843418185) (lf 127558583795816) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129454063665) (lf 990893083426783288) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 43433863667727) (lf 1116991671687872519) (lf 43433863667727) (lf 43433863667727)) (node (lf 7852204085) (lf 117659824472116) (lf 7852204085) (lf 7852204085)) (node (lf 16711885015) (lf 1022424880303865918) (lf 16711885015) (lf 16711885015)) (node (lf 8523800679) (lf 990879885126402080) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403070090) (lf 16107044892) (lf 10403070090) (lf 10403070090)) (node (lf 68723570860085) (lf 139652339056726) (lf 68723570860085) (lf 68723570860085)) (node (lf 1859779) (lf 720654011073822734) (lf 1859779) (lf 1859779)) (node (lf 115457101795695841518534718) (lf 999903577189777470) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1384489) (lf 12482723870) (lf 1384489) (lf 1384489)) (node (lf 8486466157489704943750) (lf 1144031961552732246) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909355) (lf 8117288050842128351254) (lf 909355) (lf 909355)) (lf 3457325))) (node (node (node (lf 122887) (lf 3375481) (lf 122887) (lf 122887)) (node (lf 105015105904783) (lf 9297996778346138517550) (lf 105015105904783) (lf 105015105904783)) (node (lf 14430134419) (lf 140752723378208) (lf 14430134419) (lf 14430134419)) (node (lf 974965) (lf 140750777172038) (lf 974965) (lf 974965))) (node (node (lf 3288604689) (lf 17046683655) (lf 3288604689) (lf 3288604689)) (node (lf 12416508055) (lf 8855473082258443518004) (lf 12416508055) (lf 12416508055)) (node (lf 12765696389844770185290) (lf 124809334456400) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 13872496543863466164280) (lf 8117396144929766834212) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 52228882882575) (lf 1035941170838618140) (lf 52228882882575) (lf 52228882882575)) (node (lf 138551150149804) (lf 136355548954736) (lf 138551150149804) (lf 138551150149804)) (node (lf 1892455) (lf 8191183109130111352846) (lf 1892455) (lf 1892455)) (node (lf 141304358969585) (lf 8560262136579375169606) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 12416524453) (lf 927853678659469342) (lf 12416524453) (lf 12416524453)) (node (lf 15638012101) (lf 9372081021903331885156) (lf 15638012101) (lf 15638012101)) (node (lf 2056395) (lf 846759198686937110) (lf 2056395) (lf 2056395)) (lf 3309887))) (node (node (node (lf 9740205152083657228294) (lf 3408255) (lf 9740205152083657228294) (lf 9740205152083657228294)) (node (lf 11216124826914660876304) (lf 8486430111093989425198) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 52232775720983) (lf 1022418281623388198) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056439) (lf 8560027928508030550048) (lf 2056439) (lf 2056439))) (node (node (lf 945853788618670227) (lf 245788) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 66524279119913) (lf 9150503897146556252218) (lf 66524279119913) (lf 66524279119913)) (node (lf 69825364451407) (lf 140752723886174) (lf 69825364451407) (lf 69825364451407)) (node (lf 9445854497302812360888) (lf 8560118009296671146032) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 11476967587) (lf 1035953265466703900) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 1117004865827717196) (lf 13624713411) (lf 13624713411)) (node (lf 57731273498665) (lf 990869989521752078) (lf 57731273498665) (lf 57731273498665)) (lf 3260681)) (node (node (lf 12550791339) (lf 1035945568885194782) (lf 12550791339) (lf 12550791339)) (node (lf 100344827939109294114947140) (lf 137999045279766) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980517101) (lf 8191327228716233981974) (lf 16980517101) (lf 16980517101)) (lf 3178833))) (node (node (node (lf 1663115) (lf 113258757996574) (lf 1663115) (lf 1663115)) (node (lf 3959840803) (lf 9150611976940543574062) (lf 3959840803) (lf 3959840803)) (node (lf 135804653068439) (lf 1022420481854636088) (lf 135804653068439) (lf 135804653068439)) (node (lf 8389566517) (lf 846764696245076000) (lf 8389566517) (lf 8389566517))) (node (node (lf 3825410071) (lf 95663551791132) (lf 3825410071) (lf 3825410071)) (node (lf 11585104751532957909034) (lf 136353133035596) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14967054497) (lf 747682210068611086) (lf 14967054497) (lf 14967054497)) (node (lf 14020088513050675216444) (lf 1153042463234687032) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 125906229502117) (lf 11543085086) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026932878649893058) (lf 1117005965339344974) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 136905372803301) (lf 828747003898298390) (lf 136905372803301) (lf 136905372803301)) (lf 3293463)) (node (node (lf 11611234469) (lf 1144046255204073502) (lf 11611234469) (lf 11611234469)) (node (lf 100949364644900102929465358) (lf 124805308432416) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449927727) (lf 990879889287249952) (lf 7449927727) (lf 7449927727)) (lf 3490139)))) (node (node (node (node (lf 286739) (lf 3506539) (lf 286739) (lf 286739)) (node (lf 91277957943850287122169870) (lf 927836087278747692) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 101553901283135817486237712) (lf 1022408385615937568) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 141303419363561) (lf 103364428431420) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 81605370723245044590043142) (lf 102260621656071) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 103916265447589) (lf 136351522422836) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564384921) (lf 1022435875822960708) (lf 14564384921) (lf 14564384921)) (node (lf 16712130791) (lf 8117540257918819696672) (lf 16712130791) (lf 16712130791))) (node (node (lf 102264984453258) (lf 927853678659469340) (lf 102264984453258) (lf 102264984453258)) (node (lf 33538661785629) (lf 16643981402) (lf 33538661785629) (lf 33538661785629)) (node (lf 107598678076773038304280644) (lf 8560009904213916385294) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 141304358887647) (lf 1153042463637340222) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 7046766631) (lf 1135009369000722462) (lf 7046766631) (lf 7046766631)) (node (lf 5973286983) (lf 9372062999808240975958) (lf 5973286983) (lf 5973286983)) (node (lf 109412288176133264657432618) (lf 6789140491931134230550) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3309873))) (node (node (node (lf 1171591) (lf 3473785) (lf 1171591) (lf 1171591)) (node (lf 8781442908838841073806) (lf 117659421818926) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14832836805) (lf 1022420480512458788) (lf 14832836805) (lf 14832836805)) (node (lf 974947) (lf 990910675612827736) (lf 974947) (lf 974947))) (node (node (lf 10805715087) (lf 117656804606038) (lf 10805715087) (lf 10805715087)) (node (lf 12013854871) (lf 9298239976024551850036) (lf 12013854871) (lf 12013854871)) (node (lf 68725718605901) (lf 17181728848) (lf 68725718605901) (lf 68725718605901)) (node (lf 136905775456473) (lf 8191210142822503530532) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10551960982613844549646) (lf 1144027563506122780) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 69823216705567) (lf 139654620758136) (lf 69823216705567) (lf 69823216705567)) (node (lf 108203214782563297027211302) (lf 8191201123528620867598) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 17249050873) (lf 140752253059152) (lf 17249050873) (lf 17249050873))) (node (node (lf 15637881001) (lf 1080976068271767582) (lf 15637881001) (lf 15637881001)) (node (lf 6107537483) (lf 9372081032898448162936) (lf 6107537483) (lf 6107537483)) (node (lf 1941613) (lf 8560136009401529499670) (lf 1941613) (lf 1941613)) (lf 3293509))) (node (node (node (lf 1646727) (lf 3539327) (lf 1646727) (lf 1646727)) (node (lf 132503030849705) (lf 963865983809404974) (lf 132503030849705) (lf 132503030849705)) (node (lf 122610110882003) (lf 1022438072832983078) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056419) (lf 6789194540624220913696) (lf 2056419) (lf 2056419))) (node (node (lf 151736094523416) (lf 6040043548) (lf 151736094523416) (lf 151736094523416)) (node (lf 1405189058262794264) (lf 1026922976333479994) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 52232641437727) (lf 5903633721598635327502) (lf 52232641437727) (lf 52232641437727)) (node (lf 9445854496202495295672) (lf 1153025970023153712) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 8338730055520019054755) (lf 1144039658134208540) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161633475) (lf 9150621000632472748108) (lf 14161633475) (lf 14161633475)) (node (lf 66528037642341) (lf 8117540248023215046670) (lf 66528037642341) (lf 66528037642341)) (lf 3244303)) (node (node (lf 6862972516324592599178) (lf 1144031961552699422) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13758980293) (lf 1022420479572934678) (lf 13758980293) (lf 13758980293)) (node (lf 15906676941) (lf 1153043560464629782) (lf 15906676941) (lf 15906676941)) (lf 3342673))) (node (node (node (lf 11476885643) (lf 9060433950) (lf 11476885643) (lf 11476885643)) (node (lf 12148170915) (lf 9150620984139798331438) (lf 12148170915) (lf 12148170915)) (node (lf 9076798002144061571222) (lf 124806918438968) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2040053) (lf 8560136014899087638560) (lf 2040053) (lf 2040053))) (node (node (lf 729113) (lf 12080021532) (lf 729113) (lf 729113)) (node (lf 103916399648923) (lf 13825163342) (lf 103916399648923) (lf 103916399648923)) (node (lf 17248788641) (lf 855768601125699598) (lf 17248788641) (lf 17248788641)) (node (lf 141304224653501) (lf 1153029269363392572) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1026919682631049378) (lf 11677319198) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 98530627489893313900199942) (lf 8855464089352839921742) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9150666052579048063176) (lf 891797398681600022) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3211553)) (node (node (lf 12685025453) (lf 783720899202629676) (lf 12685025453) (lf 12685025453)) (node (lf 122609439694991) (lf 124806919045176) (lf 122609439694991) (lf 122609439694991)) (node (lf 16175194343) (lf 999889287565262884) (lf 16175194343) (lf 16175194343)) (lf 3375461)))) (node (node (node (node (lf 1204359) (lf 3408241) (lf 1204359) (lf 1204359)) (node (lf 97318524510351) (lf 7600869301964008489006) (lf 97318524510351) (lf 97318524510351)) (node (lf 1728595) (lf 1022424878290599968) (lf 1728595) (lf 1728595)) (node (lf 132507057856689) (lf 1044938477978583100) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 927820697673220230) (lf 737287) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1098979476296319140) (lf 9150512901047276126260) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 2040025) (lf 124807857963078) (lf 2040025) (lf 2040025)) (node (lf 17114783959) (lf 8560280130087163756576) (lf 17114783959) (lf 17114783959))) (node (node (lf 6241624093) (lf 1035940071326973980) (lf 6241624093) (lf 6241624093)) (node (lf 103916399665325) (lf 131956697071716) (lf 103916399665325) (lf 103916399665325)) (node (lf 134705812644037) (lf 6936723447322287325198) (lf 134705812644037) (lf 134705812644037)) (node (lf 140203773386943) (lf 972885277557784644) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 3825606697) (lf 14362001438) (lf 3825606697) (lf 3825606697)) (node (lf 7047028805) (lf 1080990361923141722) (lf 7047028805) (lf 7047028805)) (node (lf 1941707) (lf 8191147084731138834454) (lf 1941707) (lf 1941707)) (lf 3326265))) (node (node (node (lf 139271) (lf 3391869) (lf 139271) (lf 139271)) (node (lf 62125695688749) (lf 131953073193006) (lf 62125695688749) (lf 62125695688749)) (node (lf 1098999269854691524) (lf 1022425978070679588) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 811059) (lf 999920073890840668) (lf 811059) (lf 811059))) (node (node (lf 11879587985) (lf 125353386082394) (lf 11879587985) (lf 11879587985)) (node (lf 16577257623) (lf 117660227125306) (lf 16577257623) (lf 16577257623)) (node (lf 1810637) (lf 1130525566756962392) (lf 1810637) (lf 1810637)) (node (lf 141303956283577) (lf 1153018272770555942) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10625473221738958618640) (lf 1117010363385823260) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12819325103) (lf 8855365009061525962828) (lf 12819325103) (lf 12819325103)) (node (lf 131407143297191) (lf 7305766415188206534670) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162371) (lf 1153043564893814872) (lf 3162371) (lf 3162371))) (node (node (lf 3154468899) (lf 963883575726948382) (lf 3154468899) (lf 3154468899)) (node (lf 13893214411) (lf 1022405085873045518) (lf 13893214411) (lf 13893214411)) (node (lf 7584194605) (lf 8560145016600784257046) (lf 7584194605) (lf 7584194605)) (lf 3375437))) (node (node (node (lf 1384601) (lf 113258757996572) (lf 1384601) (lf 1384601)) (node (lf 797232803100295312) (lf 9371909855430677545006) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 122610110881943) (lf 1022424879364341808) (lf 122610110881943) (lf 122610110881943)) (node (lf 1859763) (lf 8191147090228696973344) (lf 1859763) (lf 1859763))) (node (node (lf 10256777027746147745798) (lf 138546786844700) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16711622825) (lf 9298239979323086733370) (lf 16711622825) (lf 16711622825)) (node (lf 17114587351) (lf 7010438366023221690382) (lf 17114587351) (lf 17114587351)) (node (lf 1007707) (lf 1153042462697816112) (lf 1007707) (lf 1007707))) (node (node (lf 55528894341157) (lf 1117024657037197340) (lf 55528894341157) (lf 55528894341157)) (node (lf 1459208065542299714) (lf 8412679181188222074958) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 66528037642281) (lf 1153042460416114702) (lf 66528037642281) (lf 66528037642281)) (lf 3227925)) (node (node (lf 33538393350181) (lf 138546787336222) (lf 33538393350181) (lf 33538393350181)) (node (lf 15906611405) (lf 1022425977131155478) (lf 15906611405) (lf 15906611405)) (node (lf 15906480301) (lf 792721505682587680) (lf 15906480301) (lf 15906480301)) (lf 3211609))) (node (node (node (lf 13758734481) (lf 136348502523934) (lf 13758734481) (lf 13758734481)) (node (lf 1466515) (lf 9372026949020989390894) (lf 1466515) (lf 1466515)) (node (lf 1777753) (lf 1130525564609478712) (lf 1777753) (lf 1777753)) (node (lf 16980549813) (lf 1153025968949411872) (lf 16980549813) (lf 16980549813))) (node (node (lf 10805780631) (lf 1080966172666970140) (lf 10805780631) (lf 10805780631)) (node (lf 9224227824150620029098) (lf 136353267253326) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1153043565163249824) (lf 990876589947060238) (lf 1153043565163249824) (lf 1153043565163249824)) (node (lf 9445872513900345131196) (lf 8191345264005464424508) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10846892702916925472774) (lf 1080959575597105182) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 118211393151171) (lf 9371981930616901648462) (lf 118211393151171) (lf 118211393151171)) (node (lf 9150666052579047833768) (lf 1044919786012475414) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3178789)) (node (node (lf 130304812884133) (lf 102266124582956) (lf 130304812884133) (lf 130304812884133)) (node (lf 131406606491791) (lf 124807858569286) (lf 131406606491791) (lf 131406606491791)) (node (lf 17114718439) (lf 140748629688358) (lf 17114718439) (lf 17114718439)) (lf 3506533)))) (node (node (node (node (lf 1335443) (lf 3391859) (lf 1335443) (lf 1335443)) (node (lf 105015240155279) (lf 102266258800686) (lf 105015240155279) (lf 105015240155279)) (node (lf 1761491) (lf 1022438072430329888) (lf 1761491) (lf 1761491)) (node (lf 1085498367919587504) (lf 1044939577490210878) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1187857) (lf 16107233392) (lf 1187857) (lf 1187857)) (node (lf 12416606359) (lf 1116991671688183860) (lf 12416606359) (lf 12416606359)) (node (lf 16711885001) (lf 1044959921408114758) (lf 16711885001) (lf 16711885001)) (node (lf 2023639) (lf 1153049058693939232) (lf 2023639) (lf 2023639))) (node (node (lf 34636831121423) (lf 1144026463994478620) (lf 34636831121423) (lf 34636831121423)) (node (lf 103916332548268) (lf 131956831289446) (lf 103916332548268) (lf 103916332548268)) (node (lf 9003074085041039229124) (lf 792711605111881742) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 9445881521099197104318) (lf 972886377069412422) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 11879653543) (lf 16107044894) (lf 11879653543) (lf 11879653543)) (node (lf 13490512069) (lf 9150621013826612281444) (lf 13490512069) (lf 13490512069)) (node (lf 1958091) (lf 7969822184643240591382) (lf 1958091) (lf 1958091)) (lf 3473723))) (node (node (node (lf 335889) (lf 3506557) (lf 335889) (lf 335889)) (node (lf 11215841098488869093392) (lf 918829987535618094) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 134155184259268) (lf 1044959919126413348) (lf 134155184259268) (lf 134155184259268)) (node (lf 2056437) (lf 140752387784798) (lf 2056437) (lf 2056437))) (node (node (lf 12013723795) (lf 1080989262411497479) (lf 12013723795) (lf 12013723795)) (node (lf 1107986675349635222) (lf 131953878499386) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1826911) (lf 1022439175968505948) (lf 1826911) (lf 1826911)) (node (lf 141303956185273) (lf 1153024869840420902) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1335331) (lf 131948912263196) (lf 1335331) (lf 1335331)) (node (lf 139650796044462) (lf 9150548943038434689100) (lf 139650796044462) (lf 139650796044462)) (node (lf 9076870067985174806694) (lf 1153025967741452302) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3383707) (lf 1153049062854688862) (lf 3383707) (lf 3383707))) (node (node (lf 11611234467) (lf 1117005965339246622) (lf 11611234467) (lf 11611234467)) (node (lf 13893197963) (lf 1044959917650018318) (lf 13893197963) (lf 13893197963)) (node (lf 8389501005) (lf 990874387568263190) (lf 8389501005) (lf 8389501005)) (lf 3359055))) (node (node (node (lf 1138699) (lf 102258473943047) (lf 1138699) (lf 1138699)) (node (lf 1080961228892078224) (lf 1135002771931217966) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 122609976631447) (lf 1022438073504071728) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389599349) (lf 7969822190140798730272) (lf 8389599349) (lf 8389599349))) (node (node (lf 963853893275631750) (lf 1080958476085461020) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94905178124558541550665770) (lf 13690945612) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14967087321) (lf 8191029986742780477454) (lf 14967087321) (lf 14967087321)) (node (lf 2056379) (lf 8191201146618365050936) (lf 2056379) (lf 2056379))) (node (node (lf 125905692565667) (lf 1144050653250650140) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369543875) (lf 9298122896727891165262) (lf 15369543875) (lf 15369543875)) (node (lf 132506789404901) (lf 720660612841209878) (lf 132506789404901) (lf 132506789404901)) (lf 3162391)) (node (node (lf 97318390292645) (lf 1080990361923141662) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535523106831) (lf 1022439171270885398) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584211023) (lf 882793498230161440) (lf 7584211023) (lf 7584211023)) (lf 3359067))) (node (node (node (lf 13691617418) (lf 11677319175) (lf 13691617418) (lf 13691617418)) (node (lf 31339638579237) (lf 102266661453876) (lf 31339638579237) (lf 31339638579237)) (node (lf 12691900403601495359512) (lf 1022424880169648188) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2023543) (lf 891800692518862880) (lf 2023543) (lf 2023543))) (node (node (lf 14563942553) (lf 14362001436) (lf 14563942553) (lf 14563942553)) (node (lf 9224227823600260169882) (lf 125358687682646) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 827491) (lf 6493974567954688507918) (lf 827491) (lf 827491)) (node (lf 14093884496544902529118) (lf 1153049060572987452) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 11745419427) (lf 12080021534) (lf 11745419427) (lf 11745419427)) (node (lf 7896134315035445444742) (lf 1026938369496268886) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1007725) (lf 6936696430122569564182) (lf 1007725) (lf 1007725)) (lf 3211559)) (node (node (lf 1433647) (lf 125355869110316) (lf 1433647) (lf 1433647)) (node (lf 1071978770998050958) (lf 124809334964316) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 17114718383) (lf 999895884635029552) (lf 17114718383) (lf 17114718383)) (lf 3424615))))) (node (node (node (node (node (lf 155659) (lf 3359083) (lf 155659) (lf 155659)) (node (lf 34637904994319) (lf 8855355984270085161004) (lf 34637904994319) (lf 34637904994319)) (node (lf 62127843418129) (lf 17181728922) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577312605488510992464) (lf 999900282681540664) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 81604190059559036492267526) (lf 1144013269854748679) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 4094074917) (lf 12080332852) (lf 4094074917) (lf 4094074917)) (node (lf 14564384921) (lf 1044959920871243838) (lf 14564384921) (lf 14564384921)) (node (lf 8523800663) (lf 999887084515360800) (lf 8523800663) (lf 8523800663))) (node (node (lf 12483518610) (lf 16643981340) (lf 12483518610) (lf 12483518610)) (node (lf 33539064438813) (lf 15301640282) (lf 33539064438813) (lf 33539064438813)) (node (lf 1859747) (lf 7969714093854136991758) (lf 1859747) (lf 1859747)) (node (lf 141304358953199) (lf 140750239694910) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 2751782949) (lf 963872580610506782) (lf 2751782949) (lf 2751782949)) (node (lf 1646665) (lf 9371972927815693402198) (lf 1646665) (lf 1646665)) (node (lf 811083) (lf 8191075027137100775446) (lf 811083) (lf 811083)) (lf 3522861))) (node (node (node (lf 188423) (lf 3408249) (lf 188423) (lf 188423)) (node (lf 105015105872015) (lf 9371783754641110941742) (lf 105015105872015) (lf 105015105872015)) (node (lf 14832836819) (lf 140754333990944) (lf 14832836819) (lf 14832836819)) (node (lf 958563) (lf 120956614574160) (lf 958563) (lf 958563))) (node (node (lf 5436088337) (lf 17046757502) (lf 5436088337) (lf 5436088337)) (node (lf 16577405095) (lf 9150620987438333214772) (lf 16577405095) (lf 16577405095)) (node (lf 12765696388745191374922) (lf 124809468690512) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 13872496543863466033208) (lf 846766895268331556) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 52231030431767) (lf 1080977167783411740) (lf 52231030431767) (lf 52231030431767)) (node (lf 1564735) (lf 138554572243056) (lf 1564735) (lf 1564735)) (node (lf 57731273252903) (lf 1153022669206519822) (lf 57731273252903) (lf 57731273252903)) (node (lf 17249067257) (lf 1153043563685855302) (lf 17249067257) (lf 17249067257))) (node (node (lf 15637749925) (lf 963882476215304222) (lf 15637749925) (lf 15637749925)) (node (lf 15638143177) (lf 9298240003512342544486) (lf 15638143177) (lf 15638143177)) (node (lf 2056363) (lf 7969840199041750106134) (lf 2056363) (lf 2056363)) (lf 3350935))) (node (node (node (lf 1187975) (lf 3441023) (lf 1187975) (lf 1187975)) (node (lf 97318524526761) (lf 8855364992568851546158) (lf 97318524526761) (lf 97318524526761)) (node (lf 48934106488855) (lf 1022424878693253158) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023651) (lf 1153011675298037792) (lf 2023651) (lf 2023651))) (node (node (lf 1243022086335823890) (lf 112155286552604) (lf 1243022086335823890) (lf 1243022086335823890)) (node (lf 66524279119897) (lf 927843783860142138) (lf 66524279119897) (lf 66524279119897)) (node (lf 52232909873183) (lf 140754334498910) (lf 52232909873183) (lf 52232909873183)) (node (lf 9445854497302812229816) (lf 1153022671488221232) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12013838499) (lf 1080989262411497500) (lf 12013838499) (lf 12013838499)) (node (lf 14161584323) (lf 1144026463994593356) (lf 14161584323) (lf 14161584323)) (node (lf 66528037642343) (lf 999877188910710798) (lf 66528037642343) (lf 66528037642343)) (lf 3293449)) (node (node (lf 11745452171) (lf 1080981565829988382) (lf 11745452171) (lf 11745452171)) (node (lf 12249124497688531386436) (lf 1022405086409916438) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16175177933) (lf 8191345243114743496726) (lf 16175177933) (lf 16175177933)) (lf 3244369))) (node (node (node (lf 10403045515) (lf 117653515780103) (lf 10403045515) (lf 10403045515)) (node (lf 3959840787) (lf 9298185929530488422446) (lf 3959840787) (lf 3959840787)) (node (lf 135804116066455) (lf 1022421581366280248) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852564533) (lf 7969840204539308245024) (lf 7852564533) (lf 7852564533))) (node (node (lf 5972893719) (lf 1080959575597105180) (lf 5972893719) (lf 5972893719)) (node (lf 105016045559987) (lf 138552156323916) (lf 105016045559987) (lf 105016045559987)) (node (lf 17248805025) (lf 792718206342397966) (lf 17248805025) (lf 17248805025)) (node (lf 14020088513050138345532) (lf 8191210156016643063868) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 810742502202319010) (lf 1135001672419213342) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1630279) (lf 1135020364117262414) (lf 1630279) (lf 1630279)) (node (lf 136904835899561) (lf 846761402407813142) (lf 136904835899561) (lf 136904835899561)) (lf 3408159)) (node (node (lf 12684992683) (lf 1144050653250650142) (lf 12684992683) (lf 12684992683)) (node (lf 100949364644899552838074382) (lf 137999447965728) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523735119) (lf 999887088542007328) (lf 8523735119) (lf 8523735119)) (lf 3539291)))) (node (node (node (node (lf 548883) (lf 3539307) (lf 548883) (lf 548883)) (node (lf 91277957943849737030778894) (lf 1116987273641672748) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12396716465226540220432) (lf 1022413883174158368) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 132507192074417) (lf 972880883940524092) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 113811198713999) (lf 13690830855) (lf 113811198713999) (lf 113811198713999)) (node (lf 846777897163571364) (lf 138550545711156) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 136903762043081) (lf 1022439174357893188) (lf 136903762043081) (lf 136903762043081)) (node (lf 16712130775) (lf 8191327234213792120864) (lf 16712130775) (lf 16712130775))) (node (node (lf 4093911069) (lf 963882476215304220) (lf 4093911069) (lf 4093911069)) (node (lf 68723570810925) (lf 16912449626) (lf 68723570810925) (lf 68723570810925)) (node (lf 107598678076773038304280612) (lf 1153009475066789902) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141304358887615) (lf 1153043563148984382) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 3288670245) (lf 1144016568389681182) (lf 3288670245) (lf 3288670245)) (node (lf 7047028807) (lf 9372081014206750490710) (lf 7047028807) (lf 7047028807)) (node (lf 1958125) (lf 6936714444521079078934) (lf 1958125) (lf 1958125)) (lf 3227961))) (node (node (node (lf 1237127) (lf 3187075) (lf 1237127) (lf 1237127)) (node (lf 8781505959783715651726) (lf 11677679662) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16443482329) (lf 1130506871569350692) (lf 16443482329) (lf 16443482329)) (node (lf 974931) (lf 999917874867585112) (lf 974931) (lf 974931))) (node (node (lf 11879456911) (lf 1080981567373705302) (lf 11879456911) (lf 11879456911)) (node (lf 12819161239) (lf 9372062981116543303732) (lf 12819161239) (lf 12819161239)) (node (lf 51133398229021) (lf 17181925456) (lf 51133398229021) (lf 51133398229021)) (node (lf 136905775456441) (lf 8560145024297365651492) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10551960982613777367054) (lf 117653784674332) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823216607263) (lf 139654889193596) (lf 69823216607263) (lf 69823216607263)) (node (lf 131407277777095) (lf 8560136005003482988558) (lf 131407277777095) (lf 131407277777095)) (node (lf 17249050865) (lf 140752387293264) (lf 17249050865) (lf 17249050865))) (node (node (lf 1400875) (lf 1117004865827602462) (lf 1400875) (lf 1400875)) (node (lf 6107553867) (lf 1022399588314824718) (lf 6107553867) (lf 6107553867)) (node (lf 7584194661) (lf 1153024868766679062) (lf 7584194661) (lf 7584194661)) (lf 3342661))) (node (node (node (lf 1253521) (lf 98959536390151) (lf 1253521) (lf 1253521)) (node (lf 132503030849681) (lf 8486466139891008454702) (lf 132503030849681) (lf 132503030849681)) (node (lf 119311441748119) (lf 1130525563401519142) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056403) (lf 7305703374689027883040) (lf 2056403) (lf 2056403))) (node (node (lf 1237015) (lf 125351036698652) (lf 1237015) (lf 1237015)) (node (lf 12416622761) (lf 1080966172667232314) (lf 12416622761) (lf 12416622761)) (node (lf 69825364418591) (lf 6493929531958414721038) (lf 69825364418591) (lf 69825364418591)) (node (lf 2056315) (lf 1153030368069730352) (lf 2056315) (lf 2056315))) (node (node (lf 1351717) (lf 1080990361923141660) (lf 1351717) (lf 1351717)) (node (lf 8338874188302428700867) (lf 9372062994310682837068) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454227529) (lf 8191327224318187470862) (lf 62129454227529) (lf 62129454227529)) (lf 3260687)) (node (node (lf 1417261) (lf 126450683035678) (lf 1417261) (lf 1417261)) (node (lf 14832738507) (lf 1130506870629826582) (lf 14832738507) (lf 14832738507)) (node (lf 15906676909) (lf 1153049058022850582) (lf 15906676909) (lf 15906676909)) (lf 3424599))) (node (node (node (lf 13624369291) (lf 125353386082334) (lf 13624369291) (lf 13624369291)) (node (lf 12148170899) (lf 9298194936729743179822) (lf 12148170899) (lf 12148170899)) (node (lf 9076770979996205891734) (lf 1022435875017654328) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712114357) (lf 1153024869437767712) (lf 16712114357) (lf 16712114357))) (node (node (lf 3825475609) (lf 1080962874132037660) (lf 3825475609) (lf 3825475609)) (node (lf 103916399583387) (lf 125358150811726) (lf 103916399583387) (lf 103916399583387)) (node (lf 17248755873) (lf 882790198889971726) (lf 17248755873) (lf 17248755873)) (node (lf 141304224522429) (lf 1153030368875036732) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1026919682631073957) (lf 963865983540641822) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 118211393167559) (lf 9150611994532729618510) (lf 118211393167559) (lf 118211393167559)) (node (lf 9150666052579048063144) (lf 84672462323734) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3244321)) (node (node (lf 130304812916909) (lf 9297942734051098345516) (lf 130304812916909) (lf 130304812916909)) (node (lf 131406606491847) (lf 138001327013948) (lf 131406606491847) (lf 131406606491847)) (node (lf 17114734831) (lf 140748495470628) (lf 17114734831) (lf 17114734831)) (lf 3391845)))) (node (node (node (node (lf 1204363) (lf 3441009) (lf 1204363) (lf 1204363)) (node (lf 105015240155303) (lf 810743596478529582) (lf 105015240155303) (lf 105015240155303)) (node (lf 6107619411) (lf 1022425977802244128) (lf 6107619411) (lf 6107619411)) (node (lf 141303419347121) (lf 140750106083388) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 7600842263877932630150) (lf 1106010) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1098981675319574692) (lf 9298086853637220974644) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1777817) (lf 1022435875957178438) (lf 1777817) (lf 1777817)) (node (lf 2089207) (lf 1153042461624074272) (lf 2089207) (lf 2089207))) (node (node (lf 18144022421519) (lf 1080976068271767580) (lf 18144022421519) (lf 18144022421519)) (node (lf 139100906021045) (lf 136354743648356) (lf 139100906021045) (lf 139100906021045)) (node (lf 134705812644005) (lf 7305658328797149446158) (lf 134705812644005) (lf 134705812644005)) (node (lf 9445881521099734106334) (lf 1044942872669454404) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 7046832169) (lf 737310) (lf 7046832169) (lf 7046832169)) (node (lf 5973352521) (lf 1117019159478976602) (lf 5973352521) (lf 5973352521)) (node (lf 1941675) (lf 1153018271696814102) (lf 1941675) (lf 1941675)) (lf 3359035))) (node (node (node (lf 204807) (lf 3416479) (lf 204807) (lf 204807)) (node (lf 62125695688745) (lf 136351119769646) (lf 62125695688745) (lf 62125695688745)) (node (lf 120960776290500) (lf 124805576261668) (lf 120960776290500) (lf 120960776290500)) (node (lf 679987) (lf 1044956070164627548) (lf 679987) (lf 679987))) (node (node (lf 1204243) (lf 126452897726554) (lf 1204243) (lf 1204243)) (node (lf 855785096216887446) (lf 12482986042) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 2072797) (lf 1044959922616074328) (lf 2072797) (lf 2072797)) (node (lf 136905641238745) (lf 8560118003799113007142) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1297054836638023696) (lf 1135024762163740700) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 17114325179) (lf 9150512914241415659596) (lf 17114325179) (lf 17114325179)) (node (lf 135805189808295) (lf 855761999895183374) (lf 135805189808295) (lf 135805189808295)) (node (lf 3195139) (lf 1153049062452035672) (lf 3195139) (lf 3195139))) (node (node (lf 3959808043) (lf 113255738097694) (lf 3959808043) (lf 3959808043)) (node (lf 13758980291) (lf 1022424877082640398) (lf 13758980291) (lf 13758980291)) (node (lf 8389501029) (lf 1153025968278323222) (lf 8389501029) (lf 8389501029)) (lf 3391821))) (node (node (node (lf 1646745) (lf 94567060045854) (lf 1646745) (lf 1646745)) (node (lf 1080961229026328744) (lf 1026916379263713326) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 135804250415303) (lf 1022425978875985968) (lf 135804250415303) (lf 135804250415303)) (node (lf 1728691) (lf 8560081971703559094304) (lf 1728691) (lf 1728691))) (node (node (lf 10256777031044749778950) (lf 139646432690204) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 16711622809) (lf 9372026955618059157562) (lf 16711622809) (lf 16711622809)) (node (lf 17114587343) (lf 675618014800035854) (lf 17114587343) (lf 17114587343)) (node (lf 1007675) (lf 1153043562209460272) (lf 1007675) (lf 1007675))) (node (node (lf 10773132750418941878306) (lf 1135039055815114780) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1459221259950293061) (lf 8486466157483194499150) (lf 1459221259950293061) (lf 1459221259950293061)) (node (lf 108807751456828358694338600) (lf 8560289127390813863950) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3277077)) (node (node (lf 90673421238059478307651620) (lf 139646433181726) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1062970472097464516) (lf 124804636737558) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1957999) (lf 828750302701617184) (lf 1957999) (lf 1957999)) (lf 3227993))) (node (node (node (lf 11543904394) (lf 138546786844679) (lf 11543904394) (lf 11543904394)) (node (lf 12550824099) (lf 9298276001523035996206) (lf 12550824099) (lf 12550824099)) (node (lf 66526426882121) (lf 1044959920468590648) (lf 66526426882121) (lf 66526426882121)) (node (lf 2007269) (lf 882793493264105504) (lf 2007269) (lf 2007269))) (node (node (lf 12416393367) (lf 1135009369000722460) (lf 12416393367) (lf 12416393367)) (node (lf 9224227824150620029082) (lf 138552290541646) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140752388325536) (lf 999883789201817614) (lf 140752388325536) (lf 140752388325536)) (node (lf 9445872513900345000124) (lf 8560280145480326545468) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10847144904496058220550) (lf 1116988373152940062) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 127007486173379) (lf 9298239990318203011150) (lf 127007486173379) (lf 127007486173379)) (node (lf 9150666052578913616040) (lf 140747824349206) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3195173)) (node (node (lf 15906218149) (lf 112161729380396) (lf 15906218149) (lf 15906218149)) (node (lf 1071978770998051014) (lf 15234973776) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040911055) (lf 846773497304154160) (lf 16040911055) (lf 16040911055)) (lf 3539301)))) (node (node (node (node (lf 1597587) (lf 3424627) (lf 1597587) (lf 1597587)) (node (lf 131404458762415) (lf 7896044228741662457902) (lf 131404458762415) (lf 131404458762415)) (node (lf 1728707) (lf 1022439171941974048) (lf 1728707) (lf 1728707)) (node (lf 1153054011731837104) (lf 140750240301118) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 2214731791) (lf 16643981319) (lf 2214731791) (lf 2214731791)) (node (lf 12819308711) (lf 8486529193584326639668) (lf 12819308711) (lf 12819308711)) (node (lf 16711884953) (lf 140752723689542) (lf 16711884953) (lf 16711884953)) (node (lf 2039929) (lf 8117360116132747804708) (lf 2039929) (lf 2039929))) (node (node (lf 52229017165839) (lf 963883575726948380) (lf 52229017165839) (lf 52229017165839)) (node (lf 1135011022429913260) (lf 136354877866086) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9003074085041039229092) (lf 8191147080333092323342) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 9408965512754617893054) (lf 1044943972181082182) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12416524455) (lf 16643981342) (lf 12416524455) (lf 12416524455)) (node (lf 14564270279) (lf 9298194966416557129828) (lf 14564270279) (lf 14564270279)) (node (lf 1958059) (lf 8191183113528157863958) (lf 1958059) (lf 1958059)) (lf 3506491))) (node (node (node (lf 598033) (lf 3539325) (lf 598033) (lf 598033)) (node (lf 91882494582086001678942224) (lf 9371864819434403758126) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 134155184308420) (lf 140752723410980) (lf 134155184308420) (lf 134155184308420)) (node (lf 2007267) (lf 140753058873448) (lf 2007267) (lf 2007267))) (node (node (lf 14161207443) (lf 1117018059967332359) (lf 14161207443) (lf 14161207443)) (node (lf 1107989974287171734) (lf 136351925076026) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 52232909938767) (lf 1044959922884509788) (lf 52232909938767) (lf 52232909938767)) (node (lf 141303956054201) (lf 1153025969352065062) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 2617548835) (lf 136347495645212) (lf 2617548835) (lf 2617548835)) (node (lf 1597507) (lf 9298122895628379537484) (lf 1597507) (lf 1597507)) (node (lf 1908841) (lf 1153029266276384782) (lf 1908841) (lf 1908841)) (lf 3178761)) (node (node (lf 12550774955) (lf 1135020364117164062) (lf 12550774955) (lf 12550774955)) (node (lf 927853687049044106) (lf 140752723230734) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8389500973) (lf 999881586957221910) (lf 8389500973) (lf 8389500973)) (lf 3408207))) (node (node (node (lf 1171595) (lf 102263641554974) (lf 1171595) (lf 1171595)) (node (lf 3959857203) (lf 1144009971320176686) (lf 3959857203) (lf 3959857203)) (node (lf 118211661586583) (lf 1044959919931719728) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121131109) (lf 8191183119025716002848) (lf 8121131109) (lf 8121131109))) (node (node (lf 1253401) (lf 1135001672419213340) (lf 1253401) (lf 1253401)) (node (lf 11585104751533025091634) (lf 125358016593996) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 17248805085) (lf 8559964868217642598414) (lf 17248805085) (lf 17248805085)) (node (lf 2072701) (lf 1153024871048380472) (lf 2072701) (lf 2072701))) (node (node (lf 125906229436579) (lf 1144052852273938460) (lf 125906229436579) (lf 125906229436579)) (node (lf 13758963909) (lf 9371909873022863589454) (lf 13758963909) (lf 13758963909)) (node (lf 136904835916005) (lf 738675011350724630) (lf 136904835916005) (lf 136904835916005)) (lf 3211543)) (node (node (lf 103915728511147) (lf 1117019159478976542) (lf 103915728511147) (lf 103915728511147)) (node (lf 52232238784527) (lf 1130525562327777302) (lf 52232238784527) (lf 52232238784527)) (node (lf 7584210991) (lf 891800697484918816) (lf 7584210991) (lf 7584210991)) (lf 3391835))) (node (node (node (lf 13691617424) (lf 927840488345157684) (lf 13691617424) (lf 13691617424)) (node (lf 33538661834789) (lf 8855274923874838855732) (lf 33538661834789) (lf 33538661834789)) (node (lf 12691900403601495359512) (lf 1022438074309378108) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8523817079) (lf 8117459193125526880288) (lf 8523817079) (lf 8523817079))) (node (node (lf 14564139161) (lf 737308) (lf 14564139161) (lf 14564139161)) (node (lf 1548349) (lf 131955757547606) (lf 1548349) (lf 1548349)) (node (lf 843875) (lf 6789122473134578204686) (lf 843875) (lf 843875)) (node (lf 14093884496544902529086) (lf 891817185193279550) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 15503515811) (lf 1080962874132037662) (lf 15503515811) (lf 15503515811)) (node (lf 8486430125394151096454) (lf 1080981565830021206) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 893003) (lf 7010483406417541988374) (lf 893003) (lf 893003)) (lf 3227943)) (node (node (lf 26941189349415) (lf 131952938975276) (lf 26941189349415) (lf 26941189349415)) (node (lf 1071978770998018190) (lf 138003474497628) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040714415) (lf 1044931880908816432) (lf 16040714415) (lf 16040714415)) (lf 3457383))))) (node (node (node (node (node (lf 286731) (lf 3391851) (lf 286731) (lf 286731)) (node (lf 34637770711055) (lf 9150503889449974857772) (lf 34637770711055) (lf 34637770711055)) (node (lf 12396716465226540220488) (lf 17181925530) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 13577312605488510992432) (lf 140749837647928) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 81605370651179753903570950) (lf 1144013270459334708) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 103916265447603) (lf 125356405981236) (lf 103916265447603) (lf 103916265447603)) (node (lf 14564384969) (lf 1022425980218163268) (lf 14564384969) (lf 14564384969)) (node (lf 7986798679) (lf 1044923081460154400) (lf 7986798679) (lf 7986798679))) (node (node (lf 12483518602) (lf 16912449564) (lf 12483518602) (lf 12483518602)) (node (lf 68723570860077) (lf 15435874394) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876069) (lf 8117288046444081840142) (lf 1876069) (lf 1876069)) (node (lf 141304358953183) (lf 8117540274411494113342) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 3288670247) (lf 1080966172666970142) (lf 3288670247) (lf 3288670247)) (node (lf 4899528773) (lf 9298239994716249522262) (lf 4899528773) (lf 4899528773)) (node (lf 811051) (lf 8560009908611962896406) (lf 811051) (lf 811051)) (lf 3457327))) (node (node (node (lf 319495) (lf 3424633) (lf 319495) (lf 319495)) (node (lf 131403384938639) (lf 112161863598126) (lf 131403384938639) (lf 131403384938639)) (node (lf 14564352197) (lf 1022408385884373028) (lf 14564352197) (lf 14564352197)) (node (lf 958547) (lf 122056126218320) (lf 958547) (lf 958547))) (node (node (lf 5436219409) (lf 1144026464598868044) (lf 5436219409) (lf 5436219409)) (node (lf 16577405079) (lf 9371981916323250487348) (lf 16577405079) (lf 16577405079)) (node (lf 12765696389844703002698) (lf 138003608223824) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 141303956300009) (lf 8191201135623248773156) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 52231030431759) (lf 1117005965339246620) (lf 52231030431759) (lf 52231030431759)) (node (lf 34638576082975) (lf 139654083887216) (lf 34638576082975) (lf 34638576082975)) (node (lf 108203214782563847118798918) (lf 846754800640425998) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 17249067249) (lf 1153049061244076102) (lf 17249067249) (lf 17249067249))) (node (node (lf 12416589993) (lf 112156226453534) (lf 12416589993) (lf 12416589993)) (node (lf 1663051) (lf 9372063008604333998182) (lf 1663051) (lf 1663051)) (node (lf 1663147) (lf 8117414151631694954518) (lf 1663147) (lf 1663147)) (lf 3547567))) (node (node (node (lf 1253511) (lf 3473791) (lf 1253511) (lf 1253511)) (node (lf 97318524526737) (lf 9298086850338686091310) (lf 97318524526737) (lf 97318524526737)) (node (lf 52232641372183) (lf 1022425978204897318) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023635) (lf 8117315077937450762272) (lf 2023635) (lf 2023635))) (node (node (lf 151734483877906) (lf 113254932398108) (lf 151734483877906) (lf 151734483877906)) (node (lf 1405154423310975000) (lf 8855364999165921312826) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 69825364451359) (lf 140753059471464) (lf 69825364451359) (lf 69825364451359)) (node (lf 9187586568371679461560) (lf 8117414165925346115632) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 11476983971) (lf 1117018059967332380) (lf 11476983971) (lf 11476983971)) (node (lf 13624729795) (lf 8486529206778466173004) (lf 13624729795) (lf 13624729795)) (node (lf 62129454243913) (lf 1044913185855504398) (lf 62129454243913) (lf 62129454243913)) (lf 3326217)) (node (node (lf 12550758563) (lf 1117010363385823262) (lf 12550758563) (lf 12550758563)) (node (lf 12249124504285802504266) (lf 1022407285433204758) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16175177901) (lf 1153042460952985622) (lf 16175177901) (lf 16175177901)) (lf 3260753))) (node (node (node (lf 11476787339) (lf 117656804573214) (lf 11476787339) (lf 11476787339)) (node (lf 1482931) (lf 9371972905825460846638) (lf 1482931) (lf 1482931)) (node (lf 9076798002144061571270) (lf 1022424879901212728) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980582645) (lf 8117414157129253093408) (lf 16980582645) (lf 16980582645))) (node (node (lf 270361) (lf 1135002771930857500) (lf 270361) (lf 270361)) (node (lf 105016045559979) (lf 139651667968076) (lf 105016045559979) (lf 105016045559979)) (node (lf 17248788697) (lf 828747003361427470) (lf 17248788697) (lf 17248788697)) (node (lf 114852565098911132447113276) (lf 1153025970828460092) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1026915284316102818) (lf 1144008871808172062) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 56630687883331) (lf 1144027563506221134) (lf 56630687883331) (lf 56630687883331)) (node (lf 136905372803273) (lf 855768601662570518) (lf 136905372803273) (lf 136905372803273)) (lf 3490079)) (node (node (lf 103915728511141) (lf 1144052852273938462) (lf 103915728511141) (lf 103915728511141)) (node (lf 122609439695047) (lf 124805576867876) (lf 122609439695047) (lf 122609439695047)) (node (lf 8523735087) (lf 1044923084815794208) (lf 8523735087) (lf 8523735087)) (lf 3318163)))) (node (node (node (node (lf 9518817198302440800262) (lf 3285391) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 97318524510375) (lf 8855464070661142249516) (lf 97318524510375) (lf 97318524510375)) (node (lf 12396716465226540187664) (lf 1022418281220735008) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 141303419363505) (lf 990895282450038844) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 113811198697611) (lf 13691314252) (lf 113811198697611) (lf 113811198697611)) (node (lf 9002857885867424759972) (lf 139650057355316) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 136903762043033) (lf 1044959921273897028) (lf 136903762043033) (lf 136903762043033)) (node (lf 2040055) (lf 8560262115688654241824) (lf 2040055) (lf 2040055))) (node (node (lf 6241394717) (lf 112156226453532) (lf 6241394717) (lf 6241394717)) (node (lf 68723570810909) (lf 17046683738) (lf 68723570810909) (lf 68723570810909)) (node (lf 107598678076771388835266596) (lf 8560027918612425900046) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 141304358756543) (lf 1153049060707205182) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 3825541157) (lf 13690830878) (lf 3825541157) (lf 3825541157)) (node (lf 5436416069) (lf 1035953265466703962) (lf 5436416069) (lf 5436416069)) (node (lf 1941731) (lf 8191093041535610290198) (lf 1941731) (lf 1941731)) (lf 3277113))) (node (node (node (lf 1368199) (lf 3219847) (lf 1368199) (lf 1368199)) (node (lf 8781505959233624260750) (lf 125356003328046) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443449541) (lf 1022421580024102948) (lf 16443449541) (lf 16443449541)) (node (lf 974899) (lf 1044953871141371992) (lf 974899) (lf 974899))) (node (node (lf 1319057) (lf 1135024762902249558) (lf 1319057) (lf 1319057)) (node (lf 16577454247) (lf 112162668904506) (lf 16577454247) (lf 16577454247)) (node (lf 68725718605853) (lf 1022438076188426328) (lf 68725718605853) (lf 68725718605853)) (node (lf 136905775325369) (lf 6789194543922755797030) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1318945) (lf 1035945568885194780) (lf 1318945) (lf 1318945)) (node (lf 1432179320012783646) (lf 7896134317226884448332) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 135805324288199) (lf 1153024868229808142) (lf 135805324288199) (lf 135805324288199)) (node (lf 17249018097) (lf 140753058463824) (lf 17249018097) (lf 17249018097))) (node (node (lf 3154485291) (lf 1135019264605519902) (lf 3154485291) (lf 3154485291)) (node (lf 6107521091) (lf 124804905680910) (lf 6107521091) (lf 6107521091)) (node (lf 8389533805) (lf 8117423158830949711894) (lf 8389533805) (lf 8389533805)) (lf 3260743))) (node (node (node (lf 1384593) (lf 229383) (lf 1384593) (lf 1384593)) (node (lf 132503030833321) (lf 9150548926545760272430) (lf 132503030833321) (lf 132503030833321)) (node (lf 122610110881991) (lf 1044959919260631078) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056371) (lf 792721500716531744) (lf 2056371) (lf 2056371))) (node (node (lf 10256524826167014998022) (lf 126450682544156) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12416622745) (lf 1135009369000984634) (lf 12416622745) (lf 12416622745)) (node (lf 69825364353055) (lf 6789077437138304417806) (lf 69825364353055) (lf 69825364353055)) (node (lf 1024123) (lf 140749300170800) (lf 1024123) (lf 1024123))) (node (node (lf 55528894275619) (lf 1117019159478976540) (lf 55528894275619) (lf 55528894275619)) (node (lf 1613893) (lf 9372081008709192351820) (lf 1613893) (lf 1613893)) (node (lf 62129454227497) (lf 1153040261392826382) (lf 62129454227497) (lf 62129454227497)) (lf 3178773)) (node (node (lf 26941055131685) (lf 131948912263198) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832738501) (lf 1130507970141470742) (lf 14832738501) (lf 14832738501)) (node (lf 16980484301) (lf 738678310154043424) (lf 16980484301) (lf 16980484301)) (lf 3473751))) (node (node (node (lf 11611021451) (lf 126450682544135) (lf 11611021451) (lf 11611021451)) (node (lf 1532083) (lf 9371981913024715604014) (lf 1532083) (lf 1532083)) (node (lf 9076798002144061472918) (lf 1022438074040942648) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980549861) (lf 8117423164328507850784) (lf 16980549861) (lf 16980549861))) (node (node (lf 5972959257) (lf 12482723868) (lf 5972959257) (lf 5972959257)) (node (lf 105015911276699) (lf 126457662455886) (lf 105015911276699) (lf 105015911276699)) (node (lf 140752388325592) (lf 891797398144729102) (lf 140752388325592) (lf 140752388325592)) (node (lf 139104127525053) (lf 140750105477180) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1368103) (lf 95663551791134) (lf 1368103) (lf 1368103)) (node (lf 127007486189767) (lf 9371972923417646891086) (lf 127007486189767) (lf 127007486189767)) (node (lf 8855486620552901755048) (lf 990876590483931158) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3277089)) (node (node (lf 15906250925) (lf 9371729710346070769708) (lf 15906250925) (lf 15906250925)) (node (lf 122609439662223) (lf 138001461231678) (lf 122609439662223) (lf 122609439662223)) (node (lf 16175194319) (lf 828753601236500518) (lf 16175194319) (lf 16175194319)) (lf 3424613)))) (node (node (node (node (lf 1335435) (lf 3457393) (lf 1335435) (lf 1335435)) (node (lf 97318524477583) (lf 9297969756748374245422) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107586627) (lf 124805307826208) (lf 6107586627) (lf 6107586627)) (node (lf 141303419314353) (lf 990896381961666622) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 927837190414786694) (lf 15436144742) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1098981675520925860) (lf 9371873829932193398836) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16711885001) (lf 1022438074980466758) (lf 16711885001) (lf 16711885001)) (node (lf 16577781975) (lf 8560289137286418513952) (lf 16577781975) (lf 16577781975))) (node (node (lf 34636831121431) (lf 1117004865827602460) (lf 34636831121431) (lf 34636831121431)) (node (lf 139100906021037) (lf 138553766936676) (lf 139100906021037) (lf 139100906021037)) (node (lf 128108474179749) (lf 8560036925811680657422) (lf 128108474179749) (lf 128108474179749)) (node (lf 9445881521099734106302) (lf 8560262135479863541828) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 7046897705) (lf 15301640222) (lf 7046897705) (lf 7046897705)) (node (lf 7047094345) (lf 1144050653250650202) (lf 7047094345) (lf 7047094345)) (node (lf 1958115) (lf 6936804516513626652694) (lf 1958115) (lf 1958115)) (lf 3391803))) (node (node (node (lf 335879) (lf 3441021) (lf 335879) (lf 335879)) (node (lf 62125695688721) (lf 138550143057966) (lf 62125695688721) (lf 62125695688721)) (node (lf 134155184308434) (lf 1022435873675477028) (lf 134155184308434) (lf 134155184308434)) (node (lf 111830139851395718072385586) (lf 140752253567068) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 188435) (lf 138547525812314) (lf 188435) (lf 188435)) (node (lf 1107989974287270054) (lf 125356808634426) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 16980353229) (lf 140752723837016) (lf 16980353229) (lf 16980353229)) (node (lf 136905641238713) (lf 1153022670817132582) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1297054836503805968) (lf 1144031961552699420) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 140200551866543) (lf 9298086866831360507980) (lf 140200551866543) (lf 140200551866543)) (node (lf 9076870068535266394310) (lf 8117423154432903200782) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3416479) (lf 1153043565162250332) (lf 3416479) (lf 3416479))) (node (node (lf 3154468875) (lf 1035941170838618142) (lf 3154468875) (lf 3154468875)) (node (lf 13758980235) (lf 124804099866638) (lf 13758980235) (lf 13758980235)) (node (lf 7315693645) (lf 8191237156723686408214) (lf 7315693645) (lf 7315693645)) (lf 3457357))) (node (node (node (lf 1646761) (lf 95666571690014) (lf 1646761) (lf 1646761)) (node (lf 1080961229026328720) (lf 1080959575597465646) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 119311441649815) (lf 124806381568048) (lf 119311441649815) (lf 119311441649815)) (node (lf 9224480056518695862450) (lf 1153018272367902752) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14429659287) (lf 11543085084) (lf 14429659287) (lf 14429659287)) (node (lf 1116994424494424216) (lf 113263388508236) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 140202699579599) (lf 7969669057857863204878) (lf 140202699579599) (lf 140202699579599)) (node (lf 2072827) (lf 1153049059767681072) (lf 2072827) (lf 2072827))) (node (node (lf 10773348923201055662114) (lf 1144046255204073500) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 13758931139) (lf 8855401038958056620110) (lf 13758931139) (lf 13758931139)) (node (lf 108807751488355205487591464) (lf 1153043559927758862) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3293461)) (node (node (lf 11068532865974057410602) (lf 1035953265466703902) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 1695823) (lf 1022435872735952918) (lf 1695823) (lf 1695823)) (node (lf 7584211047) (lf 846764701211131936) (lf 7584211047) (lf 7584211047)) (lf 3277145))) (node (node (node (lf 13691388042) (lf 139646432690183) (lf 13691388042) (lf 13691388042)) (node (lf 12550824083) (lf 9372062977818008420398) (lf 12550824083) (lf 12550824083)) (node (lf 66526426882073) (lf 140752723574840) (lf 66526426882073) (lf 66526426882073)) (node (lf 16443547829) (lf 8560172043696106668064) (lf 16443547829) (lf 16443547829))) (node (node (lf 14563877015) (lf 13690830876) (lf 14563877015) (lf 14563877015)) (node (lf 9224227824150619963546) (lf 139651802185806) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 140752388292768) (lf 1044919785475604494) (lf 140752388292768) (lf 140752388292768)) (node (lf 9335178535360133824700) (lf 1153042463503122492) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11745435815) (lf 1135002771930857502) (lf 11745435815) (lf 11745435815)) (node (lf 127008023044291) (lf 9372062995410194464846) (lf 127008023044291) (lf 127008023044291)) (node (lf 909421) (lf 6493974572352735019030) (lf 909421) (lf 909421)) (lf 3260709)) (node (node (lf 15906349229) (lf 117659287601196) (lf 15906349229) (lf 15906349229)) (node (lf 999912930287337614) (lf 16845586512) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040911023) (lf 855780696558911536) (lf 16040911023) (lf 16040911023)) (lf 3359079)))) (node (node (node (node (lf 1597603) (lf 3473779) (lf 1597603) (lf 1597603)) (node (lf 131403519221903) (lf 837765194242801710) (lf 131403519221903) (lf 131403519221903)) (node (lf 1728659) (lf 1130525562998865952) (lf 1728659) (lf 1728659)) (node (lf 1153054011731804336) (lf 990900780008177734) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 3288473615) (lf 16912449543) (lf 3288473615) (lf 3288473615)) (node (lf 12819308695) (lf 8855464075059188760628) (lf 12819308695) (lf 12819308695)) (node (lf 104576584825608357357961290) (lf 140754334302278) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 66527500640313) (lf 1153018272636338212) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 52231030448159) (lf 113255738097692) (lf 52231030448159) (lf 52231030448159)) (node (lf 138551150198964) (lf 138553901154406) (lf 138551150198964) (lf 138551150198964)) (node (lf 9003056068993060733092) (lf 1153018271159943182) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 141304359002361) (lf 140750776565830) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 15637749927) (lf 16912449566) (lf 15637749927) (lf 15637749927)) (node (lf 15638012103) (lf 9371981942711529554020) (lf 15638012103) (lf 15638012103)) (node (lf 1859787) (lf 7231970436092025864214) (lf 1859787) (lf 1859787)) (lf 3522875))) (node (node (node (lf 335897) (lf 3359103) (lf 335897) (lf 335897)) (node (lf 11216124826914795126800) (lf 7896134300734210031662) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1761367) (lf 140754334023716) (lf 1761367) (lf 1761367)) (node (lf 2007251) (lf 6493992592248802672672) (lf 2007251) (lf 2007251))) (node (node (lf 12013756563) (lf 1080990361923141639) (lf 12013756563) (lf 12013756563)) (node (lf 1107989973884518550) (lf 138550948364346) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 69825364451415) (lf 140752723869788) (lf 69825364451415) (lf 69825364451415)) (node (lf 136904835801273) (lf 7010591507102250238000) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 87650737709102135901454371) (lf 138546787336220) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 4765294659) (lf 9371909871923351961676) (lf 4765294659) (lf 4765294659)) (node (lf 62129454243941) (lf 8191246159524894654478) (lf 62129454243941) (lf 62129454243941)) (lf 3211529)) (node (node (lf 11611234443) (lf 1144027563506122782) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 140754333843470) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 140747555340310) (lf 7315497005) (lf 7315497005)) (lf 3440975))) (node (node (node (lf 1269899) (lf 245767) (lf 1269899) (lf 1269899)) (node (lf 3557187619) (lf 8486529190285791756334) (lf 3557187619) (lf 3557187619)) (node (lf 135804653068487) (lf 140752723509296) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121131061) (lf 8560118000500578123808) (lf 8121131061) (lf 8121131061))) (node (node (lf 204823) (lf 11677319196) (lf 204823) (lf 204823)) (node (lf 11585104751533025091626) (lf 126457528238156) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 14967087265) (lf 1153003977508569102) (lf 14967087265) (lf 14967087265)) (node (lf 14020088513050675347548) (lf 8191210153817619808312) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 99517413531813) (lf 783720896249823262) (lf 99517413531813) (lf 99517413531813)) (node (lf 15369576645) (lf 1026933971449757774) (lf 15369576645) (lf 15369576645)) (node (lf 128108608659625) (lf 747682210605482006) (lf 128108608659625) (lf 128108608659625)) (lf 3227927)) (node (node (lf 11879686315) (lf 1135033558256893982) (lf 11879686315) (lf 11879686315)) (node (lf 52232104501263) (lf 1044959918186889238) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523735143) (lf 87971265642528) (lf 8523735143) (lf 8523735143)) (lf 3440987))) (node (node (node (lf 1171471) (lf 98965106933812) (lf 1171471) (lf 1171471)) (node (lf 4094107701) (lf 112162266251316) (lf 4094107701) (lf 4094107701)) (node (lf 1549304248486395928) (lf 1044959920737026108) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 8121147495) (lf 8560181050895361425440) (lf 8121147495) (lf 8121147495))) (node (node (lf 972878685320454294) (lf 15301640220) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 33539064504365) (lf 136353804124246) (lf 33539064504365) (lf 33539064504365)) (node (lf 1876195) (lf 6936696425724523053070) (lf 1876195) (lf 1876195)) (node (lf 14093884496544902398014) (lf 8191246185913173721150) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 15503581351) (lf 1116991671687872542) (lf 15503581351) (lf 15503581351)) (node (lf 8486466154191170060422) (lf 1117010363385856086) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 892971) (lf 720658409120333846) (lf 892971) (lf 892971)) (lf 3260711)) (node (node (lf 26941189349391) (lf 136350985551916) (lf 26941189349391) (lf 26941189349391)) (node (lf 62127843434573) (lf 122056126259294) (lf 62127843434573) (lf 62127843434573)) (node (lf 1974385) (lf 140749300777008) (lf 1974385) (lf 1974385)) (lf 3539303))))) (node (node (node (node (node (lf 548875) (lf 3457387) (lf 548875) (lf 548875)) (node (lf 91277957943850287122169894) (lf 9371864818334892130348) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12396576851988690042896) (lf 1022407286104293408) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 13577312605488510795824) (lf 855787293628678204) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 81605370723237347941498886) (lf 963872580610506759) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 103915996995749) (lf 131953475846196) (lf 103915996995749) (lf 103915996995749)) (node (lf 16711885015) (lf 124807723745348) (lf 16711885015) (lf 16711885015)) (node (lf 17114800375) (lf 140748226428960) (lf 17114800375) (lf 17114800375))) (node (node (lf 102264984453258) (lf 17046683676) (lf 102264984453258) (lf 102264984453258)) (node (lf 68723570860061) (lf 16107044954) (lf 68723570860061) (lf 68723570860061)) (node (lf 57731139018789) (lf 8191075022739054264334) (lf 57731139018789) (lf 57731139018789)) (node (lf 141304358953151) (lf 1153040264614051902) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 3825541159) (lf 1116994970222805022) (lf 3825541159) (lf 3825541159)) (node (lf 5436416071) (lf 9298276023513268551766) (lf 5436416071) (lf 5436416071)) (node (lf 614443) (lf 1153009475603660822) (lf 614443) (lf 614443)) (lf 3244337))) (node (node (node (lf 581639) (lf 3449251) (lf 581639) (lf 581639)) (node (lf 8781505959783715651750) (lf 113261375242286) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14832787653) (lf 1022418281489170468) (lf 14832787653) (lf 14832787653)) (node (lf 958515) (lf 17181130832) (lf 958515) (lf 958515))) (node (node (lf 1187983) (lf 963883579015348302) (lf 1187983) (lf 1187983)) (node (lf 12819259543) (lf 9150666023434607001652) (lf 12819259543) (lf 12819259543)) (node (lf 1810525) (lf 127558583386192) (lf 1810525) (lf 1810525)) (node (lf 141303956299961) (lf 1153024869706203172) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10551960982613844549654) (lf 1135020364117164060) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 69823216705583) (lf 138555109113976) (lf 69823216705583) (lf 69823216705583)) (node (lf 108203214782563847118798886) (lf 8117414147233648443406) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304224751857) (lf 1044953867785797712) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 15637815465) (lf 1035940071326973982) (lf 15637815465) (lf 15637815465)) (node (lf 5302231115) (lf 9372081023002843512934) (lf 5302231115) (lf 5302231115)) (node (lf 9224444023323630321834) (lf 8191201127926667378710) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3227973))) (node (node (node (lf 1384583) (lf 3506559) (lf 1384583) (lf 1384583)) (node (lf 132503030849709) (lf 9371873826633658515502) (lf 132503030849709) (lf 132503030849709)) (node (lf 103367511432038389123694614) (lf 124805710479398) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023603) (lf 1153012774809681952) (lf 2023603) (lf 2023603))) (node (node (lf 151736094490642) (lf 117653515780124) (lf 151736094490642) (lf 151736094490642)) (node (lf 11511308765289616048152) (lf 8855401027962940342330) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 69825364418639) (lf 693636815516778510) (lf 69825364418639) (lf 69825364418639)) (node (lf 9445854497302006923448) (lf 1153024870511509552) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 12013887651) (lf 1135032458745249820) (lf 12013887651) (lf 12013887651)) (node (lf 14161600707) (lf 8855473095452583051340) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243881) (lf 140747018469390) (lf 62129454243881) (lf 62129454243881)) (lf 3162383)) (node (node (lf 12550758539) (lf 1135024762163740702) (lf 12550758539) (lf 12550758539)) (node (lf 12249124504285601153092) (lf 1022418280549646358) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16980484325) (lf 8560289131788860375062) (lf 16980484325) (lf 16980484325)) (lf 3293521))) (node (node (node (lf 13624270987) (lf 6040043527) (lf 13624270987) (lf 13624270987)) (node (lf 12550840499) (lf 8855473078959908634670) (lf 12550840499) (lf 12550840499)) (node (lf 8191327264458147414166) (lf 1022425979412856888) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712114405) (lf 8191201133424225517600) (lf 16712114405) (lf 16712114405))) (node (node (lf 466969) (lf 1144009971319816220) (lf 466969) (lf 466969)) (node (lf 105016045559963) (lf 117661569302606) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832836769) (lf 846761401870942222) (lf 14832836769) (lf 14832836769)) (node (lf 141304224719037) (lf 7969876248729490063420) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1026919682362613922) (lf 837765192095219742) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 56630687948871) (lf 8486529207877977800782) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803241) (lf 882790199426842646) (lf 136905372803241) (lf 136905372803241)) (lf 3178785)) (node (node (lf 11879686309) (lf 95669054717996) (lf 11879686309) (lf 11879686309)) (node (lf 113813078204559) (lf 124805711085606) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449731119) (lf 140748227035168) (lf 7449731119) (lf 7449731119)) (lf 3514795)))) (node (node (node (node (lf 1138823) (lf 3375473) (lf 1138823) (lf 1138823)) (node (lf 105015240155307) (lf 98967723868206) (lf 105015240155307) (lf 105015240155307)) (node (lf 12396716465226405969936) (lf 1022420480244023328) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 141303419347177) (lf 999902481704796220) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 783705509597364358) (lf 14362402902) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1098981675520925874) (lf 8486430114392524308532) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1777865) (lf 140752723673156) (lf 1777865) (lf 1777865)) (node (lf 17114783975) (lf 8191345248612301635616) (lf 17114783975) (lf 17114783975))) (node (node (lf 51131384602653) (lf 1026932871938015260) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723570745373) (lf 126459138850916) (lf 68723570745373) (lf 68723570745373)) (node (lf 130307766132933) (lf 1153011674090078222) (lf 130307766132933) (lf 130307766132933)) (node (lf 140204310257855) (lf 8560181070686570725444) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 7046766629) (lf 13825064990) (lf 7046766629) (lf 7046766629)) (node (lf 5973286981) (lf 1117018059967332442) (lf 5973286981) (lf 5973286981)) (node (lf 2056429) (lf 8191102048734865047574) (lf 2056429) (lf 2056429)) (lf 3309881))) (node (node (node (lf 1630343) (lf 3375485) (lf 1630343) (lf 1630343)) (node (lf 1450033) (lf 126455514972206) (lf 1450033) (lf 1450033)) (node (lf 16443482309) (lf 1022424878559035428) (lf 16443482309) (lf 16443482309)) (node (lf 811091) (lf 140751985131608) (lf 811091) (lf 811091))) (node (node (lf 1450129) (lf 1144031962157006934) (lf 1450129) (lf 1450129)) (node (lf 16577454231) (lf 113262180548666) (lf 16577454231) (lf 16577454231)) (node (lf 68725718491165) (lf 1022439175700070488) (lf 68725718491165) (lf 68725718491165)) (node (lf 141303956283625) (lf 8560081975002093977638) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 18144022470681) (lf 1080981565829988380) (lf 18144022470681) (lf 18144022470681)) (node (lf 1432213954964701214) (lf 927853679464792140) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 128108608413863) (lf 7231979438893234110478) (lf 128108608413863) (lf 128108608413863)) (node (lf 1157564759124410608) (lf 1153042465382170712) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 3959791659) (lf 1144026463994478622) (lf 3959791659) (lf 3959791659)) (node (lf 6107521035) (lf 137999045214222) (lf 6107521035) (lf 6107521035)) (node (lf 7584194637) (lf 8191210135125922136086) (lf 7584194637) (lf 7584194637)) (lf 3342663))) (node (node (node (lf 1646737) (lf 1105948) (lf 1646737) (lf 1646737)) (node (lf 132503030833297) (lf 9298122879135705120814) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804653084887) (lf 1022418282294476848) (lf 135804653084887) (lf 135804653084887)) (node (lf 1859795) (lf 8117360113933724549152) (lf 1859795) (lf 1859795))) (node (node (lf 84023517438318590189256710) (lf 136347495153692) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16711622837) (lf 8855464078357723643962) (lf 16711622837) (lf 16711622837)) (node (lf 14967038159) (lf 6936651389728249266190) (lf 14967038159) (lf 14967038159)) (node (lf 1040507) (lf 1153040263674527792) (lf 1040507) (lf 1040507))) (node (node (lf 55528894308389) (lf 1135033558256893980) (lf 55528894308389) (lf 55528894308389)) (node (lf 55530505183301) (lf 963883575995449422) (lf 55530505183301) (lf 55530505183301)) (node (lf 66528037642313) (lf 8191345238716696985614) (lf 66528037642313) (lf 66528037642313)) (lf 3195157)) (node (node (lf 33538124898341) (lf 136347495645214) (lf 33538124898341) (lf 33538124898341)) (node (lf 15906480325) (lf 1022424877619511318) (lf 15906480325) (lf 15906480325)) (node (lf 16980484269) (lf 747685509408800800) (lf 16980484269) (lf 16980484269)) (lf 3178841))) (node (node (node (lf 13758734475) (lf 126452897726494) (lf 13758734475) (lf 13758734475)) (node (lf 1466531) (lf 9298239972726016966702) (lf 1466531) (lf 1466531)) (node (lf 9076798001593970114710) (lf 1022439173552586808) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072821) (lf 8191210140623480274976) (lf 2072821) (lf 2072821))) (node (node (lf 5973155865) (lf 918836583665713180) (lf 5973155865) (lf 5973155865)) (node (lf 105015911211163) (lf 131955220676686) (lf 105015911211163) (lf 105015911211163)) (node (lf 122060556402848) (lf 84671925452814) (lf 122060556402848) (lf 122060556402848)) (node (lf 9445872513900345131228) (lf 1153040264479834172) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 56628003266595) (lf 1026916379263352862) (lf 56628003266595) (lf 56628003266595)) (node (lf 127008023060679) (lf 8855473096552094679118) (lf 127008023060679) (lf 127008023060679)) (node (lf 9150634525732254580904) (lf 999883789738688534) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3522851)) (node (node (lf 12684992677) (lf 98967589650476) (lf 12684992677) (lf 12684992677)) (node (lf 131405532684431) (lf 124807724351556) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194287) (lf 999890387076890662) (lf 16175194287) (lf 16175194287)) (lf 3457381)))) (node (node (node (node (lf 1597579) (lf 3482023) (lf 1597579) (lf 1597579)) (node (lf 131403519221927) (lf 9371756733043346669614) (lf 131403519221927) (lf 131403519221927)) (node (lf 6107586579) (lf 1022435873407041568) (lf 6107586579) (lf 6107586579)) (node (lf 1153054011731837160) (lf 999903581216423998) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 927837190347636870) (lf 16107044871) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 12819308723) (lf 9371909858729212428340) (lf 12819308723) (lf 12819308723)) (node (lf 16711884953) (lf 1022439174492110918) (lf 16711884953) (lf 16711884953)) (node (lf 2023655) (lf 1153043561135718432) (lf 2023655) (lf 2023655))) (node (node (lf 52229017165847) (lf 1135019264605519900) (lf 52229017165847) (lf 52229017165847)) (node (lf 139100905971885) (lf 139653278580836) (lf 139100905971885) (lf 139100905971885)) (node (lf 130307497435301) (lf 1153012773601722382) (lf 130307497435301) (lf 130307497435301)) (node (lf 9445881521099733975230) (lf 1153042464039993412) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 11342766245) (lf 15435874334) (lf 11342766245) (lf 11342766245)) (node (lf 7047159881) (lf 1144052852273938522) (lf 7047159881) (lf 7047159881)) (node (lf 2056431) (lf 7010591492808599076886) (lf 2056431) (lf 2056431)) (lf 3440955))) (node (node (node (lf 598023) (lf 3473789) (lf 598023) (lf 598023)) (node (lf 62125695672337) (lf 139649654702126) (lf 62125695672337) (lf 62125695672337)) (node (lf 134154915823812) (lf 1022438072698765348) (lf 134154915823812) (lf 134154915823812)) (node (lf 2023669) (lf 1044957169676255326) (lf 2023669) (lf 2023669))) (node (node (lf 10403111059) (lf 139647037456474) (lf 10403111059) (lf 10403111059)) (node (lf 1107989974287270038) (lf 126456320278586) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 16980353229) (lf 140754334449752) (lf 16980353229) (lf 16980353229)) (node (lf 141303956185305) (lf 8117414160427787976742) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10805772432) (lf 126450683035676) (lf 10805772432) (lf 10805772432)) (node (lf 17114325167) (lf 9371873843126332932172) (lf 17114325167) (lf 17114325167)) (node (lf 9076870068535266394278) (lf 8191210130727875624974) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3514795) (lf 1153049062720471132) (lf 3514795) (lf 3514795))) (node (node (lf 11745468587) (lf 1080977167783411742) (lf 11745468587) (lf 11745468587)) (node (lf 13893198019) (lf 1022435872199081998) (lf 13893198019) (lf 13893198019)) (node (lf 7315693613) (lf 8191246163922941165590) (lf 7315693613) (lf 7315693613)) (lf 3490125))) (node (node (node (lf 900812294652559494) (lf 98959536406535) (lf 900812294652559494) (lf 900812294652559494)) (node (lf 1080961229026295952) (lf 1116988373153300526) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 122609976631495) (lf 1022435874480783408) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007157) (lf 7010591498306157215776) (lf 2007157) (lf 2007157))) (node (node (lf 14429642899) (lf 918828887084204060) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 117661435084876) (lf 1531963) (lf 1531963)) (node (lf 139652943757518) (lf 8117243010447808053262) (lf 139652943757518) (lf 139652943757518)) (node (lf 2089211) (lf 846777890384609336) (lf 2089211) (lf 2089211))) (node (node (lf 99517413499043) (lf 1135043453861691420) (lf 99517413499043) (lf 99517413499043)) (node (lf 125907840311491) (lf 9150548944137946316878) (lf 125907840311491) (lf 125907840311491)) (node (lf 108807751488355205353373736) (lf 1153049057485979662) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3326229)) (node (node (lf 11068532865973856059428) (lf 1117018059967332382) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 52232238784583) (lf 1022438071759241238) (lf 52232238784583) (lf 52232238784583)) (node (lf 8523751535) (lf 855771900465889312) (lf 8523751535) (lf 8523751535)) (lf 3342681))) (node (node (node (lf 112161729937546) (lf 139647037456414) (lf 112161729937546) (lf 112161729937546)) (node (lf 1482805) (lf 9372080992216517935150) (lf 1482805) (lf 1482805)) (node (lf 1549287205854838808) (lf 140754334187576) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 2007221) (lf 1153029267484344352) (lf 2007221) (lf 2007221))) (node (node (lf 12416458905) (lf 13825064988) (lf 12416458905) (lf 12416458905)) (node (lf 9224218816401005428890) (lf 14362034262) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 140752254075040) (lf 140747824283662) (lf 140752254075040) (lf 140752254075040)) (node (lf 2089087) (lf 1153043563014766652) (lf 2089087) (lf 2089087))) (node (node (lf 15503532199) (lf 1144009971319816222) (lf 15503532199) (lf 15503532199)) (node (lf 127008023109831) (lf 9372081009808703979598) (lf 127008023109831) (lf 127008023109831)) (node (lf 893027) (lf 6789122477532624715798) (lf 893027) (lf 893027)) (lf 3309861)) (node (node (lf 8707709976289488486564) (lf 11543461932) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1071970524325265550) (lf 124809066528856) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 17114718415) (lf 990888685380272176) (lf 17114718415) (lf 17114718415)) (lf 3408231)))) (node (node (node (node (lf 873787397950750854) (lf 3252619) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 96218744414351) (lf 8855274920576303972398) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134467) (lf 1044959918857977888) (lf 14430134467) (lf 14430134467)) (node (lf 1153054011597586608) (lf 999907979262935110) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 5435957263) (lf 16912539772) (lf 5435957263) (lf 5435957263)) (node (lf 16577454265) (lf 9150611980239078457396) (lf 16577454265) (lf 16577454265)) (node (lf 12765696389844770185298) (lf 124809065988176) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 13872496543863466164312) (lf 828752496758816804) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 34636696838159) (lf 1026933971449659420) (lf 34636696838159) (lf 34636696838159)) (node (lf 138551150198956) (lf 139653412798566) (lf 138551150198956) (lf 138551150198956)) (node (lf 9003074083391570215076) (lf 7010591488410552565774) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 17249067261) (lf 8117540278809540624454) (lf 17249067261) (lf 17249067261))) (node (node (lf 11879653541) (lf 17046683678) (lf 11879653541) (lf 11879653541)) (node (lf 14564270277) (lf 9372063007504822370404) (lf 14564270277) (lf 14564270277)) (node (lf 1859755) (lf 7305757412386998288406) (lf 1859755) (lf 1859755)) (lf 3162431))) (node (node (node (lf 598057) (lf 3383707) (lf 598057) (lf 598057)) (node (lf 11216124826914795094032) (lf 927837186790375470) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 52232775721031) (lf 1022413883576811558) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007219) (lf 8191093047033168429088) (lf 2007219) (lf 2007219))) (node (node (lf 14161240211) (lf 95660598870044) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 139650460008506) (lf 1515577) (lf 1515577)) (node (lf 52232909938719) (lf 1044959923018727518) (lf 52232909938719) (lf 52232909938719)) (node (lf 9445854497302812360920) (lf 8117396151526836600880) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 11208532131) (lf 139646433181724) (lf 11208532131) (lf 11208532131)) (node (lf 13356277955) (lf 1080976068271882316) (lf 13356277955) (lf 13356277955)) (node (lf 66527500755045) (lf 1153030365788028942) (lf 66527500755045) (lf 66527500755045)) (lf 3227913)) (node (node (lf 11745452195) (lf 117653784674334) (lf 11745452195) (lf 11745452195)) (node (lf 51132727140421) (lf 124804905746454) (lf 51132727140421) (lf 51132727140421)) (node (lf 16175177957) (lf 8117540252421261557782) (lf 16175177957) (lf 16175177957)) (lf 3457359))) (node (node (node (lf 1400971) (lf 1105950) (lf 1400971) (lf 1400971)) (node (lf 3557187603) (lf 8855464071760653877294) (lf 3557187603) (lf 3557187603)) (node (lf 122609976533143) (lf 140754334122032) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389566565) (lf 7010609512704666730528) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214797335) (lf 927837185984806940) (lf 2214797335) (lf 2214797335)) (node (lf 11585104750433446281258) (lf 131955086458956) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 17248805081) (lf 720660612304338958) (lf 17248805081) (lf 17248805081)) (node (lf 14020088513050675347516) (lf 8560145035292481929272) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 125905692598437) (lf 837764092583575582) (lf 125905692598437) (lf 125905692598437)) (node (lf 15369609413) (lf 1080977167783510094) (lf 15369609413) (lf 15369609413)) (node (lf 136905372803303) (lf 792718206879268886) (lf 136905372803303) (lf 136905372803303)) (lf 3277079)) (node (node (lf 103915460059301) (lf 1135039055815114782) (lf 103915460059301) (lf 103915460059301)) (node (lf 100949364644900102929465414) (lf 140754333909014) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449927759) (lf 972865490777735200) (lf 7449927759) (lf 7449927759)) (lf 3473755))) (node (node (node (lf 25840603766799) (lf 1026919677798285319) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825639461) (lf 113261777895476) (lf 3825639461) (lf 3825639461)) (node (lf 1777879) (lf 140754334220348) (lf 1777879) (lf 1777879)) (node (lf 8121147479) (lf 1153030366995988512) (lf 8121147479) (lf 8121147479))) (node (node (lf 102264984453258) (lf 15435874332) (lf 102264984453258) (lf 102264984453258)) (node (lf 33539064504349) (lf 138552827412566) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892579) (lf 7010483402019495477262) (lf 1892579) (lf 1892579)) (node (lf 14093884496544365527102) (lf 1153030369009254462) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8486285992611741450374) (lf 1144013269854748702) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466157489772093574) (lf 1135024762163773526) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909387) (lf 7969714098252183502870) (lf 909387) (lf 909387)) (lf 3440941)) (node (node (lf 34637904994343) (lf 138550008840236) (lf 34637904994343) (lf 34637904994343)) (node (lf 62127843434513) (lf 138003608715358) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856716849) (lf 855785094605422648) (lf 62129856716849) (lf 62129856716849)) (lf 3309929))))))
set_option maxRecDepth 524288 in
private def p30341 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e2c3c35099864e28d284bc02b005a0af284ac6631037209c40d86348e8f20ac3a350938fa6424640f876aa0e742448398b7ea12312f42638b62985741dc84090890c8218e424886c305a6159c32086390d860b3c615889f00ad30ae28286d9049e05ac55e86d9063627fc54582fd02a230aa847c0f9211b02c402b508b805600b415c50818b2e42042b08616a113165c843c5650c2d42068408c7f210e1b6455a5087962a0c1c47e48b19162015a842c7730e7942062cb90810c35420e325863908693f060208fc10fa9420636c9070a0ff0104207907ba0f61cfa83ec7d320f7207c3e15079849e015a3a0c0410e8220343ea847ca0ef165c30b507581f6015a082c48108d1040e0828013020541ce2608b58a0e307a418f506f835e0c1416e506d848e41ae2f7822aa0cf0b7483384a488770af415a80b701e60362219c4330c7a10ea834c347067e10c2807c6d70bf2403a833c79d0f4a1f8a7f3c6d70d1e17c438a4fcd8daa3f323e5c8270f95200e2c486031fce200a402c5d907fa162440283de9ef71b4c2558f7aa0cb1e943ce47fb902e1fea831c3770a69418641e87930df71b3c37d862d05b1417e7b9882e8f7320fc3dc4fd589f63f5282ec6810bba1be282dc0ab012141661b385249feb40ac7fa50578ad641560d282d4a0a7117c15e505187620f4a827c3a100ad41367e08040a0971dac3c5c81f0f1541260d18570900b201441987ba8f1f1f943c7503588fe40d2823c52f0add41162e18616a087175c3ec50418e721be281fc5d70df1201e4038588a07b17ac38948318d221c4a39ac73510613f461fe86068e7312b4368883d10821ce439a882f0fb63f442bd86e29fc71b441d485b91fc540ee39c882f0dbd40e60e085a6a06f0d7c1e947d98da240ac3ec8ff4a06b106423447d98fb21be439c8621105e1b72819c83f0fb13fd636884a1093e15fc7fa46ff8d9e1bfa818c377089d40be2f186fea05b17ac38c502b8d9a20f442087390e6a20bc3ed902a9eab1b647aa502b8942127c2bd86250db940a605b8100a04f19bc21a50258836107400f4255834e0942129c255009a094a811c6d906663cea810c6d906661c6a80fc47f08cd11b62e2832088cf11b43228466a03b17b42d3501b87720edc00f50198d9e1b7480bcfdb202b1b3c34085dd0df514a627d8528a02713fc2f983770d2a14e2808c3b11fc9403e19a8714a01b0cdc38a500b833a065c28d500989fe140c0bf47e18e72200c2c447378e6e1f82803c49300ad40162dc84a92007130436790010dba20bc39c87d9107a3d9a800c4c10756178c36786210c4a1be47b8849c9fff20cc3ed4ffd876a0ecc00f4f719ee21f6a7fdc01b02010d260358349017e007a7fcc21304ad3fde7ec88429feb18ac37c4ff38a02140c00f4ff18d06131c37c4fef906e1ed640b87b49fdb1814418883310213fae7a1880e9fd310642354fe7907e203a7f2c5d11f3d3f8e42087350fb620f439c882f09521b74312849c9f9f13fc7e74fe18bae3f7e36786fa9f9f16447e74fdd838208aa7edcfc710793f6641387f89faf06b411882069e933d242c44fd586ce14a27e9c0af04ad3f4636884ad093a189437041fd8afa161c30381fd07c13f3e339851a8df31b3c37c4fcd896619bc3774fcb893a0f143ec883f0f613f263ec8fc7907e20ba3c2c8170f093f1604b80950026012c06c4fc385921e36020878d1f8320343a04fbf84e2195405d82b69f7b0cfc1bd4295832e04fc0b3428b851618fc14a4fbb83d201ca7dcc74f105a1da27dbc26705e13ed634c80d89f6717bc03d80730b8601840e185a69e7f099415b444f8d2e3cfa224c449089e19527d8cfb11c9206547294fb18322064c72e4faf89fe14c42d34fad827e05927d5c677051d3ea6017834507620de2739ce731cea0e347424fa798260e1c60a4fa587ca0d141bc4e73872a0e447394fa19f423e8c1be833f07a53e8e1cc83d29f430f9479e4f9f8db206ec2d34f9d81f60e8c7cc4f9b8be60ec42d34f91836e3e427ccc02d0336015a7cbc19105893e5622e84570ca93e4e07b81369f2317d41144f8f805e0e7402b4f8d9d3218047434f8b83d209627c4c0bf02013e1e27f86d70d1e19527c2c1ef00e53e0e03980750ba207da7c0c0ad026d1dce41687729eff1b343c9879b0e721cdc41787e1093e1284312857b0dc93df6192808102513dee16f863309453de60dd81f705ee3dde02e8f75815e01d23cbc6d50b8e19b437845778aee15f431a82d91036209c3cb448b8d16122c2324f73907e1e4a7b8c73510813dbe2de81d69ea713e433185b71ea53db613382929ed713f428c4f698d3219527b3c6cf0bc60eac37c862b09393d963678329060606bc16e4f6384da19527b0c1611ebf13f41af851e9eb319842dd830b0dbd3d4636c826d05e11e563678f590e7220bc7a887950e6a210437e86ff0c4215d436f4f5185b6189c7a84f5d90823d6e41987949eb31b3c3c9883d05b618b437e4f5784b60b627aac26d03820bc27a9c1510a193d4616e857d0dbd3d3e1d085709e9b1b3c3ec87db0e721cd441788410dba15d437c4f4b8b1221047a4c83310093d1e32c85b90dbd3d1636882dc9e8720fc41e4f418cde1bd279fc4ff0bea05f429c4f3d868a0e0279dc6930e352d9e2ea85d916cd15ae025805104b115a62b480550ad5) (ReplayFast.packedGroup 6 0x1cfe27d873e902b00b4859480d834a4232405c6cf20c12026369906e900f176c7eb480180563f123fac05d1f111fae0578f8a85bb1b4c16e450989f21422292c4fb0a49034601180d0819f008c06740d38046034a066c0230199020e0108082810f0084043408580420212044c021011105ce012817282e300940b84369804e0da237ec6cf0df9149e27d85268f6720cc3d947e790661faa3e2c83f0fe91df6406877c8eeb20343ba474b901a1d2a3d6c80d0f891e9e40687ac8f4b207c3d3477b903e1dea3aec81f0eb91d4640f8750827b1e9409e47838f4a1e0a3dbc7e70f6d1d963f387648fff205c40347ed902e20523f2c82710491eae41387ec8f471e8c3d547d78f4620023e4c7a30fad1ebe3d187c88f431e8c3d7479f8fca1ffa3c4c7e50f411dde3f287888edf1f943bb400d905a0032398c82b0e611d16415879e8c6b207431a4589901616223a1c8090b1104f63b7813c80831d14020473d8e86010239dc73d00811cce39d8040801b1ccc006479d8f3a1e944248700a1f3131419482db0c661b3c16e85870c5a160438090f790821f6e41987db094940be367902e85b31b4c16c42e18da60b8216dc6d305b50b7e36982de8dbb1b3436e46e58d9a1b92371c6cd0dc53d1e3668f468e031b3c38044a18da21282252c6d109491276368849c893f1b4424f44a38da2128a285c4f90a15143627c850ca1c700bc87150d58b8a435283dc6d720f5416e014905aa0ef13fc83b50f58b8642ea09cc6d5027141b60db906ca05b1b5c816503d8dae40f2418c6d710613ed60158fb49f7702bc7dd4f418daa3d02805c4fd20153ef60178fbc9fe3178c7f84fb78db23eda7d2c02f1f493eb60cb8fac82ff00b40bf437d805e0df21c0c02f07010dee017837a86f300bc1bc437f805e0dfa79ec02f1e791c5e36b87168e2b1b5c38a47198dae1c62389c6d70e251c6e36b871a9e771b5c79d42f98db20be2379c6d50de505262818148869714041a540938052024a04bc029012d14e627f853881b300ac06c409580520252047c029011d024601480908a3713f428d451d89fa147229bc4ff0a6d14d627f853485e31b6417842f38db20bca17ac6d905e90bde36c82f69eb31b347ac451f89fa147a37ac6d50de91bc636a86f08ddf1b543774acd8d9a2b3286bc6cd21ad14662df8518a01300b480447318e620032878c0a521e143ce0528fc2a1e30e1c31c50ef811e0194876c0670b4d43ae5918a35046227fa874c37d0a020d1c32a50e7883e108400f50e58bba149a871c34506f5438631d86430d7d437e0e0833104554376014802d04512b3636886d31599436e33385610d7d43662db815103a5435e36886cf172d418e34585ed09fe157c8314b9b89f213ec5cd50d5849e42ea75dcd3904023aea864c2d32191434e345866921a312043614bdf883210da364c66917bd1b1e36386370d91433e2f690cd87620fe2865d097003202dc0bf82bca1930b4402b4f018d1a159c16886c09c7f38fc13f8e5a9dfb34dc78083d91df9431e00780110201421e2f690868f271b343c950c59e861fa27e3c6cd1f8d20f641f883d2029430e32f85b30dbf1b3436f4781902e1e02860c491086542fe2f683fa8dc31b343704f5783663d5a0edc1db0b4d42f60b6822f040d42ee2f6861aa0c3104c25e849e9f8f1b7c7e390608f7f205c3df503b897a1be23c9d03b0f25405e36690170dbd42e63348c3ca16f074c3bfc7ed104e1dfa854c59b0c35428e3298436a1431e143cc509b82a230a2844c183189942062f781c1066208b283dc5eb0e2941de2f48536993b17b430b4c77890e1afa61ec4910d7d146627e85188ff31fe441387bc985709b415a45198cce158428c4c23890211923f7c8170fdd2f7e24884368fa71b5c36c821906711cfe2ee85248d97207c39f80408c731034246d07b008111ee4b48327130104e623d86390c82422483b85670b2e186c8408c2b213642bc2af853b0a0a1b2c32685fd1956308c3e986bd015e015c24680f5215232741c390b517be008c63b80eb1956028c2cb861b2146072c12390a1027242dc61e818d04fe4216020908502a542de3268641052a0ae285ac65f0b6613e4148828f02960bec28586df21571fb44138834a1471b6485150a98c9a1b6431c837d003a428412381650522428e18d90a318fd4286326864102fe0ae265bc76702651f4e65586390c8242bc61180a30d3632dc1c980ed081a1f0c40f87d308f911ee31c8641211241dc2b385970c36426c857855f0bfa1a6c1ea8cab1846028c85486c3196e03b423d837f215602ac850447b995632dc1c983d50c96190421e847b0fa6207c3e1840f216a42ac23580ab01e6015a85ac3bd06f6005c7ba50a9995642a4246805701562ef485583db089a330a854c3d506fe42ac05590a8a167084c0bf50b1975e044c5e0845f17fd42be847908d0d8542b63e7875990561d62854c49b00ad429e3fd87dea11b03dc846509b8b2e1684014802f07ee426c35e90a7215642a240cc833103218d2855ccab193a0f645de50a98c9600ac017864108d6229c65b84431939429e0158bdea14b0f6422188a6a147428c4f8830113dd428e182830b14f142861698056a12342443ae509f8fa21d3e416874ea127424c09a509d8ed604d284dc02d0056190432682b89857165c615861a8f0f)) (q (ReplayFast.packedGroup 6 0x3fb436e47a1a0364812005d04d00821d7c3d080d100160da21abc7e50d4102362f683b1011a0fe42e183f306ae18640d480a71f1e03dc9179140a2e712f48b952378cee48ce8128436a45f0f342775221a15614221abc5ed076202341fc85c306ae48c2046c3570b8617b40468619246217b41d883f70b8602349108405853e0a6c83b408d8762170c2f6808d07ee48841d885ed011a0fdc30a835706e614b42978404a453027404d8e4c8817028c04f8cf8880b0ec42f683f7005e0a7438685c3080a0ce436c82970b4e0bbc0e381c5003e40940604405876217b41fb802f0452070c0df85a3003e09c4202841d0ca910162e185ed045206dc2d18677245e3eca01dc4050076102a046c5ed07da023414d92278d2e14e2046c02903521ae414e870d06ae170c1d885ed01190d5e1d885c30bda13fc27e92270d7206a42b7839d06ae0fca913c5c30bda186427f83b12466489c91452358726329a3e3c79f0f8d48ce1d883f7244f02ac91343578d7206a42b783a109b60f4a046d2330db2168c325864d0672136c14d808d07a60e842b7851506ae052400f8103018148ce2d380650442029c0475231815608643e9883ea45f013402580af05aa1ae430c522da1ce11a2915c65308d148a691083f8a44f0864912c05b011d3e861cc8fa0a4471f94421522189b6133c413521f8276054a90ec1e702c9486e1418c38a4330c0c4745217a42e0bf417f88d4a42f27c418488eca42b08640558250a427005c0395211861a2352907c363088d48362dd86e2a3d306ec90591e89ed31b641368f68a41718fc17b51f384da47ca904c0ad00f5481e0548094a40b17cc2d3520380ba0402900c063020147fe053807aa3fb179438051fb84da0ada8d1d1a3160d47e632c86e0a3b709b419991db23b947de136833305e547d60258256a3e70cc48f8c1c105f147be1d483c6a3d741348f551ed8cf61bf28f5c7d508f147a62e783150de1479e0be82bca3cb16e437151e3816e0362419c83302fe005408051e1835a082288cc2cf2231477e42388390dfe1bf42ba86210db9477634983330e29476e2cd82f8a3b306cc7a251a38966468a8ebc313150d468e26c84db1646129c258890115be16e41d484a10e6e20e48a38a87237a468c59051bd8cee1a348de51d58cf646b28e9c6770ca9472e3f1873720ca211c8e551d1874615ca331c1510cc6142a8e7c58705c1473619586fca3970ca437f86fd0b0218b417051c9865647128e3c301102d47162f286fea233099488c51c38ce21bc240ec6930bf220728e0c26f02fd46fe192900ca37b0b3c36151bb836e08aa8dcc1b70b4d28362d985bb141930f63438c3ca36f17e419a871aa36b0eac2f383e2a36739c41738de6a3633dc425051afa036169a88fc675223d46b636e91ab9fb61bf2554c307155146a61d891618be645828d3c6751ed546963438716a347196436e51478cc2451a8d0c3071efe43e28cfc5b9223546767a68ff4a337058428d5199a0561bf28cbc53b0a6d3d863398f60a32b058428f5193861a198437042098102179c1044ad1875602042f383e095533dfc16d4a7b94f62aa417f8ad094f70c341838a7aa32317240b2518f8a76146a8c6c147003d462e0278360a31319cc1cc8360a30f10d4219867306c1461620c8434a3073f24250518184ce0a3a6e0c2e70205352e6e081131a9507c60f885a6a2ff05848bec5cb0a3d45ee18986f4a2f317ec2d3517784ce19528bac737108e1bf28b9c67b0cb245728b8c5b30cbe1b728b7c065012d45b60dd8fb6a2d707148b4c1c72049459e02f8072a2cb055c0fb5163895612828b0c37707e5457e34785f10e2545767a6849d0af615fc36e8fdb0df1456e3f78508a21f0ea488751598a760d8c29a515788e21a7a8aacfdb0dbd454e19f8378a2a31b7c82f82daa29f17c4347839b074614d28a6c5f10d1e14e429a819d0ae5452e05b8fb4a2933ffc24e5147861a1b923d1c3510f4601028a2c5c70cda1bba8a1c65b0a11450625883d2a27f20ac34f88218f8a208289ec819108144ee15f828ca273018c04751378cd2125436151358e6a208a899c1a90ad944c632d853f0d411f6e1d584130fb61fda897c4b3086944b63bb873ca25707041785129a23612823cec3290f3a43e2893cd59224b376c2218ddea247018c04b51218e7a1ddc11f511f82c20a32783cdb308863c1a88ec4b109ed446e7e486e4a23319ac147511781a21d64399511589620d7c20c847f0ce610c281bc3b10b9212c481b51138b9240da888c0630121443e0d78f78a21b0ec41f9510b8bf244263438712a20f17e438c51058b721b72881c5c90ce60d7c7b551019f921b8287fc5c71f9943f632c90fb8b7212a485a8fc90db943c682f82dca1df1efc3ef50e58bee20c2865c5cd096e1bba85ac413095242ce1d4849ca16317dc846c4d30e2541be685811519b9419e0d3856ca0c30eac24e42418e7a1ddc12050598b661b92806c1b305c13f5e0d385709f9717dc3894fc5815602521fac59907e93e8619f837c9f17009c8784f7b8d9a42d27bcc6d320cd20161d3880483fb179c0fe4f678da23f2a7abc6d91ef120fe01490ee906709c4865482da1622f8a2bcc3a91ef510ee84b843a8aef15e42bb482b8d0a4162413c02f1f4120962608f66903f13ec872481d8dae403240bc6d31ead) (ReplayFast.packedGroup 6 0x190c328908a92a330e413f8c72917713f427f8881928a254429e894c90ff13fc27e85691636240c5898b210a7a1e423ebc8411eb60b6a3c8c553183d08e689682388d670a5411341b18342059a0b7cc0d04fe301a0a6cc97195e110c5ec413d836205bc0a6825d02791ab6327863b0869154e0868cba8a6701747f9453189fa13fc02980510ad9147633686f488f3175c33d8fde88c719d4359445b873a411a01ac023006a3372164cfc108ed05de39e878f1f2d00de3d387d4806b009c0128d3f1a2e116c29785310a66220401a86bf0d5a1b0201acbbb177a009468b80271a7e116c29988810a5e118c23c80351a9a0aa40bb92591ed614742e592e6806b11e428280251a2e0a8469180271a7e116c2978d570a4200cc01b80350d3a154c3eb8791059111e623180251a2e0a8469180271a7e116c2978d57052a343c43f84791a9921fe0128d1708c60a546878bbb177a009c69f845b0a6614bc6ab82a910fd22060138d3f004a345c22d852f1aae14cc2318bbd177618fc33982a1052a348c68788811a9a21fe92c887f1a75116e23180251a2e009c69f802b177a2eec15882a90542348c45d845508b6434c6a68673052a44dc68788811aad22ee69180251a2e009c69f8fa11a7622ec3348673052a343c89b8d5710ff141c13f887ea26f067492348bb804e34fc7d08d23004a345c5de90e900aa0e6c1ce91371a9a22ec14a92e725d3172c7b548bb9aae34ec687851d1175491e1ce856e910319a423cc69d04fe2202231c0251a2e009c69f8bbd177619dc9238677004a345c0138d3f177a2eec231847901e603d49748d231a9a14bc34e8d5688f319dc0128d17177a2eec15582b105423efc06c44639136118c33b8277004a345c0138d3f000200cc5de869b018e1d5c3e492eb004e34fc0198037087a115423c8d4c88c7009468b8463004e34fc1ce8d570736353413b8033006e00d434e82c7858e1e443e4847ca08f067482348bb8d3a141c45d52eb80560ac415482a10d8214bc87444638542348a22dc45b08c61952923c45b08c6491a974c05306fa0d1c1589246a5cf04fc0b152e58cde432a971c0af00e54b861368697056d4b7e0b38295034614da96ec51f03463daa943c65b250d4b6e0549138a5b3104c25252d784ce1b648e951c3886e0f3421a45c18b820c4c8e151d38832474a96ac68d056d467e85a84a9233d4b4e8aa86f88c3f19bc377461d8c3e162c30e482b89f620aa968c5eb23b94b3e07880d8a59b3f2425152cb8dba3f2483052b78d1e4ada964c6dd226a1a7a810c5f709a64082846c5f70e464232963c6931ec54b16292869f06c611c4232513f8bb213ec2a1913ea5871f1441752c1906e1fb4301437786ee1a54232503b8d0640ea84ec6cb21394afe3468f62a57b152434f52bb8b9a12dc7a052b980ba0bd295bc33324dd4ad633492b388323da27cdc4ff1f354ac61a685089ec71b647b14f5f8ce63d7a957c67705194ab62f5872523b94a16942850aa557067c12852a98cee3da2953d2850d3d4a9634f88210a494a8e35087e510254a8625986f4a53f17047e6529d8ab217a430b529b8bd620c231ac7ff0c691fc6269915e8f6f14241e087b70fe14a66322841b0d7e4a5e1d08360a52b1cac7e6529386ce3fc426388450f7e0f7a948c6d70d26493a946c53b2205465634b8654a2d31c7c7e64f618ca649d48b482f6947317447b04a0f8b5a283c32f8a390db944ee42288430fde1f9428586a1029644ea507ca0f232a0c1c50c51958b5a1b8c51cc4ad1455283e2d68a0f05f61b8c36f84a7095a12bc51c4a0f8b5a283c25384ad095e465436f8a398cb2294c51c835f2182295a8cac4af095a0c3c1868a13145a289433a835f0b9246544f44a0f8b5a1b8c36e9193061e195c3108a0f13ce16b42eb81bb1f6e0c8c7ef88450fda4a3429d8605045e28b4947c1610b9607da946d28d02c228b2946d27314591f9e3f3881086af0d5c421528b8a92142c944d2850d414a1e2a48508a50b1f9c411515ba2b620a2941c6450d894a0633083010dbd3fae7f586f8a3370d7c21c46b38b96466a354c6b30d521952902c20502e13ea61be83791f524812356c6bd0d5a0a8429b527f817602e432a527d80b6029c0398075247a023c931c3b10bf6498a93dc0a9026d49e605a80c6a4ef0f441e585a6a4eb09cc0e282f68f53030c162878f0ea91dbe3b787a8a4e7172c28d50938a560fbc1bd44538a5a114c1be403d807e00f401c909308ed49c62df856e87f7139430d43f587ea0fea6dbc027004636da937c5f10e3508ee39e8777047547d602891f4801303340048170a4db207412946c784ae06940d386c6a4d71a4c38b5269873a0dfa933c5f72199499631b86450869498e2e891b8a4c3180479c4fed8b5a3fb292fc6970bea05f429b525d8b2216940fb46478b9e19c437a42bb831a008c070904c85670aec32382b2a4b703a405a844301a14966212842d0ca9495e3ae80d0a4ab02f432a52538be61a5c29b5251816a0312927c2650ca949360a18166a497144c0b352498a2a15ca152c52d0add0a6615282990ca9491e1548654a48b017403a524380d20402920c5cb0b4e078428d523f84e2007a91ec05b014e024291dc6510c860ae237dc6d324761ffc3cc88450df548ee314863124733f7c917cf5d05b145060cf81669fdb))) (q (q (ReplayFast.packedGroup 6 0x141c09d81548ccf199c28d53a58bda095a043c007010d43b60e1822521d94e8e1ed812101114e862f68619273f16441fc53658a2a059a8c6c5c50c31424e07793649b5302bc9bf4d9d815644e20a1c1431b3a0e346d04da384fe03226cfc753018d2f2e8a6856888a7162c2cd81f68287050c6cf83871b4101a603580690b4d051e03583ba8287050c19f802f07062f2c5e48da107260e546d18da908a6424c1b092590a1e358c05e805d003e051c7ba8078a1270cfc1c18da10726368c1ca8da908a62f2c5e483c9079e49641af8271005e424c9cf805f23194e7e2d38fa90a561204226837b219e15a2849c02f2126169c0a38065003d0a96134801e8287368419f802f07062f2c5e48393072a368c6d493310a2a068c22982a524b2050c0b2806f003d4e762f683b10b86169a8c4d265086a10cc8c4846a878316e41d484a907811c86390903ca2ef1b648bb421184224e6e055883ea7330e9c1e050cb8cca432a9cbc63d0c8a1b0a4decb81139226f425d89d297034e5c5ad84c317014e5e26484bf16c94e563a38759010a000c066539389f617543f053918ab6497a28ec5c70a3919c67db8671271f164c37a538d82223bda9bbd37707a54e2e0ac8148a70f4e1c0945389815244429c3c765108d4e1631f82b6a7070bfc16d5381815a4dfe02e8072a6fb170c0d3904f07a54dee2d69280a6f3196496953778ba201ca928c0dd24a13e567ca9152a6eb3ed498a8654a6e7117c06c53718c6e10da9b7c66924fd4db613880c0a6d70de499c837ca4ab02fc92a53698ad23d7e2e48f5ea6cf1d7c06853658d3a11f29b1c39d0a5e0df29b0c43d01a148de0098011003248da152c39d0026004400c8515204a059c13586771f56195435582a4a6bf03e49925195803205fc1389194a6bb14542b75317a62e49e29a1c0fb26854d6e1ce837ca6b30f3403a5357815a01d29aac0ad00e54d4e07281172611135634884d521c94d4693f80d8a69f0a9c1578654a69b0e6c1bc534b8ed204d2984c0b526114d2602d80a700e94d1e14f82970ca94d1643b80568e3317dc38c534383520b527c1c05d1f054d060078056a67f0d041b0533d90321fdc294433d804e0cf43d1533b835215ba99cc5f30a6d4cde05f8106a66b017c03085a688a311449955333826a1da43b5874f0d96000406253318a2a0d82973c19725cd4cbe074839325d94cb6259866f0de54cae07a91e2a653231446484c111a54c9e0538072a64b02b402b50e58bee1c6a323c4d521c90c5e18b8646a64716fc64e421d87ce0fbc2d34211842208742d3532180a2014c2978570a63f0e7429790e2a4930e8492445138a260a5298ec0f508a2036298dc73d26331e3c1625317a13e11da98ac45901760362989c3ed06f14c460bf8015011d4c3e0d481a10a354c361f69110a61710642408669086d4c26086930782623ee406253058ce219b40b34f759eea07da981c44317b931860318ff2985330a4613828318c14c0604d8bb4a5ff180460a52fd859e44da97dc64f0c760d3421b52f98a462a3a923c0dd016a033254fc4fd09fe2a6c54f8543153942269238c8d071a329a612cc25211230e290fc283243d4bde30a8568a5db41343a980c4a5d7029c912514189fa140c8a04aa7896e0d82551caa715454a56078923a985309f413f8c28984b063c0c48c24a48f0e541c88c86a10b04ec84250ad8156086412b4d3b853646ea687c00f008601d2067c5cf019e18ec9504c4da47a08a211dc601047525464a88c5b030a31324a8c193031230fa140c39b1a1d033e27f8501062e0a0469d895101f64bac37586bb0e561c7c26f924725e20b540c081a50336033c23f837c819f4a542ce859507e64bb401380cf183e1e446538c5b01ca02841eb8387209a24a448e876d098a04c2067c83d25f20e2c0678c150c024bda067c02701ca42b4050904d016a045c222875f019d4be6605810d18b14bde1eb84ff25ee302461f80e51f154bb69768c12a5ef0f5c2918b6ea52b306c65c9295197d4bd62fe9132a5e7013402582d4a5e3014c02a82d4a5df180462c52ed992a326494ac10d107942b65fc805d211600ac05b8ff2a11704345eb4bf9821a2fe2587c543161d34ee14084e781ee3e02140c63b0b9e0a044a884eb09ce1bba4a8c5cf12a23f32657c0f1026d254637586ac9177033c85684768503173c94a8281181a22ec63a49418a7a2c6a45dc4fd09fe1bac3948c6d0ad231cc08688bb1a7621fe2a1854912810a0618b85cf25da0a044a8887f195e422c97586eb03de07a40868c3718b209fc6508601150d32be2ca872b0c2d21fe976887f0e5632ba43fc5cf1f9a1bac394887e92a30a0418b84fd09fe3084394872b03de07a40b78c0b12a22a8c54f8aa78a7a2a9a4a8c4fd09fe30543008a9d0a7e2a8241ed08b11750a069768cc525da0c5c375872b0e3e32ec60f86430ca213f427f810d11d20a044a8827f052a23f447f8907120216ac28582b50fd20c8c41e52ed89fa13fc97587290e5615a2975c5cf1f99491e27e84ff035215bc02982d4a26f13f428181b0995f173c657512d8c9e18ec2184be597d209fc5f2508b89fe34ec2a188fea08f009c0118bd09a9b0e8c2b74d3b89fa13fc4a5853f1285348e27e85030346059a3cfc79f0e79343e27f8501089a0df211dc201047532be2ca8616977b) (ReplayFast.packedGroup 6 0xe9c3f054538756514aa40c69320f54fde2dd9292a3b3178c26686f88a53177429450f1a1e21b820bbc19102ed205e18088169eff3dfc8ec53f582c64fd49fb547f864a4a02a3ec0a90121476619291d8a47f09bc91f547b9dde3be434e8edaa8f3505430d54778d221952143c2870ca951d641c91049077175c2d69154902f20ec40b50398bde40e29e2c5ef2789107e2348467083e0deaa39c19904a151c636b85f920715176a2e82f8a8df0bac2d3546d8ab21862736cd351b5a044c736546b862a4f1aa34c5f10a6946e62e780cf2371519e3488464a8cb035c21080c0a8c74c9c1fb54619f9245c2a2fcf7328b151760dd8320a85f50bc16f545b8be614d2a2cc5850c620b62a2bc53b0cd5515629e93d88cd71a3433582cf0d890bd617c82f504ce0c82941c63d25053dae29d834d1ed5514e2f387fea8a300b401785388efb05c43be875ea84f1754a13544f80aa05fa8dbc69109a246daa26c13f02fd512e2ea85430cfa149aa12c5430cfa1a82a03c26d28494fce19993f2a76b06ec9da53999056501c302507787fa4e62244c69720ed03f624480fca893128c2c382dca88f1764a1f410780ba041aa22c69702fa0ae29f1d25f27c6113aa21c29b0455510602980510ae550fe1fe8602a87b4a1c3f3c7e70c05465e25185831035081e3c287ed040e18140b69196a7ab09a49ea543b8be21a3c29b54398da61f743f1881b20ca161417047db8fb620aaa1bc4d321c9342674a8d09024236129eac1b927a950d62fc83371e75042600b8108a8670e7c277410980360422a18d255021150be31887fea85b4bcc7c94e5b8b7a07526d3c051009609426bcc0af00ed340e0d2825099fb35fc0908d02877733f46bc81211ccd0d061a083ba9b3734146c081211d1d333e6cd8da70236333a6cdc117022634a2690cd211cb635dc0908cfa9a4334846cd811b199950ae0dd826706220bda8b6c31122d950a61d584a49fa317647e84ccb8236332aa13c5430c09509619982f92847166c81151f187920f3c2d34335866a47c2a10d1f528054a2e2d5928aa83f0ea4251541da66a01d2a0dc1bb2779506602e8f74a82f16ac2a492870fce1812a0ac0af00f5504e2c5859907a550462e69050878f1ed41e3538fa71e0bdaa07cdf7281b04346e84e658bb618126d2cd271cca044c6d24f5586623d527fdc0171ff5502e0278053026d50260cd817ea7d73eb4113822d033e4faaa03c7c5101d501607a80d88ad715aca01c0b1026d479e34b91e6a803018403953ff8a862e729fed34923752e265ca8b7509762e2282dc22720b608b29fdc01701214fe613993bb05f14fde2b8851aa5bb4b742b88f6aa7eb4fa402a83a102c6146a9f9cf510b363cea410c67d0baa150c29388210d414fc62d881d4a7df177c1b387db0a514fb6805851b1e9e147a9f5c0ab04b14fa628f92dd02c54f9e3fd85288b130ea42c487ff20ca1f7c2bc5149a076104c25e914910814f9602e8078a75712d49d553e383520e742b950bd8b8a186a83bc5e90c3242f483b5165837245920e8c7ef0fda142c0e88604a7b709940ab93daa7c303cc06c53df82fa1a5c92f82b50a760afc35053dd83823eda9edc1bf02f205229ecc5b30cbe142a9ebc17b0291460e1d484a9230645c29eac15702914f4e2d585490fde1fb494383bf0c054f4626284ad1fe94f3e2e281bb03ed4f369dd9274a79706a42b953c9a3ba166c9da53b3905e16049d953c783763d429e2c1b70b8a169a9e1c4c50dfe1bf42c0857f0c563de29e0c44f24be4efe1ce8378a70f17942668081270e1c029dec26d05ed4eee00a8019020144a61d484a922514ee636785e503660c9c3ff87990fbe0b8431984a2a5474a8c30253b7802a06e47ba52b980f2017c95c5155a2aa3f7a940d28120be471a9c1c25b27054cf627d933ca667039499942c781de0b1a3d0c4ff0f41002e011800aa31310648c45319831a4c62983c0e5260d4c2606f93089f2b0e647ca433d870a0cf29bcc02720994a6621292988f53039c3d4513f8d0a44fa920c4fd24811f6e26187daa1d300bc87448058b5e20127b3c3a91ecd46568049194a52719ec9bc521f8bc64a4a554c4ad15511e76262879ca1270e5c8494da381ce368a90cc183243d04f627c813ca34712e48d142fd85fa4862908c30b242144c633e9130987b1c8c61e476f815e1dba9aec1a326b94d960d193648ce30c4c338524b8346492a924c1a324914cc61d09330a50f16ac943482b8bbe20aa94ec5bf253947a618a91e8a43b067c90e5229813e48a2205c0a5081528362d68a0c903f1a0440f40d381ba034a39fc6810e7d20560cc88148fd706943f553a9814e4ea2865c72921954a7e395929ea64f016c9934035804200d2937c0a7012945fe347926e8ceb19d48bf51538732454a09cc58f02713ef61cc8fbc9a43044c08b8d20a76b0ccc7a842a584d60a92568c4c315a120ee832883b0dc11c863438720a7673dcc16c53b18d2649529d7c4c109414eb63498714a4733dc438045758aea15f491c5053889e05f48295075834a41d23b7c19f03ce0962399c1a70ae50d4e1c980a50e6505561c8850700ea01cc1de81cb06a61dbc0aa53ab8b9a1bd29aec3a126b94ea602d923d0bf6023a01bc43f275200dc23b53a9887e0f5c1b453a780aa013c12b51a782c6469c0b241558312)) (q (ReplayFast.packedGroup 6 0x5b4a4250a7a14e3f52829c26d02fa47cc8f39053056a562607991e2a2c70ea48b155878f0a082aab3c1572acd561618281af064e560e2f28fc690931a0c424520b8b9e0c540dd920b0de956062549104aaff16ec18786e4aafb0ca43cac3070f2955ee1d594fd21de0f8a8e7cfff275d1c0633090fa85c312f42098849239e0b8442085810e0155e62099428903f40547fb881eaaef1a0c2658700aaeb0c1c3cc883705bf0b7c31386de9fab1a147ea50a18d021c027a2c4c3094108260d9820921423d12a2fc0ab04ad48be36986df106e20bca2f94528f271e4c16f42dd83660b727efc4ff09fa15ba7e3cfc71fbe189c9174fdf9fbe18847e355739fce05faab8c5ad0dbd1d0e27c86d3035e1d0a1acc5390a6e0d149df41c38ce613f434986d70b2606dc0e19025252219549f48359247d55be0d18164aadb36ac0898d2ca56719bc959556b86b210e2a5ccf432066104c25e94b920753f562ef8fd4a31f1ba48c78604aad3104c25e868322b94ebe1d593aea93719cc92a5175a2ea12829d9c329099a1c022bac57529364ecc36f556782b655967d685392a9214daab1c6932ac31c9481e54e18e4a5382aafc5490a7e2c627bec6d31ef9557655b81b3145d41ee392907aa01b1fbc9ec4809860a202482f90c29efb130c7be47e189f21f84407943e9efb0eaca2987990fbe46fc31984a48ec70eac7be87631ffe3d6c25286332019556e33f83670bbe4a92a1fc5d9287d55661ce837a8bc3178429247e18da61f82962c67d2589555e1838906aaab16941e94fed8a92176c1188fecaa370bec86152a58a7e4a92a43c5e5290d50fe2a4943ea7a7129ca8d51a9831a4f6222dc45b057129ae9e99148949f291452791a914d50dc61b883f2aaa703ac09a904ba0960b1212ac0af04a9488e33d949324464af2762d1c913353ade341893085bb0c9416e4d279d8a349c1008eb6a3bf1cdc8ef5461898226e2a29c1b328a550e6a30849ea7cf50e425251558b8a114c30d5151a7ce111a316c30722aa18b48a849db8a7a276aaa8c5d70dfd553e20992caaa9b14f4415554b897e42d2aa4c39d034615ca308c6110b4d551e2e19038aa8b19f42d6854325914b0e2d6944b25861b72aa1c0a9011d55062f184c10df148e625e92391015549e1d5952686af19ec1ab9492aa7f2c242a48b02aa7b12443cfc6690d8515563cf8554aa7717dc1f955398bae132c34186f8aa6f0fcca9ac39b06f954ce34586c4aa630d34218552f81620962a96c4431c4154ae25681031c6954a66aa81131b9154962559524aa4f178c8a455258b7a3d9aa91c683207d548634686c4aa3f12b4a7e551d897643eaa8dc73522e1546639690daaa2f19ec37c549785f64aea082c4190209421600a94968ef70fe41db935a8ebb060c84240098eba1dec004551583d236a2a89c02520994e96055939b274a0252a88c39f005202ac83a515ba26214fc8ad550f862a5392a86c0af04b1542e2e18618aa131ed48f7550780f24f940e382f6aa0b183499a4037871200daa81c5d91fd9540625f90faa9ff17b48225179838245e2a3ac73728e953f620984bb20c142ae9ec90ab22e147be25591eea9f70d7c21954f98976467aa7bc82b163d53d62e1861aa9e710cc20d8360a9e302d497654ef87521ffaa76c3011519003620a800ca26b44d486153c386524f0aa45c4fd291540e636c9038a7f307149fc53a3813e4e8aa75c4cf296551b62df946c8a531a0429451b98daa46e29ebc26f27ad198e2db8662987b19a461e54e99f1e015c01483f4a277196c89d54e7809a15caa72c5cf1e81538e07292ec9063162c41854698d1e51a22c2c7dd0fc6206c832858505bd4df62e1861726fa186aa70c5eb2089537e38f8725164551ce1099472a9bb1c9457d4a9d8a8614fc54e529b8e4a4a6aa6dc4cf09dd536658b854916494a6e268929a9fa316bc7e854d7836e091c11454d5a1561b72a69c2472319534619f8360a39f3d6c7ff91cea5d319cc97454cf8bda0fdaa66c5d70c0551b62f4946c921f16e42d9890ea56318641e9853b2561455e339910306be14ec8ab8430a35f17b48d748bb81c622ea7b5c6031ed60f0a803c673087210d41ae9006a99719dc21a54c9886a10e4a63c48f06c1531629d918ca39f473c25254c38da617940d987fe8803100420182c8a9834a1c95e834d08e210c295ec65b257952fe1cf8438a97b11fc26784eca97717ec8dd53c3a1f23d749e14b7f89962dfa424d06510921e6c39b8413097a1c04a5cc57f09491a5620c847f08ce11a431b8695296f3ef421b54b58a8620aaa59c419296311fc1bb541f8956507aa57c4c715ed52b62f184c10e0152ae052873aa95306dc11454a7860623928d4c4cf2351478611891e0a94b0d8c23354a38102133469b54a1861206b41188e5aa93f02048da549d83760942a4dc57522a90b660d982d920be1b92a1ec549287952662d686dca92f006407f5159874e180c8ac83dea7cf4f9c3e643538e620d4a3f0c1b30fc14a3e0db928ea54f15249539286a92b150c29254938cf640faa48c80b291f3dc481d548d8bae40ea3a1c5b70e8550be18181af0b6250baa45c4ff0ad233123bfc5ab0462198c3bf90d8a8b71a5ca2d548980ba4d5aa43c32b1fbd1f5e19487d71fbd09e628582790d41521603e822ca9073dcc3f447e18bce) (ReplayFast.packedGroup 6 0xa3458b8ba71655320e5dc8c830c7619441468c291519320e0f48bb90ca218ec148832098eb03bc1644c6f9f9255fa631c229067130ee0ae85950b1a186a5dcc15d177245046918c3a98830eac7a24bb9941a2ee261fc3a3086d30ee2ca858d0c312ee632884fd0c762c5c7bd8b2a974f167c2c681f7151a0c2e1858a00974b193c31d8438974313f4281819f20f205925cec4ff0a0211541be430b8616426a5b8c4a70861283650684fd162e13fc58f853f16512db62588360941b057429d872d0b2a163430b48218c86194427f8503056e205491d47918d0a149a35dd4d50a1114c6053805682bb057415f8b250a620b3cadf8b29019e280427f8b1f0cfa13f458b865b0baa16acae385950b3e2084951816d045e08c451b9327045114c659295c71142228c27e8b1702ba44dc5468531019e2cacadf869b05a6283435c86bb187232cc0a78b6d133e2e745b890c9246a1e425b8d5c716e2329a5cec6430c9e56dc2358c1f053a320a5b8d5c719660e4c21e88a107320dac8968af509d20ffc60f80ed23d52db6ae38cb309fe2c7c2ea84fd162e2c043428b6d193214947d087f727a644b25b6cb0108862f748f18c008f23190c328864909fe18ec0278099015a307c07691eb213a10f43c890e909b6326421f8cbe941b2c94ae38cc502ba13f427f913307422c9429880cf2b7e1e3632786c88a632a3489b95c709fa2c5c27f8a0102a230e42b486b91875096612c8a8c858f4bbc65d425982a230e20aec15d04b20b1a245cc3b04fe31d2163c4ff09fa15a4321953c84b305745b3825909fe13f42b4869b0a622c9435b8a0d0e5213a41638c57189e302c62a80ef01460e4c23e87d5091615b40c0819d2a2630fa245c4db0e5214ec2ca859d073a0fcc24542c789d22db416380a1094e14ec27e84ff162e2c7c59585ab0cbe17548b888370fde1fb49ec85090c06062c1c68b71114203ac3c642c7982a303460b839303220b1a5b6c4e909b614ec13b8d2316d92e0e0ce900896e331ac6068c6901da0e4c23e87d5209a009c0128c67188206747c74b6d84ee129c2cf84fd0b1a2c5c5959171106e1fbc3318a0103ee0c744cf8b6d181a31bc08e8c6305ce2fa25b6cb1704fe4f62506c15d141a13fc27e87290ad12d9e27e84ff009e01342b64a0d89fe13f40ae85690d6e14ec32885030c762d9cab78b2b141a2c5c500865f225a0d3428487ab106a3d648618a8d05f60a325b3cb2b164a057412c84ff09fa15a435b864f0c7616b458b84310cbe14ec2cf84fd0b1a13fc1a683a10a1215b43d581a3106a546c0fb478d962e46a47e1455389fe1404aac425989fe13f40ae85690a762c9432185950b3a193c31d822f034e419cadc804f073a0e841d1825907ee1b0c06784310917193c27e84ff094e136c2458553173a2e845b68b67170616b49cc45538aa62e9c5b8865f2a05154e2d585d50c0a204c4088fd90e6a45c45bb882b1715057659286430c76057436095bc82bb2c940ae95bb281a193c27f863b2b86154cae48ba518e630e46598bb918b612cc218834d01de06342d58b1f1142280459485d5046e0544a1e82c507261e325dccb25281a12cc11784ff164a570c2a995c90c9e18ec58f8b290baa54c4a0b4553ab8656ec0ae8b250b2a167427e84eb09ca137c2a995c107f2554c9ff8b6d194e32fc1ed8bb8aaa716542ce83f909fe2e946538cbf17720f6c57a455389fe4bfcae48ba518e630e46538c5b0322028c500855302a2554aae4c4fd162d571e27e84ff162e14f458f55c5946e08c450055c3964a1ca4a0655c1a542094a5d2c5490a7a2e929ffc4fd09fe4ffc5cf4c5d8c0231720aecb2509fa140c0ae8169019e5036a0695bf8e5e56f627e84ff162e2c7c29e948aab77033cadd940d0e5d56e605582572543190c3288219042a0ad20aec63b02ba1634add940d254156de321864f09c613ac232415d82ba3fb627e850303ca05d60cf816482bb190c31d95b70d823fb459284fd0a0605740b280cf0ca213f431d8b1716522cac2a48f7a82bb190c328819702ba05d2adbcfed0c86194427e8503281a1cbc06781651f5a067c0bac2b506724c9c0ba52ff983e4bfc605540d8c8618ecadb4fed964a190c32884fd0a0618ecadc8311062605947d6804d00a2067c15a813706620b9c7f695b70e5d3fb632184fd0c761b0458b8b29165628dc50089070cb63fb4118940cab7356e4addc6430c761b0427e8cc529b22ca2adcc63b0c8656dc2c6863b25434a8439755b789221b12adac39f086943ce0c890f29907320c08c8bb91802318605b8c60ab67190c27e84ff0c7615a40ce86c3074615b20bac5950b3e05d411455ab89fa56aa3bfc1ad0efd56c620c847f225f19bc89755af89a21c5aad6c3a907562b52ad5c4190ce63da2ad4c0b11a05473e8e78840a5af1a6496b55a78e5e13d2ad2ca2b046227daa2ed45d05e5568e00e817b06f54e7e2c5939eab431064813559f8e523f328b9c41322e54b062dc86590a864b04882559d8aca159c02b4f1d9a8e0f7478e55458cb25512acdcf2b1e460f646aa55998bda00bc01483b107ed545e2f19516a8a317c43479450ab2f17d40be8359237156561869570ab27199495f53b78b9605649db55918ba24142858c69321614e1e1959386ab1f10fc2218dc8ab1b01d403d85c52669562e2e786f4a90b)))) (q (q (q (ReplayFast.packedGroup 6 0x31a2a9c64f0c7611c421b41838f163e5a000c52300021d84608810b18f237045f7417382e6060c64341738aa60224632828f185e09fc29180e710424c6c0b98c868aa7009401087728a4702246328191031a31441478c2e8003321c0448c6501ce00045e780b50706030c11d80a5104231421c1c08918ca13f4281827704fe09f46178c7903de05a211dc0b50046321c0448c6501ce13fc280874d0ea61d648268383070e32149b0837c8003022463280e7005600043a9823b185e09fc0618bef016614ca11dcc87030605cc0448c6501ce148c5d980010ea600ac2818501047609dc06180b30aa6007a11dc089051e31440108c6501ce13f428182951a4605a46218c8d039608ea0c1c08918ca0264052809f014631445d98c11226a016c6218215011d000664387750002029404f818318a21dce5d98c430c93066410a90088003321c0b9808918ca039c8268025188600040448c6509fa192414a8c2f04fe212a324c2770f5105ce1c18393070e3fb464441718ed61e2c073818d04fe0b1209dc219227102265f7864918a20224621802502761dcc0c181850ec23044072817104022ecc0fc80a7227105c6643817102e644820b8c171191d1d86327863b087213a4647475b81523e4a324c6492a2a2fba324c50309fa48746178089188604ec3b98c792432072c971855380ba2fba11ec0f72805060e64384fd0a06029404f8c5117663f0c90e8fc918f230bc0e59218811305cc643819b20120224052809f18a208545d94173870605ca044c08905422f3c05a80dd053632048a0904d222e1d7c94a92471916045490d8c108113066c80481f9053632041508bcf09fa140c0c187610ebe1ddc3a5823d18a208545d9811f01120f541ec921d190a30bc2a9818f191908f60cd900903f213f427f85030316064c6178c8d25fa05942b481cb0bfa08f20c1c29b19020a845e7819b201216542cf91eb248e31441158123022a064c6458c1117de3234054930d190a3e7492d8c888277193c31d875b02760a8414d8bcf1902491c09181151916304426e843882e713f427f8c870726422464486bd267505c627e84ff0bfa180464686b90ad104ee62187790c86165427e858d0a06192414e81730e36323c0c18c8d0312208c0b8813b185e4bf40d08165019e1cbc90e86189047320432185950e3605742cf865103f208140ff832b064e2ecc62880ab130244e417c4183991632043218595191e310c2ce864f0b3e13f427f86b926764bdc643839d074631441138c8507e6119464481ff087e0f5c51e417382e603940748c1109c232220b9c29d19021de427e850303062e848988c8d104646a40b9813b185e148c5d9809d2259148e0158c6117dd05ce902817302e22ecc29181f9012a0fb4642513183060a7464080f3005600943bc9131185e04ec9028171176607e49125131835213f428180570706321c39d80a5225b48746284ba1830a062462891371919060e079802b09fa13fc027912d030606140c48c2f18a232345d09132a25b0264027802509fa13fc39d8823191a4cec35e8c890726321a324cc43004a1d6c3218651179e0af406e80b5248e034421e923518a2061494a8c8b0c9244b491d8bb302263042324c6430ca2192427f863b009e026487491310e7544b691d8c1101421cec5f78c87261a44b294ac43d09fe14042208445191254d4642523b89c232246438393295548d691a8bb30156086489c8beea46b044c0908c111916486e2718c8ea3d7069414d9009054208546408bcf1766047c92351a9804a062439d5141804a008c62182a1179d44de27e84ff191e1ae497b513582da500c15f9294a263321c896c3871909208e1c1882307163fb65ce8c84851f194431d8fed051e450285bc1e904a5426e0f793269f93016c9714fc380b63eea681cb0302a227da64fc6430c7656cc3604c838a7e14f45904c7d82262eb261fc051026d30ee32f951c981357145924a0d941a304a5b8cb71072e0e5464f4b71a46a32ca506cc090a46307a411c391072e322218dcabf2aae2caa185c30f14010a369a0807284b30e8c127c1a71fbd0576127929f02b9093e32784fd09fe18ec14682590352093c2b78bb9187d093e18582fb165613f458b85b3114609641468a0d02ba16542c682cf05a6567435c8a8d0c3608bc127824b140228dc0a88663035a42da185cb2b114613f458b8259051a057418d92fd059e0b4cace8a8d1046093c1854823851a0c6c12c86b918750c6e59584fd162e197c2d984ff163e0a3412c81a9057e193c31d8b290ade2ee41d1913110461cd45b886dc84b32cac18d828d141a13f458b8a0118fa44dc12c4c7d89fe2c7c27e8b1706360a3415f86510a0618ec16782cb16520594149913105f644d218dca0d09fa18ec58b8c83120e0c6c1888f6d18fa052c08890aa863705741468a0d0b2a163489b8a8d243631f418d861899070a3415f8a0d0ca213f427f863b162e2c7c64182cf165244c441488230fde1cd49ec90c302960bec1494c83957e2834a76831d18f92ee627e84ff03522ee25ded1c306c10c6e05781e92a2a0c6c8f98d0297730e842b7428d9772194431d829105192e9e0ce817e851b2ee4641828d177a2834546831d174e2f947a2c0b70a652e9e321865109fe140c15b923b05ce0cc40bf819d18010a3632884fd0c76) (ReplayFast.packedGroup 6 0x32cc9818c9882df13f427f8b47169215245a240cf89fe2a7c1ad8c830a922a82005c0cf001613a4327863b09d610d2005c0cf001600045d8849702de1ae45dc416f8002033c0058bb1092e0e840b78fdf0d6e0e0a0b7cc0d01ce140401485030346301c0b7805b003e02cc06393190ea9125e014849701ba15545e144978052305424b80a518164bac10c85410aab31845f045418c92190c32882bc892f4d2460f8497180e063c60a83950a821b2c3e1873b0e9e00a4280850300b6007c05983bd079a1ab4063816f2a224bfc20745418c9e13f4280863b004e008c6098bc307322e745de4497983e00a42ca84fd0b1a13fc2818501182a0e542a08c0d032a1e2c60c828f01ce302c97f8619014a029c02d801f01661ea460b84970d36155497688bd190622e22aac111264e07bc6074497873e305460580a525fe307c1ca84ff0eee120424b8fa100ae304c0cb8027141a15523d4cc0d183e190c31d84710d3a1b143bb478b983e150460686430c7610a460b86c50d3a0a3c3bbc5950b1a4bfc30c8b208a83068420486ad0a670f349a4440980520e7c07d8530819f002c61080010812033c2ca80010c8613742ce864f09fa14042588361073211941f98c9b195232d466083d7109511be27e850107422db2204cbbb0f5249ea067c5950b3a13fc270847f1f420fcc067435b89fe2a8c54f414d87322db2067d23d1775002e000800b029a033a0b9c5ab287905360a68000819f13fc1ea8fbd18260f6460a400b801600040678173182613f4280839906c213fc7de807d0b2a1674327863b07f20a048e1417380fa00042ca859d09fe1e2c2ce859500fa0fdc27e8501000205cc1d0836106b6102425887a8881300041d0885126490d6e03e85950b3e069c0ce8c53188a08a410088de82e701f42ca859d02e60fdc64c859509fa163427f835a82e716542ce84ff0f15033e005807d000216542ce84fd0b1a13fc1b180cf182a05cc1fb8ca706b72484237891e849f0374a78417380fa0d8c127835b09fa14041d083610b2a16742cf83f7079a21443d488df02e64c92127c3a1049d0d6e1d081f91706311c100824f18a9033e1b1800b00fa16542ce83f706b6033c0008c1908520d8c27e8501123e14cc204853b07422a9c35d89268a67305c1b186430c9e2f0c23584431235102627f892109fa247c321863b183e283429f892505421b12067c35b0b3a0d8c2ca807d07ee002c00080cf0eee1024299847f123514ce48e8cb9097e2312204ccb906c6190c3278cad08ca10fc48d40cf815a190c2ca864f08520f341c1807b019e249c26e84e908ca1c4c870891d123605748b9892486b70d8c1c3800b00020d6c20445238c9e13f4280863b2b6a0d82237c53d0a7e248c492872d0c2d0d6e00084a70b3a0d8c2ca807d07ee0e1c04f8021015a11bc48e85230f5221441ad932503020ef427f892109fa247c327863b080e1f0c365843501ce12445f48925177214fc6004523921201ec25480cf124d11be056859d06c6165403e83f7094e193c31d93810aa649140678927086a13f448f865f094e1ea442884ff1242190c2ca859d0c9e11c4291846f12361a14275849126fa24949538922881316742ca807d07ee027c01084fd09fe14045f085531786247c49088510a6602cc06e8b2f073e0d841de925125da1d4c0c085410f5a307c20485fd0ad92cbe25386ac82e70674114400b801605cc5f04a3d8b66197c80b48bb998a3174654484b887e2b9a411c44311752086071844305911ea607c86ac8f173ef47d084cf07f105ce00581728eef138c65e423b84762cd42568b2e847712ac2578b6282e702b40b986ad01f204da0b9c4e91805053627f83d51f7a08ec0a684e31951053627f83d51f7a0f642718c9a801701f400085950b3a13fc005817307f23ef411d86430aa6193c27f80010b2a167403e83f91f7a11bc3b09381019e1ddc0a6877981f23e023bbc5950b3a01f41fc8b4f16b212b465c8bd7024226c211dc23b19460f6464b46bb8cbe16cc35d414d829a1ddc21f844117a11dde649844517a91dce07891e282e7002c03e80010b2a167460d83f9182a027c1ed81730ec313f4280805d079a462c9ac417389fe3ef46098c1b1832044460795150aa62f0c222943309fe3ef47d38c130c9e18ec21a849102e5154e0158f448017002c291c64f0c761384291424f8c8613f427f863b034e419c1278615215e0114a01452389ba10d2005c021000213f427f8501182a027c005839f08520a04228836118323e9c6098bc3077a017408883d901ba02d46078fbb1816148c3e184090bfa4bfc61086b70ad1148e27e85030ea21b2c0638181031609dc0b38c0682e713f405a80dd0a020d841de9367182a13f427f87ad26f210240c0856f25fd002e03e80010b2a167432784fd0a0218ec00583f707322ef2005cc15182e0e4c0748173013e0004321864f09fa13fc7de8c1307b214cc05b846b1786110c5a88b530706307c2a0800a8707193c27e85010c760e845de4173982a305c03e85950b3a00ac017817317860fdc8528c1284770f6c1ee8c9082e7190c327802b005e11aa044cc8316d100060448c6501ce148c0b98c5107061d8460880a10476322c0008c81023a412c099423b8a461d845f78c1102e63144050808918ca0e0c0738553191211445e780b50476)) (q (ReplayFast.packedGroup 6 0x8de11b81768aa7175c2d692d28a6712f48cf4523875212a48a445078046445a24bd1f304da40c40be86970875123627c909488df16b437144098cb20fce2dc9128879b1364272871286b7194c21c42c78c6e191421c428f8e3a207210fc65b2549051602b84b9286a00ac0178145116e4d1425f901f115d087610e8865098e218210ec4cb099a229a0a2c02f005612e480f814509961314454414590ca12f44344091812200946c78db71b7608742e881f30b8a172c6c6821f1b8e0a3c0a288b8843f06741ce852f0ad90876010932719b105162838db501270e64a684091804233640128d8f1b6e2f6c5ec8091009e024c10f822501160b1c2d340938126008466c8091009a013c0128d8f1b6e2f6c5ec821d2b4605fc7d78067012d024e0108cd9012202ac6dd804d004a363c6db859b028a05fc2978dc70c320a3c44b4091804233640128d8f1b6e2f6c5ec809101260fbc41f428f851e18046c840938126005c00a806500ce3ebca27837a8123008466c80251b1e36dc5ed8bd9043e43b410e8090858f4c7c92f90e2851f17f40128d8f0042336410a819928bd0a0651b8171865228620b7c6d50db20c720a6c1dd22cd010697d800080731df4066400b80020d345d2400180720f340b882810002329c62d816f032231ca000c2810072000400581950326313a000c00109fe0e541c583f319221dac017828f1f79002e02083cd2666002a020c171079a000402084290a46002c0728039077a0534327810d0aa60e5462c82c717ae064c207802309190a0601c8171079a000402084290a46002c07283bd09fe11bc204816f072a0a0423f810d1f420b1c3c5907e82df00040208429001632ec0b7810d004e0e1c1ad44098072010400085950b3e13fc281818112a21024a21817e86b7093c600855317b90a061ad85950b1a00e40b88619107905be000804108520e7c0058cbb19320a045ce816e88df0d6c02085950b1a00e40b88619000210a4005864f107a329a1adc491008105c6020800102e21af45dc4171879a00040208429001603941cf84fd09fe0d6c2b48b670ada1adc2408c9f0302068c7d0855502e211bc0a6810d26fe31b461b8c49192a072c13f83870eb911be00580e5026a4ccc3b483870e9e125a0b8cc69186605c41f9435b879a002c072803900020104214839f0b2a13f42c684ff0bfa186c35b935d0ade011c0c0819d06b63ef42aa846f0ea21b2c24b83870c9e31a46d18c32892f00040208429001632546188c67021a368a237c3cd0016039400080410852148c1de876b0f860fcc2078387192a043409a43f3879a002c0728001008210a43278134879b00e400580a3014231521adc00b01ca00e400080410852148c1de83d506b61dac3e1803b0c9e31541c1c0a102690d6e020859d0b2a0a3c26f83f2851f1d4400080410852167400580e5073e165427f8fa105022e7421e83f900b63fcc05980c52116002c072925682df32fc9a98bdc807300e4a8a800b02de028c5f9416f815e0004020816f00b65444950808e82df00e4a8a816f06b60a3c5d68bbf0a0613f490e8001008202bc1cf9075007254545f28bf30ca218ec14885950b3a13fc07a8b9d00ae0fdc0d3819917ce2fc460083d925f10a3e147800a86b7002c0158bbf051f02d463e9306807302bc28184fd243a00040b78041073e002c2ca859d0ca218ec14980392a2241d41c1802b005e0fdc1ad828f17a22eac5e28bc907b20a0c43d428f80160394147925086b7002c1c18001008210a46508bb517a6044c984403982de002c072850309fa487461480c90eaa1e3c1ad803901460b14634435b82de002c072850309fa487461480c9051f1d3c9a5416f829a545400080410852002c086810b18f50536000804108522fe4005404180021ab423784fd0a0601040b78cb3029a064c90e8c5682df01040c0828f00021ab45b8800b0b2a13f427f85030a0205bc0c783cd06c20e641ad829b02fe0a8424b8165243a4ff224bcc2d178a30c405a811510450d6e27e850312a24874612413b815604ea0b7c6ad00021d84600414d9966063c61a4041808200043bb86ac80831ab40008b71051e053428084fd00820ef40b7836100a6013c3c5800b01da1d8403a801305922fc421e844301b22efa0b7c00b26920e0a020c0010d5a002c24b86ad00022dc4147835b029a1e2c00580ed00821ebc1e682c90e8214cc34d840f0bfa150c0b7478b8aaa0a848234533887a32442218bd301e6478c5f9449781320e0c02d9358829b00040a686ac86b7002c076800109fa13fc2808ca701460d6c7de83991f420f541b0843d077a19221adcc99004e002c65380a301da2dc41ad428f80021ab45b8800b09fa140424b828f0a6632cc65380a3079a0d841cc8c99004e0d6e164835b0aa63002299c0010d5a0a3c005849716e213f4280853318d631a405183cd06c20e6463380270592110c5e3855317d114ce147800b092e2dc429986ad00161e2c1c186c589624d22299c0010d5a190c31d86c5004214cc34e889a8a6714cc5db478b8d5a000402087c921261dde3b08bf6851f1ddc0c98195031e313c1478c268eef31cc0c8818d18b60a3c61c414d89fa14040a6473b8352413a327c10d194119261c9840720fa11da2aac027004a31122a0c65b22b5125e07680eb18d50e0e051930086b7) (ReplayFast.packedGroup 6 0x3bc0c88400869f14141a792e514490d3e1a784ab11b90d3e51685490b56196c43c8749146a560485586bb106e20d41a787ed0fca2fe451390b1146e19ec33394cd0c761a8495e8403031631d23a4ca2d0a9216ac2fe865b09663f342e789e714d612e460787b707fa289c3a48f368f6f19bc1d487b7069a10c4208952511b9303e25c85ab08e211fc9118a29146e104c2698a2707fa3d9a535ca2d075229ac23f8a290cce28dc858915f144e28bc25d83fd0ff129ae25984ec8ccf0ea42eb866720751d265168a310d3615a43f88a370bae53ac9728a291456289481d83a90ccf29ac42243cb8b2216641e5933526ad00e656f823114490026310862b095a303a002c5cb0ccd000e0c280090e92020c001800500712ec619391fc96a70ea4255849c95db067c95742db8c660b6a547d1d7157129062ee90a08417290410584b90d262c7438f91690b161c4a520c20b09721a4c5d884bf09862bb4ab08b1b286a1c8c41e91a516a629045b783230666121c2d68ab7237a4a045474aed9762130c10584b9286a311481185f715d9311632c8ab7145e5574192836d11fd2ec64cb820b897250d42f8915f22fe408c1918c451892082c25f896913021c8c0d9899b0cb223041b6c4ad1761082ea28915f22fe313c19185f1204613fca1a8a29156253742d6928115021ddc20e917f28a2457c62785f120462ac43918afd0cb213fca1a8a29064653742d6928115021ddc2088c5115ae09942ed8725041650ec913853b06da40dc57c93cb178d31461d4958109524b32105cc4f064605b40bd901b03660fe403e820b0f0a55d447c4c4fa02652c4210817b20364582624cc450972457c62384bf0e3e52cc57f4c458972457c6228c4709861c7c5794c478e3e2672622c4b922fe0c8c8af85f1204650d46228c47131e25a439187251336266432c85ad245e0c1c4604c47897217c4811917f188a0c8c8af84ff286a1b5c25f84c315ce289c3928aef0b5a4a043a58a7e988b2abc26189809887065ca264c398462399261bc6d129dd0d2e812834a986b0ea48a44c338d16121ca8c4c3182b22eac2184c2f8cd2124439186870d8530b682f95709857171439690d52b3a3272415c82b1fee3fc2614c5612645309e3308532984b0c1c16e4c2389660c5a610c5cb03760c44a158161147250623bacaad060229f2061d21905061dd43a980c2983f1b640814bf38bca2fca60dc4a911f5306625784ab1615305e173831c982b197c82c4c138dae51da608c64d04ea09cc0dd91ae981f440424f4c0d903a55ca378d3050de1302e837811f0232361a066c0e10199301e071844307b2192216fc5bb05bd0b6612d82d8980712ecabd4c018d2e565a170c68305c1082619282088ec70c943b14bf98b5650fa5fbc65b2ab52fce341923897e31b44a294bc98bda2f225f7c6d922f105c6195817086b316641ac4be98cc256525f3c5e327652f9632c92c28187037406144978662125a5f0c6912b5d2f7625a941097b709c4a324bd98cee46025ebc67722ed0a4e33b829296a310645a84091804602425eac67724952f4e2e192b097a319dc89d4bcf8da650ba0e8c5ab03a12f261d89462978f19dc7bd4bc58656528a5e1c65b254d205e3308816977f196c9454bbd8c7a4a625ddc5af20ed2ee61d181a7211d030e05a80c28a27144c29790e88a2719dc2894bb783ce36a25dacbb51ce23a5c0928d0a976b2ed478581191aa92ed608e811b1a710da61b4830f061a27ba5d9cf6328612ec618390f0975b0cdc2fc91ba975701bc81247cd8826111c8da87bf0f9902ee15e82b501764f825d2c3131ea92e862e68f9a973b3d4c5884b839b8a35440898e9296e3524c862928696db10642408aa096d3162c2c883f696cf12bc8824b59862614725a8c02f00561204345846a969f046408a8cd88adf0e841af856e969344349d483f485bf06bc18282de968f53fc87a81a70b8617b41d883d3015e0d340009011207209421f8c3f107d2169a295c02f06f2406c29542e9863e0c8417482918cee0a423d3c0f3262a0a623a5c2650d32474a1b4d21111d1001e3a587a7010a001c1b44b4588321a2c6114b2f809e01342b847f98cfe17641b385430a4a1fe41ef4aa78566470415b4aa38cf61a045c94aa18cd210d254fc38d072a3c3a506c4c724451a2620984bb095a4b2a0fec991133217644c683a707fa16bc506899f0d9e131c90f8ff1132e211442087bf0fda3ffc54f868912a217d44b481fd0ffe18bc2528992953f26644c685af07fa17644cf8ff1108a1fb43da83a713361cbca1f89950b8e19b47b54a0d93221c7c391899d13361964a8e899292a317643f687bf07fa456248fc1850726237e07780a5059122f6345866918ed074e2d881ad0462074a360c05720ea069c360452b86f24dac1be852b07f122e615b88150571229e269837885b3198418082d891371984a4c489786660c7243dd36b07ed21463499436909709fc71e483d8d0e4232411c69320411f8620984a28f5f1a4c1998c2a8f531bbc2e783188f1f16ac3f0478b84da0af23bec1ad02a20c247b747778cee4a422c4c6d10b111d8633b8f6c8eab0c9c3aa475d8cbe14ca3aac1b32b051d461828fc68d5b0c9c8e3464fa07e3f6ca4c463b8bae18122cfc65f233d093e011824e8adb1a242af86be8aab19a4248872d0d7d))) (q (q (ReplayFast.packedGroup 6 0x50e0c68d6b1e42050c073884b0c0239d473e83bf0679212e7258e531ca233e442583dd15353db66ee86011bc93d7664c8f6e9daf09941484c178c02503a143c6d7182e1c2c1738291050e01a499b4a9d950a2a7453e4a9b95362a42755c77706393a8e0a081689d4316ac32d9285257905ce0b98a2c9c93051c1a08e489c7b38f44fe4e9f8ce655ac00f4e858ce649ca739c33323f5316662c8eaa9c93106c21c4a9d951629fc5408ea115052a6e2fe8a9d0a922a6a6ddc66f08710d2e1a5801e9b6302e415a46b78d6e152a6b5c9411d090a0e6b5828304fe3a8a425c84b1c9135ae13e82829a271984ab842839d3e0a0c76b4b0f804e00940108d128a970e8c82445458ce64b740ac843928a240921c2c5450a963c6c1c28f12928325045878b129a8732f46a9811d022e36c25e7c0ab179e090c0478095002e019c1be953a9a0325a4118896099eb00e44f94b9998f233d454fc6011ad5276e1fa839b1a29275603183f88a9f276c4eb854313a9152e1c38a9e8a8b152c2a785451731326e64d8f6c93b715244ed435b8c7e0d6a669cd010142334c089811b1b7534066a18d009cbb504c79d45478b2655520c6c5fd0ad206342a38e5c954f1a4c55349418a922502695ccbd1a5533d665e8cf49acf50d497541439c9e180474840c9826a1da43a792510286032268fd2511a3d356e671917d179533ae67581131acd0e0e6908c791eba356c1c14e418236331a6bace731f6235d47204d158bee34361fc83f5076e0df2061ccbd1a2a336c68680c31a5535ae71281171ad53dbe2fe81fc881721bc432887110c22fdc43540a18142102a7b6cdd719be047c6ac4f6b808e48fa6f4cde90815050e13e814326653d9e08a81171c2d3d7608b8c73070637e26adc27f1ab5347e68f80c89cf30d3400081ef03ea078c28d933f0b4d35f636b87071a470b8c32a4cb9997239e46be8d231d093d1e38192589973180465c4de9814a37a27a2c1a71b8d32e665c83871cf935d665c86011ae93c8672486011cb93c3e1a283789d7f0cdc1594e419ce6093c6be4d9581260cfc7d4418d831a06547204d8b80463afa6c4c02d0332015a68fcd1f1b120a0c6ca4d1f84fa09fc6c54ccd9a3e04546664edf9caa34740898d929d83302c69c8e71022636ca75fc021199134660518d188a9b039c07280dd1aed151e2a8854d0a8e2e625e7c029179d326e64d8119022a331a75ac81d2162481a759d025087203046494e4da1d20fda6bace4d1ca635d41ca824e9a8735f40908e829a37044c08b8d1a9a83351c0898dbc99a7334c6a093531a8514c601485309a33026c6a3440ba452102c68c4eaf833e06941484ead99f235d40908e50988f311c4c6899b13263d1c7f783c083fb07f44c74ea5933615244ca4ea18cbe53e274dcaf3163a1f6c585455b87420cfc049855b06f53996861865f2441396e33b88791f0e15c271ec231146532ee0728cba9bd302746804dc78ae2514402b4db7870e3c826dac02f0732015a6d1c1131ad5363e36b80d90e0e49fa6c6c0a1014a3a126b8ce37022e35c2068c0b501a1348e1c5824e99c7454c1bc8cd9868e10e2410c023104133164fc8231145932fe6e581131aad32f608d81131b8d32ee07480dd1afd0e0e07280c91f720e0a65cc24f1b0932d63268641056d32ce3ac9246995b192c3208ca981e203e42344ca7994e3afc0c58ea0994f06340c88e9a8313329c0c48193030a3aca0c4cca71d5a06247604ca7830e06540c88eae99473ad40c28ec29943046460f8bec993f0ea47bc4c9b9aca375c0898ce8800708040014c9999be35640908de2992f34741ec8eca992b566c1ed83d71a7d324e1aa801e992319dc27f8697249d323e20984bf093d32360db8c8b89fa172c2d34c1b983623d23a8c1af0ea10a1e33b8286991317d48dc4c878b765612063c0e1016a09f40634c859322267c25e8992990302a498983ed27f531f693f92ce98f719dc8bd4c45883219bc23f8c4498f3338c6e881131abd31de9c18f5d2aed31d66f0811319e131ce701827f1bd131b625990c098d70e4c23e4bcf8156015a2ffc02b005a0aca1e2c7df0fc61ed43c09065078a396c2ff8bce98d300b40ce805684eb0bc413a810098cf4ca426284cd12390416345810498cb37f47138c618c0238ea2c4c3030b11300e1b38c0298bb175c61a4c5b9ade044c6794589835e16f42c44c5984fe3b7a62bc34d082210c262ac67704ce0c4c9c74c53895a55a2627c26902c9111e209844698930ccc9354c458caa10c41a68000981f0994167829097f3196c3d587e50a161a840a582bf255d29ae13f8ea493cf17d40e0833102fa47cc24b905b00c608b243cc1a303520a42402c08b048a52a23dbc25b09191d26a5f84348a8306e49c544018d321a5c7d043ff8162079495543578ce610d2066c133212203321a7c2f724ea194413a91ae839b13ec1b3880482e715242d5865b09f221e40b985d9069e28dc367867b14560eacaa084c1108a488c1ab87ef0fda1ffc07785090a16533431d838f031607341ff8238869f1c7c1a78a2a82e7289c0b98a370e3e42c20b9ca270a92196c33d85d7145619bc2598401144a2f741a68bc302e64a1ca0b80a50fd21fbc7a1882920761a8407786488803175c33d85ab10f2199c514841908fe53ac2188a2f069a15045e18173282e) (ReplayFast.packedGroup 6 0x55949a680170036106c03992e3280a06340a18285118102e604c871f09d613942fe849108e202e435b93688173440c12183448133067427584e509be017c99385fd09224f9403d8079282a026400b8013269a501405c917f28d20d6c9a1854d1ede348463c8c9903221c1c06440b980f650549f293270bfa2cbc05c470384ce541a0cec4e500161c7c26f805f0dae0c7c19082670e661dbc28d82eb033a47c438d419d8dae162c2cc870303391dbe38f805f063e137ca0347338e3e017c18f84df27ca501a1adc5f10d1e453c33b8ce328d214e414d828b1f5649241ad4359a5ce0d62385d3f302050d16482890311ee23e41a288fe8a7b14f47d54707821a042c70645459ffa324c1a5453d989e0a2a28dc2e7063d114e11888d4885b09947d543858dae4954080432fa8d20cbc8a9854687070a947d54373a2ca406a1a2c659227d0cf608b8d52850f31d46b641eb9ae22a7c0f54285973232620f5cd5f022e37e20edc1eb03b5017e272805e831303d40c440b393020c1c4ce405f80be137c05982839ace499a0a1c40b02860a0c5448549150902ce005805f09be124424784eb0bee17f468793491a2a0fd41fc868f22fe0dcc2c883b900ea0264057834524ba0cf499c813f203640941438673050a02ca143d2df0cee5322059c0b300161b5c33992e908c649541a691f707060a1c5cc93068707050c6698c4712f20bfc4c0434580be17dc26f934907f20ee403a804d0b22123c68a917f00161c7c24885fd03de0e0c1a285728707137c2478d1522fe1a3c2fb83f926723f3c99f835b05360a4438f8896868b19cc28f84251afa3aaa19ed2490a8a5522143cc99118109d64cb853d1329017e248805e83fb0bfc1868abc8287305c20541359b120aca02fc4df00bd030e0ee81ed0b4d02e60fe8f5c80bf002c0a186d70bfa124c2478135017219cc671805f28a217c48bf94690aba363c6e385cb00164cd403893b7204a09d202fc0b90ce6123c2e585fd25ba0d7c0618143050e2cbc35b807500be07da143c0b90ce6123c2e585fd25ba0d7c687800b092604d40c48143276e109428d815f00ae01b413ad36d0e89062636b80d90d2649fa061c48f017219cc671849301865144a34855d015e015a061c6730b9617f47eb876f0a3502e609a84eb091e124c00585fd018648f405c868f0be24534671915306f218f433b8017003600741a292df01b209d40268099031a15cc0c48d750706230213ad37700e90626a07833d0c02334c75240b9a47a030c09a84eb0926050c2fe847103e215a412182e31bca02e46b887688173090c17185fd0ad2002c6fd8de51b1a06240268181017206840cb842d161e0e1205cc6d724ba114c06c8f3b002602e4383807524b24dda0c4c00b04ea17f42b4824305c637ec6c68de50016114c79d829d05562c3c0c48384848717f42b489410679030e09a84eb091e124c0a181cb0bfa11c4057876f03ba07b43998d89050e1c2c1718243247a37940618769919a232c46388c517ee233a121c1dd0bfa123c39981ed050e1c2c17181f1092602bc6c4813509d6002c015805720ea0604121926f161e37942168a9b070b03941c2470b83ba17f4247873303da0a1c27581431282102a216c7030e1636c406c43858bfa15a479d828501b210b4059838525d91c6e163871a84eb036400c841d0eee059a09ac48f0926002c0a186d700ba04d43398ce304ea1a3ca2894690aba495402b874500e24eda13ac5cb0ce60174247800b0dae17f496e835f1a1e4edc9d88744826b124c0a18275265621fc247800b026a01c40f9925d07920d6c163884b0342065c15c440b9102042c0868ef283e73f940814135828609d443f805d091e1b5c2fe8d0f248a4d249dd804d204a07cc205800b031a123c2fe804d0ae6026499584eb03e22a741718134831b1ddc97941358a9a063409a87690e9e347a0c6ce53031a32e254ec941153907ce02e800b03c207cc0b385a70cee392254ec5fd009a15cc4408f6f021634aa13ac05d0b361c2c13a810290ff123c249800b02861b5c2fe80af0ede07740f68d891e8a4914143887f265647c41ad82c70526052482a88b89537028c04d8d44910339a40888e9090ff02bc922805d0dae166438185f926ee3f4c92c83551ed5212e86380568e8b409474f440ba29a3fec1bc414389be050a171c5fd05c50cf66f2810d1c650cbe8a7828685c721fc44041f187360dfa0efc1df03e10a1607a8d8e82871c7c0a141fd973207f20a1c48f0bfa002c0fa81ef02860b8c33b8285065e356c2128e5a865f0a14188867703c607d40f4800b091e1b5c143833d1e8e0cba19ec463091e19dc275849308e210e491e841d067a03643a28b9908163dbc03780711d663e649ea47459932153c6f2433d80ba4cda171c6d7063a4bcc3499023280e09b42cc9245033b49641e9414383de3b5c0a181ef03c607d4005848f0dae17f418e833d0d1e17c48bf85a705c60d6492c819d1ab619cc2b9433d8bfa15a433993ed0f5d050e0f78ed7091e07d40f1828700161b5c18e8143084a10b419787031ec50cbe0f191f11cf10a1e36b943b28d23c3c7d74143863a07bc97481f503d2501c247837f058e48f41ad831d05ae002c27582fb0dee0a1c02e871b0b320f4c03a80990286250454e80e518b20cbc9958d42865f04cc3b38745065d)) (q (ReplayFast.packedGroup 6 0x16442cc861a9a174c9c03c806107f134269bf818899971c2c30d454580de151250fcccb0652287a676c26d19da0ada67cc5eb217933be07d905499db03ec97992f11f321e2a675c09328da3ef2671cd6119ca044c6e94cd799ae04540898d3499af36b408c8cd699bb0e8c30e4cdb999e0c82669d01b07f10926124824b00ad333e1269078999726141938970997f28d44f3905d163932f61948abc95a71b3c340913d20b9209680086e1105e40cc7a1882485b316e416c4a1f8656287a4f0cad313c20c94538483190621bba65cc16f1a460c72109c21b042614e264cc5ad2085083e107821b0b4d232e6cd88cb1b86044c6a74c958c7e0ad20ffcebb03fe080c68b4c938246049466e4c759c3633dc08f8d7298b733b40898d6898b3326462d81171c81000e6b98cf7000637c23afcbe317fe046c5d7400781a6001c3af4897912e351a467c8cf17c526d63398568893726d424d9528989f02dc901474da4a21d34068c75901a1311e7848dc5023e3542608d23f056d070e3288c108177194c05d41bf837e070a10fc67d043d0eee66783ba833306647fc4c398b663992614c4c3293d305e2d88c3897ef1304a574bcf8d0a4fba5e5c33120a51d8e26187629713037493c4b5789a6499a068c0dd01a1276e3498e72879716841e545638e5a30a2002c5630009081e2ed82068cdb19b48c7462d865218b24eac5d52581233e5ff811d17d9232e08b811b19ad1cce3998f028503046c6784171850205c41928abe902b4cd440a487f8672326a40ac87f00e51f9e79592611da51ea63f3850a8ed319cc8cd47199cce0444747459d9712167426084bd16ad16765b084c716f91576049855d1f41140628084ff0b3a1654a9b4711a6925644993454f9d2a39443008e828a973db46e8453d920e0e1647d84bd11f10cbe19788cb02163782197c8cb1c190626718810d1bc5057e5f5810f17f5026e0cf809a800b057c002416b9fd6181a04dc53d02d501de1c28de680bf1da419780f501b2004c02f80af096201d202fc5fd00be026c8af8769065e03d406c80130a9e01dc45d818880ef233c597854b00ed153e19780f500be026c36b8687221203642ca936e865f1da4258871900be026c8af85fd102a1c6405792450ef2017c04d87a90a9e1c643b4832f00be026c3d4915f03e2129c388432f8136017c38c85fd065d126e08d811719b90cbe24d910b015e095c0d2832e8e331de424889db0ed2017c04d915f0dae17f44ea923d2752029c9758fcb0e3208843219277248a47fc632854b8852152a4eac05f0136457c2fe834513aa01744678b2f00e9276e02f809b22be1b5c5e58fcb0c8649f44ed4bcb8ed248f402f809b22be07c425384910e2311c425984990e21152e2a58569085645f23b4c7790ed1126664a8f1d2b350cbe343910b09320cbc6c4863f05712e6618f831d03de0a42542c10d15092a9e0ac851e953f027c0528d1c902b205438c4a9b896213ca05cc0b91a1126d66c38e970242342a40ac9db0432094c9d391f5179d1ea638591071f891da604d805f09e5062621581888e2326ec4dc954513691c3e3d4831c8d8316b42d789168d6f3ab468d8ccb1b21153e1c28c9888170ff447b43859ae6045c71c432f89361264360416186060c1c4ff41559a4a044c6d040bdaada39aa04dc09b09a648f204dc4d90bfa1adc248809b001602f4467868f24060e8c36b801b24aa19cc4538a9a817b124404d86b70bfa002c02e9245009a2cbc8e8868f0ce60e1204dc4d900be026c27086b700ba1144971816081371c4426986b70922017c2e8832f00ba040405e93bb00e21384881800b00ba114436b854f0136545490e88150e1e49640aa8941197e102c460471189c21adc02e84510e2235e402f8161877202840b089d526121dba388c6b7153e123c269871128d20de419981088e23017c36b86b709a62a7c3888aa709c2124422884710ed249122a7c16101420ee44ea93090a9e372a3b4c0af02c20ee44ea810d0ed12a9e02e86731c92490254fc6b700ba01e4249805f1fce138435b849108a22a7c04dcec10a9e355c79b8e991b96026c9844a9f9fce3a14231815f103a0b545534a9d81264cfc1fb47459d0a05643a24a9b87462f2a4eac161197e3b7c30089d4950b044473549d59a823a1a0aace991c8639dc0aa8e46919f0e8c2b881a326d1232e088810d1ba91ade24884d909c2134c02f85fd091e002c465931d0312006c339934d179651a442586b6919748f41a2884b1181205e4b48981133a205c4bc48978c02355a440c10b1c2521fe2e881e30b4d212e6f3810d1c691dbe6e58d930c0236f2399c6011e1902860508de88e3737746d18cee8d831b0402382568e1708647e247079c3604546b946b785c638ea1dccf291da2180479b435b99d6376219ec33d1bb90d660f49414868b379c67b81131ae50cf60868e22850b0bd418f41619f1a39520a1c161181d03269dd90c70133040480d89d480bf050c04c805f0191090e29782b8833b360408f8d048287134c04c40c9a64e17dc1fc9267077201e205cccbd067a336a04cc4df0132067438540998132067424784e509be17f4248805f01721a3c8bf835b0192050c8e8914d009a484c9a641439ebe0d6488940c98bfa124426f80b922fe0674272835b0be21a3c04c800b09d6017c993910328d2) (q (ReplayFast.packedGroup 6 0x49c430d4163802a058a6dbd187074210ca6a9cdf30216374210dc395072636da075c21b01d6354c72c4fbd8d6214b4a674fbb8d320ae2768d0251da13b660058ed89f73435487a80748c0b2c844e189df12f6261430289cc82eb05d4973422184420fc2706c4ad1c19039607280e91d19071618e81c49f631a2c33290d098231a646084faf9c26044471a448b8376459a0e2c1fd0389033ea45848b019d22064408de68a0f061c2834ed186be19cc21b4e1d883238748e1450781c2141a758c10d1da107fe0ff8ec91d62081468e454d8b2642a2001c0a10a9a000c6fe4fa7815e0534a0e4f1fa31a542c9f243c98a5e2e9a1a0c3c906813c5670e91849bdb06446f64f138db251ba788c1e303ea169a71ece3d1641090e121952088cf119c017922c9c3b18dc31e84689c23173c2e693e49c130e4c1c38f1e8723043470e433f867e3c4c79383911e21368e20c937120692cbe6d1852f165d37b60c28dec9af33844704433f87263c52073c0e501d2039a10dc0ed1af101b6057821b2839001619f80931a1e00149db8db500da007a073c0e71cb13c561c683951e293c4e1c783971e253e7653f8a8d09822a0a17ed21705f93c7607280e91cc53b9e1c9838d1dcd344601280211a2138460858ddc83fb07f478e47c78f8e384238cc7191de129762a1854914b93e6620c94b728cd3e5e1c982c885fb0bf453c414d815e053493b4ed9a3e210ca2efc5df1db21f7a7c6c31525753dee2f8868f12a1193e33d86590c9d3de6ad28b069edf30d45594f6da412212a78eca79060e2a2a3d4c5ab0f5127fe78e8b2a8703104c4ff4347868e0e027b5cae907fa2b627aec6631605131e26384c1097a2d52263cb5f098e2dea501ca031e8f130425e8ae69e8b38f49438cc49c03374c0868e00940752bc57440398072280a79dc4b329c93cae2f69327219e342a790c4ad259a281200ec01d06f93c761868a8c9e3319845444e5184da3942787ce6709413c1632c94989de7477c9d74e7986ce39e25e5c69717953b762ef8ed986ce1efc3fd83e3290a3f5275dc2470bde53d2502d20d23f247945024c318cd212442588f5f06be30c2759d1f923262a626e1c6691b853ab632c8eab955619845d44ea9a0663dcc2bc43c58b6206bc72384ab07520f12750c17314613a7e1188a2882e705cc51941d58b6208c40d681d49d331524750448d85fe1232569c4fb15a539262098e491c8d3a561d484ab09464ee2246c67f09191bee0d983270df5128e31184a28b4317b4ac693490b413a4625e92229d1f12b42578ad88c0b196433f84ad04b618148c94e51889e39448f34e878ac21552741c68d2a7939e67ea8585840a46d2251c62f0c5218c42c284a282b33d7c8ab8159175539de7398b089ceb131c739d5171fb647e2736cfa306fd39a639b883923f1399e7b894929c9b12b44124a0f897655e2414c8410e6a283a302c82f206620d43668413095a465a246c41309763924abc42798fca19742d5854904f212320bbd13f0fee3f643fd847508e61cd4409882926f618143019425014a05da3c9c9510fbd0b6e16d94488c6712b42c3857b094117262e48e4c8b0f1b7c4179033095a128424f85870c661e4a732c5850949396e136945c9ca719841f94e4d86be3932728c0cb241d393633993e89c97502415e46638a92198a220ceef1b56110477b49518b5e2542724c25b0cba161636985849c8f104ca0f4e438cb2467a720c07b00e649dc8f885c300c20f4a6fdc1c129391f1e0858de48aaf0e542ab87c7081d37a62f78dd9848e42f261ac4ab186935ae18a958a950b545405792bb248929ae5358ed884d30c7418f826902ae0a42139ca851ad63bd20e2c8811cd505260e282730291371e13692d49b87409495f45918b22166430b45a18b420fe2399c7331d913366a9a8fa119b136f66eb81231ab136c62ff8c109b5f061c0c88eb09b5b19a495f8da184da36826d1c39d264231a26d0d16b05f1366ea799026991b2504588955f16411c060d082b2870726744c88993131a1c044bc410997b204241c146b389fa526a0bacc8d036e1aca0a0c14102e9157e2f6855f1c99366608c8de09a7b009c0108d3c9b07360c6f14d91874231a26a4cd491e09363e10783389b1b385c08c8cf29b073d9c6b78d81823a3592355c6b50d561952358c5930b361862353c6a70d6203cc9a84d7f9e1604546e44d379a6e36bc0898e6e97a3210c3f288450fde15245e886532981335e2a48bd0833b335c0ce8e6c954f172c5534d7da316491204dc1e7013535e607180ef1aed03ae07580df1b31001e22180069aeb17ec1154d71812651b47d0471982161c626b5ca8502163a4a6b4c637270929ee35786a50ca923ae53d88eb12a60c044784d67809e539a50fc17d0565278650f89e087170e2c78c4d5f8cee493a6add3950ecd35266a481191d11354e0708d7e9a8f54149714cb399661d9a6a1d0991a8626226a2c65923a9350e1958a208d43196c3504d41a52e18624ffc5d7291e12923dbc6d30f6d27be2eb949085fb485c17e89ee93e316e4949430586d224144ff830915150586182816113e20c3c55e430591da235418289049a5718f432286be9a4b286451a830711b906e60dc801e9a474e742cd81dd217934861d590f72959347e76e827f1d51341e683811f1b05346e2e2901c9a2f) (ReplayFast.packedGroup 6 0x2f7a48fc91f0c0526fe0778f96934f131464c494393ca175c6a5464f939e193c4e948d393c626bc87e89c88fb326ac4d189a10cb2553a036c06d0fb123261d484bd21f6452432f85e50bba250c471939112951f6648084a70fb22c8c463cb07133213149e8902b0e6e41748e488c5907245c458c8a3127222c4240fcdad13311f668d184f50e462c923e3c4c51331189680184ff1211090e12186250c56321496946a7986a2632168c3fd17e907ae4cf8b01161a552c572406d8cd22f7c03681eb0e460b442a5890711f623d427f89048a97152c49a84bf127d152e26284cb12550b4646488c311a2231c46984bd09fd07ae000866917be01b427a86c90c8a1afc325953d0f4e107434d84f5097214ec16885ff2776040c0d4864b0822152c0f589068bff32ec7138e2f18d61f443a792511ae5166680788dc8a9712e425385d70a56480460586ff10823ffc24f88fa8a57000493e834485a31b0446488c311a2231c85a84ff0fbe234c3f6883d288e23120f5c333181a02ea036c6c903d60b443918b2b00021b240f582d109b61c8c4cf864b0cd22f7c253806d25061a9c7b3406d8d921fd435c87230d92192c295806d1e7914ae29d86c9083a106c322864b0cd22f7c6d08f6105f611bc41b882f0fda40cc79e80d90556014c02585ad269201d400a8ae50a56511c1fa8b652a962d6a291c5fb26920d641fa936304510b46000841d0c8a192c2088669094e54f427a86bf1d161e9c25c853b1b5a0b444f289d1135a20f42d78b5313761f7c3f6944685a316b42378837105e1fb481982d1107a148c8308b531341148e4d2944713650b464e98b53135d07ae364866917be129c2ff84f503d60b442eb8b0b29222bfa168c0010d92192c27a866917be1a9c37b82d10a46040c036cc110d9219a45ef841d01b2036c325869b05560ce42a591191af207f49a4806d1dce344470580a11aa611f46f68fc08a97194c5cc45238fea3d8417d846f105e40cc7a193d12a722bda168c6530822090c8b587d905e20bec40f42438dee3fb4237882f20663d0c29189a6842f13145bf41eb8bae19a45ef81eb1a96192c7b341eb80021bdc325866917be129c12192830cd60b440f58103063a152c6bc87c70b1616643008d531b1e3f4c10b80ba83d70b4425389bf0fea07ac6d049bf88221ad440fc46f105e40cc7a1881f134f268ca0f89be903f1bdc291cc852a45090e2eb86f70c8a194c325866917be14ec35c824325aa0ae4191816d103e3e9c0818339089e088c62c89c1134e148c4e54fa78ca64b54325866917be1f647b3c7f51e7b000493e8c588fb30c8c3fa85d70dee3d8417d846f105e3d0c64286fe8bff1b24322864b0cd22f7c26d953d0d7e17fc3ec4e8b85f61fd444047d98bae107425391bd038a1f646a58dada4064d241a24d4b93a2271c61a89ac838b040c0e247d9800216b425c85d7083a352c237882f1e861bfca9183231b5a48043ec8ec1137d352e17d87f51ec133f62ea949499ab352c67e811b022e33526a5cd4b1d153ade4e28ff1137136f6132934918b20a74328cb990859152e3e38d791b7a18043288d5283d7316485681eb0a953a7e1838ab89cdb0aaca5483389b7b00046bc87c71f4e18046a9406d800201b26d1cc651b1b0d644404d839d3e27d26c0cdd5022e358a660d1f9135531de6c18dbd1ece3602608d3490f99301e33d8eb6949b1a0c52648bba926548c52648218cf61a0c4e247cd8f9a208408e812519bd20866c68de28f9b1f346eb811b19d11f366c68e6e8e0750ac38141ed80021abc9a4934f068901b6a0a81ed00d91abe70d934913691a96460832911d9090e35286b90d5e0e7412190e88f1b00049a7475180024afa37dc9bb07fa26b235ac99d061a25e2328c1ed2829190e19388ec8bff000435a87a68b2b037c3c6458d8bfe3042289c47f1b450e0625e8380878b0c0c1e245038bca1bea280cf3d1cd9033606f80cc838717140e140bb8c8a02ea1a0c061068107663948fb0828307640a044ff89523f8c81f8621075218aca3a849c89fb07f447f434f8db20d3a066c1150199131e25d87cc87f71a148a843cd873a144a12cc09f180d05761c48820819f16ec3a8400b865231da000c001001501061df840e8003010427285950b1a0f340ae84fd0a06487432882930002096430b800119de033a0aec15d00810f3602084e500021654328858d02ba0d640f48259096a185c7e4832082bb139400084ff09fa16542c683fb0ad222ec32183cd02ba136423f8cc10a02131a7f6c0b311813fae47d88ff118223e43ed88f69fcb0cac460478d822604ca000c001069a1e327efce110de93f5e0f392aa829b02bc0a6958c82bf057c5f14fcf8206490c7db4fcd86060c3c4c44fcba8da35027e4ceaf2a193f1e5828ae915ee2c1c3fc8b088f0f099479f878705653ef62f58dd09f5b4a746e846b1a99e3ef49ad86b084230fa42f682110c35379e230845917ad184630586109b5f0184a6747878d2e513414842c58b7e3eb211fc191047e1e1c1624d61a04a10d2651cdaf194532e6304860f266926d66f3811919ed000e1a2800313320ab463289b51971340668089988ddb358408a8dd288db1bb42364e4b9c960ada035c06b02013f1615992e102fd3f0e02591e313b5396600a800f002606f48d74df39e224cd41a04dd18c3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x136c03085ed08b6111c29682fb03fa48dc5ff9349029a0dcc1fc452d894e14b421f899d070618ce33a86328a5b00042f684db17fe4d240a683f507f21f349d08c59076e0ce49ad82ab1f21111e00085ed0b8a129c0e181bb1f3e50ac17c82f7076e0c8c17d898326920d642d083f527424bcc1b1935b0a4614b429782b90196268c41086fd108626c43e589c7088e27424d1c9bf108226c47ff89a2937f1bf48e491ed149926c642087350e723aca4d1c33f1615260e59581eb9d5a07ac370445b8bda040c04c81c3083a48dc05b84370ce618dc9a48f77248a0fd49d092f308b50156006855f09b60184253805502060c7c0b08e0f1e5626f42ce907317ee1964502882f20663dcc3fe8ac314123d944d94055801a157c26d80551e56202a469c9c7097a27423c9cc850697131417ac4cb15ed015600080610abe4f9436c88d305ea0bec18293cd1ec248dc1338bd705ee0bcc14f8c910b2616940e3828b06960dfc9348055234d0bd626d84a70f260bd44208735140a4d2403c807b0026012c06c8c59121726ec2f18d4a85eb136c9a4807900f6004c0e3804b05ea03641918c5910421bf2469c00d0abe136c795480b940626f23fed56927a226c2185c30b165502669dd80988f272cac0f58a04843f00049dd85bf0ce64fa4034821e8abf018400684a709ea12e426b85ed0abe42f46ec879302061ff44058fed0636127c44ec30715622acc8b98aba901712e4253880b087e2674319c633132510fe21f89e490170ce40b883591c0d1ff633981e722f91e4e00084d70bda42f412685c50db206ec7cf82110f22363425c93bb00d648dc05b81672832370476083828f2300042e286d91cb219cc55392328abf157c0818703863e2202319c8210e0619648b98f4d0c66260a381c9d71356167c4e2462b84ca0ae22afd3e50abe0c84440455f80c24f9427a92370c56267491b855e8c5718ac25c84a70abe2084381807905f6071c1428a05064646aa315cb2b097210fc2afd34900f6012c06c83448a3f147c9f483212799147e00086730b7e147c36c923702b646bc8b58436893f2c2c19f8737108e28d41958bf3239a19ec5c3443f91a6274a0f5c82f206607aa20bc6e5182a19645cf433f8942202c1d48b3a80c34c2c030421fa46e0402105c72d0cd215b49dd8ffb0d92191420e83490aaa48049ad94ce80c3003439684f5027219a426b868d0aaa54f42b282d318561b24329934900f201842af41b5a0ba272a09ec20b01cb551421f8b5280db24648b9890a806f1964a4c88350fca20dc3f685ad2a8a2f944ea9427284a00940c28403137d00360068b23001a2c1c036800d006e266459091a301ca2f7c339813d043e2b7c59086592b02314441b862b0ff606d210fc4c315dd06d65ef86730832519c1b18377163232342f09435146104f656f91831621039607284bf15f5039657d90fd15bd00de036800d0e5e468c27a400d80da003448288fb006e240c46088f5094e1964a4c88370ff604f40da841928ce0d8c5a9820b01c906d632c9499105e40ccaa588f8827b129c25c80e4806f1cbc01b84f481cb1964a4c882f20662cf201bc4a7097200dc32c9499105e40cc7a19493167a246201bc91509fe2562006c06d006e2c2c01b899d1346127c01b84a7113a2b8c1d48ad50f2210f420c869128ce0d8c21b86770ce62a2c58a9435146a003458e820b06ee17c4250879315e500362ed854909f20ea42d786d10a4219f467e821f0ad21fdc3fe833f01ca3ffc7a4813d08ee507c0da87d1082e00323c8c5af15fe12fc64787df286a28d42ed8791163a17c48118103157a2ff40d98c368f23176c3f687fb0b5e13ec2a18791284e07ec61b4ad58752129c25c84db09a6128457987df07fa1efc568881d1469268e24f8037094e1cbc27a84b90fc32b8c59583a91e1d127e5938037806e127c4c98b090fc2129c32c9499106e1fb43fd85ad15b2268c20c946706c62d4c5ef8b050ce60ddca9f944715d1268e2538659293220bc7b98693286a28ac6128ab3280e0ccc136843b22fe05b45f28b048fc3129c32c9499106e12e426984d115d22b647b583a71ef63f1a24fc4a70e5e13d425c8b090cb252644178f4308df524c5864037894e11bc32c9499106e1fec59684db0e5e00dc24f841928ce0d8c5a98bdf0cee1ad44c6865904160fca24fc0370cb252644179033106e1fec56a89a329fa268420987e1093e0e94a9d836316a6082a56ac03707521964a4c882f206610563f08990806f1964a4c882f206620dc3fd8c41006e1064a338363082a2d4c56a837715b92d4e33e8cfc882b519c1b18659293220bc81988370ff60ea4a0f84a10c5633f410540378cb252644179033191e2b5c32c9499105e40cc1d4941f094218ac20a820b0cb2526441a87e5106e1fecaa289d519fa50940778036965b1964a4c882f1e8640cc2d684f50972524c5a984d309a22cb459e87d8965b323c62084a107522cb25a9c4b9166e26bc59ec3a909412cde25c8c8f188212841d48b37099e2cf2237c4a716a6136c397899b08de2f7c32b8677293220bc7b98b5b020607f418e8e0f1baa04745448b65a7062aea5add499105e40cc620833309aa2bc2237cae108de12fc57e4b5389ea12e4570846f8752460c2508737107211bc5f4830f15122c4c33a89fc8a2702dc28949c18c7e) (ReplayFast.packedGroup 6 0xea425083c70fbd003628989050a2623d42898055001a1d7439284f509724a6c48188fb21fa23e23aec72509ea134c94d8669187a15b429d8fea8e8704646cb46439d362bfa0abc30f02ad147e9a48ce68a27015400687250bd64ab40cfc1031102363485e831e83174f940c5405580aa067c48244178bba14fc962419f882e00340cf84f50e5a015428f85130d4a240c47a84a70b7216d46a2463391f6401447b45139382129c48185b50a25178648684c5118516d6460859f898a23ea289c8f50cb219ec2dc91051a8a20d441783231fca1f947a188dd2a2e41742f791f327be144c490451f80aa241a20bc055120a00340cf84f50e5a0154253890706d3240c47d917311f1087e48383850a3d082e48389030cb201b4882882f20663d0c1c29517043e19642dc91051a8a20bc7f28f4311ba125c82e8416833f015400684a709b6082c0cf84cf06d224122bcd1cf17cd0da625c83690a3210de21b86a51a8a16e447a45198636256448c8409127d0da6483843706d237a446e8fe51a8a56ac48743698a320da473988f6833f015448284a7001a015426d820b0972067c28fc51f0d4a240c6a285b900d9147e18d8959123224fc721893480db01b448645198b7616e446b4437922a24ec8028924843f247448d90fd1211067e00086d9094e003402a84db041612e426b85ed120e146417d93cd043e243c1b485c50376070c85e91af1eae067c91b816686d30bec1b4923704ce240c6a283231f9e0bca10fc5ed0db219cc3c8821f1ec210da28cc4d70972111c2df86730f22147a27ec915127642d4498420ba616082c334856d0a3212e427e895b1736245c49e8947129e24cc4798413075216d42ee849d0fbe1cdca61874311ca37a446d44fd841619a42b685190972243c22388fd02c20c6c32f8de9237a13f446e86810c8646b21a7d00d1089082e98589050a3212e426b844705f646f4105834f06d1111e22388fb11f223d43ae88fc888f246449f89490b3e24d220bc8cd125a24dcaa5891080c347e48f28b4a80ab000420b805500c23fb496b86b480c3015420b8061001a111c17d84a716562c2c5938ae30cf613141d484a10e6e211c8e68a3522ea0c8c65e89c12255111e20c84a7060e15e42f084470b022aca223c001094e18cc18686d910721d2c7ce8447150520e600086d905f617b4289834f0e960c12319c67b0cb212e4267844715d22b6431991d88bc300044ff92a9063515e6000830d060e2aec96b8a88882f105c02a8061001a17842bc47e386c61a6423245e18832435c253899d131a266c4c98e4d0b7247941d48659131e20dc41a85ed099e0ddc3fd87e50a26265c27d85dd20321ffc19181ab0bc226043aa85890d3225a44b092c5048e53122f0c9c105f115e620b899e8abf16fc30c44178abe00340308055082e129c2bc8b0b164e2b8c26293c3075219ec2508abd22ea1cdc1958847197d15e62bc8ad915c2160626284468af310642dc91e5105e40cc7a193d1161219ec32c948723b228ac57485fb06ee144c58285dd0c5a47cc559455f961a01842af8b2b15ea2b9459484c30811157e253800d00c2015420b855f0bda144c595841906ee17b42e28ae516522c7c8f286590d3219f441b8835105e40d423287fb0fca40cc7b980d506c60dac66786190a764b142f08581146e15e48f98abe8abf157c59545138a2602622afca05105e40cc5868c411e562bd220bc4a70972136c267841710721f8c6f48b0b164e19ec2af8c410e6e211c8e68a348fc72c2c0008af318821f8c39b9065108e43e4593867b239a2af451a86d91eaa1d2c190452d9216111c726852d166520e641c890b9cee2ba241cc4471c9a2bc2223c67b0cb23d349e84417888e2cac20b8b0d0a4739a459b441789722e545a58b370b721cdc1f988391d5619d420b44479656111c32c85230b721b944179033166e2c3244ec7fd1ce626ac4e78973130e16e474a47fd934227c44dc46339fb62d9a2afcb63166a29141d491b1239914b65b0852d1ca619d4548452d96c22dac32f83f28a472d0c5038c6f166d111e25c8b9517522d2c1f9865717bd0dce4c7899d132239d44cd418ba69201e403d8c590026012c06c417f92c20c3c4ce4157860e257a04dc18b1b9901560bf880b001a01842af84db00aa05fc04d84a702ae0bec1a783731fd90d3e2e281bb069d0dce18d889d042d055e00680610abe136c02a817f0136129c0ab8c8483d727244f289e313a626bc209865918a1055e0f580010b8a19dc91b84370c96194c20d8e59003e4f540ab829105420a6c63b41eb869607ac0d8cb8b097e2e5a04dc0010b8a040c9dd8c1f0376202c2f68e59235e0dcc7c4923705f610dca0c867317aa06c404d918c86e7000408181bb183e4eec2e291af246e02dc6428103037617b47fd93bb26923ddc9228f1f0776013497985231b823f120bfc055001a157c26d8061094e0dcc0bf82d5088e07f47f693491b7a1f32223c45b087e2674319844688b74d243e68c5906720aac2f794d685ab06ec16a82fb27790b56a1584a705aa10fc4858447904226c475b86591ce63d343fe89b285ab50ac26d84a726921f348f983231346260a0bfc0010b8a040c7fd8c1f028e3e7c9e285e927761fd402e9245086e0404026804b0c6e18fc33b80b702fe0b5415c43738002003402a85c50abe)) (q (ReplayFast.packedGroup 6 0x23bc3ba93c31185020e25c84ff120101b6464892e80c30004006842f084e000c253875d1ed2000429e806100da210482e8f630d2e23fa036c0611ffe01b419f893c80db1cd47ff84fd00da19648824079872611f484f925080c324d44ad8919127e43f44ac4059920a241c47d88f511f2021448140058b26166c30b4003800200342178427000600142688691182640d41538055a2fe13547cc400580020034217842700061b5c253805509ea1c94391800502061a4c3bb8655063a07f4138826f1af2147c9a4805900c23044302822b0b5a263c1fe83db0fb22692030c0010dae1a4c32a8777286a0c8c1538c59102d01662fb8cd280ab000400184db001a109c002877703890016000800d085e109c9638003800a000c02a800d094e109c02c899d00c213d439780b3013220dc3fd8079133e1a64232903506c60e6404980d5199e33aca3685ed231a14ec39f899680f302cc04c882f206607ac0a689ab139e391c4e24061869a01844e889ad12c626242de8fcd035e47bc75487b080c313d41a6815700c21cbc795807900f65054675801300960dcc34a8fb508c90166006842f084e00140018055094e016404186b5000213d4397814313ca070c7b48d4a838700042e285d30bca178c2ee8f9f12ea26ec4ee83b7048e3f2a0a1c00101063da44cf814d028506d62f794d2829b26448b98992828726ac4be89cf184e271204cd1e51981020e000826722da0c445eb829f1f55016602c832104da541a02cc00d085e109c0028055094e00047b4817f00b101864d789e513a601842dc879080b31b6402c8c910106352c2ee89dc8107281441790331e86321404140858cb214ca041cff5036901664d789e513a627241d484131e410016006800309ea1cb434d8055094e0c2c081805901062d14082809302860c745ed80d50009020e4cf80831286277a041c0b3118e16b42eb824280b302cc18f8d790a3e382c78e8079282a027c63580591aa61f3c3a3808501060f6c0fc820306723b8a001c055001a070c0a680030132084426d8de90972129c059833903da067c70d85d30bda22746a14211829a136c00680550386000c04c85c50272084410bc4db084e10bc2ad84d68423000409c85ed0ac6084204cc24109b612e425384271c4e220460282fb03da0a8c60282651922085c06080991b46207a151c00103ea0bec25c82a3099e08ac6f989b10ba61be43fe867b1c9a273a151c8210c0a250c2eb90410c9d090626d91bd0389000e0a681c3001a0c2c00185c50002136c213842f1b1a42ec7b484d68007136ca158427085e36349a4800111021b641368f630d2e51749a79347000508ae37d89de829b070c26d814d0e0507b64d789e513a610244f1414d83da003400086d909b6109c2178f69029a135a0f6c1c303da136c38141ed8386136c02a8d8d1bfa47cc68041c380aa00349f28001020610bc2138f691ff6040c25c8d7d18420e0a04cc8791e9d015602a81ed001a109c04c810308b6062c79594150d3233ac2324099801a10bc21381ed00aa026411581c3000210bc21384f51ed21cb425382d50b3a26f40d8858105e9070e000942b03761b640e18d1b0caa51741db91f30002171472c85ed08020abc15690bf01824e6c00f85411a8108ae0008f69031502e63c98b0d097e2c0204cc00d00aa3fec9f285c5037602642f78247231a4cc40fb93491b8208aa04cc00100aa00340f68427085e4f942e28ffb09ea02640a391231f3e18243068ceb01423da489185fd101634f46279123039632ec66a80b90d6e0e5c0c982408133000436c85ed013249542009349217d085e000867704ca1e9c32841ed83da040c26d8055001a109c2178217054637a419c86ae8547058418f807900f6505400b804f009a187494b8fad0bde0ce40b88e06829b00042f6934928f205346b88b68842f000409c855b0ada135c7d085ed0ac6085c2e28211a10e084454e421782c20c7c28f807d1b5e01e20f6c00100aa0034213842f042e0c2c7b4842f084e136c25c84a7165607b46f4849e83db000426b86d91ec60a8c0f684b9069a3fec94b8c9d0b522c2c19f87df0f6a47bc57142a380021b6425c85bf26461454108849f23e642047aa82a305d10c2e00085130019085e000800d085e109c7b4800d085e109c36c84db00aa129c3a881ed0002135c36c8ffb042e0bec9f285c51cb206ec64e93311ee9085e000830b09ae17b436c84b9069a085c1e390d52b19085e310867b0d06085a1e3c3c70b02128457e43c795b22c242dc8659140a4b4c41b857f078d12868b98c8f15c21f7c2dc95088617000436c8b0d1652148c17d89ff06164f1c9a38bd8842f2ce41f98b7c80ab015400684a7042e2b8c5858b2b157a13141d491cb0941085e00087e1107106c610b81b08fc3468c25c84a70eba2c9c3f08b0a8ab70004267868b21a622f43d3855b08d520e627a85130e5d015602a800d094e20e45838b2515723a7c9e148398b5a20e44d385d715660c1c31686210c4e1f5a41cc5ad069a2c34572831b23ca1e46a84883680ab0154006446fa0ba28c44f38b1880ab109c21780550ea2569a02ac0550eba2b648d185ad0972129c3c8882f1e8611bc5844791a28e45c48f28b67061e19645058b8f18422a623aec0010a2710bc21392be80ab468c25c84a719322b942d6834d094e) (ReplayFast.packedGroup 6 0x285c0b8928729064e0a14fca2b0ba20a7c4b889752b3e05ca14fd3c305f64aec51a42858b8617b485d82552089087e0de82850db60b5c81b821f053e4bac86784b9099e0b64169896f12d6197c62988be85b3299432f85b30db60b5c473831b0b0d087e0de828505ae40dc25882d914ca0d544f695910206239c1a68307095a087c61c8e2303d218046fb435592ee0b5c0b8880885b30b64194896885c311fca6d42d9850a0b64262896885b31e5445f82850db60b5c169cd2527850a7e16b8a7112e22784262879511c50a160de8a5b12da40dc529865f0b660a7c52a85ed09624bac86684cf14921a0c25c832905ae1bf442087350dbe0bec142429f8bae18b447041bda5d62d5a0dcc1bd0b4a168c2cd85930962133c82892eb07ee3e84290802f09a612e41aa83d50372181420e92bb050a29dc6a18a4f14b20b8412d8a1508021672142c103050a296c4b6957d11c10a1646e821f860e38320dec103099e134c2d2859b0b46287446e8a23143606f430292bb1442072632f8c52837b259c97585a30b36164c1bb81c922ce4d5400c804b01b221fa0dcc1bd0371082e32c92c880b3130c2628b74801b003437d805909b2312408184d91c71016626c926b0646312440e869309b2558402f86d70db6129c0818493096210ac2118563054e0c744758d8105b1003625880590df613643ba86db094e10ac211848f033e38e46619349248a3ddc02e932b08ce013424d86970ae210fc3f3800c833f02e4642405980b21bea04cc6970571016626c87750db6129c24984b10856108c247805905a619e40cf820b043e0a1435a8099105e3d0c14f88811dee01749f28f771f72202a14fc46d19b6186c85d85d310161be421f428589b212c402c84230db210ac142818b278e1e349a4849a850b1dd426c84b1091e016436d84930846067c10f84a70852082c17d832108da336c85d880b0a5a3ab458683f315c9087e253820b0856108c1698697050a087c2168881053e4f1c9f2421f84da1b6436d82fb0622087c4058373087d0a161698285085a0a7c9e392b8850b0c440c5421f8bda1d743c980ab1d5e09420cfc6d90bde37a47aa82490f260c8202cc4b109b21dd436d84a70206016419c819f180a0a120cfc6db043d016625887750db617bc6f48161033e01623c9c7930c391e9e26c86fa8f27099464888791ba10a166c688811c72153468b82850b4e202a006c00d13990b664bd8971130a0b644d44791897e13245af47779e1639c408b8db28eeb124437d475d8bda3432354c6a917011d2e7a389bc8407171410144f58e4a13d21b8d01b06e2007a033c06703d91c0e25f9125024d13d626984f48df712cc00146f1a39a06b47a546c19eaa28c235bd3cd0b9e06ec8f494190de21abe02692448d5706cc8df8631186d1aa626584cd15cd1a562628221898226ea000c001044119560008de68ca3000472c461180021842327c001197118960008f128c0b000478845a1800216822ffc0011b8517de0008e408bc7000435545e18002348a2dec0011a8d16d60008a7a8187000406145a78002346a2cec0011abd15fe0009592841f00041074579800220522b1c00126a114ce000941c83e700040f941db8002076a291c0011b290636000818c83bf00040ef451f800231f21e5c0010795146600087a68a2700043a544fd800247c21f8c00107e113560008bee89430004aa3429980020a6224fc0011825119e0008bb288b70004ac6444980024aca223c001274910de00091ae885f00048084069800201a2213c00128e110260009262878f00049e243a180024e721ccc00117ad0dde000933486d3000492a433f80023e52185c001268d0bd6000937485d300048e942d5800249fa169c0011ec50b46000927c855b00047d442a780021dda151c0010d5109be0008f68848700049184241800220fa115c0011f65085e0008fbe84230004224420380023e7a0f6c0010b4d07ae0008654838b432474141c380024ad2001c4b10005055e1b38c28829b035c2334143898a16040a191a120563b1451989e71575050e26285812056417458d4085860e2aca041c3070b0d01862c089a7164101560049198801b2c848b989c28007000403086d7001a109c217800309a21a4402a934f2069000e0018083120a23e447d88c1097e23d487e8902810700040308c2f0dae0034217872309ea1e9c04180030e46040c34d85fe81070034217842700c201b600092c680c3000c006842700c201b40418085120e241425389030d4a19640a1890d0b72351480c8c6706ee24da0a1c6590d4a050c63385e1098a0ddc2dc90191199050e33d9198810b129c25c84cf010a10dc49e895711e6249c468867b0af1021625c851912b5020e0368003094e241c1b4890480db0184006842f084e000c0368083020a241c21e81030d4a16d40008e1705564d3c14e8c4b18e230746588ca501ce00940c380a31f2d020e26d84cf042e04e40428083122e249c0a189528107136c09c8083121a24e448e814387fa32aa041c4b9094e020c48986c10c490216081891912520b444aa406d800624140018907094e021427a872d0a7a23d447d84ff00d90216000800d000610bc03084270972136c04281390d1a46f478086c30aaa436c32a831d249a0b4c1d0844702c2333c8aa408589b6241c8de88fb0106))) (q (q (ReplayFast.packedGroup 6 0xff41f0455b836e091c91e906a8aab07f4474454f83e249a435f421f8366087a298c4dd0f4d12565848b0d16e22c0a226c09f247a337a222c90711f64f0c47643d184a6001a1e4c4190d3207aa1cdcde30216383a175d3f90b910ab61d4838084b319a424a8749086634ac39d939682c702d408694e282630fac8a940df98ce4ca449f84c3125100761ce83c90a5e0072003c0071b26313c6fe4007800e3b32066ccb30261001e0038ecf02c611343628163089a13647698dfd1caa028c06f82591a3a0f6c0668d5b026103360b1844d09b23b4c29884451d960e6c21e80b51caa028c62f810b1d8e040c17582e71d920334156924527ca0c44761849125e50ab61e88ffb055914c60b18e550146037c12c80d30eb232da003c1631caa028c12c844d18be11c41c982d10df634740178ecb192e001a0b1c16318be0b420b1c1631f01120e02f880a889b3954758825911810b4e18088ec84b304b462f825905a23b7a15dc3ed089a454a12cc12d04b200ac169425984b211446fe425998be3b4c08d82d11a3906562e2865082c73b3402880f11b2603e476780f701b602b468e81631d9637f4a4483bd04b1058e7678393153e3b0c6c9803504fe3a740b18195077a49146fe41639712031c13b8ec71f0a07bc0b1419587263b0c3a987570f5a41343e4840f1946065463585fd1daa1a6c597427f816a0aec13f8d9e88d3035434c848308d108c60d68231040d14b614382e71b49148e56b84bf135d0f2e6198487038a1cb409c866908324c2c049855b1689030e2e183b10bda43d41bb80c325c508ae0228043026d07160e2872d092244720eec877147a21aa001c00309ed071629085650e5a02b40e2849109621cb411581dd29ea17ac87a84ed16a2135a115c0ad0e5a04e475d822a83bb1244396868d0a4219a430581390d8656a406181dd07963b62290c68d0aa913f6251890489e302bc7eb44a3860223a2240c4812a6511b6268843e88cf121c02f443f8df613c2200c4d1114d0fde26e84d900050f3e6218c0e843f1a1410f431b8b5e511a18bc6d90a250b662bf8bbd18d90b4e37d84f6850b196433d883a812f1bec2774067a2de019c04b421f86ce13ec36984130756206499e86350f7616142bb41f38a861f6a0e4c4f90a92200a0dec6d50a2506e637584e5000505a655a8abb16e22afa043c1690cde12cc04386ef25ca173c7088f6c82d312cc33780870dde173c2c586f325ca4a7c23f816900be24e4497891311b20bec0dc91dd11e106e620981af0d261c5438983230972327a043c0870e3e05a694f84b3092211fc23881688317301c49a867f12b105a647d89011206241c47c853d0702488c1d283a911fa444c47a40878e3e13ac26f929f0966124c248847f02d2264c23f84910966137c275871f031607cc10f81b9010e1d2c0c441b9837212f40c441b993c619fc142880b135e12ac1d4866f0daa0b441fa939f0dea0bec0de8c550372128c4c541bd8cde06f4a8781c8850b26bc2558e30843f07cc0c5871f253e12cc248847102064eeca878e1127ca31ec04385c9131e267c4ca899b141a26620f9c18b08fe26420c5c71f09d6137c94f84b30926124423f8169833e19bc36a82d10312040c54293bb0fea478c7088fdf05ae543c6dd8d09119631ec0c5835f25e6359c08681690a9e38fc54741c99392262c4bf89e31c9226ba0decd0b0be633620dcc31718f6062c6858965131626bc2e98588810f1b5423f92e505a2137c1a84061896206f403084f725ca52f40dc88dd206e0ef405692eb026e3e4c219908324ca014c07883cf2a7a021c169944109163e6c29181f31e5a3c946ab8dcb04b23cca043c5e1050901860de8493091e01842e195992176333c1424061837a4b9425894bd037223740e484d309c24bac030849108e212e481b83bd07aa0b4c18d829f043e0b64043848b0be613f2030c1bd11ba4b9425894bd0392134c270848f0926124423884b9206e0ef41ea804d0a6202bc03890f506360b64043834d00c1072625894bd09da2a6c249927b06a106f625881bd099e11fca6d80ad03910d560788f14839304dc0788e1c837b06f4392929f206e28ac51b8a2d039228d20dec1bd146a40dc8658ea0837b06f441e9037145628dc51681c9839228a20dec6db037a1cba030c4ad00c229945388a750a921aea030c4ad00c20d544ae4373895a269a1aac30f095a1ce403088bb12e10d4681b84b107622d241fc939f1f46165c2cd8523282507ce0f98c8314ce1524534421f88e212442b482d9063612b410f8f368393072446e431b94c629bc539922314ed021e256808685b3294c52a8a572446296a043ce931e52354478b8d19071a101c3e187c10f4a1d1c043835085a72874a958a20853f307c602421f83e6320c5368a6714d23a4452541f394c2297452f41b987aa087c0dc81f305a606f414f42d383e606e40e582d725ca4aec38f82fb04a60ce41698977181205c40818df485a725a49e18a2a853f0b5c52c897514de29dc2eb8d43294e43e43ce88490d02293a0f9c21f253e28d20dcc21f05ae40dc1d892eb053e2d5c2e185ed253e433c53189eb14ee350c0f981b906722fb40f6429f843e4bac5ab829f13d225744f689eb292e4f0a14fd2eb16ae087c16b903709621744ac888dd069a0a7c4bb8a7714ca29c4acf831714ea) (ReplayFast.packedGroup 6 0x6241da80870a1630d4a5c87e919ea2f7481b8579869a3d122afd1f3253e543c680950f253e47cc129940f11810d4625c83511015135619984d48a171ca427b44d58ca201b225acda72805059e0dd9419279a1abc0b3446584da47cc19889e727764fd4028900b261e0acc8a582b4882f0ec426a43bb8ac2157a18ac435177a10ca0d0c53f0a862b3a0a7c4ad191d03ce34c841680b3104c25e8ad280174aec18a8c2303420bec86583bd01e6002c02c83bb05f611940a78aaf07560e04246d5b11561053e9e1885d131e13042469517029e264488a899488cb29e49e1897887772a0c33d85d71566264c12d87d680b32a24584846500b20eea232c99b06522aea1ddd55110823d6c5b2405980b251820d0c31505f60682079c00b01e63e344838c23133e2c3408183b5219617f455f83bb154a2a5455585430fb6130c71b8a97222a15a21ddcb2915ea1234ad88b00876b56c426b40f381e63e3455f43758e320b9608883ba81e7002c16b8103096a0b9404395a11016135c07942e5801612d434b86d51802113c6448375076a0b9462240f385ae0ce40b88e16801703cc00542459c2a04346eb40f381e64aea0d0c445118103ce0f78f5f062a173c36a83b100e215e42f984092196040c19c81710bfa15a44a08e188017308c00585cf01e60c540dd826d05ee50640d086b7279a4c1426d8d6a81e7002c2e786d508ca18dc31f866525e63e4c168924500ea14cc1228015002617cc19c898d1c961f3407984cf01b1119600585cf0daa0b441228339131a142c9228f93193603cc232450b85a2012c05692f30d1a1194083c369020d119664d87cd262a0a62122c5fb0a66091469d85fb10090766043912e8017002c6118a7c8017002c18a8f3a8017002c47a82ff1559002e57285d70b9e1194005959f1229002e2e7800b2b3e2b02005c00b2b3e26aa005d3c300162b5c0ec8b4088cb175c33d8aad04b61f5c4c6438f899e11920a7c65b0a9216ac33d884510861fbc3f687e50f6e4a1c28594cd0c764af43508413071e053c46f447b8f8e2c1a0b8c17108f6267a0cbc1970e011c4e34c859c8e1b3de41e84703a86a138c40e46fb87260e5c78d46f586262d643cb84db89b613a42728096854b19dc5e8400f801e0a92298c00f0a61096600782588de7003c3d3443f801e10fa001c00f000505660078158812f003c04b43f7801e0fda236c00f08d906e600781b886e3003c1b8400d801e0032375c00f0df51b6e00787748d8b003c76846c3801e358233cc00f186117fe00785fe8ca3003c6d04109801e04222a2c00f0a89092600782488c5b003c667461b801e1d12305c00f17551786007935e8ba7003c5dc41bf801e06fa21bc00f2b390d260079006864f003c21b42e5801e48fa115c00f26490876007916a83bb003c7b04145801e413a07fc00f0f41015e00790e6808b003c1a44043801e4322017c00f101900b6007901a8057003c7fe4029801e409200fc00f003d004602b800f90be0514008800f005200ac11581dd05ca136c26f802d01fe0a1c427802f00560434893402d828a0b9426d802d0086003c8638326805b051401684df05c900b610e88a30ba6087402282e50e5e051426d81dd045612e40178011001e00a401585d70d061be442088471ffe1cd43b2810119360a1c19185e1005a1c0c45a402d909e4f445f4802d10f917860a284b9109e043c44f87391125174e022889885cb08ac014802b218e0d120eed0c705ca08740ee82e504560874022802900560d145a8872e864f482c03942e5ab62223a10ec22b001e00440808029005605143058c9a83bb051425c8045109e22ac45488af115a12b464c4145845600a401585e08093047c6b740458456431c0224047822e33fa022c5d30cf2194442780290056217c62c834509b60a1c25688b3116e194442780290056051419382fb03ba09b417c832310be0d1462c84db050e12b425784b91482210439a90c3111a19e40228043008e0124acc84d72b5622c20eec32705f607740a2826d0ba619e43288045008600bc014802b008e01240dd82e51936425c9a2886f10e2214c34c85dd0b764a4c25c90bf04390c9e0a2826d00860a320eec14504da010c0ee828d89160bda0eec145005a00ac01485d30cf2194417d81dd18b212e414688850cc222dc0e283f311490a3644a802b0052316425c85dd0d021944427904111250776346861b0646174c33c865110de3a1c0ee41458cf2011402180290056011c02486c3028a326c19c862d051905162e986790ca2213c0228043008e01249a2886f10b621c42ee83070cb20c9c42a862d028a4fdc4294327909e0c9c0d9836d10d11b0e0e28d0e8d7f35740898ce08cf3558ca28802f0022003c26884d30e4a040433c886f10ca21841b38e208cf3003c00881010e4a01140218029005604dc1a24651a53e227a0b5c5d702d518d6798958f1e4515d633d85748c5b06dc12385ef21b918ae78183d91dfd186e1369096805b00b4015868d059e18aa305c70d068917868638c588ba700bc01685e9244d1626932918508661194049c6730125161e26684c3172d161638f915e8aff094c60480068aef240c59383071575114e22988dc8aab1a8415f8bc6854b19dc15281ea85a738f41e841fd83fa0b4c48243fd8bca55da169c1fd05a615521f0c5d9074e)) (q (ReplayFast.packedGroup 6 0x1bea19dc6d517410aee20c846884e309c400c80b71c9509f62d286b084f30cc4728420d8f5609e20f0c3bb1f59068e8418ed8832712ec73c418784fa3b820c0d1670bed058e2e984ec826718fc85141178c7a192c32986450832147c15b41158c6e325206ec6d705a22d5a069c4d1078103465fd82d0819b0e8c0d194e8818b106424f40bd874631a2026c04d187d00fe01f854f0a0500fe05e803f018a10f4066849d088203447778dab08863bac06e802318fe139c76d827f1d4e384c26e948927022edc1de85d103c2001c4138f9b0322454c3a08ee928f61e8c19d93be81a31bcc13940c5817a0334777849d1b56037423b80d10f9d02f606683e11ddd00fe01f849d0e9a36aa01fc0cd1dde12746d580b5004600fc9978eec807f12746d580b501ba03143ab87c90ea61eb40668eef08863bac220843d18fe00fc23e869b017a39ac0698edb28f606440c3839d1d8e3ae47d2801d165e083430840d3807e060407b80d31df2064c2a88ec7016236d426e8ee91dda010477a40d381ee0e7411540bd893a36ac05a9307025a0334777849d1b56110c7758441017a04541f68e131dca142c89140cd893a36ac06e87791cd60f7c08b80cd02c600fc08b87791cd60f7c24e8dab01ba09cc4408eed0a623bdc09987670eda1d1c3ac87ad01a610f415d93491eee34b400383db274608cc20642bb877a101c20783d50905058e3bc8e6b07be12746d580dd0046153c6968eed02c61b2c3b5859482c7045c3bc8e6b07be12746d580dd071a3ba40668779085209ca08bc7791cd60f7c24e8dab004602f408a81171c263b9477b813b09b2001c77a858502c61de4735849d1b563bb408b8ef7017a0e1c1c68eeb05763ba22c2c18503223ae414d8eda8a9f31fc168450b8e16088c28580068a9303c47c0450b830a3ae2281cd2d013e3bb224ecc4f1c25119e92182f088a703c493d440b83ce094a1f0c3931dd90f7e0518eec878710749b643c18d2240d21d3c10d0222397a147c28f074e045c08d82d119a10e9e1688d36851f39bc6bd812105a233fa103c2151b3907ee70b81cf99d204846b241199ba6046467241cd88a624020e4cff111f105ae0e4890702d618cc48241c9839230f42d788f70a76511c0e681c908ce05ac0fd84d1039d07ee4088fff074e24cc0e784b925b224f20e6c1c908ce23dc0e681cf8cd21a1c617872309da1bac885915f234a481c14e8499020a153a0e6c1c908ce23dc20585af187a14eca2388111ffe1ecc25c8669074e14c447d84a90782315c24e41c9839e05ac4ab81c9097223dc20581cd11ba134449881fb0f763ffc10341fb89720e9c2ec83df06c60d9c227894c839b07342688930839b1b3425c83a70bb216bc147894d039a0d9c1ef87bd0f723f644078fd503f6181a147c4b90d1e17c44a887df040f42d449d41cf839205ac47b840b039e237410384b9074e0a3c4a787f909a224ca147c5f909720e9c34789510fbe134449e88c103ba24ca103c40b11ee12e41d385d90b5e13444608207106e20bc3df87ed20660f7c30183630a76150ca34892d2a9624da103c659040d073e0e484b911ee073c32c88c101020f843dd8735040f560447d41cf82d624120e4c40b11ee05ac0e483bd120a240c60d89d48393072495b88fe839323b42c488ff03f20e9c2d7868f0be245fc19181c908a6241448192810f1e23a447e867508c60d3429d944710221ecc1e141c983661b4c1d385d90b5e3f4410388110f321ecc7a484f928b223f427e81610cea0d341e1416b82d6140c38f932c82d70a3c4818503051e23dc20584b30a161b3c28e866f2b160e9c2ec85af11fa05ac46a865b0a9207240e787a88a17142c99645038cde12cc17d828f11ee0e9c205890302d6140c2cc871f0b0a20c447f87f911f1166647d82fb02d6240c1d3871f09a21bbc8a288f90b9e23f43fc841311aa152447f868f1fce0c8c2cc8313221e23b22ccc2fb11d21c3c3bf85988a07102c47b828f05f605ac47d84b9097623e438f883082d7241c0b584c111f505ae48189070cf60e9c2d7951702d6211428187ed299a14ec2a1925f11fd140e22988dd1ad6140c476428fab3e12cc394828f092213b2147c28f16da135a147c71d0b9e17f42d5828f08a6001a2d5c71d24d91626a1a88dc8af31bac27b450b8e3e241a261c3250756130c7be862f0c4618a431893e6876b10642c442d98bea0704198817d20b5077625f92d883a707640ee8039a53e543c337844923e613540e980391a02094c64283b48073074c8f9929f2a1e142c7bc91f30cde1354a878c09098a04b42248c5505b22bec4808a31150e27ec341832b17e647349c384ab108a00e4577455f869a3d4a16cd1f30cde1354a878c090892114c6c1855f25ca43fc16c8cf5198a199c71e455f8bae1ba43948c3529720e0467a87e9074a0f4c88985788a17074c33784d5253e543c8f98253089202e41dac00709c637e216cd2e505b1074e33784d5253e543c8f98253089231542af83b5281e237417d890111aa23a447c89070bae0cac0d685b12aee21143c087ed21b2074c47e814b0cda45121dac66f09aa47cc2248c552a1e3de460484c50a162bec4808a31150e27ec3418189065647345f983b5108a12ac01cc7ef00722f7481b834d1739142e8f9950f1ef219bc26a8c09098a11242eb84531b06) (ReplayFast.packedGroup 6 0x31420c868b02661c9c4ce8447104a1ce40ec898e826703cc3458419018a010c01b899921a622f409c90db0bc614ec4ca8133069a1aecad8899c84171bdc1e5819e81e702cc37b8043006e26644c9899b0cf6082c25c84c1033e263c94f80f329d6267404b8995132e19642df90370bba2634ac088370ff6086426d8c9d217614eca01852501e2529210cc67300864612105c0b3133619ec06289930416267432c919c841700dc94f899883b3418c82e899681e700dc4cc929f133a031405989930cbe45c4ab48837106a26443fd87e508320f2c26794eb133603cc4cb40c5918200dc4cc8993095a0312072d289228502ce4cf8037133202cc062d29f133902ce07284b9018a263c01b899913264a6c4c880b3131a43f461d899b07b62652059c03713321c942f58043223a11a4059940281cb03144c780371332264c390899b0cb24a6c392899122be12eca8e8997131a0d9c2e184b10a023c8a062c043006e266441e872509ea134c3f8902d2816013429a82191f79010e01b8999132611c4247929f08fe1244249899d1322266c33f86590086267c39280c501ca26341b085b92a3a457c105898f132e14ec991853f1329010e01b8999253e2674248899b0cb211fc4c88043132505fe0bf88c081cb00dc4cc85eb29ea4114316824904a9034e0578250806f00dc043899d132610a44ce8037132611fc248899100be266c8b9899e806f264c0ec899d01a6264401b899f0bae40ec4208fff01ca263c09ed51f1181039601b899f03b226744c980d3033e13fc4c68991206e265432f804398a6230201bc043101e00dc4cd8c3d107a30bc391853b131e0c6c4c684b10af20d2427640d3806e266c3458419008620bc0ec899d0b5a034c22386e281a70764062404383b2010c062c99308522672021cf43206600dc4cd899300862644a4694fd133e20f44c74043806e266c33481d9133a16b44c984190086263c801899f0dae30bc14c80d2808700dc4cd868b08321f147a1866903b226742d689930da220f4a75838f133e265c1b1836b202a14a439f832302da14ec13a8481206e263413783a902e24e4c02185fb0356022c116403783b212dc417840f1ee640cc41a87e5106e1fb43fd899d0cb216b44c9885d006e26044608fed095a020c16d84b9064645fc4cb867d0a8617542939427284a5514072891e806f076425b8835133a1a6c4c988c1095a00dc25880c512f204f44c89115132a3a94219834d0d7504f632c85ad13261b4420986890cfe263c10690371329031601b81d9133a264c46084b7105e103c41a87e50d3619642d6867704ce03144c886890cfe263c81b89951d4a155201bc1d9133a264c46084ad096e20bc2079033131a0ea401b867704ce031420a403783b2267425b882f081e26341b08993118212b409e843d006e0ed44cb84db22bd09be20c826e827b264c4ce898d095212dc41b87fb132204f41c144b7933a19642d689930dba10a625688c0881f267c33d89931e861f14a4995410972067c4c7841929d6265c3f18b5283b312cc0ec88c12b3e1ca486585cf081e26320ecc6d51326266c0ec8429131a12dc97292bb0e3e267c00583190a2653ec4c8819f132a0e045b883ab069a2f744c744299182264c25584b308521c7c290899e83b3076425981d283b31fd40ec4521932627bcad88990888f230435a83991fd90f6e2b0852086c312e4268899321fa26421a4c53109c210cc1a680b324ca138c12c90b916da10dc29b853b132626444cc899d118212b41a4898d06be1aec4ca4349897242d427f87df133e1ed42698bbb131d02ce29884e11182014c271853701663cbc1a4899c816714c427088c100a6138c29b899d01660d262568992816723042718531097203dc07c805307b610cc1a68537133a02cc1a4835f132a16cc60a88370fde450c34e8ee08693014c07c8537133a196407b88c1016610cc0258051131a16e4372882f20660d841a484112166264a1b0c04b00a60d8400b807481670bec0598bd90d690f6e4cd92652a7908663e99215215a08642e2844687af0f6c1eb8d308b0329dc0408b76839f073c0918125198d15460c88f968a9f1a6491582b68a7333c40908d6c8a6f4b948a28d9a8a6b457c3238d148403349c0858d051c8a0804727429583764ef40dd9489278e02b409b80f909ce32bc1768295057218dc32291c2852b2f647c1805d052a04fc3624523925e2dec2568b8488f711ec59244a38946148c5a1451f991a2bec5778999160e1f6c58c450b94ea296c51d8a5121fa29da0d8c1b111a62792281c7790865128e56b84cb097a269221bc4a301ee140c21b85208a0702b425144dd86ce132470f44a38e5a15e218ac491094e1cb40e284a3062913667468e7d02ba3612251d26521b50c563348314829b306c48240038922000a00cc01300321a640a6449f867217eca2282b91a1a12761119310890717448b2806f0052532a049d265086a10cc049853482d7245c0b5895288d31c94a7a44438a724efc29b44418b8a42ec67c84d68853103c2e7861e881f0ef420793e51095103e1de8407a28a502c0438d9a87c3175c341879c871b094c0e6800685b319dc185842c84ff125c16c4259809e0962070c0e104fd01061c6804087bf184c2de43c181a233c21ddc30709450d5607c8354873b12b42c043898712)))) (q (q (q (ReplayFast.packedGroup 6 0x73600f872b164a1b3c3948b210cf6136c33b8c23062631ec37a8ba5275627ec2d48b111d422b7c01b847b09f2179437883a9160d06fe185829b052e150401441ab8356161c5b1869516ed06ae4e8822113c9068636c826d05ee164c2cd85a504820fe20cdc01f0e5d05ee89180d082ef12b488d8c8e822b0c941b380811a6103763b98e4a8187502c0268570817705840614083810635fc74b4083824604746c340699ace510409b406188fe017a00fc06d006e1a4c00f872509b61c8c0308b2129be2ae457d8659160e12fc0418a310bf20cdca1a943709be2bbc03483ab0a3e2c6496c81bf0bbd020e58381b3064a0db44804061817601b401b8693003e1c9426d8723010650dc19180dd16122bf455d84bf00c2189c554890281bb1c8c26d8725003e01b405d808309a600dc32c806115622acca8082831559018601b806d01761c8c26d8725003e020c269943500c2176c2d6811511f605dc41b882f1ee61aac06e88f482ef1c7ca4c80dd029904561838c2d184901860308a291456540451240838b5a00dc34981150bb604640bb8ab315ee2ba4a3f81b3064a02042648a8301060a9c2f8841b11f6110caba816d2b0d05de32c85ad006e05dc5588aaf0d1223b20bbc5ad03660c94261836d11ed04665848abb09862bc208ac5ad0d9a017c01b811516122bf45198af1097e17e419b943500d217641d58b1b03ba13ec3ef87ff03563b7208ac05f0cb20454a1a80690972020a08ac5ad144e28a4515868911b9020e32c85ad022a2adc582808311fd045632c85ad0baa150c08a8ab311222bdc5748177296904562a186590b5a0454558808311f104562d680370fb62abc0418fea817701b402f80370d261c9426d871f0e462c9c05d8a35066e50d4a1b8069163a150c32140bb8e3e01b457f801f157a00dc26d8103120a2c2c25f80bb05ba045457980810ec6043c1e0411589b61c7c26980dd1c6212ac57140bb806e1c7c0368aff097e1e6c39b8a0f22c62bcc06e8ae280db134415d847f1f02025a035c7db0a76440c0d04069a782113c08a867320d1007e38f84db066601a415f806d13b609b439287230dae02ec8bf85f109be007ca2e80b723c63fec921806b00a6100417881ed229a172c190401f8dae276c3d7817b10461a4c33b856300a613542f8801f086502ee38f833300d20afc03687af13b609b434986d701761c2408c822d1886085c19a411984da517405b8095240201ac89590df03b60c8205dc33300d20afc03687af13b61a4ca1a9407012b478c028883280db276c2688c4f280d01260fd804919e501a60368267066601a4271917f0dae1a4c1538703280e025472580151f11025613382e90ee501b603484e30e46501ca168c4f13b501a603680690666025401b80bb19f6395c08f8c4f1aed02ee6278218812b01b40348333006e04646ff406d80d20ccc04a80bb09a61344400912300da00da05dc249280d0256a1a91f3236e01a42698fc3222101b63768dfe80d302ec39192f304da208c034809522220cd2034c0bb0e3e09b4199945d01761c8c39281cd20ae0ccc0c687091fba134426f882304da1a4c978843b03360874419817b003f1a4c36b9153229a51a4287851100d201b41b48343003d087626d8432839b063439280bb276a1fac268872325e21c94411826d066606ec17c8ffb06f21a4c21d92f322224fe438486d7175a50248a68c8b0d6601aa0c6c33322fe50d4a03869304e2480a05dc1cd043a02ec199916d09b61c8c9f2937f09de06342128e5c817702ec1164249a86a208c891422d84ce0a4210ec1cd0cee1b5c38283692405086666681130e8502ee0e68267066645b433b872509b61c8c36b80bb22fe17c434795671f0e559426f8369008a490c0f68517086502ee19981cd042e310c10c870509a202ec1cc42199886508c7db82890f5d085ea1a833322da1c940e085f927d6056c26d84df0e0a0e6402284330a2e109a0e6c33304ce0be419a916d0cee1c9426d86d7042e0734411916e839b094c3e68c9b0a32380408c81cd1d79085e133833504a62304680940e84230d04302420ba6aa482400a919106ed06960d2825683c3112c389417f9cce458a0a0c98501022b1208ac68f0dae0cdc227817d24be4f8c75f81152882085c9b9413b946e04ec0a08a29097a28aa0a0d015145e04eca758a27098228aa09dd015145e55448f686fd205e28c45198683144e418c51441338c12183c0f64005800a15e2055c10b007d001613380050c3a21e466e854d1f6e0a4c36c847f27920b6421184f30882135c2f681e101550016968800481574f340b2400584ce0a4c00282f7038213c2002c26705263eac09985c10cee1b6409d916d1f6e4f741288005028202ac28a821d053210e4298817e827715e41338fab04161b6433b813b042203ec14e85c1090a18b40bf420b84ce3eac33b86d90af20c2c105842309e5082e26b85ed017e191409d82ef0db20a6c0358ffb091e184443d417f893605fa0ecc5312ac105fe0bf803e838f1b6419381c7003d03ce0798fba8267069457640f385960b3400840c5a9d6067a061c31f007d02ce4da8e1a80870d547c04037918203140598043006e26644c980f30cd204cc4c89527131e07642b68139132e030c2ee86a683b300dc4cc872d01e504ce4c98037133202cc079820b1182) (ReplayFast.packedGroup 6 0x41541b788b881fb014c8fa80fd06f61854202418189a20ce4136818105ee02bc245418189a200d419c86d9216e02bc0f4860d03010216005803509c613441fb8217010908660868cde842f002c10b8655189e396a10bc103041b05c41224085801600d427184df099e0fdc25c81fb23920cac4208f5b0e6a083425684af184a2b6488a8217010a430c56442178db248f464d84ad00ba04041d392650d660bec8618b02841b002c267803509c607ec195923d021a33fc0408af283f7002c2688b2b09a207b62568b0c83af481c27b41d581a20a1a0c3c26d06620ada01ac00b099e0fdc01a803701c2138462781d5007e038421e81d71b8a3cbc794839309ce061c0edc0e3262d075e088803e83ab03842a48dc109ce10646b4843481c3038401f8dc1247a313c76040e185f609ca05ac00b161500d601b81d5099e10f400583f7247a00d463a834509c202b47138f931c5e38146b98cf70726027c07780ad1f5e02d416480e10a0e06446f58df1000e07bca3941d580160fdc2a4884a83a700d40528e2f1c0a03a42a84143895a050a0e6c01f007d06f62f785c31d7653d41e9824b280106be1fa8455093506b66548f808177002c05d417f803e42c20b9c2d5280905a677e83d71a660f7477d41638f0207520a8c00b0641039695e869f251a23f2043c9e711fd002e259800b25ca021c0058406810f002c0438578817332743bd90be80d313cc68b81630b2100e67b89162801701a40a8872b09b6007c394800b0892543c05c8b29161a039457283a902d22c5c28e93e5007105a6580867f161a104c3688a8d041a1f740cf84a481cb543c500844916022a342e692bb05f600e49dd85c929b22c5c3bf8663146e1fa420b89e70f8a53dc57a40b98016136ca87844900d2054400f872903a602e45408afd13ea039456b819f292621149dd87ef0b92198c57c40e595ee067c0bf88f8817305442eb800b0e56136ca8784490cde0b5c034801f0e521a0c0728a83161222444fb865d02d22b640b9953f1606340c3318e99177e1ea43f487ab08ea11cc16084031e86204c39e8fe12926305c3c480b9065905ce4fb8b091506171c0cf88fb292621142328781294228aa0b4c00b09b6543c4fb8729161201a454181d30892054400f819f292621149dd87ef0b923d72072c4db0016074c0a885d72a1e01a4394903b108a1fbc1568381075605a40728ae113fa2bc481b8bdd0abe2c4a0b4c66f010e05cc53e40e58cde054415686cf0826175c81d88430d06083407284db0a3a4eac56d40e58d9e104c0a885d72076210c32e868309b6002c0e983810b06206c12f825d041a0ebc1d2857b055a1f9442287ed0ff6543c337808700d21ba431282e701ca17cc0b481738fea470a0b4c88b02e62b72072c3ab2b5a0bac575400b801603940b48aac82e7197433d854316a6512ca139425299a1a7c1b2818505860d4a0b4c151003e2afc2eb8ab311da30d424640e5801601a40a884db003e1ca40b980e516522a345728b0d04b619741d480372b622c0433f8413097e3992072c5d702d219ec0728a8304b61f5c01b417385f6539417e416995122c2448182ff01cb4f0c01b400b80d2054426d801f0b9a002c18c8f4080d3099400f8c2302a21cac3948169165228042d8806906261bd45d294d9162e05cc60b881317f2112433f8b0080d305a400f8b0d0e52007c0b48b29037a2c0433f8abf18462804450803704ee054439584db097e021c4838103078a0c0c57294fb29b22c5c0d6847308ea03940c480691c6d039632d81af02a216c400f84d717ba0d3494380e50fe61e0c11b93f0835b1cac26d801f0e5238ac7168bc309ae15a41a68547067505a601b8c2302a21b540b481ad039a075c4208f5b0a262ac44fa8f6511f1075e33d8fe129260ca42628ab2839b05a439486d5039906b60a88c230e56136c39486d5062619c463d86f5174a0c8c2c585a902e606b40e6c51315f906b6132867b08f2211466b87ed15f227e434c8c17046232320b4c1510bae00dc1328c230cee1cac26d87290d06132c37c88450f0a1fb40b483130ce231ec37a8ba527560c8c2d48173035a335c4fc91e1100e305c575816d0a76494c64641ad95c20ab45844169835a1a0c0a885d7006e132c37c88411eb6308c33b8169039a3d944f993ab05f64f0c4fb41cd82a219dc47a88fb27560bec1f04169835a2ab401b84cb02a2136c00f8729010e53ec559816907020d341d58bdd155d06b60a885d7035a3dbc47641ad82a200dc61181ad055a23ea0d6c6830bae132c37c88411eb63d9461a89f682a31cac480872b02a22ae400f8b25006e073454382ff0359073601b872b02a22ae400f8b25184627ec18181ada7862c1a0a8c26d09b6076c0f6872b03f62b7c48081cd150e076ca3589fb0612007c01b8b250e522c8433d93bb042e521c0d688450f02172458881510b6e075a10bc72b03f62b7c2e681db28d607343948a310d82279c20b86e708ca112428f41fb8e56240400f847b164a1ca4590867b160e00dc8b183a909561cdc8ba8847065611ba0f6c03905e5076e3958901003e11ec3948b21164a0c8c8f688411ffe076c56f9163160d076e26d81db00724aea0edc72b003e11ec3948b21164a0c8c8f688450f020cc451881cd150e136c17381db25762b7a0edc51d162224043be950f13f5)) (q (ReplayFast.packedGroup 6 0x2043428367179e131c0b680cb0f1501f600f86930e2e14c404a8fe717c221444b8822113b226dc4e188c1095a05ec7848d51040a08ba035c095003e3f9c5f088510dae04c4035897113b226dc4e189850bce0eac25d821f06ce25ec03e87bb0fee0f8c0c9862b068e1a4c2ce407d9ffe04f2035c851003e2f847f38095026201ac5b78a4316aa2b143c8832502ae3c2c70d807d0a62421478484a9166202247868ba703fe04d41048ec0811314ec8818c3d011101ae04a8a3110a2007c5f08fe7012a04c42f3808102ae2adc56381410fb612a429d8aad00d630f45904157864a34e48918e1a826308840d381fb034a061c1d5815721de077208ac58b1596273452a8b5f022a0c940408131104e34d46998d2f077e2cfa117d0a729f9050650c8ab702822b146018ac6822b2b2c5bd89cd14aa2d7c08a8b90826b02c400f8be10dae1a4c935907b09c247d49d382b50ac600bc09a421f8602198412d821e84130c4c081801f24d614c4189822f10a247d498a82a705ae05e419788c11246237449c820911e10c4e349907b27f247d400f86931fce2f8413691db23c6392a04ac037003e2f8402f885103ae0c4c0598ec10206007c5f095890d263f9c04a87ae856b19dc31f93a70d8e362482a82b48627007c5f0805f01ba21440eb81030a9231d206ec693003e3f9c5f093f904da03748ed421b803e14c493541d783ae481c37540d9843603641c48f268217042c23642d383360b4a0f2c1e522460be2070c0e1016509ae0a882db007d0566258815883a709ac06040d789ce1e7a00dc01b0026035c6d8407587ea4e7c07f9534802f212c05680750026140c7d7920903ea0d6400393490626005c27092cf2106389c2998f93026235cc0e9952d1c5d005e42580ad00ea005c7d7920903de4d2428184ed073e531c2f08e850aba12641fa823b1c690c4e01a847f07690c266b9812119ed0c1e14b83d0860b12443fa8aa0808f048402341e5838245ba0d5c2f311d903ee0f2815080230e8c07d80108017002c0d541b1801606c2001c00b00050536005814c8607002c28542ff8016148a17ec00b0b0105ae005816a85e7002c27e41fd801607f2178c00b20e10bae005857685bb002c4ff42db80160c12134c00b04d10b660058d2485af002c47542cb80162e62164c00b0a350afe005945c8533002c60c423b801608ea14bc00b21d50a4e0058acc851f002c439419b8016066a144c00b16290a0e005831e84eb002c5714273801628d2137c00b1429099e0058a9284bf002c4ab425d801624f212bc00b12650956005890484a3002c4a7424b8016249a124c00b122d08e60058b26846f002c58e42318016256a114c00b15e5088600589de843b002c53b421780162e2a100c00b15fd07ee0058b84834f002c5b941a5801629ba0cec00b169906660058b22830f002c5d141818016251a0bcc00b0639041e083832e81b30e541cb838a80b74bac0bc923d2752016c1b880d882c311fc375412f867217bc0db829b045104a614e842c824f002c0b0410b803e1a44268864722be11fca058549083d04266b281091ff602b402e8f930ef249946d84109979a0a3a07ec801224631da071c5eb08d2069ca70409b9c72136c7184055806e133c91e800b021201540fc803509c6137c26783f70972049c04d828702161164230845f1b320cf419782451c12027c14e80e70b3a0c840e581e903de503c65380210471026e08684b9024e03f422e845f08ae1c6c21e8ddf089a0e4c0058d5901c6362c197859d05920c840f481ef013631e207ec00b087a337c6ed8ddd1bbe11341ec823b077a03f2093c6410c96057c416846b17c6002c2d185970db22ebc65082ab20e23132089c52d03390426627805502063fec60f803509be133c34c8bcb030e144c0e18fe925e20dea02ac055001e002c51584ad1469021603e8c5b1bb50156005800f006a138c26884cf07ee12e40bd810b010a0a1c6cc845f067a0cbc17d805507b20e4473d4055801628fc5228055148d0216627800b2776040c1fb803509c6133c0bd810b0332003c26884b9033a14b41918dc100ba015c042810902260c3450b8ef31425044e005858114b2473c8174109801629141868a10810b19dc1858108801f002c01a84e3099e0fdc042817b001e042e6828cf10206313c0ce810b0a5901fe81591c8801f002c1fb8085006a138c26f8127077a003c6f08ffb189e4622007c00b00fe02041fb8085006a137c21e812f0226003c094839308ee1f543d6840d0bfa06020cccc1f17f5060600584191542066a093c00b00fe0204042803509c6137c1fb843d024e04bc089800f0c9204a67118c4f1b71003e00584cf07ee02140bd803509c6137c6a48e291b7e003c6e082ab0401049e7408e8901fb03a43244085801600d427184df099e0fdc25c843d010a0c8c0fd91c9108e1d9407e810d024e370462781291976020403f823b077a19240888e62824f002c267923d021a12e41fb803509c602140fd91c9108e1d9407e832309be10f466f808100fe08ec1de81271bbe038c324415580162d8c8618b5c81fb03f4087923d067a3704627815481fb0cf46e081111cc102be0058b2a801f00d427184df09a2133c19c86d904da06047fd93bb0d32313c057805d1b52015c007846b01fa085c0d281991f75085e34c83cb0c5a) (ReplayFast.packedGroup 6 0x124404b417d82fa1512129c1511ea901b63c2825306b100be017806c816302c40364193832601b21afc5fd0815055e0ab806c86b3122403643538ab601b20ecc1d900d90c1e2fe8306825f04bc03641b5836a01b2071c0e300d90d3e2fe9420869317f438640c38bfa030a05cc0b900d901a6034806c862b0c540364133826601b20e3c1c700d90016002806c82eb05d40364347a9c201b21a2c5fd071905ae2fe816a868717f42b54203840601b219dc5fd0afd07160e2806c866b0f2c03643339bd201b20cac19500d90cb6327806c84fb09f403643279ba201b2192c5fd28810c861ef806c863f41ac036431d8b4e01b218dcd4100d90c66316806c862742f4036430f8bfa54ba186cb4700d90bfe250806c85e7116c03642eba17e01b2170d50b00d90b7e5e9806c85af0c9c03642d3a53601b2162cbc900d90afe1e3806c856b4f3c03642b1874201b2154d18d00d90a962fe9248852f17f48fa408d811a01b2149cc9d00d90a3e2fe829685034354036426fa17601b2131d06d00d9098681e806c84b317f42b842538ab201b2126c72d00d9091e30a806c845f183403642218bde01b210fc5ed00d9086e2f5806c842b17a403642098b8a01b2102c5c300d907fe2fe825283f7091c03641f78bfa15ca0f8c5fd0ad10776126806c83a7185c03641cb8c3a01b2064c0c9178906f632c8f188373197432c826e827709cc414813a83670ccc0d6c26d057d06ae2d681768353130469040f384ca03ca0d0c4e90371066600f8b28832f12c417040478246011a029c05304b1060600f8eb480371a6400d417d883a074a0bac5eb08d101fe19583fc802306a4008407d86221d82036c90100fe05f40ba8037160e0664256806d15723dfc03e8a3080ff01fc592417d80fe03745924175960e06640ba84ad120105d6480817500db00dc58384bf00fe2c940368afa82eb0664187830d160e01fc0ba8b25150e27ec3498c2107322c44208943882eb3a7c0cc407f80fe2c1c0cc803712020e7459084ad098a4f44815873720ba231203fc037160e24040cc84ad098a01fa0adc081270e06046a7402b9ebe056c3b4841d0056444a07ec81d0d26099416783cf0571032690380fc812302dc05f8cb5056635a48ca400d801a06c202dc67b0d062bf2019d46928b6135a018cf071dfd009e3c381971dad009691e8025004e03246f7402781220aac0d080c901220a8415890e500b600c476b802702fa4baa013c033004e31cc4414027804600940138175156e221c44485dd08260fea0bac3291c2d00ce1498025004e2164147886310ce21d442b886d04b6198420986830bba4cf2018c09100b60ac487282a10552068406480271c2e387c5ff8e0307de0f9c1e68031042a05c2018ce371c4a2ffc70b8df90c0200c44f08619231a0b12018c031006607e40ba8277047d016e04882a10562006c06a805a834306840d586d907ce0fbc3029326835703240138e1e834303240d0839b1099068606480a923e60682064c0c9012102ce76084510165047e7858d55023e37220d3d37f18c906962cb85a318c5066e2c68a1f06f9064e05685a0831f17f40cd402fa5e242ec0178cef0af1061e02a841924ca06b404b4181825a003209cc4b11a9a15bc21940b18302159c2b28561038a04e42488003272e02c46fd8611267e1b220c0c6bd086d05ee36c8f55081205420b6c6bf1b9d020e04187768193018c81440198d32032421080b700320e64676415789623d7c1af81bd09e102f605e88f882a70994165842c827b14e471840cd9bc20a0471840bd827a23b412a8907017a23740668c8711a9033609e843d0a7a23ec05e88dd11da095409e89070d062ec44208f5b0d5a23a439a8fff108a1fbc42181cb0bca06cc42686d3082642d447a8a3911fa13e42d9865f22e21ffc5f8881b094e0ebc1d688f704c6098439895910ee20d34284850d031e054a05ec13d120e1a0c12a843d11da23ec29e80bd120252342d684ff108223d439a937b11d2033451c88fd218645c417d84a7054a049e88c8902819b04f405e88fb120e2404a4688410e6a3d6c12a88ed05be235205ec13d11f6241c47680bd024e033205ec13d11f6241c47680bd019b4f0c46040bd84aa04f448388fb048e06dc2e285ef082610f429e868311da0bec179928f03ee23f432f90fb22ba23d42538ebb090601c4a8584df0926033405e8c4c827b01f409e89010bd6230447688dd020623ec035801f02fe23dc26180810b52332c67b413d84aa230447685ad00fa23740bf813c82974a340c0410b803e042a0a0c01f120d042e243810a826317f4098406189620184241413d91ee130c47d41358ce60d7c553860b086104c60cd8179035600fa08cc90301c328cc2fe8037033608e42d680e101ba2ca41b98b08822b052c1a740e184720bac55d8755165242c408c40dd866601aa04ad1e3109502262fe82d280fb0cdc035c01f103a007ca40809500d627340358095003e3f9c5f0885100fa086c5bd8a5517220d9c04093ad24d6022490380dd0229022604481f10af1022669f8e7f1002448c383407d80d602544288b5e80d7025400f8fe717c2214403586930e2e14c403e81350112069c0708922811302040448187129612b40984135834a2374070c4ad02f6311c71a877301c10226040808905fe04c60bd8d508113))) (q (q (ReplayFast.packedGroup 6 0x210439a8031037a5262018c201016a30d413a402f91d2237448391c910821cd444d825704ba3174124401b801a06ec36c8209043e0ac400d84e3050214ca00dc209003609bc12d8578803700dc00d81bb001a1b6410483f10a62065415884df043e0c74018871b005e0edc1f283d5001e32ec21980450ce600e2022c26d03760bdc10481e9063500e61e1861b037e091c6718c79029a064410c8f8b010900c6007830b05ce3e241ab8166805f499401b830b0db2044c14382fb02021acc0b3401b801a137c0dd86d90562087c298800f04da0aac179804f03761b6418e83b705620824017843305ae150499f400d8062025c24780dd001a00c404b821f03761b64158830b04da003c198831d003600e407a84db006e0c640f58dc1008a0b44066404589b611fc0a68189036212bc2514039812e1b64168800f006e3164173825b03d500c600681bb0db20ac40c9402f883a461a00dc21f041209bc140806903a600bc0ee824307ea096c7c786eb01e20aec05c801d01310036007833106460374006890700360d3c14a811905f60a1412a401b831e00dc0dd86d9087e006c15a93bb1ff6126c0d780b700e9006e0c7843f0036003c01b86d900ee0abc0b0842b02e5006e0c784f2801b063c007833104da0c2c36c800d285a3e041a7804b01e20a546e08c6501860c9434b85f32966172c15c8241003a0fd2006c18f001e037401b86d9087e13cc00c800d05a206ba00cce971c723704055400f801e00640fc826d03760be401b86d9003600c434c94eb099e09c40808063032a063c5da40318036003c13681bb05f23d4436c80310a624eec7fd803900ae063c26f8209063a087c15880450866461c0f4835d0635015e01b82d11d8100e613681bb189e0be2018c01b04da06ec17c80312656025a018c01b001e09b40dd82f91ea200dc18586d90106063c0d08ffb09de33b434b953505a20baa00dc01903f20c2ca16804d1f0203c4049400f803207e400d826d03760be47a880dd006e0c2c01c832b001e1aa405f812d285a502c02687790ee6015c1598fc525c22b9c53f8c432b46347c2718030817f0c2c06e801b04da00640fc81e5006e06ec7a882f90072003c354832b017e068406a80c9021229fcac481ef1a3d035600d80cb81ba04c205fcf0b236614c40868f0881274fe47e2400f806e0cac13681f903ca024c0078bb503420b1a049c699285a3e0406a82b68073037401c80ae80af09b40fc81e5006e020467f8d39285a502c3b984e325c20dfc0b44039807203740f6801a80730c2c06e81bb006e2bd40de8f5105f61b84417903318822c3200cc057003209cc02b8019003600dc0a18a2a8033006c0dd8f5105f600dc18589e7007206f40a180191546024c2a98091899a2ba200cc5fb012200dc00d803902860c2c0de89e703763d4417d826d05f22a8c049855300320d2a048c037003600e40a1830b037a279c0dd8f5105f612e45518553012500e64f3801b01ba1b6404880b5006e04c420480388123279c00d80370db2024420480b3816a00e6262823704ea00e482e4091816a279c01b84c50126063c1148237047207cc2a182011e7256ac0f8405781ba015c51b8091015d024e15a82628123037400d8b0d04da06ec17c8f5105f600dc18581bd095a1b8441790331882053c57a8b010bf6006202bc1bb1ea2006c02a80dd026212e458682fb006e0c2c36c80570122102405781bd0b5a0fcc0bb8ad68123087453a8a51037206aa02bc1bb0036015406e813109721b6415a82b104c60c0a00dc0dd04da06ec17c803727763fec0cd84b90a620ad400d818f120e137c104826311ba3f948e488470eca015c04884d7038e087c05f92651b6e024c138409191ba12e413681bb05f23fec9dd8f5105f600dc36c8699099e051c10182151c9609c406580d502560bd40408657123a092c1f9890880af098c13681bb05f24eec7a886d9056201bc26b81010d32015c05b82bd04e211ac10a852f2a2a0aa200dc2b5033614c406e826d03760be418580b3285a1384a05804d022e0174080801b012205ec26b41179ff6045c8c340b3806e02cc2bc419b84da06ec17c8ffb01ba3d4418582ed285a502c194806325b64e2493d84530202066c0bd80f90b1a02fc29e83630342461a1b1c63511f10ca6176830b285a09b40dd82f901ba0ca46278037056e1a6429e811e86530bb4026830b285a09b40dd82f92776063c1318c4f1f890bb613681bb05f203747a88037056a2ed40c781a1120e098c46e8fe5058f313c084cd37008e042215ac6d905a107ae9e384db279a06ec9de82b505520c2c5ea93650406011436c82ed058e07aa185c31117b250ac0dd83111f6e19dc36c87f50615096e24784930631028e56893871852028c1c3909c844f2d3c683410b8206042a08ec047023a049466441fd843233c20bcc0371b3233c2085c1790216096a0e5cc610395042e0fe810b09b60cba0fec1fd044e05e470781fd006e0ca42a48300865307f45f582d119cd0c060908d62844f05e418041e383c64bac3888d91044d0c06271825b83fa00fa098c05509ad042e01b88ed11d2096c085836106520954330830106c624ec098893e86c700dc47688e904aa0c0419493c3120d0ca608582d3017904c61948574821702f4098810b11da00dc12a83bb08890d8619a80bc86b3) (ReplayFast.packedGroup 6 0x20740ec800f09ce042c1328ed71f560a0c1ff8312801f02f40858677020e0a0c17883128017003c00540118386042a006c0110046003471584eb1c7100360118019005a0034712809f05a233ca006c0e90022008c01280270e8211f43e8874f001a03c407b8d6f1c062e240c880c704ee31cc6fc80fb1c1d00360118011006e500c09b8df9015206440c28e031bde0a6c150800c804f008c074802700220134a05822b08e2009407880f71ade380c71c869d09b6063c71b8f15086638941238df9032218e40ae83d522a6387a016c02307263892013c0110046009434d802709d609347158e25072600b46fc80a50c0238dc35c8e0301de06443a0402580420094679402d804600440138e2509d638ac04d824d0d360d0ca0180db01e235bc03c811103d2383a013ce3900470044026940b004603c41154023802200dc01184e9061200641684023805a009c008804d281600dc01180a90302010c2a580df01e653ac24e4043802202a409b818101a20d5401b81b1069607b2011c02d04ca19dc00c8037027a010c01183c9008a007c8af4045806e0d2c1a880388087099433b8019006e0f242a5818d0179008e01b813d005a099433b801900220f241a580230072007c34980fd0e060984061803f869e3192011c351003e03f401180c3005600f64a08e3a805b042c01b802d007a00240d98105033d00f60a882db0602339a016c10b04da47cc0d9802700220134054875b240e023c03282f702a2002434682b9018a1272013c027035a042a013c011006e00343ad80a9026e03e42a782b300d60064132842d1dae009c79f813f23e6089432282830182077c016880a805f389c0e5800680332ffc01786d70c9a190436c80112816013400c804b195a03c407b849f1015006636c810b0c9600dca018137015200645d78121178100be5ff8011006e2fb409181251782114c5d74011806e00bc01f875f0b2e233c2c782430db2042c326803d02be010c053932721360aa404b8011052100f601b802f0ebe00f436c80bd032e48f2021c04306b2063a021cc05005d00fe01784db180900f69a4875e805f025c01b82d118b21f3401e810b007e139400f849108fe002414e9405055e0b540a882db005e19cc1978ea311d2152c535403f806e0b443e68c59007a042c2488030807b03d433b81e1055e158a018c00904d500be31f86770cd20bdc004815080470714258801f02ea008c004825b09ee042ca0180f70cee01bc36182690859008e071817501a605d4071806b242a2d5c1a3801f0dae08140e2820f07664efc01181570271008e347821280330a9c33b878d05560692007c11d008e334408d8d7a801b073c024400b844e34da004c00d001e0cc419180dd006e0c2c00482e72246002c0118019098a024200cc30b01ba003c198800d00120b9c191800b026200bc00c9489271a12c479a402f81ba0034185800f06460cc4004800b0262448c26d802f006200dc6279489119500c606e84db031e0034185800f06460cc400482e7001604c40dd80310e3100be06e802f001a0c2c007832306620444005402f861603740078331001a002417391230646002c0118131006e06ec694803f031e136c778802f047601bc08080b706ea00c63bc8295045e068a017c08104e63934515402385ba00fc5868131006e136c0278ef11a5212b417e400b806e237406f890711d2240c8e488430fca21143df800b11ee19ec8e488470eca02040958023270e03b48e488411ffe21143df88fb0756028c96c803c8017197433d86a311ee23ec42682c30582028a004c6d905a203740058907001203740058037001e0cc446e830b001a09b40dd82f701be0bec474803109ae47244208735005e097c86195ab128900be8e488410e6a210c3f2867b005d00c66aa808111ed002e004800d01ba04c40058f811c720aec405400b81ba003400481311c720374006800910160584425400984da06ec17b800d001e0cc419180dd0616136c01881310012202c021847f09dd002636c830b04da03740078331001a06ec17b82fb064600c4004813109b6063c01b8189025a50b490387791f0203c409e81ef001612b458684330dfa0d0410888410266085439a8e85218605545c69265206a454c26e8b78801704c401b800b04e64e1c6398266801704c401b82fd19e50026098818f0412136c004800b03123e041aa805b033219fc10b400989b6011433d8b0d0012013e405847f030d0116098818f006e2ca4340814317262d8452b8215010213340338cf28063063c10482fb11ba037c0a091c50bca211442087350062188433d868104be253436f90c30afa01b44a240318282037c8e288410e6a210c3f288e905f600be47b890304aa197473990c3029a056447e401b85ca232a006c00f0662037418581bb0db2003425c84cf0a62006c0c7802f0ba210bcac883f11f360fac018804f07723cdc1af80451ebe0b8a027c2a51ebe07c2022c037069e0a5c04a8b82806301c401880e12b220d3481b8495095a02bc5b882888063063c01b88e911ba062c48391c910861f94481803108e215e41a780c3195e001c06c876f046a08cc12740318cba0392017c323005e053401c85d7006100e658684ad09560672018ce8f006100be01b802f008a00e409d4045961a2c0459480af21fa2b9201cc5db2392)) (q (ReplayFast.packedGroup 6 0x224183833b073a0d22009c04d00020c3c24b8d750116030c0d34011983e15e402480568013000408180dd00aa0024098400f8206037409880550002063c004c21f1ff6307c99393e51b52313c86f82b1058a0b84177827d003a1e2a000c00100260004081866900021fd43a840018002005c8fb800900320b640858011001a00dc007801f0a6205fc035804503ae04a467b80471c6a02041a780610475006600081cd002f0004a0d8001001205c419c8e0700120ce40b8800d1c36136c2718e15021e375a008c6d90dae05c419c8bec801300048f9810b0012004400c800123e6042c0069119002d006600091f30216002400c81310019006640e8011a232063a004c00d00120d4c19b81308013088400081fb23e6042c0db8009063e52a414d842c801300248f9810b27b600341f6817d269100268f98011001248f2008c1fb175a00d2004c1b704120034000845307e214c40af40018022002408582650046063c010800d0a62003c01481b50262000401a887901161c4416582cd02890006010800d0022008c0c7800f005204c40fd81f909be138c10480090216099413b8037003200040508c79025e03ac11f8ce28003003411180010c820ae4046934880330044010800d004614c40c7800f005204c411081fb036a002408594bb0032022c65a82cd03c500a60088023031e0084006800f0a62138c004802880470044004810300460044004800f066600ca012c00d0a62212a011c0110012008c298802110960044004810b28160134012825903ee19d401c86d702fe17c410840398022002401080230262005c019c33902e2386a012c0110012008c01285492816008401b803d0072497c0198339190231d201ec81d007d00e600880090216118c01e80218022004e00481028023004c00884e300260044270868d01ad00460098011001a008c173877309ce371a009c00300260b3c010402986720832010c31104ca0b2a009c10b037609b40b7824d09b6004434d8037009e003417c91f309be07a40f782d103ea0cf4050940f0c0207f40098021005219a4361843327ae05247d0829b0556039c7008085032204341c387411bbd00a626d826d006e075471982ab00860524014401389b60b44126800d067a180400f813109be1a6c00a801306ee01bc07f83eb00a62c3c02c829d01ce380401c8e0921e500e601b80391d1e02ca02cc68d006e07540b682b9021a061435c84d880a700dc1558ba703aa04346f2404f821601749dd85fe80230044188810300aa0032024c1e12655011e2958036805b020c01b402b84aa00ac02380bd005a002418a81c5049a0824199804f04de02c4149402d808e00b41c280bd0056014c02488411ffe23ec7f188f911ea104c17f83a50949014e023802b11ba014c0e288fb11f200dc016807f10823ffcaa588f4809f00b401b88dd0656011c1c286f709ae013c006868322462fcc0ad891c80a700b401b832b11aa16ec0238385017a301c8e688450fde240c32c8d4511f623e4253814d0826014c0d488f680a700ac36c821f206e0ec418688fd06420b7a027c047005a24ac56b90051235011e47d804700560cd400488d5005a00dc2628049008e210439a8f59062e23a2023c02d0056042c1b08677120619ec32c8037098a467423f84a7230900b6015800f120d00ae12a802d017a0374483804f006e132ca9188410e6a016c253814d008e00b405e82fb00563d541a280090d1a446433c953d2172016402992f4808f344c861804711d1016e265952310821cd42d6889b0dc63c1447482fb024d013e47c802d805a070c015802d00120d1447d8037009e13142eb802d04aa16b47aa82fb2526240a027c02d01ba241a016c10b00561a64132829f05d100ae01580dd017a1b5c289802c8057016c0a6804f006e152c01688f904aa136c01581412a46210439a88450bae063c24880bd11fa430c32f82fb00be2354a2b81d080bf120c0f3807c80b7013c01b854b04aa241c64c88fa809f063c483804f03861a92027c02d031e121c335853b059e241c2eb803704aa070c13288ed019e23ec22288d5098a0bec88f86ff0516045447e402d8216013c03288dd005a016c12b805f04a2097406e8231291a21143fd806702d6092caa6814b1055019e06e82310db21024156824880bf042c06e802d0462016c12b868300ca237412e948d097a104c42187cb04f1016e085804f00b60022016c06511ba042c02786d9005a10240a088f511f6017c27f402d8216013c004805b11d200b4689882f1e8605040e488f680cb00b4474814104aa344c4178f43006e167c8e4404f84aa23a402788dd005a344c41b816311a9013e129810a805b00b40a0804f04a9017e2628036805b00b402dc4db16d9013e027805991f21a0c08582db0376175c06e86d9033e23ec37c84ff0826210447a8fff0ba23e6ca1488f6809f23a447c868305b6042c06e84db005a19842eb88ff033e23ec37c849109fe016442288f504f61fbc09a945511f9012601b91c920ba021c46e4047805623f2022c4d100be003a021c5b5054613da01ac22103f639b41314005804e02ec16480048063047c6498d39024236ca016c10b0012063c13540278062042a00bc009020614c46028409002d009601a80238206003200cc2bf07d2098a007c2d3003e086c36b80dd0d26) (q (ReplayFast.packedGroup 4 0x24271804d0a620004005920926aa02b400a8f9302a63b5c36c820b02ca504c28a802e8017099411e84b51f5647cc1414009800a0034298884b000a00342988001065e0a0c36c81510cee002428c8e0123e608b4278940f03224c9c0fe809d00aa063c26f833d001605e412282af0ac60144025807b00e60ef400a832d02ca38cc28285570d3a38a2005c00d0a620cf4000832f05061b640a886770a32137c07391f3045a13c4a078e0104ee002c1ea82990076060c3e1400b801a14c4000832f01960a0a004c001000a0034298832f05061b640a882650cee09dc99381fd006e07540868d590012063c26f83211bbe0cf491483931712076c3a991250f5a103402083d5067e0d6a004c025000b040c004800509b6003c01b8011189e002c173801a80230004993400f80024e02002c00127020012003c00104d50016007800700020012007c009020609b460f8001001e10fc0088049016e05442334011801200b4007c103000e002401b804d28161524018806328fa1d6caa1827f0bf60acc1038326800f002408180dd183e000401b818f002e009c19889e7001e013418780c3000e1f9c3998123024a1dbc2298896801f00dc21f80490105002608180dd001e002400b8331020603740078009002e070401381310026004200bc001006e) (ReplayFast.packedGroup 2 0xac00180012702001436d8005060a000e0068531000a00040038003003e093400491f303fe503c0008037051e57141b995a480130004141832e8007001c0018004800f0034002800109c613848de815102163e04136804b05190016002800d0012138c0038005001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30341 : (runProg 6 (evenMask 217) (s30341,get4 s30341 0) p30341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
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
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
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
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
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
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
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
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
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
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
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
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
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
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [48] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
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
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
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
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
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
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h10 h13 h32 h64 h70 h74 h78 h79 h91 h96 h104 h106 h109 h112
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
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
  have u6 := (R u70 Z228 70)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R u10 (R u4 (R u1 Z37 1) 4) 10)
  have u66 := (R u70 (R u68 (R u65 Z62 65) 68) 70)
  have good : Claims4 f s30341 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3800,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1135,(R (R Z5126 u32 32) u96 96),Z1135,Z1135⟩,⟨Z2042,(R Z6286 u13 13),Z2042,Z2042⟩,⟨Z2878,(R Z7349 u13 13),Z2878,Z2878⟩⟩,⟨⟨Z301,Z4303,Z301,Z301⟩,⟨(R u10 Z1304 10),(R (R Z5343 u32 32) u96 96),(R u10 Z1304 10),(R u10 Z1304 10)⟩,⟨(R u106 Z2271 106),Z6570,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u57 Z3010 57),(R Z7475 u104 104),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z4834 u32 32) u78 78) u96 96),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1507,(R (R Z5624 u32 32) u96 96),Z1507,Z1507⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6940 u104 104),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3237,(R Z7784 u104 104),Z3237,Z3237⟩⟩,⟨⟨Z970,(R (R (R Z4966 u32 32) u79 79) u96 96),Z970,Z970⟩,⟨Z1817,(R Z5795 u109 109),Z1817,Z1817⟩,⟨(R u53 Z2729 53),Z7198,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3531⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3858,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1169,Z5233,Z1169,Z1169⟩,⟨(R u121 Z2125 121),(R Z6346 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2914 57),(R (R Z7382 u13 13) u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4467 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u91 Z1375 91),Z5408,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2319 u13 13),(R Z6658 u104 104),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨(R Z3074 u64 64),Z7518,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z723,(R Z4854 u78 78),Z723,Z723⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5647 u32 32) u96 96),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2613,Z6989,Z2613,Z2613⟩,⟨Z3295,Z7825,Z3295,Z3295⟩⟩,⟨⟨(R u68 Z1010 68),(R Z4991 u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1860 68),Z5862,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2749 117),(R Z7251 u104 104),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3611⟩⟩,⟨⟨⟨(R u4 (R Z158 u2 2) 4),Z3882,(R u4 (R Z158 u2 2) 4),(R u4 (R Z158 u2 2) 4)⟩,⟨(R Z1208 u32 32),Z5263,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2196,Z6406,Z2196,Z2196⟩,⟨(R u121 Z2935 121),Z7409,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z436 u74 74),(R (R (R (R Z4738 u32 32) u78 78) u79 79) u96 96),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1409,Z5529,Z1409,Z1409⟩,⟨Z2415,(R Z6706 u64 64),Z2415,Z2415⟩,⟨Z3100,Z7641,Z3100,Z3100⟩⟩,⟨⟨(R u65 Z843 65),(R Z4889 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),(R Z5684 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2670,(R Z7023 u104 104),Z2670,Z2670⟩,Z3355⟩,⟨⟨(R u117 Z1064 117),(R Z5024 u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1945,(R Z6172 u13 13),Z1945,Z1945⟩,⟨(R u117 Z2781 117),Z7284,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3689⟩⟩,⟨⟨⟨(R u70 (R u65 Z208 65) 70),(R Z4080 u79 79),(R u70 (R u65 Z208 65) 70),(R u70 (R u65 Z208 65) 70)⟩,⟨(R u57 Z1253 57),Z5300,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2234,Z6494,Z2234,Z2234⟩,⟨(R u57 Z2953 57),(R Z7447 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4776 u78 78) u109 109),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1473 u13 13),(R (R Z5595 u32 32) u96 96),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R u112 Z2487 112),(R Z6919 u13 13),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨(R Z3181 u64 64),(R Z7729 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z908,(R (R (R Z4908 u32 32) u79 79) u96 96),Z908,Z908⟩,⟨(R Z1761 u66 66),(R Z5729 u109 109),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2703,(R Z7177 u13 13),Z2703,Z2703⟩,Z3428⟩,⟨⟨(R u70 Z1108 70),(R Z5053 u79 79),(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨Z2001,(R Z6234 u13 13),Z2001,Z2001⟩,⟨(R u53 Z2819 53),(R Z7303 u13 13),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3808,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1153,(R Z5140 u109 109),Z1153,Z1153⟩,⟨Z2053,Z6298,Z2053,Z2053⟩,⟨Z2890,(R (R Z7356 u13 13) u104 104),Z2890,Z2890⟩⟩,⟨⟨Z306,(R Z4391 u109 109),Z306,Z306⟩,⟨Z1325,(R (R Z5349 u32 32) u96 96),Z1325,Z1325⟩,⟨(R u112 Z2275 112),Z6610,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u121 Z3027 121),Z7479,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4838 u78 78),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1517,(R (R (R Z5629 u32 32) u96 96) u109 109),Z1517,Z1517⟩,⟨Z2581,Z6944,Z2581,Z2581⟩,⟨Z3245,(R Z7793 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R u4 Z980 4),(R Z4977 u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1827 4),Z5815,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2736 53),Z7204,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3550⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3862,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1178,(R (R Z5238 u32 32) u96 96),Z1178,Z1178⟩,⟨(R u106 Z2173 106),Z6362,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2920 57),(R Z7388 u13 13),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4592 u109 109),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u91 Z1381 91),Z5413,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2356,(R (R Z6670 u64 64) u104 104),Z2356,Z2356⟩,⟨Z3086,Z7536,Z3086,Z3086⟩⟩,⟨⟨(R Z729 u13 13),(R Z4858 u78 78),(R Z729 u13 13),(R Z729 u13 13)⟩,⟨Z1569,(R (R Z5651 u32 32) u96 96),Z1569,Z1569⟩,⟨Z2639,Z6998,Z2639,Z2639⟩,⟨(R u112 Z3302 112),(R (R Z7839 u64 64) u104 104),(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨(R u68 Z1016 68),(R Z4998 u79 79),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1879 53),Z5872,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2753,Z7255,Z2753,Z2753⟩,Z3639⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3886,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1215,(R Z5277 u109 109),Z1215,Z1215⟩,⟨Z2216,Z6434,Z2216,Z2216⟩,⟨(R u121 Z2939 121),Z7423,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R u10 (R Z466 u2 2) 10) u42 42),(R (R (R Z4743 u78 78) u79 79) u109 109),(R (R u10 (R Z466 u2 2) 10) u42 42),(R (R u10 (R Z466 u2 2) 10) u42 42)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5560 u109 109),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2419,Z6902,Z2419,Z2419⟩,⟨Z3104,(R Z7659 u64 64),Z3104,Z3104⟩⟩,⟨⟨Z859,(R Z4893 u78 78),Z859,Z859⟩,⟨(R u65 Z1703 65),Z5699,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2677,Z7027,Z2677,Z2677⟩,Z3385⟩,⟨⟨Z1070,(R Z5028 u79 79),Z1070,Z1070⟩,⟨(R u70 Z1957 70),Z6194,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R u117 Z2785 117),(R Z7291 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z4092 u79 79) u109 109),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1270 121),Z5304,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2238,(R Z6510 u104 104),Z2238,Z2238⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7451,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u10 (R u4 Z561 4) 10),(R (R (R Z4786 u32 32) u78 78) u96 96),(R u10 (R u4 Z561 4) 10),(R u10 (R u4 Z561 4) 10)⟩,⟨Z1479,(R (R (R Z5600 u32 32) u96 96) u109 109),Z1479,Z1479⟩,⟨(R u112 Z2496 112),(R Z6923 u13 13),(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3199,(R Z7747 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R Z915 u66 66),(R (R (R Z4924 u32 32) u79 79) u96 96),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1787,Z5739,Z1787,Z1787⟩,⟨Z2713,(R Z7181 u13 13),Z2713,Z2713⟩,Z3470⟩,⟨⟨(R u70 Z1116 70),(R Z5065 u109 109),(R u70 Z1116 70),(R u70 Z1116 70)⟩,⟨Z2018,(R Z6250 u13 13),Z2018,Z2018⟩,⟨(R u117 Z2833 117),(R Z7317 u13 13),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3827,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1158,Z5197,Z1158,Z1158⟩,⟨Z2083,Z6318,Z2083,Z2083⟩,⟨Z2898,(R Z7360 u13 13),Z2898,Z2898⟩⟩,⟨⟨(R Z329 u79 79),(R (R (R Z4439 u32 32) u96 96) u109 109),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R Z1338 u74 74),Z5370,(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R u112 (R u106 Z2280 106) 112),(R Z6630 u104 104),(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨(R u121 Z3037 121),Z7484,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u10 Z671 10),(R Z4844 u78 78),(R u10 Z671 10),(R u10 Z671 10)⟩,⟨Z1531,(R (R Z5639 u32 32) u96 96),Z1531,Z1531⟩,⟨Z2600,Z6961,Z2600,Z2600⟩,⟨Z3257,(R Z7803 u104 104),Z3257,Z3257⟩⟩,⟨⟨(R u4 Z987 4),(R (R (R Z4982 u32 32) u79 79) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1834 4),(R Z5828 u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2740 117),Z7235,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3587⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3874,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1186,(R (R Z5243 u32 32) u96 96),Z1186,Z1186⟩,⟨(R u106 Z2183 106),Z6374,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z2927 57),(R Z7392 u13 13),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4628 u109 109),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1387 91),(R (R Z5512 u32 32) u96 96),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u112 (R u106 Z2385 106) 112),Z6680,(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,⟨Z3091,(R Z7577 u64 64),Z3091,Z3091⟩⟩,⟨⟨(R Z780 u48 48),(R Z4873 u78 78),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u91 Z1590 91),Z5659,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2658,Z7002,Z2658,Z2658⟩,⟨Z3317,(R Z7847 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u53 Z1036 53),(R Z5003 u79 79),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u117 Z1900 117),Z6042,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2757 53),Z7263,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3671⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4008 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1229 u96 96),Z5284,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2222,Z6462,Z2222,Z2222⟩,⟨(R u121 Z2943 121),Z7431,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4749 u78 78) u79 79),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1429 91),Z5582,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u112 Z2433 112),Z6908,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7684 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z882,(R Z4898 u78 78),Z882,Z882⟩,⟨(R (R Z1734 u2 2) u42 42),Z5719,(R (R Z1734 u2 2) u42 42),(R (R Z1734 u2 2) u42 42)⟩,⟨Z2684,(R Z7033 u64 64),Z2684,Z2684⟩,Z3415⟩,⟨⟨Z1087,(R (R Z5034 u79 79) u109 109),Z1087,Z1087⟩,⟨(R u70 Z1970 70),Z6206,(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨(R u117 Z2789 117),(R Z7295 u13 13),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3726⟩⟩,⟨⟨⟨(R u70 Z270 70),(R Z4112 u79 79),(R u70 Z270 70),(R u70 Z270 70)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5309,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2242,Z6524,Z2242,Z2242⟩,⟨(R u121 Z2979 121),(R Z7460 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4822 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1495,(R (R Z5605 u32 32) u96 96),Z1495,Z1495⟩,⟨(R u112 Z2503 112),(R Z6928 u13 13),(R u112 Z2503 112),(R u112 Z2503 112)⟩,⟨Z3206,Z7763,Z3206,Z3206⟩⟩,⟨⟨(R Z938 u27 27),(R Z4933 u79 79),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1802,Z5746,Z1802,Z1802⟩,⟨Z2717,(R Z7186 u13 13),Z2717,Z2717⟩,Z3488⟩,⟨⟨Z1120,(R (R Z5102 u32 32) u96 96),Z1120,Z1120⟩,⟨Z2023,(R Z6266 u13 13),Z2023,Z2023⟩,⟨(R u117 Z2843 117),(R (R Z7331 u13 13) u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3835,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1163,(R (R Z5222 u32 32) u96 96),Z1163,Z1163⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6334,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R Z2908 u104 104),(R Z7368 u13 13),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z334,(R (R Z4456 u32 32) u96 96),Z334,Z334⟩,⟨(R u91 Z1370 91),(R Z5394 u109 109),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u112 Z2285 112),Z6646,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7488 u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z713,(R Z4848 u78 78),Z713,Z713⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5643 u32 32) u96 96),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2607,(R Z6976 u104 104),Z2607,Z2607⟩,⟨Z3261,(R Z7818 u104 104),Z3261,Z3261⟩⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z4987 u32 32) u79 79) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1848 68),Z5854,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2744 117),Z7243,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3594⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3878,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1203 u32 32),(R Z5250 u109 109),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 (R Z2187 u74 74) 106),Z6394,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u121 Z2931 121),(R (R Z7396 u13 13) u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4679,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1391 91),(R (R Z5517 u32 32) u96 96),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2401,Z6690,Z2401,Z2401⟩,⟨Z3096,(R Z7596 u64 64),Z3096,Z3096⟩⟩,⟨⟨Z811,(R (R Z4879 u78 78) u109 109),Z811,Z811⟩,⟨(R (R Z1603 u79 79) u96 96),Z5677,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2665,(R Z7008 u64 64),Z2665,Z2665⟩,⟨Z3341,(R Z7852 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u117 Z1056 117),(R Z5009 u79 79),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1913 117),Z6094,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2761 53),(R Z7279 u104 104),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3680⟩⟩,⟨⟨⟨Z175,(R Z4067 u79 79),Z175,Z175⟩,⟨(R Z1234 u96 96),(R Z5290 u109 109),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2228,Z6478,Z2228,Z2228⟩,⟨(R u57 Z2947 57),Z7439,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4764 u78 78),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1469,(R (R (R Z5590 u32 32) u96 96) u109 109),Z1469,Z1469⟩,⟨(R u112 Z2481 112),Z6914,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7694,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z897,(R Z4902 u78 78),Z897,Z897⟩,⟨(R u106 Z1746 106),Z5723,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2693,(R Z7173 u13 13),Z2693,Z2693⟩,Z3422⟩,⟨⟨Z1103,(R Z5047 u79 79),Z1103,Z1103⟩,⟨Z1984,Z6222,Z1984,Z1984⟩,⟨(R u53 Z2809 53),(R Z7299 u13 13),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3733⟩⟩,⟨⟨⟨(R (R u70 (R Z279 u66 66) 70) u78 78),(R (R Z4203 u32 32) u96 96),(R (R u70 (R Z279 u66 66) 70) u78 78),(R (R u70 (R Z279 u66 66) 70) u78 78)⟩,⟨Z1290,(R (R Z5327 u32 32) u96 96),Z1290,Z1290⟩,⟨(R Z2266 u42 42),Z6538,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z2999,(R Z7468 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1499,(R (R Z5619 u32 32) u96 96),Z1499,Z1499⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6934,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R Z3232 u64 64),(R Z7768 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u91 Z954 91),(R (R (R Z4939 u32 32) u79 79) u96 96),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1813,(R Z5790 u109 109),Z1813,Z1813⟩,⟨(R u53 Z2723 53),Z7192,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3500⟩,⟨⟨Z1129,(R (R Z5121 u32 32) u96 96),Z1129,Z1129⟩,⟨(R Z2027 u104 104),(R Z6278 u13 13),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u117 Z2847 117),(R Z7340 u13 13),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3801,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1137,Z5134,Z1137,Z1137⟩,⟨Z2046,(R (R Z6290 u13 13) u64 64),Z2046,Z2046⟩,⟨(R Z2880 u64 64),(R Z7350 u13 13),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z302,Z4311,Z302,Z302⟩,⟨(R u10 Z1305 10),(R (R (R Z5344 u32 32) u96 96) u109 109),(R u10 Z1305 10),(R u10 Z1305 10)⟩,⟨(R u106 Z2272 106),Z6594,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u57 Z3011 57),(R Z7476 u104 104),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z4835 u32 32) u78 78) u96 96),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1508,(R (R (R Z5626 u32 32) u96 96) u109 109),Z1508,Z1508⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6941,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3242,(R (R Z7786 u64 64) u104 104),Z3242,Z3242⟩⟩,⟨⟨(R u4 Z973 4),(R Z4970 u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1818,Z5806,Z1818,Z1818⟩,⟨(R u53 Z2731 53),Z7199,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3534⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3859,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1172,Z5234,Z1172,Z1172⟩,⟨(R u106 Z2163 106),(R Z6348 u64 64),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z2916 57),(R (R Z7384 u13 13) u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4468 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u91 Z1376 91),Z5409,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2320 u13 13),(R Z6662 u104 104),(R Z2320 u13 13),(R Z2320 u13 13)⟩,⟨(R Z3075 u64 64),(R Z7525 u104 104),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z724,(R Z4855 u78 78),Z724,Z724⟩,⟨Z1553,(R (R Z5648 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2623,(R Z6991 u64 64),Z2623,Z2623⟩,⟨(R u112 Z3296 112),(R Z7831 u64 64),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩,⟨⟨(R u68 Z1012 68),(R Z4993 u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1864 68),Z5864,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2750 117),Z7252,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3883,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1209,Z5264,Z1209,Z1209⟩,⟨Z2198,Z6418,Z2198,Z2198⟩,⟨(R u121 Z2936 121),(R Z7410 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u10 (R Z461 u2 2) 10),(R (R Z4739 u78 78) u79 79),(R u10 (R Z461 u2 2) 10),(R u10 (R Z461 u2 2) 10)⟩,⟨Z1410,(R Z5534 u109 109),Z1410,Z1410⟩,⟨Z2416,(R Z6708 u64 64),Z2416,Z2416⟩,⟨Z3101,(R Z7642 u64 64),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z845 65),(R Z4890 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),(R Z5686 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2671,(R Z7024 u104 104),Z2671,Z2671⟩,Z3357⟩,⟨⟨(R u117 Z1065 117),(R Z5025 u79 79),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1947 u6 6),Z6174,(R Z1947 u6 6),(R Z1947 u6 6)⟩,⟨(R u117 Z2782 117),Z7287,(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4087 u79 79),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1254 57),Z5301,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2235,Z6498,Z2235,Z2235⟩,⟨(R u57 Z2955 57),Z7448,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4780 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1474,(R (R Z5596 u32 32) u96 96),Z1474,Z1474⟩,⟨(R u112 Z2490 112),(R Z6920 u13 13),(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨(R Z3182 u64 64),Z7738,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z911 u66 66),(R Z4919 u79 79),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨Z1765,(R Z5730 u109 109),Z1765,Z1765⟩,⟨Z2707,(R Z7178 u13 13),Z2707,Z2707⟩,Z3462⟩,⟨⟨(R u70 Z1110 70),(R Z5055 u79 79),(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨Z2003,(R Z6236 u13 13),Z2003,Z2003⟩,⟨(R u53 Z2820 53),(R Z7304 u13 13),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3809,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1155,(R Z5169 u109 109),Z1155,Z1155⟩,⟨(R Z2054 u48 48),Z6302,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z2892,(R Z7357 u13 13),Z2892,Z2892⟩⟩,⟨⟨Z317,(R (R Z4423 u32 32) u96 96),Z317,Z317⟩,⟨(R Z1335 u74 74),(R (R Z5350 u32 32) u96 96),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨Z2276,Z6618,Z2276,Z2276⟩,⟨(R u121 Z3028 121),Z7480,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u10 Z664 10),(R Z4840 u78 78),(R u10 Z664 10),(R u10 Z664 10)⟩,⟨Z1518,(R (R (R Z5630 u32 32) u96 96) u109 109),Z1518,Z1518⟩,⟨Z2582,(R Z6945 u64 64),Z2582,Z2582⟩,⟨Z3246,(R Z7795 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u4 Z982 4),(R Z4978 u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1828 4),Z5816,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2737 117),Z7205,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3583⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3866,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1179,(R (R (R Z5239 u32 32) u96 96) u109 109),Z1179,Z1179⟩,⟨(R u106 Z2174 106),Z6364,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z2921 57),(R Z7389 u13 13),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4608,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1384 91),Z5416,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2357,(R (R Z6672 u64 64) u104 104),Z2357,Z2357⟩,⟨Z3087,Z7537,Z3087,Z3087⟩⟩,⟨⟨(R Z731 u13 13),(R (R Z4868 u78 78) u109 109),(R Z731 u13 13),(R Z731 u13 13)⟩,⟨Z1573,(R (R Z5652 u32 32) u96 96),Z1573,Z1573⟩,⟨Z2645,Z6999,Z2645,Z2645⟩,⟨(R u112 Z3304 112),(R (R Z7841 u64 64) u104 104),(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩,⟨⟨Z1023,(R Z4999 u79 79),Z1023,Z1023⟩,⟨(R u53 Z1885 53),Z6034,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2754 53),(R Z7256 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z3987 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1218,Z5280,Z1218,Z1218⟩,⟨Z2219,Z6440,Z2219,Z2219⟩,⟨(R u121 Z2940 121),Z7427,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z493,(R (R Z4745 u78 78) u79 79),Z493,Z493⟩,⟨(R u91 Z1422 91),(R Z5562 u109 109),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2420,Z6905,Z2420,Z2420⟩,⟨Z3105,(R Z7672 u64 64),Z3105,Z3105⟩⟩,⟨⟨Z864,(R Z4894 u78 78),Z864,Z864⟩,⟨Z1706,Z5706,Z1706,Z1706⟩,⟨Z2678,Z7028,Z2678,Z2678⟩,Z3386⟩,⟨⟨Z1076,(R (R Z5031 u79 79) u109 109),Z1076,Z1076⟩,⟨(R u70 Z1959 70),Z6196,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u117 Z2786 117),(R Z7292 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z4100 u79 79),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1271 121),Z5305,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2239,Z6514,Z2239,Z2239⟩,⟨(R u121 Z2976 121),(R Z7452 u64 64),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4795 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1481,(R (R Z5602 u32 32) u96 96),Z1481,Z1481⟩,⟨(R u112 Z2499 112),(R Z6924 u13 13),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3200,(R Z7753 u64 64),Z3200,Z3200⟩⟩,⟨⟨(R Z916 u66 66),(R Z4928 u79 79),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨Z1796,Z5740,Z1796,Z1796⟩,⟨Z2714,(R (R Z7182 u13 13) u104 104),Z2714,Z2714⟩,Z3471⟩,⟨⟨Z1117,Z5071,Z1117,Z1117⟩,⟨Z2020,(R Z6256 u13 13),Z2020,Z2020⟩,⟨(R u117 Z2834 117),(R (R Z7319 u13 13) u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3828,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1160,(R Z5200 u109 109),Z1160,Z1160⟩,⟨(R u57 Z2095 57),Z6322,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2900,(R (R Z7361 u13 13) u64 64),Z2900,Z2900⟩⟩,⟨⟨Z330,(R (R (R Z4440 u32 32) u96 96) u109 109),Z330,Z330⟩,⟨(R Z1339 u74 74),Z5371,(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨(R u112 (R u106 Z2281 106) 112),Z6634,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7485 u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z710,(R Z4845 u78 78),Z710,Z710⟩,⟨Z1533,(R (R Z5640 u32 32) u96 96),Z1533,Z1533⟩,⟨Z2601,Z6964,Z2601,Z2601⟩,⟨Z3258,(R Z7806 u104 104),Z3258,Z3258⟩⟩,⟨⟨(R u4 Z989 4),(R (R (R (R Z4983 u32 32) u79 79) u96 96) u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1836 4),(R Z5829 u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2741 117),(R Z7237 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3589⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3875,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1189,(R (R Z5244 u32 32) u96 96),Z1189,Z1189⟩,⟨(R u106 (R Z2184 u74 74) 106),(R Z6378 u104 104),(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨(R u57 Z2928 57),(R Z7393 u13 13),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z387,(R Z4632 u109 109),Z387,Z387⟩,⟨(R u91 Z1388 91),(R (R (R Z5513 u32 32) u96 96) u109 109),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u112 (R u106 Z2386 106) 112),Z6682,(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,⟨Z3092,Z7586,Z3092,Z3092⟩⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R Z4874 u78 78),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R u91 Z1592 91),Z5660,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2659,(R Z7003 u104 104),Z2659,Z2659⟩,⟨Z3319,(R Z7848 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u53 Z1038 53),(R (R Z5004 u79 79) u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1903 117),Z6070,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2758 53),(R Z7264 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3672⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4052 u79 79),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1230 u96 96),(R Z5286 u109 109),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2223,Z6466,Z2223,Z2223⟩,⟨(R u121 Z2944 121),Z7432,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z518 u27 27),(R (R Z4750 u78 78) u79 79),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u91 Z1430 91),Z5583,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u112 Z2435 112),(R Z6911 u104 104),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7686 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z885 u2 2),(R Z4899 u78 78),(R Z885 u2 2),(R Z885 u2 2)⟩,⟨(R (R Z1738 u2 2) u42 42),Z5720,(R (R Z1738 u2 2) u42 42),(R (R Z1738 u2 2) u42 42)⟩,⟨Z2690,Z7034,Z2690,Z2690⟩,Z3417⟩,⟨⟨Z1098,(R (R Z5035 u79 79) u109 109),Z1098,Z1098⟩,⟨(R Z1971 u104 104),(R Z6210 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2806,(R Z7296 u13 13),Z2806,Z2806⟩,Z3727⟩⟩,⟨⟨⟨(R (R u70 (R Z275 u66 66) 70) u78 78),(R Z4115 u79 79),(R (R u70 (R Z275 u66 66) 70) u78 78),(R (R u70 (R Z275 u66 66) 70) u78 78)⟩,⟨(R u121 Z1279 121),Z5310,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2250,Z6526,Z2250,Z2250⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7462 u104 104),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4824 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1496,(R (R Z5606 u32 32) u96 96),Z1496,Z1496⟩,⟨(R u112 (R Z2504 u104 104) 112),(R Z6929 u13 13),(R u112 (R Z2504 u104 104) 112),(R u112 (R Z2504 u104 104) 112)⟩,⟨Z3207,Z7764,Z3207,Z3207⟩⟩,⟨⟨(R Z941 u27 27),(R Z4934 u79 79),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1803,Z5748,Z1803,Z1803⟩,⟨Z2718,(R (R Z7187 u13 13) u64 64),Z2718,Z2718⟩,Z3489⟩,⟨⟨(R u70 Z1121 70),(R (R Z5115 u32 32) u96 96),(R u70 Z1121 70),(R u70 Z1121 70)⟩,⟨(R Z2024 u104 104),(R (R Z6270 u13 13) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u117 Z2844 117),(R Z7333 u13 13),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3837,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1164,Z5226,Z1164,Z1164⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6338,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z2909 u104 104),(R (R Z7369 u13 13) u64 64),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4459 u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u91 Z1372 91),Z5403,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u112 Z2287 112),(R Z6650 u64 64),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3052,Z7508,Z3052,Z3052⟩⟩,⟨⟨Z714,(R Z4850 u78 78),Z714,Z714⟩,⟨(R Z1548 u96 96),(R (R Z5644 u32 32) u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2608,Z6979,Z2608,Z2608⟩,⟨Z3263,(R Z7821 u104 104),Z3263,Z3263⟩⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z4988 u32 32) u79 79) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1853 68),Z5855,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2745 117),Z7245,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3595⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3879,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1205,Z5257,Z1205,Z1205⟩,⟨(R u106 (R Z2188 u74 74) 106),(R Z6398 u64 64),(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨(R u121 Z2932 121),(R (R Z7397 u13 13) u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4683,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1392 91),(R (R Z5518 u32 32) u96 96),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2412,Z6694,Z2412,Z2412⟩,⟨Z3097,(R Z7604 u64 64),Z3097,Z3097⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4880 u78 78) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1659,Z5678,Z1659,Z1659⟩,⟨Z2666,(R Z7015 u64 64),Z2666,Z2666⟩,Z3351⟩,⟨⟨(R u117 Z1058 117),(R Z5010 u79 79),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1919 u109 109),(R Z6098 u64 64),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2762 53),(R Z7280 u104 104),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3682⟩⟩,⟨⟨⟨(R u70 (R u65 Z202 65) 70),(R Z4068 u79 79),(R u70 (R u65 Z202 65) 70),(R u70 (R u65 Z202 65) 70)⟩,⟨(R u57 Z1242 57),(R Z5291 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2230,Z6486,Z2230,Z2230⟩,⟨(R u57 Z2948 57),Z7441,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z546,(R Z4766 u78 78),Z546,Z546⟩,⟨(R Z1470 u13 13),(R (R Z5592 u32 32) u96 96),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R u112 Z2483 112),Z6915,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3158,(R Z7696 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z899,(R Z4903 u78 78),Z899,Z899⟩,⟨(R u106 Z1749 106),Z5724,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2694,(R Z7174 u13 13),Z2694,Z2694⟩,Z3424⟩,⟨⟨Z1104,(R Z5048 u79 79),Z1104,Z1104⟩,⟨Z1986,Z6224,Z1986,Z1986⟩,⟨(R u53 Z2810 53),(R Z7300 u13 13),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3735⟩⟩,⟨⟨⟨(R (R u70 (R Z280 u66 66) 70) u78 78),Z4272,(R (R u70 (R Z280 u66 66) 70) u78 78),(R (R u70 (R Z280 u66 66) 70) u78 78)⟩,⟨Z1293,Z5336,Z1293,Z1293⟩,⟨(R Z2267 u48 48),Z6554,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u57 Z3000 57),Z7470,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R (R Z4830 u32 32) u78 78) u96 96) u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1500,(R (R Z5621 u32 32) u96 96),Z1500,Z1500⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6935,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R Z3233 u64 64),(R Z7776 u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u91 Z958 91),(R Z4948 u79 79),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1814,(R Z5792 u109 109),Z1814,Z1814⟩,⟨(R u53 Z2724 53),Z7193,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3501⟩,⟨⟨Z1130,(R (R Z5123 u32 32) u96 96),Z1130,Z1130⟩,⟨(R Z2028 u104 104),(R Z6280 u13 13),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u117 Z2848 117),(R Z7341 u13 13),(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3803,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1146,Z5135,Z1146,Z1146⟩,⟨(R Z2051 u48 48),(R (R Z6292 u13 13) u64 64),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R Z2881 u64 64),(R (R Z7352 u13 13) u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z303,Z4312,Z303,Z303⟩,⟨Z1315,(R (R Z5346 u32 32) u96 96),Z1315,Z1315⟩,⟨(R u112 Z2273 112),Z6602,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u57 Z3013 57),(R Z7477 u104 104),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z4836 u32 32) u78 78) u96 96),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1509,(R (R (R Z5627 u32 32) u96 96) u109 109),Z1509,Z1509⟩,⟨Z2560,Z6942,Z2560,Z2560⟩,⟨Z3243,Z7787,Z3243,Z3243⟩⟩,⟨⟨(R u4 Z976 4),(R Z4975 u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1822 4),Z5812,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2732 53),Z7200,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3540⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3860,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1174,(R (R Z5235 u32 32) u96 96),Z1174,Z1174⟩,⟨(R u106 Z2164 106),Z6350,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2917 57),(R (R Z7385 u13 13) u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4512,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1377 91),Z5411,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2321 u13 13),(R Z6664 u104 104),(R Z2321 u13 13),(R Z2321 u13 13)⟩,⟨Z3083,Z7528,Z3083,Z3083⟩⟩,⟨⟨Z725,(R Z4856 u78 78),Z725,Z725⟩,⟨Z1567,(R (R Z5649 u32 32) u96 96),Z1567,Z1567⟩,⟨Z2634,(R Z6995 u104 104),Z2634,Z2634⟩,⟨(R u112 Z3298 112),(R Z7832 u64 64),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨(R u68 Z1013 68),(R (R Z4994 u79 79) u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1871,Z5867,Z1871,Z1871⟩,⟨(R u117 Z2751 117),Z7253,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3884,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1211,Z5266,Z1211,Z1211⟩,⟨Z2207,Z6422,Z2207,Z2207⟩,⟨(R u121 Z2937 121),Z7419,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R u10 (R Z462 u2 2) 10) u42 42),(R (R Z4740 u78 78) u79 79),(R (R u10 (R Z462 u2 2) 10) u42 42),(R (R u10 (R Z462 u2 2) 10) u42 42)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5538,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2417,(R Z6710 u64 64),Z2417,Z2417⟩,⟨Z3102,Z7648,Z3102,Z3102⟩⟩,⟨⟨(R u65 Z849 65),(R Z4891 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),Z5693,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2672,(R Z7025 u104 104),Z2672,Z2672⟩,Z3359⟩,⟨⟨(R u117 Z1067 117),(R Z5026 u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1948 u6 6),Z6178,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R u117 Z2783 117),(R Z7289 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4088 u79 79),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5302,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2236,Z6502,Z2236,Z2236⟩,⟨(R u121 Z2973 121),Z7449,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u10 (R u4 Z557 4) 10),(R Z4782 u78 78),(R u10 (R u4 Z557 4) 10),(R u10 (R u4 Z557 4) 10)⟩,⟨Z1475,(R (R Z5597 u32 32) u96 96),Z1475,Z1475⟩,⟨(R u112 Z2492 112),(R Z6921 u13 13),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3183,(R Z7740 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R Z913 u66 66),(R Z4920 u79 79),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1779,(R Z5731 u109 109),Z1779,Z1779⟩,⟨Z2709,(R Z7179 u13 13),Z2709,Z2709⟩,Z3465⟩,⟨⟨Z1113,(R Z5056 u79 79),Z1113,Z1113⟩,⟨Z2014,(R Z6238 u13 13),Z2014,Z2014⟩,⟨(R u53 Z2821 53),(R Z7305 u13 13),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3823,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z1156,Z5179,Z1156,Z1156⟩,⟨(R Z2055 u48 48),Z6306,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2894,(R Z7358 u13 13),Z2894,Z2894⟩⟩,⟨⟨Z323,(R (R Z4424 u32 32) u96 96),Z323,Z323⟩,⟨Z1336,(R (R Z5351 u32 32) u96 96),Z1336,Z1336⟩,⟨Z2278,Z6622,Z2278,Z2278⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7481,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u10 Z665 10),(R (R Z4841 u78 78) u109 109),(R u10 Z665 10),(R u10 Z665 10)⟩,⟨Z1519,(R (R (R Z5631 u32 32) u96 96) u109 109),Z1519,Z1519⟩,⟨Z2585,Z6957,Z2585,Z2585⟩,⟨Z3247,(R Z7796 u64 64),Z3247,Z3247⟩⟩,⟨⟨(R u4 Z984 4),(R (R (R Z4979 u32 32) u79 79) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1831 4),(R Z5823 u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2738 117),Z7212,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3585⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3868,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1181,(R (R Z5241 u32 32) u96 96),Z1181,Z1181⟩,⟨(R u106 Z2176 106),Z6366,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2922 57),(R Z7390 u13 13),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u70 (R u68 Z371 68) 70),Z4616,(R u70 (R u68 Z371 68) 70),(R u70 (R u68 Z371 68) 70)⟩,⟨(R u91 Z1385 91),(R (R Z5509 u32 32) u96 96),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2358,Z6674,Z2358,Z2358⟩,⟨Z3088,Z7567,Z3088,Z3088⟩⟩,⟨⟨Z758,(R Z4871 u78 78),Z758,Z758⟩,⟨(R (R Z1574 u27 27) u32 32),Z5654,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨Z2647,(R Z7000 u64 64),Z2647,Z2647⟩,⟨(R u112 Z3307 112),(R (R Z7842 u64 64) u104 104),(R u112 Z3307 112),(R u112 Z3307 112)⟩⟩,⟨⟨(R u53 Z1027 53),(R Z5000 u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1888 53),(R Z6038 u13 13),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2755 53),Z7261,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z3999 u32 32) u78 78) u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1221,Z5282,Z1221,Z1221⟩,⟨Z2220,Z6442,Z2220,Z2220⟩,⟨(R u121 Z2941 121),(R Z7428 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4746 u78 78) u79 79),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1423 91),(R Z5564 u109 109),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2421,Z6906,Z2421,Z2421⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7677 u64 64) u104 104),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z873,(R Z4895 u78 78),Z873,Z873⟩,⟨Z1712,Z5707,Z1712,Z1712⟩,⟨Z2679,(R Z7030 u64 64),Z2679,Z2679⟩,Z3412⟩,⟨⟨Z1077,(R (R Z5032 u79 79) u109 109),Z1077,Z1077⟩,⟨(R u70 Z1968 70),Z6200,(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨(R u117 Z2787 117),(R Z7293 u13 13),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3721⟩⟩,⟨⟨⟨(R u70 Z257 70),(R Z4103 u79 79),(R u70 Z257 70),(R u70 Z257 70)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5306,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2240,Z6518,Z2240,Z2240⟩,⟨(R u121 Z2977 121),Z7457,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1485,(R (R Z5603 u32 32) u96 96),Z1485,Z1485⟩,⟨(R u112 (R Z2501 u104 104) 112),(R Z6925 u13 13),(R u112 (R Z2501 u104 104) 112),(R u112 (R Z2501 u104 104) 112)⟩,⟨Z3204,(R (R Z7758 u64 64) u104 104),Z3204,Z3204⟩⟩,⟨⟨Z917,(R (R Z4929 u79 79) u109 109),Z917,Z917⟩,⟨Z1797,Z5742,Z1797,Z1797⟩,⟨Z2715,(R Z7184 u13 13),Z2715,Z2715⟩,Z3472⟩,⟨⟨(R u70 Z1118 70),Z5072,(R u70 Z1118 70),(R u70 Z1118 70)⟩,⟨Z2021,(R Z6260 u13 13),Z2021,Z2021⟩,⟨(R u117 Z2835 117),(R Z7321 u13 13),(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3829,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1161,Z5206,Z1161,Z1161⟩,⟨(R u57 Z2100 57),(R Z6326 u104 104),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2903,(R Z7366 u13 13),Z2903,Z2903⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z4452 u32 32) u96 96),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R Z1340 u74 74),Z5372,(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨(R u106 Z2282 106),Z6638,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 Z3039 121),Z7486,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z711,(R Z4846 u78 78),Z711,Z711⟩,⟨Z1535,(R (R Z5641 u32 32) u96 96),Z1535,Z1535⟩,⟨Z2602,Z6969,Z2602,Z2602⟩,⟨Z3259,Z7810,Z3259,Z3259⟩⟩,⟨⟨(R u4 Z990 4),(R (R (R Z4985 u32 32) u79 79) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1837 4),(R Z5836 u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2742 117),Z7238,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3591⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3876,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1192,(R (R Z5245 u32 32) u96 96),Z1192,Z1192⟩,⟨(R u106 (R Z2185 u74 74) 106),Z6382,(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨(R u57 Z2929 57),(R (R Z7394 u13 13) u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u10 (R u1 Z389 1) 10),(R Z4644 u109 109),(R u10 (R u1 Z389 1) 10),(R u10 (R u1 Z389 1) 10)⟩,⟨(R u91 Z1389 91),(R (R Z5515 u32 32) u96 96),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u112 Z2388 112),(R Z6686 u64 64),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3093,(R Z7587 u64 64),Z3093,Z3093⟩⟩,⟨⟨(R (R Z784 u32 32) u48 48),(R Z4875 u78 78),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨Z1594,Z5661,Z1594,Z1594⟩,⟨Z2660,Z7005,Z2660,Z2660⟩,⟨Z3331,(R Z7850 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u53 Z1039 53),(R Z5007 u79 79),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u117 Z1907 117),(R Z6078 u104 104),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2759 53),Z7269,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4056 u79 79),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1232 u96 96),(R Z5288 u109 109),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2224,(R Z6470 u104 104),Z2224,Z2224⟩,⟨(R u121 Z2945 121),(R Z7433 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z529 91),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R Z1446 u96 96),(R (R Z5587 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2444,Z6912,Z2444,Z2444⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7687 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z887 u2 2),(R Z4900 u78 78),(R Z887 u2 2),(R Z887 u2 2)⟩,⟨(R u106 Z1743 106),Z5721,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2691,(R Z7035 u64 64),Z2691,Z2691⟩,Z3418⟩,⟨⟨(R Z1100 u6 6),(R Z5042 u79 79),(R Z1100 u6 6),(R Z1100 u6 6)⟩,⟨Z1977,Z6214,Z1977,Z1977⟩,⟨(R u53 Z2807 53),(R Z7297 u13 13),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3729⟩⟩,⟨⟨⟨(R (R u70 (R Z276 u66 66) 70) u78 78),(R Z4119 u79 79),(R (R u70 (R Z276 u66 66) 70) u78 78),(R (R u70 (R Z276 u66 66) 70) u78 78)⟩,⟨(R u121 Z1280 121),Z5311,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2252,(R Z6530 u64 64),Z2252,Z2252⟩,⟨(R u121 Z2981 121),Z7466,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1497,(R (R Z5607 u32 32) u96 96),Z1497,Z1497⟩,⟨(R u112 (R Z2505 u104 104) 112),(R Z6930 u13 13),(R u112 (R Z2505 u104 104) 112),(R u112 (R Z2505 u104 104) 112)⟩,⟨Z3209,(R Z7765 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R u91 Z948 91),(R Z4935 u79 79),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1805,Z5751,Z1805,Z1805⟩,⟨(R u53 Z2721 53),Z7190,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3493⟩,⟨⟨(R u70 Z1122 70),(R (R Z5118 u32 32) u96 96),(R u70 Z1122 70),(R u70 Z1122 70)⟩,⟨(R Z2025 u104 104),(R (R Z6272 u13 13) u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u117 Z2845 117),(R Z7334 u13 13),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3839,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1165,(R Z5227 u109 109),Z1165,Z1165⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6340,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R Z2910 u104 104),(R Z7379 u13 13),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4463 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u91 Z1373 91),Z5404,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2316,(R Z6652 u64 64),Z2316,Z2316⟩,⟨Z3072,(R Z7511 u64 64),Z3072,Z3072⟩⟩,⟨⟨Z715,(R (R Z4851 u78 78) u109 109),Z715,Z715⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5645 u32 32) u96 96),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2610,(R Z6981 u64 64),Z2610,Z2610⟩,⟨Z3291,(R (R Z7822 u64 64) u104 104),Z3291,Z3291⟩⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z4989 u32 32) u79 79) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1854 68),Z5856,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2747 117),Z7249,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3596⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3880,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1206 u32 32),Z5259,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2189,(R Z6400 u64 64),Z2189,Z2189⟩,⟨(R u121 Z2933 121),Z7399,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4695,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1393 91),(R (R Z5519 u32 32) u96 96),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2413,(R Z6698 u64 64),Z2413,Z2413⟩,⟨Z3098,Z7634,Z3098,Z3098⟩⟩,⟨⟨Z833,(R (R Z4881 u78 78) u109 109),Z833,Z833⟩,⟨(R u1 Z1663 1),Z5679,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2667,Z7019,Z2667,Z2667⟩,Z3352⟩,⟨⟨(R u117 Z1059 117),(R Z5011 u79 79),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1924,(R Z6100 u64 64),Z1924,Z1924⟩,⟨(R u53 Z2763 53),(R (R Z7282 u64 64) u104 104),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3683⟩⟩,⟨⟨⟨(R u70 (R u65 Z206 65) 70),(R (R (R Z4071 u32 32) u79 79) u96 96),(R u70 (R u65 Z206 65) 70),(R u70 (R u65 Z206 65) 70)⟩,⟨(R u57 Z1244 57),Z5298,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2232,(R Z6490 u64 64),Z2232,Z2232⟩,⟨(R u57 Z2950 57),Z7442,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u10 (R u4 Z548 4) 10),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u10 (R u4 Z548 4) 10),(R u10 (R u4 Z548 4) 10)⟩,⟨(R Z1471 u13 13),(R (R Z5593 u32 32) u96 96),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨(R u112 Z2484 112),(R Z6916 u64 64),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨(R Z3179 u64 64),Z7702,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z901,(R Z4904 u79 79),Z901,Z901⟩,⟨(R u106 Z1752 106),(R Z5726 u109 109),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2696,(R Z7175 u13 13),Z2696,Z2696⟩,Z3425⟩,⟨⟨(R u70 Z1105 70),(R Z5049 u79 79),(R u70 Z1105 70),(R u70 Z1105 70)⟩,⟨Z1995,Z6226,Z1995,Z1995⟩,⟨(R u53 Z2817 53),(R (R Z7301 u13 13) u104 104),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3737⟩⟩,⟨⟨⟨Z281,(R Z4284 u109 109),Z281,Z281⟩,⟨(R u10 Z1300 10),(R (R Z5340 u32 32) u96 96),(R u10 Z1300 10),(R u10 Z1300 10)⟩,⟨(R (R Z2268 u42 42) u48 48),Z6562,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u57 Z3001 57),Z7472,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z595 u74 74),(R (R (R Z4832 u32 32) u78 78) u96 96),(R Z595 u74 74),(R Z595 u74 74)⟩,⟨Z1505,(R (R Z5622 u32 32) u96 96),Z1505,Z1505⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6936,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R Z3234 u64 64),Z7779,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u91 Z961 91),(R Z4949 u79 79),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1815,(R Z5793 u109 109),Z1815,Z1815⟩,⟨(R u53 Z2725 53),(R Z7196 u104 104),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3503⟩,⟨⟨Z1132,(R (R Z5124 u32 32) u96 96),Z1132,Z1132⟩,⟨Z2033,(R Z6281 u13 13),Z2033,Z2033⟩,⟨Z2859,(R (R Z7342 u13 13) u64 64),Z2859,Z2859⟩,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3806,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1151,Z5137,Z1151,Z1151⟩,⟨(R Z2052 u48 48),Z6294,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R Z2883 u64 64),(R Z7353 u13 13),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z304,Z4387,Z304,Z304⟩,⟨Z1319,(R (R Z5348 u32 32) u96 96),Z1319,Z1319⟩,⟨(R u112 Z2274 112),(R Z6606 u104 104),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u121 Z3026 121),(R (R Z7478 u64 64) u104 104),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R (R Z4837 u32 32) u78 78) u96 96),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1510,(R (R (R Z5628 u32 32) u96 96) u109 109),Z1510,Z1510⟩,⟨Z2576,Z6943,Z2576,Z2576⟩,⟨Z3244,(R Z7790 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u4 Z978 4),(R Z4976 u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1825 4),Z5814,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2735 53),(R Z7201 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3547⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3861,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1177,(R (R Z5236 u32 32) u96 96),Z1177,Z1177⟩,⟨(R u106 Z2167 106),Z6358,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z2918 57),(R (R (R Z7387 u13 13) u64 64) u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u70 (R u68 Z361 68) 70),Z4520,(R u70 (R u68 Z361 68) 70),(R u70 (R u68 Z361 68) 70)⟩,⟨(R u91 Z1379 91),Z5412,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2348,(R Z6666 u104 104),Z2348,Z2348⟩,⟨Z3085,(R Z7530 u64 64),Z3085,Z3085⟩⟩,⟨⟨(R Z728 u13 13),(R Z4857 u78 78),(R Z728 u13 13),(R Z728 u13 13)⟩,⟨Z1568,(R (R Z5650 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2635,Z6997,Z2635,Z2635⟩,⟨Z3301,(R Z7835 u104 104),Z3301,Z3301⟩⟩,⟨⟨(R u68 Z1015 68),(R Z4997 u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1874 53),Z5868,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2752 117),Z7254,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3635⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3885,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1212,Z5267,Z1212,Z1212⟩,⟨Z2215,(R Z6426 u104 104),Z2215,Z2215⟩,⟨(R u121 Z2938 121),(R Z7422 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R u10 (R Z464 u2 2) 10) u42 42),(R (R Z4742 u78 78) u79 79),(R (R u10 (R Z464 u2 2) 10) u42 42),(R (R u10 (R Z464 u2 2) 10) u42 42)⟩,⟨(R Z1418 u27 27),Z5555,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2418,(R Z6901 u13 13),Z2418,Z2418⟩,⟨Z3103,(R Z7651 u64 64),Z3103,Z3103⟩⟩,⟨⟨(R u65 Z854 65),(R Z4892 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1700 65),Z5698,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2673,(R (R Z7026 u64 64) u104 104),Z2673,Z2673⟩,Z3382⟩,⟨⟨(R u117 Z1069 117),(R Z5027 u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1949 u6 6),Z6190,(R Z1949 u6 6),(R Z1949 u6 6)⟩,⟨(R u117 Z2784 117),Z7290,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z4091 u79 79) u109 109),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1268 121),Z5303,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2237,Z6506,Z2237,Z2237⟩,⟨(R u121 Z2974 121),Z7450,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u10 (R u4 Z560 4) 10),(R Z4783 u78 78),(R u10 (R u4 Z560 4) 10),(R u10 (R u4 Z560 4) 10)⟩,⟨Z1476,(R (R Z5599 u32 32) u96 96),Z1476,Z1476⟩,⟨(R u112 Z2493 112),(R Z6922 u13 13),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3197,Z7743,Z3197,Z3197⟩⟩,⟨⟨(R Z914 u66 66),(R Z4923 u79 79),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨Z1782,Z5738,Z1782,Z1782⟩,⟨Z2710,(R Z7180 u13 13),Z2710,Z2710⟩,Z3469⟩,⟨⟨(R u70 Z1114 70),(R (R Z5060 u32 32) u96 96),(R u70 Z1114 70),(R u70 Z1114 70)⟩,⟨Z2016,(R Z6242 u13 13),Z2016,Z2016⟩,⟨(R u53 Z2822 53),(R (R Z7306 u13 13) u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3826,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1157,(R (R Z5195 u32 32) u96 96),Z1157,Z1157⟩,⟨(R Z2056 u48 48),Z6310,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2896,(R Z7359 u13 13),Z2896,Z2896⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4436 u32 32) u96 96),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R Z1337 u74 74),Z5368,(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨(R u112 (R u106 Z2279 106) 112),(R Z6626 u64 64),(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨(R u121 Z3036 121),Z7483,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z668,(R Z4843 u78 78),Z668,Z668⟩,⟨Z1520,(R (R Z5638 u32 32) u96 96),Z1520,Z1520⟩,⟨Z2598,(R Z6958 u64 64),Z2598,Z2598⟩,⟨Z3256,Z7801,Z3256,Z3256⟩⟩,⟨⟨(R u4 Z986 4),(R (R (R Z4980 u32 32) u79 79) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1833 4),(R Z5825 u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2739 117),Z7224,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3586⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3873,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1182,(R (R Z5242 u32 32) u96 96),Z1182,Z1182⟩,⟨(R u106 Z2179 106),Z6370,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u57 Z2926 57),(R (R Z7391 u13 13) u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u70 (R u68 Z372 68) 70),Z4620,(R u70 (R u68 Z372 68) 70),(R u70 (R u68 Z372 68) 70)⟩,⟨(R u91 Z1386 91),(R (R Z5510 u32 32) u96 96),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2368,Z6678,Z2368,Z2368⟩,⟨Z3089,Z7576,Z3089,Z3089⟩⟩,⟨⟨Z759,(R Z4872 u78 78),Z759,Z759⟩,⟨(R (R Z1576 u27 27) u32 32),(R Z5655 u109 109),(R (R Z1576 u27 27) u32 32),(R (R Z1576 u27 27) u32 32)⟩,⟨Z2649,Z7001,Z2649,Z2649⟩,⟨(R Z3312 u96 96),(R Z7845 u64 64),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩,⟨⟨(R u53 Z1032 53),(R Z5001 u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1891 53),(R Z6040 u13 13),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2756 53),Z7262,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1224,Z5283,Z1224,Z1224⟩,⟨Z2221,Z6450,Z2221,Z2221⟩,⟨(R u121 Z2942 121),Z7430,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z515,(R (R Z4748 u78 78) u79 79),Z515,Z515⟩,⟨(R u91 Z1424 91),Z5573,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u112 Z2432 112),Z6907,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7681 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z879,(R Z4896 u78 78),Z879,Z879⟩,⟨Z1724,(R Z5717 u109 109),Z1724,Z1724⟩,⟨Z2683,Z7031,Z2683,Z2683⟩,Z3413⟩,⟨⟨Z1081,(R (R Z5033 u79 79) u109 109),Z1081,Z1081⟩,⟨(R u70 Z1969 70),Z6202,(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨(R u117 Z2788 117),(R Z7294 u13 13),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3725⟩⟩,⟨⟨⟨(R u70 Z264 70),(R Z4104 u79 79),(R u70 Z264 70),(R u70 Z264 70)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5308,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2241,Z6522,Z2241,Z2241⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7458,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4814 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1487,(R (R Z5604 u32 32) u96 96),Z1487,Z1487⟩,⟨(R u112 (R Z2502 u104 104) 112),(R (R Z6926 u13 13) u104 104),(R u112 (R Z2502 u104 104) 112),(R u112 (R Z2502 u104 104) 112)⟩,⟨Z3205,(R Z7762 u64 64),Z3205,Z3205⟩⟩,⟨⟨Z930,(R Z4931 u79 79),Z930,Z930⟩,⟨Z1799,Z5743,Z1799,Z1799⟩,⟨Z2716,(R Z7185 u13 13),Z2716,Z2716⟩,Z3486⟩,⟨⟨(R u70 Z1119 70),(R (R Z5075 u32 32) u96 96),(R u70 Z1119 70),(R u70 Z1119 70)⟩,⟨Z2022,(R Z6262 u13 13),Z2022,Z2022⟩,⟨(R u117 Z2836 117),(R Z7329 u13 13),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3830,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1162,Z5207,Z1162,Z1162⟩,⟨(R u57 Z2102 57),Z6330,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z2906 u104 104),(R Z7367 u13 13),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z4455 u32 32) u96 96),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u91 Z1368 91),Z5389,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u106 Z2284 106),Z6642,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7487 u64 64),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z712,(R Z4847 u78 78),Z712,Z712⟩,⟨Z1544,(R (R Z5642 u32 32) u96 96),Z1544,Z1544⟩,⟨Z2605,(R Z6970 u64 64),Z2605,Z2605⟩,⟨Z3260,(R Z7814 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u68 Z999 68),(R (R (R Z4986 u32 32) u79 79) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1838 4),(R Z5837 u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2743 117),Z7239,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3593⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3877,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1198,(R (R Z5246 u32 32) u96 96),Z1198,Z1198⟩,⟨(R u106 (R Z2186 u74 74) 106),Z6386,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R u121 Z2930 121),(R Z7395 u13 13),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4648 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1390 91),(R (R Z5516 u32 32) u96 96),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u106 Z2391 106),(R Z6688 u64 64),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3095,Z7593,Z3095,Z3095⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R Z4878 u78 78) u109 109),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u91 Z1597 91),Z5662,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2661,Z7006,Z2661,Z2661⟩,⟨Z3337,(R Z7851 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u117 Z1053 117),(R Z5008 u79 79),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1909 117),Z6082,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2760 53),Z7275,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3677⟩⟩,⟨⟨⟨(R u68 (R Z174 u66 66) 68),(R Z4059 u79 79),(R u68 (R Z174 u66 66) 68),(R u68 (R Z174 u66 66) 68)⟩,⟨(R Z1233 u96 96),(R Z5289 u109 109),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2226,Z6474,Z2226,Z2226⟩,⟨Z2946,Z7435,Z2946,Z2946⟩⟩,⟨⟨(R u91 Z535 91),(R Z4756 u78 78),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1447,(R (R Z5589 u32 32) u96 96),Z1447,Z1447⟩,⟨(R (R Z2453 u79 79) u109 109),Z6913,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7691 u104 104),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z895,(R Z4901 u78 78),Z895,Z895⟩,⟨Z1744,Z5722,Z1744,Z1744⟩,⟨Z2692,(R Z7036 u64 64),Z2692,Z2692⟩,Z3420⟩,⟨⟨(R Z1101 u6 6),(R Z5044 u79 79),(R Z1101 u6 6),(R Z1101 u6 6)⟩,⟨Z1982,Z6218,Z1982,Z1982⟩,⟨(R u53 Z2808 53),(R Z7298 u13 13),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3732⟩⟩,⟨⟨⟨(R u70 (R Z277 u66 66) 70),(R Z4120 u79 79),(R u70 (R Z277 u66 66) 70),(R u70 (R Z277 u66 66) 70)⟩,⟨Z1288,Z5312,Z1288,Z1288⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6532 u64 64),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7467 u64 64),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1498,(R (R (R Z5617 u32 32) u96 96) u109 109),Z1498,Z1498⟩,⟨(R u112 (R Z2506 u104 104) 112),(R (R Z6931 u13 13) u64 64),(R u112 (R Z2506 u104 104) 112),(R u112 (R Z2506 u104 104) 112)⟩,⟨Z3211,(R Z7767 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u91 Z952 91),(R Z4936 u79 79),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1808,Z5752,Z1808,Z1808⟩,⟨(R u53 Z2722 53),Z7191,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3495⟩,⟨⟨Z1124,(R (R (R Z5119 u32 32) u96 96) u109 109),Z1124,Z1124⟩,⟨(R Z2026 u104 104),(R Z6274 u13 13),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u117 Z2846 117),(R Z7339 u13 13),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3854,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z1167,Z5231,Z1167,Z1167⟩,⟨(R u121 Z2123 121),Z6342,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2911 u104 104),(R Z7380 u13 13),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4464 u32 32) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u91 Z1374 91),Z5405,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2318 u13 13),(R Z6654 u104 104),(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨(R Z3073 u64 64),(R Z7516 u104 104),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z722,(R Z4853 u78 78),Z722,Z722⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5646 u32 32) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2611,Z6983,Z2611,Z2611⟩,⟨(R u112 Z3293 112),Z7823,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u68 Z1008 68),(R (R (R Z4990 u32 32) u79 79) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1859 68),Z5861,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2748 117),Z7250,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3606⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3881,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1207 u32 32),(R Z5260 u109 109),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2194,Z6402,Z2194,Z2194⟩,⟨(R u121 Z2934 121),Z7408,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4734 u78 78) u79 79),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1394,(R (R Z5520 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2414,Z6702,Z2414,Z2414⟩,⟨Z3099,Z7639,Z3099,Z3099⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4882 u78 78) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),(R Z5683 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2668,(R Z7021 u64 64),Z2668,Z2668⟩,Z3353⟩,⟨⟨(R u117 Z1062 117),(R (R Z5021 u79 79) u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1935,(R Z6170 u13 13),Z1935,Z1935⟩,⟨(R u117 Z2780 117),Z7283,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3684⟩⟩,⟨⟨⟨(R u70 (R u65 Z207 65) 70),(R (R (R Z4072 u32 32) u79 79) u96 96),(R u70 (R u65 Z207 65) 70),(R u70 (R u65 Z207 65) 70)⟩,⟨(R u57 Z1245 57),Z5299,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2233,(R Z6492 u64 64),Z2233,Z2233⟩,⟨(R u57 Z2951 57),Z7444,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4773 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1472 u13 13),(R (R Z5594 u32 32) u96 96),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R u112 Z2486 112),(R Z6917 u13 13),(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨(R Z3180 u64 64),Z7703,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z903,(R Z4907 u79 79),Z903,Z903⟩,⟨(R u106 Z1755 106),(R Z5728 u109 109),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2697,(R Z7176 u13 13),Z2697,Z2697⟩,Z3427⟩,⟨⟨Z1107,(R Z5052 u79 79),Z1107,Z1107⟩,⟨Z1998,(R Z6232 u64 64),Z1998,Z1998⟩,⟨(R u53 Z2818 53),(R Z7302 u13 13),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3738⟩⟩,⟨⟨⟨Z289,Z4291,Z289,Z289⟩,⟨(R u10 Z1302 10),(R (R Z5341 u32 32) u96 96),(R u10 Z1302 10),(R u10 Z1302 10)⟩,⟨(R u112 (R u106 Z2269 106) 112),(R Z6568 u64 64),(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨(R u57 Z3002 57),(R Z7473 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R (R Z4833 u32 32) u78 78) u96 96),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1506,(R (R Z5623 u32 32) u96 96),Z1506,Z1506⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6937,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R Z3235 u64 64),(R Z7781 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z966,(R Z4951 u79 79),Z966,Z966⟩,⟨Z1816,(R Z5794 u109 109),Z1816,Z1816⟩,⟨(R u53 Z2728 53),Z7197,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3530⟩,⟨⟨Z1134,(R (R Z5125 u32 32) u96 96),Z1134,Z1134⟩,⟨Z2040,(R Z6284 u13 13),Z2040,Z2040⟩,⟨Z2869,(R Z7344 u13 13),Z2869,Z2869⟩,Z3799⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30341 ok30341)
