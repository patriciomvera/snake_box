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
private def s28907 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3359063) (lf 90119) (lf 90119)) (node (lf 11611234443) (lf 131948912263196) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939107644646129676) (lf 1130485979371716622) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523751535) (lf 999877188910710798) (lf 8523751535) (lf 8523751535))) (node (node (lf 13624270987) (lf 3506559) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715618958) (lf 1080981565829988382) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 52232775720983) (lf 1022435873809694758) (lf 52232775720983) (lf 52232775720983)) (node (lf 8389566517) (lf 1153043560464629782) (lf 8389566517) (lf 8389566517))) (node (node (lf 2214797335) (lf 1026919680013271092) (lf 2214797335) (lf 2214797335)) (node (lf 16577454247) (lf 136351522422836) (lf 16577454247) (lf 16577454247)) (node (lf 140202699579599) (lf 140754334498910) (lf 140202699579599) (lf 140202699579599)) (node (lf 14020088513050675347548) (lf 6936768496512700645414) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1297054836503805968) (lf 1135039056419192944) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 14161600707) (lf 139654889193596) (lf 14161600707) (lf 14161600707)) (node (lf 108807751456828358694338600) (lf 140746884251660) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3162391) (lf 8191327249606954909756) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597587) (lf 3342685) (lf 1597587) (lf 1597587)) (node (lf 97318390292621) (lf 1144052852273938460) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232104501263) (lf 1130491477466808342) (lf 52232104501263) (lf 52232104501263)) (node (lf 17114718415) (lf 720658409120333846) (lf 17114718415) (lf 17114718415))) (node (node (lf 43432789811215) (lf 131948911755271) (lf 43432789811215) (lf 43432789811215)) (node (lf 132503030833321) (lf 95669054717996) (lf 132503030833321) (lf 132503030833321)) (node (lf 9076798002144061571270) (lf 1022425979412856888) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523800679) (lf 8117396142730743578656) (lf 8523800679) (lf 8523800679))) (node (node (lf 6107160605) (lf 16644087928) (lf 6107160605) (lf 6107160605)) (node (lf 12416622761) (lf 12482986042) (lf 12416622761) (lf 12416622761)) (node (lf 140752388292768) (lf 7305586270103599759372) (lf 140752388292768) (lf 140752388292768)) (node (lf 14093884496544365527102) (lf 7305757426680649449520) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 125905692565667) (lf 138546786844700) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768226848774) (lf 8855401038958056620110) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9150666052578913616040) (lf 8117243010447808053262) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3309861) (lf 999906875724660804) (lf 3309861) (lf 3309861)))) (node (node (node (lf 335879) (lf 3359083) (lf 335879) (lf 335879)) (node (lf 8707655931444491223180) (lf 963872580610506782) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1071978770998018190) (lf 1022424878290599968) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 9445818464107210014896) (lf 8191147084731138834454) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 2214731791) (lf 126452897726494) (lf 2214731791) (lf 2214731791)) (node (lf 1466515) (lf 1080958476085837868) (lf 1466515) (lf 1466515)) (node (lf 2040025) (lf 1022425980218163268) (lf 2040025) (lf 2040025)) (node (lf 13872496543863466164280) (lf 8117459193125526880288) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 4093911069) (lf 963883579015348302) (lf 4093911069) (lf 4093911069)) (node (lf 33539064504349) (lf 125358016593996) (lf 33539064504349) (lf 33539064504349)) (node (lf 128108474179749) (lf 8117288045344570212364) (lf 128108474179749) (lf 128108474179749)) (node (lf 17249067257) (lf 1044931877553176624) (lf 17249067257) (lf 17249067257))) (node (node (lf 11745419427) (lf 1144016568389681180) (lf 11745419427) (lf 11745419427)) (node (lf 5973286981) (lf 1144031961552732246) (lf 5973286981) (lf 5973286981)) (node (lf 2056431) (lf 6125057700878335901710) (lf 2056431) (lf 2056431)) (node (lf 3227961) (lf 1044953867785797712) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1646725) (lf 3424633) (lf 1646725) (lf 1646725)) (node (lf 97318524510351) (lf 963882476215304222) (lf 97318524510351) (lf 97318524510351)) (node (lf 14430134419) (lf 1130506871569350692) (lf 14430134419) (lf 14430134419)) (node (lf 2056439) (lf 1153025968278323222) (lf 2056439) (lf 2056439))) (node (node (lf 12013723795) (lf 1080958477495304236) (lf 12013723795) (lf 12013723795)) (node (lf 1098979476296319140) (lf 139649654702126) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16980353229) (lf 124809468690512) (lf 16980353229) (lf 16980353229)) (node (lf 141303956185273) (lf 6789194542823244169252) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 52231030448159) (lf 126452763508826) (lf 52231030448159) (lf 52231030448159)) (node (lf 138551150198956) (lf 15435874394) (lf 138551150198956) (lf 138551150198956)) (node (lf 131407143297191) (lf 8117396131735627300876) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178765) (lf 1153042463234687032) (lf 3178765) (lf 3178765))) (node (node (lf 11879653543) (lf 1135019264605519900) (lf 11879653543) (lf 11879653543)) (node (lf 13758980291) (lf 1022405085738827788) (lf 13758980291) (lf 13758980291)) (node (lf 8389501005) (lf 6936804512115580141582) (lf 8389501005) (lf 8389501005)) (lf 3162439)))) (node (node (node (node (lf 548875) (lf 3178841) (lf 548875) (lf 548875)) (node (lf 12550758563) (lf 1035953265466703900) (lf 12550758563) (lf 12550758563)) (node (lf 130305886822541) (lf 1022418280012775438) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449927759) (lf 1153040261392826382) (lf 7449927759) (lf 7449927759))) (node (node (lf 9887652997286160605194) (lf 95666437472284) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 62125695688745) (lf 126450683035678) (lf 62125695688745) (lf 62125695688745)) (node (lf 103367511432038939215151126) (lf 1022420481317765168) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2040053) (lf 6494001599448057430048) (lf 2040053) (lf 2040053))) (node (node (lf 466969) (lf 1116991672560844852) (lf 466969) (lf 466969)) (node (lf 1107989974287270054) (lf 9150548929844295155764) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 14967087265) (lf 6124958620587021942796) (lf 14967087265) (lf 14967087265)) (node (lf 114852565098911132447113276) (lf 8560118003799113007142) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 11208532131) (lf 94560953024540) (lf 11208532131) (lf 11208532131)) (node (lf 11953940561512800755778) (lf 9298122895628379537484) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 136904835916005) (lf 8191345237617185357836) (lf 136904835916005) (lf 136904835916005)) (node (lf 3293463) (lf 1153042463503122492) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1351813) (lf 3375461) (lf 1351813) (lf 1351813)) (node (lf 103915728511141) (lf 1144008871808172062) (lf 103915728511141) (lf 103915728511141)) (node (lf 100949364644899552838074382) (lf 1022425977131155478) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129454063665) (lf 8560009908611962896406) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 81605370723237347941498886) (lf 1089566) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8855234388183685070992) (lf 9297969755648862617644) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9076798002144061472918) (lf 1022438074040942648) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130791) (lf 7969840204539308245024) (lf 16712130791) (lf 16712130791))) (node (node (lf 1270064576834289674) (lf 17046741118) (lf 1270064576834289674) (lf 1270064576834289674)) (node (lf 1116994424494424216) (lf 138550948364346) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1876195) (lf 8191029985643268849676) (lf 1876195) (lf 1876195)) (node (lf 141304358887615) (lf 8191201142220318539824) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 125906229502117) (lf 918828887084204060) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023109831) (lf 1026933971449757774) (lf 127008023109831) (lf 127008023109831)) (node (lf 893003) (lf 6125039686479826386958) (lf 893003) (lf 893003)) (node (lf 3260711) (lf 1153042464039993412) (lf 3260711) (lf 3260711)))) (node (node (node (lf 598033) (lf 3375473) (lf 598033) (lf 598033)) (node (lf 1433647) (lf 1144016568389681182) (lf 1433647) (lf 1433647)) (node (lf 62127843418129) (lf 137999447359520) (lf 62127843418129) (lf 62127843418129)) (node (lf 1153054011597586608) (lf 828744800177422358) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 3288473613) (lf 139647037456414) (lf 3288473613) (lf 3288473613)) (node (lf 31339638579237) (lf 810743596478529582) (lf 31339638579237) (lf 31339638579237)) (node (lf 16711885001) (lf 1044959921273897028) (lf 16711885001) (lf 16711885001)) (node (lf 141303956300009) (lf 999887084515360800) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 6241361933) (lf 1080977169192976462) (lf 6241361933) (lf 6241361933)) (node (lf 68723570860061) (lf 117661569302606) (lf 68723570860061) (lf 68723570860061)) (node (lf 8707908163813707907236) (lf 6936714439023520940044) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 17249050865) (lf 8560280138883256778800) (lf 17249050865) (lf 17249050865))) (node (node (lf 1384489) (lf 737308) (lf 1384489) (lf 1384489)) (node (lf 7047159881) (lf 9372062999808240975958) (lf 7047159881) (lf 7047159881)) (node (lf 1859755) (lf 1153011674090078222) (lf 1859755) (lf 1859755)) (node (lf 3359035) (lf 140752387293264) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1384601) (lf 3375485) (lf 1384601) (lf 1384601)) (node (lf 105015240155279) (lf 1117004865827602462) (lf 105015240155279) (lf 105015240155279)) (node (lf 14832836805) (lf 90166597910564) (lf 14832836805) (lf 14832836805)) (node (lf 2056419) (lf 891795194960723990) (lf 2056419) (lf 2056419))) (node (node (lf 18522275864) (lf 810743599364210734) (lf 18522275864) (lf 18522275864)) (node (lf 12416606375) (lf 8486430111093989425198) (lf 12416606375) (lf 12416606375)) (node (lf 52232909938719) (lf 1022438076188426328) (lf 52232909938719) (lf 52232909938719)) (node (lf 9445854497302812360888) (lf 1153018272636338212) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 4228112399) (lf 139646903238746) (lf 4228112399) (lf 4228112399)) (node (lf 69823216705583) (lf 17046683738) (lf 69823216705583) (lf 69823216705583)) (node (lf 9076870067985174806694) (lf 8117414146134136815628) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3326221) (lf 7305766440476973973564) (lf 3326221) (lf 3326221))) (node (node (lf 12416524453) (lf 1026933971449659420) (lf 12416524453) (lf 12416524453)) (node (lf 927853687049044106) (lf 1022418279878557708) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16980517101) (lf 8560136005003482988558) (lf 16980517101) (lf 16980517101)) (lf 3342663)))) (node (node (node (node (lf 1335429) (lf 3293529) (lf 1335429) (lf 1335429)) (node (lf 33538393350181) (lf 1144039658134208540) (lf 33538393350181) (lf 33538393350181)) (node (lf 1062962225558880396) (lf 124804099866638) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7449731119) (lf 1153043559927758862) (lf 7449731119) (lf 7449731119))) (node (node (lf 112711552835723) (lf 98965106622492) (lf 112711552835723) (lf 112711552835723)) (node (lf 91882494582086001678942224) (lf 139646433181726) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122610110881943) (lf 124806381568048) (lf 122610110881943) (lf 122610110881943)) (node (lf 16980549813) (lf 6936768493214165762080) (lf 16980549813) (lf 16980549813))) (node (node (lf 5973155865) (lf 13825515598) (lf 5973155865) (lf 5973155865)) (node (lf 1107989973884518550) (lf 8855473082258443518004) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 17248788697) (lf 8190993956846249820172) (lf 17248788697) (lf 17248788697)) (node (lf 9445872513900345131228) (lf 999890383050244134) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8338730055520019054755) (lf 112155286552604) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15369543875) (lf 9298185946023162839116) (lf 15369543875) (lf 15369543875)) (node (lf 136904835899561) (lf 1153049057351761932) (lf 136904835899561) (lf 136904835899561)) (node (lf 3490079) (lf 999903577189777470) (lf 3490079) (lf 3490079)))) (node (node (node (lf 319495) (lf 3359079) (lf 319495) (lf 319495)) (node (lf 130304812916909) (lf 1080959575597105182) (lf 130304812916909) (lf 130304812916909)) (node (lf 131406606491847) (lf 140754333909014) (lf 131406606491847) (lf 131406606491847)) (node (lf 141303419363561) (lf 8191093041535610290198) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 113811198697611) (lf 113258757996574) (lf 113811198697611) (lf 113811198697611)) (node (lf 1466419) (lf 117659287601196) (lf 1466419) (lf 1466419)) (node (lf 12691900403601495359512) (lf 1022424880169648188) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 17114783959) (lf 1153024869437767712) (lf 17114783959) (lf 17114783959))) (node (node (lf 6241394717) (lf 1026932874152804428) (lf 6241394717) (lf 6241394717)) (node (lf 105016045559987) (lf 8855401027962940342330) (lf 105016045559987) (lf 105016045559987)) (node (lf 1876069) (lf 6493974566855176880140) (lf 1876069) (lf 1876069)) (node (lf 9445881521099734106334) (lf 882802289357127728) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8412526040113556504708) (lf 11677319196) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466157489772093574) (lf 1144027563506221134) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 614443) (lf 7010483402019495477262) (lf 614443) (lf 614443)) (node (lf 3440941) (lf 1044943972181082182) (lf 3440941) (lf 3440941)))) (node (node (node (lf 9740205152083657228294) (lf 3482023) (lf 9740205152083657228294) (lf 9740205152083657228294)) (node (lf 34637904994343) (lf 737310) (lf 34637904994343) (lf 34637904994343)) (node (lf 12396716465226540187664) (lf 1022439171941974048) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 974899) (lf 7010609507207108591638) (lf 974899) (lf 974899))) (node (node (lf 5436219409) (lf 918828890909671468) (lf 5436219409) (lf 5436219409)) (node (lf 4094074917) (lf 113261375242286) (lf 4094074917) (lf 4094074917)) (node (lf 1810525) (lf 1022438074980466758) (lf 1810525) (lf 1810525)) (node (lf 136905775456441) (lf 8560262115688654241824) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 2214846479) (lf 1026938371710943318) (lf 2214846479) (lf 2214846479)) (node (lf 68723570745373) (lf 136353267253326) (lf 68723570745373) (lf 68723570745373)) (node (lf 57731273252903) (lf 6789194529629104635916) (lf 57731273252903) (lf 57731273252903)) (node (lf 3514795) (lf 846777890384609336) (lf 3514795) (lf 3514795))) (node (node (lf 7046766631) (lf 16643981340) (lf 7046766631) (lf 7046766631)) (node (lf 14564270277) (lf 1144046255204073562) (lf 14564270277) (lf 14564270277)) (node (lf 1941613) (lf 8191102044336818536462) (lf 1941613) (lf 1941613)) (node (lf 3522875) (lf 8560289168072744091736) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1138699) (lf 3473789) (lf 1138699) (lf 1138699)) (node (lf 105015105904783) (lf 113255738097694) (lf 105015105904783) (lf 105015105904783)) (node (lf 1098999269854691524) (lf 1022439172210409508) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 1859763) (lf 1044917583902015510) (lf 1859763) (lf 1859763))) (node (node (lf 1252017190694215686) (lf 1026916381478387758) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 16577454265) (lf 1116988373153300526) (lf 16577454265) (lf 16577454265)) (node (lf 69825364418639) (lf 140754334449752) (lf 69825364418639) (lf 69825364418639)) (node (lf 1024123) (lf 846766895268331556) (lf 1024123) (lf 1024123))) (node (node (lf 52228882882575) (lf 1080989262411497479) (lf 52228882882575) (lf 52228882882575)) (node (lf 17114325179) (lf 138553766936676) (lf 17114325179) (lf 17114325179)) (node (lf 66528037642343) (lf 8191210129628363997196) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260687) (lf 1153025970828460092) (lf 3260687) (lf 3260687))) (node (node (lf 15637881001) (lf 1135020364117164060) (lf 15637881001) (lf 15637881001)) (node (lf 51132458688525) (lf 124803965648908) (lf 51132458688525) (lf 51132458688525)) (node (lf 15906676941) (lf 855761999895183374) (lf 15906676941) (lf 15906676941)) (lf 3457359)))) (node (node (node (node (lf 1204363) (lf 3473755) (lf 1204363) (lf 1204363)) (node (lf 90673421238059478307651596) (lf 1117024657037197340) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1695823) (lf 1044959917650018318) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 6789122477532624715798) (lf 16175194287) (lf 16175194287))) (node (node (lf 7527046280383705464964) (lf 1105948) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318524526737) (lf 1135039055815114782) (lf 97318524526737) (lf 97318524526737)) (node (lf 118211661586583) (lf 1044959919931719728) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 8560081971703559094304) (lf 2023543) (lf 2023543))) (node (node (lf 12416458905) (lf 15301910628) (lf 12416458905) (lf 12416458905)) (node (lf 1405189058262892584) (lf 9372062981116543303732) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 140752388325592) (lf 6493929530858903093260) (lf 140752388325592) (lf 140752388325592)) (node (lf 2089087) (lf 8117396151526836600880) (lf 2089087) (lf 2089087))) (node (node (lf 10773132750418941878306) (lf 125351036698652) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 8412634141899923931268) (lf 9372062994310682837068) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9150666052579048063144) (lf 6936651389728249266190) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3277089) (lf 1153042463637340222) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1368199) (lf 3506535) (lf 1368199) (lf 1368199)) (node (lf 130303739076749) (lf 1080962874132037662) (lf 130303739076749) (lf 130303739076749)) (node (lf 1071978770998051014) (lf 1022418281220735008) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 132507057856689) (lf 6936768487716607623190) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 927837190414786694) (lf 9060433950) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12148170915) (lf 139649520484396) (lf 12148170915) (lf 12148170915)) (node (lf 14564384921) (lf 1022424880303865918) (lf 14564384921) (lf 14564384921)) (node (lf 2023639) (lf 7305793446681575456800) (lf 2023639) (lf 2023639))) (node (node (lf 4093878285) (lf 1080976068271767559) (lf 4093878285) (lf 4093878285)) (node (lf 1126003273486450858) (lf 8855464078357723643962) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 107598678076771388835266596) (lf 7231844329804901122060) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 9408965512754617893054) (lf 8191246178216592326704) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88859811084653856798556166) (lf 1080962874132037660) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436416071) (lf 1026938369496268886) (lf 5436416071) (lf 5436416071)) (node (lf 2056429) (lf 8117288046444081840142) (lf 2056429) (lf 2056429)) (node (lf 3211569) (lf 8560262136579375169606) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1384583) (lf 3473779) (lf 1384583) (lf 1384583)) (node (lf 91277957943850287122169894) (lf 16643981342) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1761491) (lf 140754333990944) (lf 1761491) (lf 1761491)) (node (lf 2056437) (lf 1153024868766679062) (lf 2056437) (lf 2056437))) (node (node (lf 10805715085) (lf 94566926204972) (lf 10805715085) (lf 10805715085)) (node (lf 103916265447589) (lf 126455514972206) (lf 103916265447589) (lf 103916265447589)) (node (lf 68725718491165) (lf 140754334302278) (lf 68725718491165) (lf 68725718491165)) (node (lf 141303956283577) (lf 1153042461624074272) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 34636831121431) (lf 1135024762768031830) (lf 34636831121431) (lf 34636831121431)) (node (lf 139100905971885) (lf 136353804124246) (lf 139100905971885) (lf 139100905971885)) (node (lf 131407277777095) (lf 8117360102938608271372) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227913) (lf 999900278654894136) (lf 3227913) (lf 3227913))) (node (node (lf 3825606697) (lf 963882476215304220) (lf 3825606697) (lf 3825606697)) (node (lf 5302231115) (lf 9298194966416557129828) (lf 5302231115) (lf 5302231115)) (node (lf 7584194605) (lf 792711605111881742) (lf 7584194605) (lf 7584194605)) (lf 3195205))) (node (node (node (lf 9597722763) (lf 3383707) (lf 9597722763) (lf 9597722763)) (node (lf 7010555477762724118670) (lf 1135020364117164062) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 134155184259268) (lf 1022424878693253158) (lf 134155184259268) (lf 134155184259268)) (node (lf 8389599349) (lf 8191345243114743496726) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429642899) (lf 12080685108) (lf 14429642899) (lf 14429642899)) (node (lf 12819259559) (lf 113261777895476) (lf 12819259559) (lf 12819259559)) (node (lf 12913288357382577569822) (lf 140752723869788) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 2072827) (lf 990882084149657636) (lf 2072827) (lf 2072827))) (node (node (lf 1318945) (lf 1144039658738401380) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 136355548954736) (lf 4765294659) (lf 4765294659)) (node (lf 62129454227497) (lf 1153029266142167052) (lf 62129454227497) (lf 62129454227497)) (node (lf 3227925) (lf 8191246184813662093372) (lf 3227925) (lf 3227925))) (node (node (lf 3959808043) (lf 1080981565829988380) (lf 3959808043) (lf 3959808043)) (node (lf 51132458639373) (lf 1044959917515800588) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906480301) (lf 1153029266276384782) (lf 15906480301) (lf 15906480301)) (lf 3244369))))) (node (node (node (node (node (lf 286727) (lf 3424599) (lf 286727) (lf 286727)) (node (lf 11745452195) (lf 136347495645212) (lf 11745452195) (lf 11745452195)) (node (lf 112713566560397) (lf 1022405085873045518) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584211023) (lf 1044913185855504398) (lf 7584211023) (lf 7584211023))) (node (node (lf 909820592747806859) (lf 8925724700) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 8781505959233624260750) (lf 1117010363385823262) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48934106488855) (lf 1044959919260631078) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852564533) (lf 1153049058022850582) (lf 7852564533) (lf 7852564533))) (node (node (lf 3825410071) (lf 1026919677798285319) (lf 3825410071) (lf 3825410071)) (node (lf 16577454231) (lf 138550545711156) (lf 16577454231) (lf 16577454231)) (node (lf 139652943757518) (lf 140753059471464) (lf 139652943757518) (lf 139652943757518)) (node (lf 14020088513050675347516) (lf 8191147093527231856678) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10805772432) (lf 1144046255673950320) (lf 10805772432) (lf 10805772432)) (node (lf 8338874188302428700867) (lf 927853679464792140) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108807751488355205487591464) (lf 8117540246923703418892) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3211543) (lf 1153040264479834172) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597603) (lf 3277151) (lf 1597603) (lf 1597603)) (node (lf 103915460059301) (lf 837764092583575582) (lf 103915460059301) (lf 103915460059301)) (node (lf 100949364644900102929465414) (lf 1022407285433204758) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114718383) (lf 7969714098252183502870) (lf 17114718383) (lf 17114718383))) (node (node (lf 43433863667727) (lf 136348368306204) (lf 43433863667727) (lf 43433863667727)) (node (lf 132503030833297) (lf 783720899202629676) (lf 132503030833297) (lf 132503030833297)) (node (lf 8191327264458147414166) (lf 101161714188344) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523800663) (lf 8191183119025716002848) (lf 8523800663) (lf 8523800663))) (node (node (lf 6107389981) (lf 16643981319) (lf 6107389981) (lf 6107389981)) (node (lf 16711622837) (lf 125356808634426) (lf 16711622837) (lf 16711622837)) (node (lf 140752254075040) (lf 675616915288408076) (lf 140752254075040) (lf 140752254075040)) (node (lf 115457101795695841518534718) (lf 846773492338098224) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 125906229436579) (lf 139646432690204) (lf 125906229436579) (lf 125906229436579)) (node (lf 118211393167559) (lf 9150548944137946316878) (lf 118211393167559) (lf 118211393167559)) (node (lf 909421) (lf 8191029986742780477454) (lf 909421) (lf 909421)) (node (lf 3162407) (lf 1044942872669454404) (lf 3162407) (lf 3162407)))) (node (node (node (lf 598023) (lf 3457387) (lf 598023) (lf 598023)) (node (lf 8707709976289488486540) (lf 1080966172666970142) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843434573) (lf 1022425977802244128) (lf 62127843434573) (lf 62127843434573)) (node (lf 1085498367919587504) (lf 8560081966206000955414) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3288473615) (lf 136348368306206) (lf 3288473615) (lf 3288473615)) (node (lf 12550824099) (lf 1116987273641672748) (lf 12550824099) (lf 12550824099)) (node (lf 1777817) (lf 124807723745348) (lf 1777817) (lf 1777817)) (node (lf 13872496543863466033208) (lf 8560181050895361425440) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 6241394717) (lf 113258623877198) (lf 6241394717) (lf 6241394717)) (node (lf 68723570860085) (lf 131955086458956) (lf 68723570860085) (lf 68723570860085)) (node (lf 130307497435301) (lf 8191075021639542636556) (lf 130307497435301) (lf 130307497435301)) (node (lf 17249067249) (lf 140749300170800) (lf 17249067249) (lf 17249067249))) (node (node (lf 15503515811) (lf 13690830876) (lf 15503515811) (lf 15503515811)) (node (lf 7047028805) (lf 9371981935014948159574) (lf 7047028805) (lf 7047028805)) (node (lf 1958091) (lf 6936714440123032567822) (lf 1958091) (lf 1958091)) (node (lf 3277113) (lf 1044956066809086032) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1253521) (lf 3449251) (lf 1253521) (lf 1253521)) (node (lf 105015240155303) (lf 112156226453534) (lf 105015240155303) (lf 105015240155303)) (node (lf 14832836819) (lf 1022421580024102948) (lf 14832836819) (lf 14832836819)) (node (lf 2023651) (lf 882787995705966614) (lf 2023651) (lf 2023651))) (node (node (lf 14161207443) (lf 1080958476085460999) (lf 14161207443) (lf 14161207443)) (node (lf 1098981675319574692) (lf 918829987535618094) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1826911) (lf 127558583386192) (lf 1826911) (lf 1826911)) (node (lf 141303956054201) (lf 6936768495413189017636) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 2080563215) (lf 131950321729626) (lf 2080563215) (lf 2080563215)) (node (lf 138551150149804) (lf 16107044954) (lf 138551150149804) (lf 138551150149804)) (node (lf 135805189808295) (lf 8191183108030599725068) (lf 135805189808295) (lf 135805189808295)) (node (lf 3195149) (lf 1153043562746331192) (lf 3195149) (lf 3195149))) (node (node (lf 12416524455) (lf 1144026463994478620) (lf 12416524455) (lf 12416524455)) (node (lf 13758980235) (lf 1130491476795719692) (lf 13758980235) (lf 13758980235)) (node (lf 8389500973) (lf 828740402130911246) (lf 8389500973) (lf 8389500973)) (lf 3227975)))) (node (node (node (node (lf 548899) (lf 3211609) (lf 548899) (lf 548899)) (node (lf 12550758539) (lf 1080989262411497500) (lf 12550758539) (lf 12550758539)) (node (lf 130306960629901) (lf 1022424877082640398) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449927727) (lf 8191345238716696985614) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887797112474236461066) (lf 95666571690012) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 62125695688721) (lf 131948912263198) (lf 62125695688721) (lf 62125695688721)) (node (lf 103367511432038389123694614) (lf 1130506872374657072) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712114357) (lf 6789149504627947126816) (lf 16712114357) (lf 16712114357))) (node (node (lf 729113) (lf 1116991671687872519) (lf 729113) (lf 729113)) (node (lf 1107989974287270038) (lf 1116991671688183860) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 17248805081) (lf 7010402336126691033100) (lf 17248805081) (lf 17248805081)) (node (lf 141304224653501) (lf 1153022670817132582) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 11476967587) (lf 98959536406556) (lf 11476967587) (lf 11476967587)) (node (lf 1459221259681833026) (lf 1080976068271882316) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 128108608659625) (lf 8560280119092047478796) (lf 128108608659625) (lf 128108608659625)) (node (lf 3326231) (lf 1153043563014766652) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1613957) (lf 3391845) (lf 1613957) (lf 1613957)) (node (lf 97318390243469) (lf 11677319198) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609439695047) (lf 1022439171270885398) (lf 122609439695047) (lf 122609439695047)) (node (lf 13577312605488510992464) (lf 1153009475603660822) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 81605370723245044590043142) (lf 245767) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 1080961229026328720) (lf 102266124582956) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1777753) (lf 1044959920468590648) (lf 1777753) (lf 1777753)) (node (lf 16712130775) (lf 8117414157129253093408) (lf 16712130775) (lf 16712130775))) (node (node (lf 270365) (lf 927853682350473292) (lf 270365) (lf 270365)) (node (lf 1531963) (lf 139650460008506) (lf 1531963) (lf 1531963)) (node (lf 1892579) (lf 8559964867118130970636) (lf 1892579) (lf 1892579)) (node (lf 141304358756543) (lf 8560136023695180660784) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 6641602578041397330052) (lf 927836086473162780) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7896134315035445444742) (lf 1080977167783510094) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 892971) (lf 6493974567954688507918) (lf 892971) (lf 892971)) (node (lf 3309863) (lf 1153049061109858372) (lf 3309863) (lf 3309863)))) (node (node (node (lf 335897) (lf 3408241) (lf 335897) (lf 335897)) (node (lf 26941189349415) (lf 13690830878) (lf 26941189349415) (lf 26941189349415)) (node (lf 12396716465226540220488) (lf 1022435873407041568) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 974965) (lf 8191183113528157863958) (lf 974965) (lf 974965))) (node (node (lf 5435957261) (lf 783720902088310828) (lf 5435957261) (lf 5435957261)) (node (lf 4094107701) (lf 102266258800686) (lf 4094107701) (lf 4094107701)) (node (lf 16711884953) (lf 140752723673156) (lf 16711884953) (lf 16711884953)) (node (lf 141303956299993) (lf 1044923081460154400) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 6241624093) (lf 1144027563976278094) (lf 6241624093) (lf 6241624093)) (node (lf 33538661785629) (lf 13825163342) (lf 33538661785629) (lf 33538661785629)) (node (lf 9003056068993060733092) (lf 738667310071709708) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 17249018097) (lf 1153042462697816112) (lf 17249018097) (lf 17249018097))) (node (node (lf 2751782949) (lf 15301640220) (lf 2751782949) (lf 2751782949)) (node (lf 13490512069) (lf 9372081014206750490710) (lf 13490512069) (lf 13490512069)) (node (lf 2056395) (lf 6936723447322287325198) (lf 2056395) (lf 2056395)) (node (lf 3391803) (lf 140753058463824) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1646745) (lf 3391869) (lf 1646745) (lf 1646745)) (node (lf 131404458762415) (lf 1135019264605519902) (lf 131404458762415) (lf 131404458762415)) (node (lf 16443482329) (lf 124805576261668) (lf 16443482329) (lf 16443482329)) (node (lf 2056403) (lf 8191246163922941165590) (lf 2056403) (lf 2056403))) (node (node (lf 18522472472) (lf 11678031918) (lf 18522472472) (lf 18522472472)) (node (lf 12416606359) (lf 9150548926545760272430) (lf 12416606359) (lf 12416606359)) (node (lf 69825364451407) (lf 1022439175700070488) (lf 69825364451407) (lf 69825364451407)) (node (lf 9445854497302812229816) (lf 828752496758816804) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 6375596047) (lf 139647037456474) (lf 6375596047) (lf 6375596047)) (node (lf 69823216705567) (lf 126459138850916) (lf 69823216705567) (lf 69823216705567)) (node (lf 1908841) (lf 8191201122429109239820) (lf 1908841) (lf 1908841)) (node (lf 3162383) (lf 855787288662622268) (lf 3162383) (lf 3162383))) (node (node (lf 15637749925) (lf 1035941170838618140) (lf 15637749925) (lf 15637749925)) (node (lf 1679437) (lf 1022420478901846028) (lf 1679437) (lf 1679437)) (node (lf 16175177933) (lf 1153024868229808142) (lf 16175177933) (lf 16175177933)) (lf 3457357)))) (node (node (node (node (lf 1597573) (lf 3342681) (lf 1597573) (lf 1597573)) (node (lf 26941055082509) (lf 1080990361923141660) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062970472097464460) (lf 1022435872199081998) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175194343) (lf 1153049057485979662) (lf 16175194343) (lf 16175194343))) (node (node (lf 112711552868493) (lf 102263507337244) (lf 112711552868493) (lf 112711552868493)) (node (lf 11216124826914795126800) (lf 1117018059967332382) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 135804250415303) (lf 1022435874480783408) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007269) (lf 792721500716531744) (lf 2007269) (lf 2007269))) (node (node (lf 10805780631) (lf 14362386518) (lf 10805780631) (lf 10805780631)) (node (lf 1515577) (lf 9150620987438333214772) (lf 1515577) (lf 1515577)) (node (lf 14832836769) (lf 1152999579327774732) (lf 14832836769) (lf 14832836769)) (node (lf 9445872513900345131196) (lf 6936804530807277813808) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1351717) (lf 113254932398108) (lf 1351717) (lf 1351717)) (node (lf 13758963909) (lf 9371972922318135263308) (lf 13758963909) (lf 13758963909)) (node (lf 136905372803273) (lf 5903633721598635327502) (lf 136905372803273) (lf 136905372803273)) (node (lf 3178785) (lf 140750239694910) (lf 3178785) (lf 3178785)))) (node (node (node (lf 581639) (lf 3408231) (lf 581639) (lf 581639)) (node (lf 130304007577741) (lf 1116988373152940062) (lf 130304007577741) (lf 130304007577741)) (node (lf 122609439662223) (lf 1022407286104293408) (lf 122609439662223) (lf 122609439662223)) (node (lf 132507192074417) (lf 7305658333195195957270) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 783705509597364358) (lf 117656670355486) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3959857203) (lf 11543461932) (lf 3959857203) (lf 3959857203)) (node (lf 1549304248486395928) (lf 1022439173821022268) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 2089207) (lf 8117423164328507850784) (lf 2089207) (lf 2089207))) (node (node (lf 237581) (lf 1026932871938015239) (lf 237581) (lf 237581)) (node (lf 105016045559979) (lf 1080966172667232314) (lf 105016045559979) (lf 105016045559979)) (node (lf 57731139018789) (lf 6789122472035066576908) (lf 57731139018789) (lf 57731139018789)) (node (lf 9445881521099734106302) (lf 8117450194722365145136) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8412526040113757855876) (lf 927837185984806940) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8486466157489704943750) (lf 8855473096552094679118) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 109412288176133264657432618) (lf 7231844330904412749838) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3457325) (lf 140750776565830) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1106053) (lf 3359091) (lf 1106053) (lf 1106053)) (node (lf 26941189316623) (lf 15301640222) (lf 26941189316623) (lf 26941189316623)) (node (lf 12396716465226405969936) (lf 1130525562998865952) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 811059) (lf 7305757412386998288406) (lf 811059) (lf 811059))) (node (node (lf 9731956877) (lf 918828887084204039) (lf 9731956877) (lf 9731956877)) (node (lf 103916265447603) (lf 117659421818926) (lf 103916265447603) (lf 103916265447603)) (node (lf 68725718605901) (lf 1022439174492110918) (lf 68725718605901) (lf 68725718605901)) (node (lf 136905775325369) (lf 1153040262600785952) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 4228128799) (lf 1035945570965700694) (lf 4228128799) (lf 4228128799)) (node (lf 103916399665325) (lf 138552290541646) (lf 103916399665325) (lf 103916399665325)) (node (lf 108203214782563847118798918) (lf 6936768482219049484300) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3383707) (lf 8191201146618365050936) (lf 3383707) (lf 3383707))) (node (node (lf 3288670245) (lf 16912449564) (lf 3288670245) (lf 3288670245)) (node (lf 15638012101) (lf 1144050653250650202) (lf 15638012101) (lf 15638012101)) (node (lf 7584194661) (lf 8560036925811680657422) (lf 7584194661) (lf 7584194661)) (node (lf 3350935) (lf 1153043564893814872) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006739467) (lf 3506557) (lf 1006739467) (lf 1006739467)) (node (lf 105015105872015) (lf 1035941170838618142) (lf 105015105872015) (lf 105015105872015)) (node (lf 120960776290500) (lf 1044959919126413348) (lf 120960776290500) (lf 120960776290500)) (node (lf 1728691) (lf 140747555340310) (lf 1728691) (lf 1728691))) (node (node (lf 1252047977019793414) (lf 1080959577006932014) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 12416508055) (lf 9371981913024715604014) (lf 12416508055) (lf 12416508055)) (node (lf 52232641437727) (lf 1022439175968505948) (lf 52232641437727) (lf 52232641437727)) (node (lf 1040507) (lf 8191201135623248773156) (lf 1040507) (lf 1040507))) (node (node (lf 52231030431767) (lf 1117018060839911524) (lf 52231030431767) (lf 52231030431767)) (node (lf 140200551866543) (lf 139653278580836) (lf 140200551866543) (lf 140200551866543)) (node (lf 62129454243913) (lf 1153025967607234572) (lf 62129454243913) (lf 62129454243913)) (node (lf 3293455) (lf 7969876248729490063420) (lf 3293455) (lf 3293455))) (node (node (lf 1400875) (lf 1144027563506122780) (lf 1400875) (lf 1400875)) (node (lf 51132727140421) (lf 1022435872064864268) (lf 51132727140421) (lf 51132727140421)) (node (lf 15906676909) (lf 8117423154432903200782) (lf 15906676909) (lf 15906676909)) (lf 3490127)))) (node (node (node (node (lf 1335435) (lf 3490139) (lf 1335435) (lf 1335435)) (node (lf 90673421238057828838834188) (lf 1135039055815114780) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 52232238784583) (lf 140752723230734) (lf 52232238784583) (lf 52232238784583)) (node (lf 17114718439) (lf 6936696430122569564182) (lf 17114718439) (lf 17114718439))) (node (node (lf 918828891447050372) (lf 113258757996572) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 132503030849709) (lf 1144046255204073502) (lf 132503030849709) (lf 132503030849709)) (node (lf 122609976533143) (lf 140752723509296) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523817079) (lf 1153018272367902752) (lf 8523817079) (lf 8523817079))) (node (node (lf 14563942553) (lf 15436128358) (lf 14563942553) (lf 14563942553)) (node (lf 11511308765289616048152) (lf 112162668904506) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122060556402848) (lf 6789077436038792790028) (lf 122060556402848) (lf 122060556402848)) (node (lf 14093884496544902529118) (lf 8560118009296671146032) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10773348927599102173218) (lf 126450682544156) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1630279) (lf 9372081008709192351820) (lf 1630279) (lf 1630279)) (node (lf 8855486620552901755048) (lf 7010438366023221690382) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3195173) (lf 1153043563148984382) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1630343) (lf 3211625) (lf 1630343) (lf 1630343)) (node (lf 130304812884109) (lf 1116991671687872542) (lf 130304812884109) (lf 130304812884109)) (node (lf 999912930287337614) (lf 1022420480244023328) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 141303419347121) (lf 7010555464011580047382) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 927837190347636870) (lf 125353251864606) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 12148170899) (lf 8855355984270085161004) (lf 12148170899) (lf 12148170899)) (node (lf 16711885015) (lf 104460249071678) (lf 16711885015) (lf 16711885015)) (node (lf 2039929) (lf 882793493264105504) (lf 2039929) (lf 2039929))) (node (node (lf 6241361933) (lf 1117004866700378188) (lf 6241361933) (lf 6241361933)) (node (lf 1126004372998078634) (lf 9298239979323086733370) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 130307766132933) (lf 7305631306099873546252) (lf 130307766132933) (lf 130307766132933)) (node (lf 141304359002361) (lf 1153030368069730352) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 10847144904496058220550) (lf 12482723868) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5973286983) (lf 1080981565830021206) (lf 5973286983) (lf 5973286983)) (node (lf 1941707) (lf 8191075022739054264334) (lf 1941707) (lf 1941707)) (node (lf 3244337) (lf 1153043563685855302) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1187973) (lf 3252619) (lf 1187973) (lf 1187973)) (node (lf 91277957943850287122169870) (lf 16912449566) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1728707) (lf 1022408385884373028) (lf 1728707) (lf 1728707)) (node (lf 2007267) (lf 8117423158830949711894) (lf 2007267) (lf 2007267))) (node (node (lf 11879456909) (lf 1026915281966759980) (lf 11879456909) (lf 11879456909)) (node (lf 134702591025317) (lf 131953073193006) (lf 134702591025317) (lf 134702591025317)) (node (lf 1567303803656044572) (lf 124809065988176) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 136905641238745) (lf 8560289137286418513952) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 52229017165847) (lf 1144031962022789206) (lf 52229017165847) (lf 52229017165847)) (node (lf 103916332548268) (lf 138552827412566) (lf 103916332548268) (lf 103916332548268)) (node (lf 131407277777063) (lf 8191147079233580695564) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260681) (lf 8191327247407931654200) (lf 3260681) (lf 3260681))) (node (node (lf 7046832169) (lf 112156226453532) (lf 7046832169) (lf 7046832169)) (node (lf 6107537483) (lf 9372063007504822370404) (lf 6107537483) (lf 6107537483)) (node (lf 8389501029) (lf 8191147080333092323342) (lf 8389501029) (lf 8389501029)) (lf 3227973))) (node (node (node (lf 11476770955) (lf 3408255) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959783715651750) (lf 1144027563506122782) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 134155184308420) (lf 1022425978204897318) (lf 134155184308420) (lf 134155184308420)) (node (lf 8121131109) (lf 8560280124589605617686) (lf 8121131109) (lf 8121131109))) (node (node (lf 963853893275631750) (lf 918833288956182580) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12819259543) (lf 12080332852) (lf 12819259543) (lf 12819259543)) (node (lf 14967038159) (lf 140754334482524) (lf 14967038159) (lf 14967038159)) (node (lf 2089211) (lf 8560280132286187012132) (lf 2089211) (lf 2089211))) (node (node (lf 10625473221738958618640) (lf 1080990363332509798) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 13356277955) (lf 138554572243056) (lf 13356277955) (lf 13356277955)) (node (lf 66527500738601) (lf 1153030365653811212) (lf 66527500738601) (lf 66527500738601)) (node (lf 3277077) (lf 1153030368875036732) (lf 3277077) (lf 3277077))) (node (node (lf 11745468587) (lf 1117010363385823260) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114947140) (lf 140752723214348) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298240007367613317292) (lf 8191246159524894654478) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3260753))))) (node (node (node (node (node (lf 548871) (lf 3473751) (lf 548871) (lf 548871)) (node (lf 12550791339) (lf 138546787336220) (lf 12550791339) (lf 12550791339)) (node (lf 121509793849485) (lf 1130491476929937422) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584210991) (lf 140747018469390) (lf 7584210991) (lf 7584210991))) (node (node (lf 24740957921293) (lf 2013495303) (lf 24740957921293) (lf 24740957921293)) (node (lf 1450033) (lf 1135024762163740702) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 140754334040102) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980582645) (lf 6493992592248802672672) (lf 16980582645) (lf 16980582645))) (node (node (lf 5972893719) (lf 1035926879268028468) (lf 5972893719) (lf 5972893719)) (node (lf 16577257623) (lf 139650057355316) (lf 16577257623) (lf 16577257623)) (node (lf 14967087321) (lf 5534662810227242549260) (lf 14967087321) (lf 14967087321)) (node (lf 14020088513050675216444) (lf 8560081975002093977638) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1335331) (lf 1144050653720461432) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 8855365009061525962828) (lf 1613893) (lf 1613893)) (node (lf 108807751488355205353373736) (lf 8191327223218675843084) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3227927) (lf 8191345264005464424508) (lf 3227927) (lf 3227927)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95119232770189) (lf 11543085086) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364581849158054887438) (lf 1022408384944848918) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16040714415) (lf 8117288050842128351254) (lf 16040714415) (lf 16040714415))) (node (node (lf 81604190059559036492267526) (lf 139646903238684) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 797232803100295312) (lf 98967589650476) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 9076798002144061571222) (lf 124806918438968) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986798679) (lf 7010609512704666730528) (lf 7986798679) (lf 7986798679))) (node (node (lf 6107389983) (lf 16912523388) (lf 6107389983) (lf 6107389983)) (node (lf 16711622825) (lf 126456320278586) (lf 16711622825) (lf 16711622825)) (node (lf 827491) (lf 7969669056758351577100) (lf 827491) (lf 827491)) (node (lf 141304358953199) (lf 7969840213335401267248) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 99517413531813) (lf 837764092583575580) (lf 99517413531813) (lf 99517413531813)) (node (lf 118211393151171) (lf 9298122896727891165262) (lf 118211393151171) (lf 118211393151171)) (node (lf 893027) (lf 8559964868217642598414) (lf 893027) (lf 893027)) (node (lf 3211559) (lf 140750642348100) (lf 3211559) (lf 3211559)))) (node (node (node (lf 204817) (lf 3506539) (lf 204817) (lf 204817)) (node (lf 8707709974640019669132) (lf 1116994970222805022) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843434569) (lf 1130512368859136032) (lf 62127843434569) (lf 62127843434569)) (node (lf 1153054011731837104) (lf 1153018271696814102) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 5435957263) (lf 136348502523934) (lf 5435957263) (lf 5435957263)) (node (lf 12550824083) (lf 1144008871808548908) (lf 12550824083) (lf 12550824083)) (node (lf 16711885001) (lf 1022435875822960708) (lf 16711885001) (lf 16711885001)) (node (lf 13872496543862660726840) (lf 1153030366995988512) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 33537319477261) (lf 1026933973664432206) (lf 33537319477261) (lf 33537319477261)) (node (lf 33539064438813) (lf 138552156323916) (lf 33539064438813) (lf 33539064438813)) (node (lf 9003074085041039229124) (lf 8560009903114404757516) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 141304224751857) (lf 1153040263674527792) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 15503581351) (lf 13825064988) (lf 15503581351) (lf 15503581351)) (node (lf 5973352521) (lf 9298239994716249522262) (lf 5973352521) (lf 5973352521)) (node (lf 1958059) (lf 7305649321597894688782) (lf 1958059) (lf 1958059)) (node (lf 3309881) (lf 140752253059152) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1384593) (lf 3187075) (lf 1384593) (lf 1384593)) (node (lf 97318524477583) (lf 1035940071326973982) (lf 97318524477583) (lf 97318524477583)) (node (lf 14564352197) (lf 1022424878559035428) (lf 14564352197) (lf 14564352197)) (node (lf 2023635) (lf 8191237156723686408214) (lf 2023635) (lf 2023635))) (node (node (lf 115460667523219) (lf 1116987274514333740) (lf 115460667523219) (lf 115460667523219)) (node (lf 1098981675520925860) (lf 7896134300734210031662) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 52232909938767) (lf 17181728848) (lf 52232909938767) (lf 52232909938767)) (node (lf 136904835801273) (lf 8117360116132747804708) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 4228112407) (lf 136348368306266) (lf 4228112407) (lf 4228112407)) (node (lf 1564735) (lf 16643981402) (lf 1564735) (lf 1564735)) (node (lf 9076870068535266394310) (lf 1153022669072302092) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244301) (lf 1153049060304551992) (lf 3244301) (lf 3244301))) (node (node (lf 15637749927) (lf 963883575726948380) (lf 15637749927) (lf 15637749927)) (node (lf 13893198019) (lf 1022407284762116108) (lf 13893198019) (lf 13893198019)) (node (lf 7315497005) (lf 8191183109130111352846) (lf 7315497005) (lf 7315497005)) (lf 3260743)))) (node (node (node (node (lf 1138821) (lf 3227993) (lf 1138821) (lf 1138821)) (node (lf 6862972516324592599178) (lf 1117018059967332380) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1062970472097464516) (lf 1022425976594284558) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8523735119) (lf 1153042460416114702) (lf 8523735119) (lf 8523735119))) (node (node (lf 9887797121271134814221) (lf 98964972404764) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 11215841098488869093392) (lf 136347495645214) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311441748119) (lf 1022424879364341808) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980549861) (lf 8560036935707285307424) (lf 16980549861) (lf 16980549861))) (node (node (lf 3825475609) (lf 12483338298) (lf 3825475609) (lf 3825475609)) (node (lf 1107986675349635222) (lf 8855464075059188760628) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 14967054497) (lf 639588118269378572) (lf 14967054497) (lf 14967054497)) (node (lf 141304224522429) (lf 1153024869840420902) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12013838499) (lf 102258473943068) (lf 12013838499) (lf 12013838499)) (node (lf 1459221259950293061) (lf 1144026463994593356) (lf 1459221259950293061) (lf 1459221259950293061)) (node (lf 136905372803303) (lf 1153042460281896972) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162395) (lf 1153049060572987452) (lf 3162395) (lf 3162395)))) (node (node (node (lf 122887) (lf 3424613) (lf 122887) (lf 122887)) (node (lf 130304007577765) (lf 927837185984806942) (lf 130304007577765) (lf 130304007577765)) (node (lf 113813078204559) (lf 1130525562327777302) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577312605488510992432) (lf 6789140491931134230550) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 113809185431691) (lf 1105950) (lf 113809185431691) (lf 113809185431691)) (node (lf 1080961229026295952) (lf 837764094731173932) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1549287205854838808) (lf 140752723574840) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 2040055) (lf 8191201133424225517600) (lf 2040055) (lf 2040055))) (node (node (lf 2214830093) (lf 963882479369502796) (lf 2214830093) (lf 2214830093)) (node (lf 4228358203) (lf 927843783860142138) (lf 4228358203) (lf 4228358203)) (node (lf 1859779) (lf 1153003977374351372) (lf 1859779) (lf 1859779)) (node (lf 140204310257855) (lf 1153024870511509552) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 8412490009117514285188) (lf 1080958476085461020) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486430125394151096454) (lf 1117005965339344974) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909387) (lf 6789122473134578204686) (lf 909387) (lf 909387)) (node (lf 3326247) (lf 972886377069412422) (lf 3326247) (lf 3326247)))) (node (node (node (lf 598041) (lf 3441009) (lf 598041) (lf 598041)) (node (lf 34637904994347) (lf 13825064990) (lf 34637904994347) (lf 34637904994347)) (node (lf 12396576851988690042896) (lf 1022438072430329888) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 958547) (lf 8560117995003019984918) (lf 958547) (lf 958547))) (node (node (lf 3288604689) (lf 810742499852582956) (lf 3288604689) (lf 3288604689)) (node (lf 3825639461) (lf 9297996778346138517550) (lf 3825639461) (lf 3825639461)) (node (lf 6376104027) (lf 140754334285892) (lf 6376104027) (lf 6376104027)) (node (lf 141303956299961) (lf 140748226428960) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 51131384569869) (lf 117656670388310) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570810925) (lf 126457662455886) (lf 68723570810925) (lf 68723570810925)) (node (lf 9003074083391570215076) (lf 7010510422517748121612) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 1157564759124410608) (lf 1153043562209460272) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 3288670247) (lf 15435874332) (lf 3288670247) (lf 3288670247)) (node (lf 14564270279) (lf 1035953265466703962) (lf 14564270279) (lf 14564270279)) (node (lf 1663147) (lf 7305658328797149446158) (lf 1663147) (lf 1663147)) (node (lf 3440955) (lf 8191345279398627213400) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1646761) (lf 3416479) (lf 1646761) (lf 1646761)) (node (lf 131403519221903) (lf 1144026463994478622) (lf 131403519221903) (lf 131403519221903)) (node (lf 16443449541) (lf 1022435873675477028) (lf 16443449541) (lf 16443449541)) (node (lf 2056371) (lf 990874387568263190) (lf 2056371) (lf 2056371))) (node (node (lf 151736094523416) (lf 918829990421299246) (lf 151736094523416) (lf 151736094523416)) (node (lf 12819308711) (lf 1026916379263713326) (lf 12819308711) (lf 12819308711)) (node (lf 52232909873183) (lf 1044959922616074328) (lf 52232909873183) (lf 52232909873183)) (node (lf 9187586568371679461560) (lf 8117396144929766834212) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 6375858207) (lf 1035953267547095140) (lf 6375858207) (lf 6375858207)) (node (lf 69823216607263) (lf 131956697071716) (lf 69823216607263) (lf 69823216607263)) (node (lf 62129454243941) (lf 1153024868095590412) (lf 62129454243941) (lf 62129454243941)) (node (lf 3211535) (lf 7969849227131725791292) (lf 3211535) (lf 3211535))) (node (node (lf 12416589993) (lf 1080977167783411740) (lf 12416589993) (lf 12416589993)) (node (lf 51132458688581) (lf 1022424876948422668) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175177901) (lf 7231979438893234110478) (lf 16175177901) (lf 16175177901)) (lf 3408207)))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 1138823) (lf 1138823)) (node (lf 33538393350157) (lf 1117019159478976540) (lf 33538393350157) (lf 33538393350157)) (node (lf 8707854107422429315212) (lf 1130524462279262222) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114734831) (lf 6125039690877872898070) (lf 17114734831) (lf 17114734831))) (node (node (lf 774698310208405636) (lf 1089564) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11216124826914795094032) (lf 1080990361923141662) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 119311441649815) (lf 1022438073504071728) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443547829) (lf 8117360113933724549152) (lf 16443547829) (lf 16443547829))) (node (node (lf 12416393367) (lf 1089626) (lf 12416393367) (lf 12416393367)) (node (lf 66524279119913) (lf 9150666023434607001652) (lf 66524279119913) (lf 66524279119913)) (node (lf 17248788641) (lf 5903633720499123699724) (lf 17248788641) (lf 17248788641)) (node (lf 9445872513900345000124) (lf 7231952435987167510576) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 55528357437477) (lf 117653515780124) (lf 55528357437477) (lf 55528357437477)) (node (lf 15369576645) (lf 8855473095452583051340) (lf 15369576645) (lf 15369576645)) (node (lf 136905372803241) (lf 6124994650483552600078) (lf 136905372803241) (lf 136905372803241)) (node (lf 3211553) (lf 8191327250706466537534) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1171591) (lf 3424615) (lf 1171591) (lf 1171591)) (node (lf 103915460010125) (lf 1135002771930857502) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405532684431) (lf 1022408385615937568) (lf 131405532684431) (lf 131405532684431)) (node (lf 141303419363505) (lf 8191102048734865047574) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 927820697673220230) (lf 117656804573214) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1482931) (lf 125355869110316) (lf 1482931) (lf 1482931)) (node (lf 1777879) (lf 1044959920737026108) (lf 1777879) (lf 1777879)) (node (lf 16577781975) (lf 8191210140623480274976) (lf 16577781975) (lf 16577781975))) (node (node (lf 499741) (lf 1035940073407561804) (lf 499741) (lf 499741)) (node (lf 9224227824150620029098) (lf 1135009369000984634) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 107598678076773038304280644) (lf 6936696424625011425292) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 9445881521099733975230) (lf 8560172052492199690288) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1368103) (lf 1135002771930857500) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 9371981930616901648462) (lf 1646665) (lf 1646665)) (node (lf 1958125) (lf 720654011073822734) (lf 1958125) (lf 1958125)) (node (lf 3522861) (lf 8117540278809540624454) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1187975) (lf 3391859) (lf 1187975) (lf 1187975)) (node (lf 34637904994319) (lf 15435874334) (lf 34637904994319) (lf 34637904994319)) (node (lf 1728595) (lf 1044959918857977888) (lf 1728595) (lf 1728595)) (node (lf 111830139851395718072385586) (lf 7969840199041750106134) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805715087) (lf 927836090164428844) (lf 10805715087) (lf 10805715087)) (node (lf 101716973740197) (lf 11677679662) (lf 101716973740197) (lf 101716973740197)) (node (lf 51133398229021) (lf 1044959921408114758) (lf 51133398229021) (lf 51133398229021)) (node (lf 141303956283625) (lf 8191345248612301635616) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 6375612447) (lf 1080981567239487574) (lf 6375612447) (lf 6375612447)) (node (lf 139100906021045) (lf 14362034262) (lf 139100906021045) (lf 139100906021045)) (node (lf 108203214782563847118798886) (lf 7231916387398939181068) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178761) (lf 1153024871048380472) (lf 3178761) (lf 3178761))) (node (node (lf 3825541157) (lf 17046683676) (lf 3825541157) (lf 3825541157)) (node (lf 15638143177) (lf 1144052852273938522) (lf 15638143177) (lf 15638143177)) (node (lf 8389533805) (lf 1153012773601722382) (lf 8389533805) (lf 8389533805)) (node (lf 3547567) (lf 1153049062720471132) (lf 3547567) (lf 3547567)))) (node (node (node (lf 106507) (lf 3539325) (lf 106507) (lf 106507)) (node (lf 131403384938639) (lf 1080977167783411742) (lf 131403384938639) (lf 131403384938639)) (node (lf 134155184308434) (lf 140754334023716) (lf 134155184308434) (lf 134155184308434)) (node (lf 9224480056518695862450) (lf 8191327228716233981974) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10256777031044749778950) (lf 1116988374025961518) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 16577405095) (lf 102266661453876) (lf 16577405095) (lf 16577405095)) (node (lf 69825364418591) (lf 1130525567025397852) (lf 69825364418591) (lf 69825364418591)) (node (lf 1007707) (lf 1153024869706203172) (lf 1007707) (lf 1007707))) (node (node (lf 52231030431759) (lf 1117018059967332359) (lf 52231030431759) (lf 52231030431759)) (node (lf 17114325167) (lf 131956831289446) (lf 17114325167) (lf 17114325167)) (node (lf 66528037642341) (lf 882782498147827724) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178773) (lf 1153029269363392572) (lf 3178773) (lf 3178773))) (node (node (lf 3154485291) (lf 117653784674332) (lf 3154485291) (lf 3154485291)) (node (lf 44535388872717) (lf 1022438071088152588) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484301) (lf 8191210130727875624974) (lf 16980484301) (lf 16980484301)) (lf 3178833)))) (node (node (node (node (lf 1597579) (lf 3178845) (lf 1597579) (lf 1597579)) (node (lf 97318390292645) (lf 1135043453861691420) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535523106831) (lf 140754333843470) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911055) (lf 7010483406417541988374) (lf 16040911055) (lf 16040911055))) (node (node (lf 918828891648401540) (lf 8926216220) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 132503030849705) (lf 1144050653250650142) (lf 132503030849705) (lf 132503030849705)) (node (lf 135804653068439) (lf 140754334122032) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121147495) (lf 828750297735561248) (lf 8121147495) (lf 8121147495))) (node (node (lf 14564139161) (lf 16107217008) (lf 14564139161) (lf 14564139161)) (node (lf 1405189058262794264) (lf 113262180548666) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1153043565163249824) (lf 7010438364923710062604) (lf 1153043565163249824) (lf 1153043565163249824)) (node (lf 14093884496544902529086) (lf 1153022671488221232) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10773348927599370633253) (lf 131948911771676) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 56630687948871) (lf 8412679181188222074958) (lf 56630687948871) (lf 56630687948871)) (node (lf 9150634525732254580904) (lf 7305586271203111387150) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3227941) (lf 891820483728162884) (lf 3227941) (lf 3227941)))) (node (node (node (lf 139271) (lf 3309929) (lf 139271) (lf 139271)) (node (lf 6936768500368374268044) (lf 12482723870) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1071970524325265550) (lf 1022421579755667488) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 141303419314353) (lf 7231916392896497319958) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1187857) (lf 125353386082334) (lf 1187857) (lf 1187857)) (node (lf 1532083) (lf 9150503889449974857772) (lf 1532083) (lf 1532083)) (node (lf 136903762043033) (lf 1130525565012131902) (lf 136903762043033) (lf 136903762043033)) (node (lf 66527500640313) (lf 8560172043696106668064) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6241624093) (lf 1135019265209892940) (lf 6241624093) (lf 6241624093)) (node (lf 1548349) (lf 117661435084876) (lf 1548349) (lf 1548349)) (node (lf 130307766132901) (lf 720652911562194956) (lf 130307766132901) (lf 130307766132901)) (node (lf 17249067261) (lf 990888681219424304) (lf 17249067261) (lf 17249067261))) (node (node (lf 10847144907794660253702) (lf 1080966172666970140) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7047028807) (lf 1117010363385856086) (lf 7047028807) (lf 7047028807)) (node (lf 1941675) (lf 8560009904213916385294) (lf 1941675) (lf 1941675)) (node (lf 3309873) (lf 1153049061244076102) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1253509) (lf 3375481) (lf 1253509) (lf 1253509)) (node (lf 97318524510375) (lf 17046683678) (lf 97318524510375) (lf 97318524510375)) (node (lf 1728659) (lf 1022413883442593828) (lf 1728659) (lf 1728659)) (node (lf 2007251) (lf 8191210135125922136086) (lf 2007251) (lf 2007251))) (node (node (lf 11879587985) (lf 1035922481221517356) (lf 11879587985) (lf 11879587985)) (node (lf 846777897163571364) (lf 136351119769646) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1810637) (lf 124809334456400) (lf 1810637) (lf 1810637)) (node (lf 136905641238713) (lf 1153043561135718432) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 34636831121423) (lf 1144031962157006934) (lf 34636831121423) (lf 34636831121423)) (node (lf 1135011022429913260) (lf 139652339056726) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 135805324288199) (lf 1153018271025725452) (lf 135805324288199) (lf 135805324288199)) (node (lf 3293449) (lf 8191345261806441168952) (lf 3293449) (lf 3293449))) (node (node (lf 7046897705) (lf 1026932871938015260) (lf 7046897705) (lf 7046897705)) (node (lf 6107553867) (lf 9298240003512342544486) (lf 6107553867) (lf 6107553867)) (node (lf 7315693645) (lf 8560081961807954444302) (lf 7315693645) (lf 7315693645)) (lf 3260741))) (node (node (node (lf 13624254603) (lf 3441023) (lf 13624254603) (lf 13624254603)) (node (lf 8781442908838841073806) (lf 117653784674334) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1761367) (lf 91266109538342) (lf 1761367) (lf 1761367)) (node (lf 8121131061) (lf 1153042460952985622) (lf 8121131061) (lf 8121131061))) (node (node (lf 1253401) (lf 963869285229969460) (lf 1253401) (lf 1253401)) (node (lf 12013854871) (lf 125356405981236) (lf 12013854871) (lf 12013854871)) (node (lf 17114587351) (lf 1044959923018727518) (lf 17114587351) (lf 17114587351)) (node (lf 2056379) (lf 1153043561404153892) (lf 2056379) (lf 2056379))) (node (node (lf 10625473221738958618640) (lf 1080990361923141639) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 13624713411) (lf 138555109113976) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642313) (lf 990868890010124300) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293461) (lf 999902477678149692) (lf 3293461) (lf 3293461))) (node (node (lf 11611234467) (lf 1135024762163740700) (lf 11611234467) (lf 11611234467)) (node (lf 100344827885064449117683724) (lf 140754333827084) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1957999) (lf 1153030365788028942) (lf 1957999) (lf 1957999)) (lf 3293521))))) (node (node (node (node (node (lf 286731) (lf 3490135) (lf 286731) (lf 286731)) (node (lf 11745452171) (lf 139646433181724) (lf 11745452171) (lf 11745452171)) (node (lf 121509793800333) (lf 1022407284896333838) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735143) (lf 8191327224318187470862) (lf 8523735143) (lf 8523735143))) (node (node (lf 42334217805837) (lf 94566925828124) (lf 42334217805837) (lf 42334217805837)) (node (lf 62125695688749) (lf 1144031961552699422) (lf 62125695688749) (lf 62125695688749)) (node (lf 103367511432038939215151174) (lf 1022418282294476848) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712114405) (lf 8560027928508030550048) (lf 16712114405) (lf 16712114405))) (node (node (lf 270361) (lf 1080962875541815348) (lf 270361) (lf 270361)) (node (lf 855785096216887446) (lf 927840485325258804) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 17248805085) (lf 5903597691702104670220) (lf 17248805085) (lf 17248805085)) (node (lf 14020088513050138345532) (lf 1153018272770555942) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 2617548835) (lf 1144052852743716988) (lf 2617548835) (lf 2617548835)) (node (lf 1459208065542299714) (lf 9298086866831360507980) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 132506789404901) (lf 1153040261258608652) (lf 132506789404901) (lf 132506789404901)) (node (lf 3277079) (lf 8560280145480326545468) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1155205) (lf 3514795) (lf 1155205) (lf 1155205)) (node (lf 103915460059277) (lf 94564040146974) (lf 103915460059277) (lf 103915460059277)) (node (lf 100949364644900102929465358) (lf 1022424877619511318) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1974385) (lf 8191075027137100775446) (lf 1974385) (lf 1974385))) (node (node (lf 81605370651179753903570950) (lf 94566925828126) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1080961229026328744) (lf 8412526040109193527340) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 9076770979996205891734) (lf 1022435875017654328) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114800375) (lf 846764696245076000) (lf 17114800375) (lf 17114800375))) (node (node (lf 1270064574955225098) (lf 16912539772) (lf 1270064574955225098) (lf 1270064574955225098)) (node (lf 16711622809) (lf 136351925076026) (lf 16711622809) (lf 16711622809)) (node (lf 843875) (lf 8117243009348296425484) (lf 843875) (lf 843875)) (node (lf 141304358953151) (lf 8117414165925346115632) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 125905692598437) (lf 11543085084) (lf 125905692598437) (lf 125905692598437)) (node (lf 127007486173379) (lf 9371909873022863589454) (lf 127007486173379) (lf 127007486173379)) (node (lf 1007725) (lf 1153003977508569102) (lf 1007725) (lf 1007725)) (node (lf 3227943) (lf 8191327254005001420868) (lf 3227943) (lf 3227943)))) (node (node (node (lf 335889) (lf 3285391) (lf 335889) (lf 335889)) (node (lf 8707709976289488437388) (lf 1135009369000722462) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62127843418185) (lf 124805307826208) (lf 62127843418185) (lf 62127843418185)) (node (lf 1153054011731804336) (lf 6936804516513626652694) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 2214731789) (lf 139646903238686) (lf 2214731789) (lf 2214731789)) (node (lf 1482805) (lf 98967723868206) (lf 1482805) (lf 1482805)) (node (lf 16711884953) (lf 1022439174357893188) (lf 16711884953) (lf 16711884953)) (node (lf 13872496542763149099064) (lf 990879885126402080) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 4093878285) (lf 1035941172919189582) (lf 4093878285) (lf 4093878285)) (node (lf 68723570860077) (lf 139651667968076) (lf 68723570860077) (lf 68723570860077)) (node (lf 9003074085041039229092) (lf 1153009474932572172) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 17249050873) (lf 8191345257408394657840) (lf 17249050873) (lf 17249050873))) (node (node (lf 8486285992611741450374) (lf 14362001436) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047094345) (lf 9372026971011221946454) (lf 7047094345) (lf 7047094345)) (node (lf 1859787) (lf 8560027918612425900046) (lf 1859787) (lf 1859787)) (node (lf 3326265) (lf 1044957166320730192) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1646737) (lf 3219847) (lf 1646737) (lf 1646737)) (node (lf 131403519221927) (lf 1080976068271767582) (lf 131403519221927) (lf 131403519221927)) (node (lf 14832787653) (lf 1022425978070679588) (lf 14832787653) (lf 14832787653)) (node (lf 2023603) (lf 1153029266813255702) (lf 2023603) (lf 2023603))) (node (node (lf 151736094523416) (lf 1144008871808172039) (lf 151736094523416) (lf 151736094523416)) (node (lf 12819308723) (lf 927837186790375470) (lf 12819308723) (lf 12819308723)) (node (lf 69825364451415) (lf 17181925456) (lf 69825364451415) (lf 69825364451415)) (node (lf 9445854497302812360920) (lf 8560081973902582349860) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 6375596055) (lf 138547391594586) (lf 6375596055) (lf 6375596055)) (node (lf 34638576082975) (lf 16912449626) (lf 34638576082975) (lf 34638576082975)) (node (lf 9076870068535266394278) (lf 7010609501709550452748) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260685) (lf 7231979464182001549372) (lf 3260685) (lf 3260685))) (node (node (lf 11879653541) (lf 113255738097692) (lf 11879653541) (lf 11879653541)) (node (lf 13893197963) (lf 1022408384273760268) (lf 13893197963) (lf 13893197963)) (node (lf 16175177957) (lf 1153022669206519822) (lf 16175177957) (lf 16175177957)) (lf 3293511)))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 1135032458745249820) (lf 1417261) (lf 1417261)) (node (lf 990904631520952460) (lf 78071970005006) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8523735087) (lf 8560289127390813863950) (lf 8523735087) (lf 8523735087))) (node (node (lf 95117487743115) (lf 98959536390151) (lf 95117487743115) (lf 95117487743115)) (node (lf 11216124826914795126824) (lf 138546787336222) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 122610110881991) (lf 1022425978875985968) (lf 122610110881991) (lf 122610110881991)) (node (lf 2072821) (lf 1153012774809681952) (lf 2072821) (lf 2072821))) (node (node (lf 5972959257) (lf 13691297868) (lf 5972959257) (lf 5972959257)) (node (lf 1107989974287171734) (lf 9150611980239078457396) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 17248805025) (lf 8117206980551277395980) (lf 17248805025) (lf 17248805025)) (node (lf 139104127525053) (lf 8191246172719034187814) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 11476983971) (lf 245788) (lf 11476983971) (lf 11476983971)) (node (lf 13758931139) (lf 8486529206778466173004) (lf 13758931139) (lf 13758931139)) (node (lf 136905372803301) (lf 1153043559793541132) (lf 136905372803301) (lf 136905372803301)) (node (lf 3195163) (lf 1153030369009254462) (lf 3195163) (lf 3195163)))) (node (node (node (lf 188423) (lf 3457381) (lf 188423) (lf 188423)) (node (lf 103915728511117) (lf 95663551791134) (lf 103915728511117) (lf 103915728511117)) (node (lf 122609439694991) (lf 1044959918186889238) (lf 122609439694991) (lf 122609439694991)) (node (lf 13577312605488510795824) (lf 6936714444521079078934) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 113811198713999) (lf 113258623778846) (lf 113811198713999) (lf 113811198713999)) (node (lf 1080961228892078224) (lf 112161729380396) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 12691900403601495359512) (lf 140754334187576) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 17114783975) (lf 8560136014899087638560) (lf 17114783975) (lf 17114783975))) (node (node (lf 4093911069) (lf 112159112249420) (lf 4093911069) (lf 4093911069)) (node (lf 94905178124558541550665770) (lf 8855364999165921312826) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1859747) (lf 6125039685380314759180) (lf 1859747) (lf 1859747)) (node (lf 140203773386943) (lf 1153025970023153712) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8412526037914533249156) (lf 1135001672419213340) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466154191170060422) (lf 1135020364117262414) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811051) (lf 6936696425724523053070) (lf 811051) (lf 811051)) (node (lf 3375405) (lf 999907975236288582) (lf 3375405) (lf 3375405)))) (node (node (node (lf 598057) (lf 3457393) (lf 598057) (lf 598057)) (node (lf 26941189349391) (lf 14362001438) (lf 26941189349391) (lf 26941189349391)) (node (lf 12396716465226540220432) (lf 1130524463487221792) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 974931) (lf 1153022669743390742) (lf 974931) (lf 974931))) (node (node (lf 5436088337) (lf 11543814188) (lf 5436088337) (lf 5436088337)) (node (lf 7852204085) (lf 112161863598126) (lf 7852204085) (lf 7852204085)) (node (lf 104576584825608357357961290) (lf 124807857963078) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 136905775456473) (lf 8117540257918819696672) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 2214846487) (lf 117656804606038) (lf 2214846487) (lf 2214846487)) (node (lf 68723570810909) (lf 131955220676686) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892455) (lf 1153012773467504652) (lf 1892455) (lf 1892455)) (node (lf 3416479) (lf 1153049059767681072) (lf 3416479) (lf 3416479))) (node (node (lf 3825541159) (lf 16107044892) (lf 3825541159) (lf 3825541159)) (node (lf 15638012103) (lf 1080990361923141722) (lf 15638012103) (lf 15638012103)) (node (lf 9224444023323630321834) (lf 747675608838094862) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3473723) (lf 1153042465382170712) (lf 3473723) (lf 3473723)))) (node (node (node (lf 7379454317793767374980) (lf 3441021) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 96218744414351) (lf 963883575726948382) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443482309) (lf 1022438072698765348) (lf 16443482309) (lf 16443482309)) (node (lf 1859795) (lf 999881586957221910) (lf 1859795) (lf 1859795))) (node (node (lf 1237015) (lf 95666437832750) (lf 1237015) (lf 1237015)) (node (lf 12819308695) (lf 1080959575597465646) (lf 12819308695) (lf 12819308695)) (node (lf 69825364451359) (lf 140752723837016) (lf 69825364451359) (lf 69825364451359)) (node (lf 2056315) (lf 8560118002699601379364) (lf 2056315) (lf 2056315))) (node (node (lf 34636696838159) (lf 1080989263820882020) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819325103) (lf 136354743648356) (lf 12819325103) (lf 12819325103)) (node (lf 66527500755045) (lf 7231979437793722482700) (lf 66527500755045) (lf 66527500755045)) (node (lf 3244303) (lf 8191210156016643063868) (lf 3244303) (lf 3244303))) (node (node (lf 15637815465) (lf 1117005965339246620) (lf 15637815465) (lf 15637815465)) (node (lf 42336231399437) (lf 1022425976460066828) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980484325) (lf 7305766415188206534670) (lf 16980484325) (lf 16980484325)) (lf 3440975)))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 1204359) (lf 1204359)) (node (lf 90673421238059478307651620) (lf 1135033558256893980) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1062970472097415308) (lf 1130525561790906382) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175194319) (lf 6493974572352735019030) (lf 16175194319) (lf 16175194319))) (node (node (lf 918813498284261508) (lf 229383) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318524526761) (lf 1135033558256893982) (lf 97318524526761) (lf 97318524526761)) (node (lf 122609976631447) (lf 1022439173015715888) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007221) (lf 8191147090228696973344) (lf 2007221) (lf 2007221))) (node (node (lf 14563877015) (lf 737287) (lf 14563877015) (lf 14563877015)) (node (lf 1405154423310975000) (lf 9298239976024551850036) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 17248755873) (lf 6124994649384040972300) (lf 17248755873) (lf 17248755873)) (node (lf 9335178535360133824700) (lf 828759093828583472) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 55528894341157) (lf 6040043548) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369609413) (lf 9150621000632472748108) (lf 15369609413) (lf 15369609413)) (node (lf 9150666052579048063176) (lf 6789077437138304417806) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3244321) (lf 8191345265104976052286) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1237127) (lf 3457383) (lf 1237127) (lf 1237127)) (node (lf 130304812884133) (lf 12080021534) (lf 130304812884133) (lf 130304812884133)) (node (lf 131406606491791) (lf 1022413883174158368) (lf 131406606491791) (lf 131406606491791)) (node (lf 141303419347177) (lf 6789194535126662774806) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7600842263877932630150) (lf 8926216222) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12550840499) (lf 138550008840236) (lf 12550840499) (lf 12550840499)) (node (lf 16711885015) (lf 140754334220348) (lf 16711885015) (lf 16711885015)) (node (lf 2023655) (lf 1153025968949411872) (lf 2023655) (lf 2023655))) (node (node (lf 761885) (lf 1080976069681348684) (lf 761885) (lf 761885)) (node (lf 1126004373065261234) (lf 1144016568389943354) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 107598678076773038304280612) (lf 7010483400919983849484) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 9445881521099197104318) (lf 1153029268558086192) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10846892702916925472774) (lf 12080021532) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 4899528773) (lf 9372062995410194464846) (lf 4899528773) (lf 4899528773)) (node (lf 1941731) (lf 7969714093854136991758) (lf 1941731) (lf 1941731)) (node (lf 3457327) (lf 8191327255104513048646) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1253511) (lf 3424627) (lf 1253511) (lf 1253511)) (node (lf 34637770711055) (lf 16107044894) (lf 34637770711055) (lf 34637770711055)) (node (lf 6107619411) (lf 140752723378208) (lf 6107619411) (lf 6107619411)) (node (lf 2023669) (lf 8191201127926667378710) (lf 2023669) (lf 2023669))) (node (node (lf 11879456911) (lf 963864887183458348) (lf 11879456911) (lf 11879456911)) (node (lf 103915996995749) (lf 125356003328046) (lf 103915996995749) (lf 103915996995749)) (node (lf 68725718605853) (lf 140752723689542) (lf 68725718605853) (lf 68725718605853)) (node (lf 141303956283609) (lf 8560280130087163756576) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 18144022421519) (lf 1117010364258517078) (lf 18144022421519) (lf 18144022421519)) (node (lf 139100906021037) (lf 131955757547606) (lf 139100906021037) (lf 139100906021037)) (node (lf 108203214782563297027211302) (lf 792710505600253964) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211529) (lf 990893079265935416) (lf 3211529) (lf 3211529))) (node (node (lf 7046766629) (lf 927853678659469340) (lf 7046766629) (lf 7046766629)) (node (lf 1663051) (lf 9150621013826612281444) (lf 1663051) (lf 1663051)) (node (lf 7584194637) (lf 6936768483318561112078) (lf 7584194637) (lf 7584194637)) (node (lf 3178821) (lf 1153049062854688862) (lf 3178821) (lf 3178821)))) (node (node (node (lf 122891) (lf 3359103) (lf 122891) (lf 122891)) (node (lf 131404458745999) (lf 1117005965339246622) (lf 131404458745999) (lf 131404458745999)) (node (lf 134154915823812) (lf 1022413883576811558) (lf 134154915823812) (lf 134154915823812)) (node (lf 2007157) (lf 1153040261929697302) (lf 2007157) (lf 2007157))) (node (node (lf 14429659287) (lf 1144009971790233646) (lf 14429659287) (lf 14429659287)) (node (lf 16577405079) (lf 8855274923874838855732) (lf 16577405079) (lf 16577405079)) (node (lf 69825364353055) (lf 1044959922884509788) (lf 69825364353055) (lf 69825364353055)) (node (lf 1007675) (lf 882795692287361060) (lf 1007675) (lf 1007675))) (node (node (lf 86441664369572614550765582) (lf 1144039658604183652) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 139650796044462) (lf 136354877866086) (lf 139650796044462) (lf 139650796044462)) (node (lf 62129454227529) (lf 8560172032700990390284) (lf 62129454227529) (lf 62129454227529)) (node (lf 3195157) (lf 7969885255928744820796) (lf 3195157) (lf 3195157))) (node (node (lf 3959791659) (lf 1035945568885194780) (lf 3959791659) (lf 3959791659)) (node (lf 51132727140365) (lf 1022439170599796748) (lf 51132727140365) (lf 51132727140365)) (node (lf 16980484269) (lf 1153025967741452302) (lf 16980484269) (lf 16980484269)) (lf 3211601)))) (node (node (node (node (lf 1335443) (lf 3244381) (lf 1335443) (lf 1335443)) (node (lf 103915728511147) (lf 1144050653250650140) (lf 103915728511147) (lf 103915728511147)) (node (lf 52232238784527) (lf 1022405086409916438) (lf 52232238784527) (lf 52232238784527)) (node (lf 16040911023) (lf 7231844335302459260950) (lf 16040911023) (lf 16040911023))) (node (node (lf 1171471) (lf 125353251864604) (lf 1171471) (lf 1171471)) (node (lf 132503030849681) (lf 1144052852273938462) (lf 132503030849681) (lf 132503030849681)) (node (lf 135804116066455) (lf 1022424879901212728) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147479) (lf 7969822190140798730272) (lf 8121147479) (lf 8121147479))) (node (node (lf 3959676957) (lf 16107044871) (lf 3959676957) (lf 3959676957)) (node (lf 11511308765289616048152) (lf 117660227125306) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 140752388325536) (lf 7231799293808627335180) (lf 140752388325536) (lf 140752388325536)) (node (lf 14093884496544902398014) (lf 7231970450385677025328) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 99517413499043) (lf 136347495153692) (lf 99517413499043) (lf 99517413499043)) (node (lf 98530627489893313900199942) (lf 8486466157483194499150) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9150666052579047833768) (lf 675618014800035854) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3260709) (lf 8560181070686570725444) (lf 3260709) (lf 3260709)))) (node (node (node (lf 204807) (lf 3342697) (lf 204807) (lf 204807)) (node (lf 8707709976289488486564) (lf 927843783054671902) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1071978770998050958) (lf 1130507970812559392) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1153054011731837160) (lf 792716003158392854) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1140973581) (lf 126452763508766) (lf 1140973581) (lf 1140973581)) (node (lf 1466531) (lf 9371864818334892130348) (lf 1466531) (lf 1466531)) (node (lf 1777865) (lf 140754334236734) (lf 1777865) (lf 1777865)) (node (lf 13872496543863466164312) (lf 891800692518862880) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2214830093) (lf 1144026464464650316) (lf 2214830093) (lf 2214830093)) (node (lf 33539064504365) (lf 13690945612) (lf 33539064504365) (lf 33539064504365)) (node (lf 134705812644005) (lf 7969714092754625363980) (lf 134705812644005) (lf 134705812644005)) (node (lf 141304358969585) (lf 999895880608383024) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 15503532199) (lf 1135009369000722460) (lf 15503532199) (lf 15503532199)) (node (lf 5436416069) (lf 1135024762163773526) (lf 5436416069) (lf 5436416069)) (node (lf 1958115) (lf 1153009475066789902) (lf 1958115) (lf 1958115)) (node (lf 3211577) (lf 999917870841004112) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1384581) (lf 3408249) (lf 1384581) (lf 1384581)) (node (lf 105015240155307) (lf 927853678659469342) (lf 105015240155307) (lf 105015240155307)) (node (lf 14430134467) (lf 1022418281489170468) (lf 14430134467) (lf 14430134467)) (node (lf 2007219) (lf 8560145016600784257046) (lf 2007219) (lf 2007219))) (node (node (lf 792721505079378060) (lf 1035922479140667399) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 1098981675520925874) (lf 138550143057966) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 2072797) (lf 138003473989712) (lf 2072797) (lf 2072797)) (node (lf 141303956185305) (lf 1153049058693939232) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 52229017165839) (lf 125353251864666) (lf 52229017165839) (lf 52229017165839)) (node (lf 138551150198964) (lf 15301640282) (lf 138551150198964) (lf 138551150198964)) (node (lf 128108608413863) (lf 828739302619283468) (lf 128108608413863) (lf 128108608413863)) (node (lf 3326217) (lf 8560280143281303289912) (lf 3326217) (lf 3326217))) (node (node (lf 11342766245) (lf 1117004865827602460) (lf 11342766245) (lf 11342766245)) (node (lf 13893214411) (lf 9372081032898448162936) (lf 13893214411) (lf 13893214411)) (node (lf 7315693613) (lf 1153018271159943182) (lf 7315693613) (lf 7315693613)) (lf 3342661))) (node (node (node (lf 11476787339) (lf 3473791) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715651726) (lf 1035945568885194782) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52232775721031) (lf 124805710479398) (lf 52232775721031) (lf 52232775721031)) (node (lf 8389566565) (lf 8560289131788860375062) (lf 8389566565) (lf 8389566565))) (node (node (lf 204823) (lf 98964972716084) (lf 204823) (lf 204823)) (node (lf 12819161239) (lf 131953475846196) (lf 12819161239) (lf 12819161239)) (node (lf 17114587343) (lf 140752723886174) (lf 17114587343) (lf 17114587343)) (node (lf 2072701) (lf 6789194543922755797030) (lf 2072701) (lf 2072701))) (node (node (lf 1297054836638023696) (lf 1135033558861054054) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 13624729795) (lf 139654620758136) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642281) (lf 999876089399083020) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326229) (lf 140750105477180) (lf 3326229) (lf 3326229))) (node (node (lf 12550774955) (lf 1144031961552699420) (lf 12550774955) (lf 12550774955)) (node (lf 100344827939109294114947084) (lf 1022399588314824718) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584211047) (lf 990869989521752078) (lf 7584211047) (lf 7584211047)) (lf 3342673))))))
set_option maxRecDepth 524288 in
private def p28907 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e02878c4cb00dd43868618818990b046464249418b82172c01a803b087a438437290f121e6250242ac86d10aa1952879cce719b2107460e49418cd600dc01d8661094e2504678848319b143c601b8c30a1df43bc5558343154943be1a3834d15e943b6193806ea1d7439c874c0e91017202c3bbc8670eed43268648180a1cf0f0425950e5a19e1d5a871c7970301438601c80370cc219b418649278b82249c32250398f821eea3b1d0390ec5437e1b48ade90af1a0c43188570ca9437642d880ca1b71e4c86cc8650ed54326406885b0f2d318663090c9177d318627384f1175d249e4bb847b1682198432c84c10dd60c9c2ca86610cb21bac1918c61124e01ba630c5310dfa0a8c0d98b290dfa0d7455b8b03067e065c63050d78fee433e4338762a18f046c642c0dd00dd11ee2e0847b0b1e18fa5a0c5c11647164c31f447b88f632dc5a086fd16452d065b88349139511ee23d86610cb2130437549798f361d5a23dc9770b2611ec37e8b41218e32744bc832306ba0a8c1148c7503963214193901aa18f07340e98c8518ea0b641724b418b822d04322504180a241044074b418dfa431c23d897712f21b946788ce70b26172c35d8bfd1682433c26e8412a1a7434c3ac50d5901a434e42d87f8a1a30a8c03750cf81960f141cc837b19b200cc085875b80a21d6c423880f09652d065fe8ce70b96104466683f5168125e667385cb0056009c2088ccd17fa0fd449849778b8218fa3cec85b0f3919a64bb897900dd11ee33485c10dfa19642c7847b0c82151c114835ca19b047403750cb896e1292864c4eb1749431e117836088f719a4330868b0b1e1ba416c854688e711cc32e847aa0f31bec3119078a18b1bec357861b0e65412637c90489007218c40147f3904e1fca3e8c7d50fa1430e42888368e3b0ea42b2465190ee1f24379871d0ca20cba860d00110d142fe316828504f5414e2939052a17b1a84303871aa177071413e50b9873a154a85bc1ed065142d61ef840ca1670f4c037478d90ca1e32858c799215f410402850ad8f2e1f0642d87c0a15707ac2cf47c5904a1f12854c4570911425625a9094a14f157c2ce50a58bd618fa851c7530e354286300871aa13f1864322509d908616ca84dc6150e6141361ce8dfa90d71ac4398474f8e9e21aa40bc4430c5d1d4e26b86f510ee21ec3a9874f10d2205c82685a90e0d417637a83db0bc2417284cc2050b9d0dce37e820506e6188c39c86670675425e1cb840ca12b116425250938cbe19cc23a481590f22052390c6f30e4142463068720a11f185439b4fe98dfa3fa2846c68f08e90aae22d845d00490a9e1558065054d422e37e83710b31422637e83710e71421e25a84a2a10b17b41b144a98d720c42251c4a90cca128a841c6170b9d42061f383e5004941fe379870120ae41f637986a10c0e1c722abc5270aad41ee295861d07521ad42b4505f87be417a83cc3730e6541de1ba8732a0eb14ac29781c690831d4c42085b2903716cc434887910811d463a8881aa0e7130c03750718bc2134c7ffc4eb0de6193438088690ea6205443b8ff48c9b13ac1ee860d0de6192c326871b1ffe133a837c86d102d0f861f183e100493ffe7ff8816a0db0d5c2fb823ea0d7415443e50698a5a14bc01250678d4613c438d506590e21fae42887eaa0c718b4830c86b10da212a82fc5f9203d417643d874f102e21dc3a9886909a61c0432684cea09714ac825505b8c024166379871ca09716ec8255057a08a21da82ac8631069414e1ce8556a0a3036c156504f8b6620644288842a09b1bd426b84cf0c9a1c122d8c5ab0b6218bc1278426a0971a4c2a3471b8de61c6a824c4df0d1e1c42823c815208b21e443447b790a21eda821c0bb0172006403180fa8f870c7402887c32083211c3ad503f858219d4071830aa07b0dec1d6455b8072156c13381c685cb00a40ef8189035d0b7616e865f05c90256013822f012940ee3bb903990ce1e5281bc2b7066940d635c80faa067186404e80950bd601f410385cea0630ad41854fdb8d6e3f6a817c52b0ac2173a816c189035940ae34b82dea05300ec1bf83df0755409601c81fb03fa071a75ed0251d7a0efc7654eb99d720ee41db8eba9d733afc1df8eb8a04f10ac1bf83aaa04b0f1c1e18ebaa043408481183af06f61032811c3cb081940862158fd8a03f1bf40ff85cea03b18741ef85cea02b07ec80a4e8d839a076c7464e8583b6075c742501b8072078c037501983b20c5a80bc1190305405630f827ca02700ec1e7806ea0233b7c3148ecca01f08bc157500d8a561bec3578674a01708d48025009a00a025c2fc823ea00f03640c15005804e02523cdc8670f35400e004800100a20e7c3aa87e190ca1f823e6c0db012d16962d285ab0caa0cbc42b88630f99400643c87c89fff1d3c43d4fe78a4a1a0c2ef8fe69ffb0adc1714ffb8a5215127fcc78510b61dba7fbc6b90ce93fd6379860d07ba1c6c32784ce9fe70af433a4ff18a520e5c2a64fef8d02178c1a687029fdb1bf415e83348f9721ec43687ca9fd70acc1974fe9857a081419a4fe7832e14e27f2c3d30b3d168e3798815102e1d4c3a7886910f61c042d1871a9fc71dac43287f49fc319e42f087029fbf21e443b4fdd8d1e1c5a7edc52b0c3e07142b44fd986fe0eca2ccc6b30e71165e2cb806d0b31) (ReplayFast.packedGroup 6 0x41b60ff906ca0cf183483350378dfa40da813c03b204d40b60ef902c838f00e40e343af80760eba1d9c03b07650eb601d83ac875700ec1d543b180760ec27ecc03b1fb11cd637d87348e671bec39947378df61cda398c6fb0e611ce637d87388b331bec2cc41ad805206b219dc6fd06751c5637c87148137009c04d4097804e025a0c8c52f03210e0e2968382816f00d405b40bb806a02ea2b4c52b0ad103ee01b80fa817300d405c40b3806a02ca05ac035016902660138098813b009c04e45478a52151a2a5c5290a95159e29585668acb14ac2b241ab805206aa0d9c029036506be01481ae836300a40d8439980560e6219bc6fd066d0ce637e83389fdf1bc47f745498a5215222a6c5290a991c5e37c87168e271be438947118df21c42886c6f1221915162f385449b8317b46e05075807241d2896c0d122551f0e06887c2a2570ee42285129816601fc893c0810b9d449602880e70eee1d5a891c1511c252dee5bd8adf050e2ada890c3af0a5a0e0433a511f8266345288ec45f08c2009288dc5c9223543ae08590eaa237171c0419068a233181c2aa511786fe0eb288ac65b0cc61b9a889c08101690fb629581c507d94446343858f0dcd443e2ef8197042d443637a86f317a91c7635586170a56163438e5103a20600ec251510b8a5e17240d7824097b314942938bd8a2130a8c02950ed864e43b2883c6ab0d12441625b86eaa2071aac25184a507020eb2880c45908ed1dae344876aa1e3132487850ff822e045437550fd8d12119c33a50fb8c2e43e61ef843ea1db0c9403750d3828604fc6c450459c4a058c6dc4b238c2e2c8a7f5cfdf1051194633f81f906d21942745c4d11b89194630786f10ca13716015884290ef21e443b907c9adf19fc2ed87038de21c0a3e4c1ff0481004e00987c898631a9c60b401380263704492802b0a8a00a41638919119e0d340cb8c3121a51ece42887b29a5f3bd41668f549863004c10282c71b8211ec6e24843898211ca3e7c0270056105a009c0130f93333447c47b1826634c2382c6170881190637887048c1707e47f543f1826634ba1f6c58d0d522ff21ebc12b1d15004e01585450026246212cc1b5050a096219ac1331a8d004e3568925058e016c02f847b07ae0a94305801306ba00a4467834d032e3bd2009c05b00be0a942ed85250d020b1c15e83f11252233c1a6819711d6246c30781f50d42004c1b283350b8a19042b58537105220b443c886310621ec42aa8251042d004e2ed86f10025014e30b86448027246c35088eb0c1e017c0298011038e149402d800d016622a4009856b0a6e20a443c887707da1c8a009c91b00a6004c01480610c82185c48883ad014630c2305c58d0c2619021f8c371182d0fb6277891487af24942ed85250d5a1a043788027005611ec3058c17125223ac3079045121a0d0c0fc82b306d20cbc3e487cf10f2214443488430e1216cc26883d7082a243c1f883ed1add411615e81ff067525061b688a88ca31c0c82286508fe321443f8483789ce1c6a305c9410b1a246c4a0856b06ca24942ed85250d021bc4013802b11d6182c41b890d068607e415990ed065d20de475860b0ad60d942ed85250de2016c013800d00a600a40ff83710482091449480b3115218cc19e86a1112a43e4384887110d2214443c883710ee1bbc391839b09c613dc2208910a1f3009c01584d109b2105c48750f3825604cc69a50ed8f921f3c43c8851105221a442185350e1216cc26883ed07ae105448750e58d1225da869c35d1de9371615e836f066b0d8c19a4dc1804e00a414d81fb048133363458ccc99cf17143224cd98ce611da666c029056a0c8c1704cbf8396320a657d0e500a12506344894098eb0984134833a986337046e385511b89305e30a873297fb184c2b34b418c2e18fa4bcc4bb0dcd25de26086e69283130435686e68a8b14a42a24835906a218c3f74927857a0c222a2c6870b1e151232cc32306c511ee32c847a905f12dc2504659805619ac32c876a8f9b2144417476b898211da3acc6fb0dfa09a41bb46ef8c0e154a330c85b0eb20142228c45121a6014225eca2b06d228f223dc7cd0cb219845a089770b2a1704322847b124e250487b858d0ad614c4377866d0c4e339c62c8c170dca1dac03784bd022e333466c83b91a0230c40178caf021a339c06785c10c8a32fc107829b17fa06148768c7503aa0b340288979033143b6336866105ca0c32680c67f0bb6149417082df03260cf429b870319e320b4431886e997f1bf465f4ccd8cda1bf432c83af00462ff414d81ad05c232fe1ae90ef196d2ff63368661038e0c323b5ccaf021a339c06780db01ae0a7c5fe8c1d00e600b465f80a70ed621943c9817e997f1bec37e815d06ee32fa60bcce70cb2198487b8c59019e1aec67883c5021e11443fc880d90b6203425947cd8cb219845a089770b2a1704322894121ee163431386bb0832339c62c80cf182e1bac678810f0f9a0ec487980d721d91f366738cf1078a1064335866108fa12c4406885b0ff2114c3e690f3094e035c08a806e8f9b0fac1d6903d003a33341fa87cd17f9305e6738c17097a01bc06b8c1d21e6107c2478d00982f10641d890f301ae43c2131c263038d30060a88c170936053c60050f7a18e32143754c2198a6301424d8163184143d6404878190ca)) (q (ReplayFast.packedGroup 6 0x4926026804f03321e843be80e68093013402480072491493e2ae859ca49b0bdc1758674a4970bf433a52498112491e8f280e8a48b04cc07448238ee2208a921c7750f4606ea920c78101e548fe867876ca47b0b04012523b80e602a291cc7850edd48de3d581bc8ec3049c3c68760a46b01e406980b4a46719c4331830c8f9741643e5832ea463079c0d75063a0c61c02917d08123e548b60f481aca4571ab418450b3805642ca914c0792009460e2739182a44f1a5c1558476a44b33c429a522381860304749522180ee029a6d5c0cf018a36aa3c2c78501e1113e0e681bc8897112c024844ea43f1adc2b4521d878a338a3fec8250ff9486e06b82690eb221b290cc2690165485e88e84a4a42b19cc252521380f202ca908c3cb18e9483e416887ca41b061c0cc520b845606b2904c345136d481e903833f0682269a903caab069626ea902c26901ae0a92901c01d200948061a789a6a3fb1ab48fe51ff8bc61c1a8fec6fd056e1a2c19c85c90ce93fde37e82bd1fed47ee0ff8feca3c30af48f051f981b202728fbc0d5017147d63bb8782a3e718742e751f181a602728f7c1631b6147b615e830aa3d747345b151e98cf219028e7c2bd06e2473c8e851e7857a0dc419b51e58ece1dea8f1c063055947861b78205067510061ed8400a3b742bc8ed51dfa1ea12ba8eec69b0e3d476e40784aea3b31a1437351d78bee0d5c38951d5838a0c428e9c5e10e0d450e1919142a3a31acc1b88732a39f171419d51cd8242273a8ddc6970d5a46ea8e5c69b235d472634b8674a38f187435a83a90ac947161ea85a08d07065c3418536a3870db438f51c186da46f28dfc3430c1546f63078720a2870ad48a148518d66188c42851bb86461baa8dcc1fb048546de0fd827ea36b07ec2e749778d4e25da8d9c3dd0c2210a28d8d0810b9d46be38091ada0ae1c7a2d6c61d0b5946ae34a8ffaa3531a9c39a51a78d5215a28adc68122b545162f09144a34b06a42a351a3856e0cda8d0c1a90a99467e1a786810c8142c6858817aa33b19843b7519ba08e42728ccc5cd04852c5e1ee80a30c22109a57bcaf7162e0d0459d4af7869e0d2457b51978ad6151a8cac47508e61a4c1cc519388b211d28c8c38f08e1463e15b82dea31b08dc2e7518b8eee1d5a8c4c1a9230f17cc2a65185856e19d28c1c69b0cf2168a8c0c5db0cfe1c028bfc07f017545f60ff9036a2f708248bcc20b055545de03d9004a2eb046403745ad875210e22d4c6af0c361cc22d1c5a3099e16a42d6870120ae1c6a8b9c56b073615928b8c4ab0d7d45be82b8702a2db187c2b2516b86f60eaa8b4c14f0911459e30d86af079a0f542b251658c361abc2b4856522c707942d05161829e39828afc7d90711457683784cea2b70d3c3845159870e1f7c02851578bde1a3438851558cf614d28a9c8610d7e4546400885ca27f17bc89f514f8d121314375514d8e9e217a41cc1f10b35201e0f8859e8fe70f7422b88390fe6201c21481630915452e26f8474a2931ef43ae42958eba1ef414a514789ba148a8a2d0470e11450e34582dea28303cc3c08754a27f1a347fd513d89ba0e5c22c84b50d2611c284bc3df0be2137484b513b8be2425a89cc3df087144de31191358d4e1cc2899c6230e6d44c62f08700a25b17c434983971ff544ae2f79048a25319e488cc5e109a642748238700a2171fc440c50b98c4221aa2fac5f509c21c4284ec45709a641de1ed84cea0871884819c4ff0e6140860f7859aa01f0f7426750098bb61c227fac1ef0b3d340631087308fdf1fbc243c803090d321606b80b88877170c21d4c7586f60eba610c03322593006019912a90f31bc468045b18c2216c2436c0352251219e294910a90cb30046104863804e40ca2d3c027201116962d385a490c31a9485c485b8076408242cc4eb1fe9214e293911890a31bec83b484f8dfa31d2305c6f70c151bbe29386ee84c700e4131484783da3212418c037208520ae06d900e8a6b149429a45538a4e154a079c02f01e503d601780f481e300bc07840a5805a0292054c02d0151029e01680a6815700b405541b9806206e20ddc031037506de01881b6837b00c40de439f80660e7a1d0c03307411c7e379871e8aab149c2aa482790da20aa3afc8790ebd200643c88308ff721e440047dd908e1f723d4c8470f511e7e423879e8ecf211c3b34771908e1dc23f2c8470ff51f8e42387e48fb7216c3ed47a790b61e9a3c2c85b0f091de642d87788fab216c3f147b58faa1ed2403c827100d1e464138790908b214484e483f90a2213a416c86310c12086431882c8fa71f4c41047df8fa61f7a41ec7d3107d204e3e988128fff1f4c3ff47e98fa61fa2412c82510791ef641287bc8f5720943d547a1904a1e823ecc8670fb11e3e433878e8f4721943d1465590b219523afc8530ca916ce42285b280a31d7c028475d8eba01423abc75700a11d563aa8050a1231bcc848432f8dee0cba380c6f10e011c2637887088e0f1bc43834fe18de23f82391c6f30e45133e37a84ce8a6f149429b45398a4a14e288bc03b222d444e01a9112a21317b48844c318df630c260bc6fb182d2ff62958bfca25f17ac02947cf8bd61f3a23dc6f908f5423e37d908ea1371bec84d486b8df621aa81ac0372069156e0f0855a812b036c04a4fdd8df23f7281ec03b2079) (ReplayFast.packedGroup 6 0x48ca8efc7dd0f0d30a6019802f1851282e294852b142615bc50551a58a5214bc0f581ae904b20943ae48918a5614b424783ae911b2234448806e91172224445806ea29f16fc31f514998e60b3465550a78a5214ac50cca0d143215b450a4df98a5614a42cb8b7713a22dbc5bc856d1207240c62a4bf5828604fc5fa417f8cc205fa6ead149051937260f481ae983b30e41668c3292eb1074610490b8cde196c23a4903828633da433c06501ba0364433483d8d1a1c5a407c6010d3641623e3c69523491b4e1e790a68ac70ca435d8561a3be03ca17ec02f05fa369a257d041095909fe2da85bd04fd127e3f1880e85fb00cc0188dfd1baa25d42af85610ac6242c17e86e70da61ba217ecc1b183a00c46ea80331bfa25d42b1890b0abe127c25787c71c120bf40df925b1ff6152c2f992e68f8f12bc29880311baa0bcc6f380331bfa25d42af8e130a9e00fc02180410d7a160441e87c7063912be24f80311baa0bcc6f380331bfa25d42af8e1305ca372448184af1c11240e0188dd5093e0b946e48c1b183a00cc6fe89750ac6157c70982fd1205242e0198dfd006237544ba855f1c26158c24f8c1d1836197c34982f305ca379c6e4890b1c12240e92d89031bf125d624f80311baa00cc6fe8037183a306c18282fd05e6379c4ba84950932441c704869305ca453c6e4890b1c2525d66f380311baa00cc6fe92111bf225d4344869305ca37248a78e13120714cc1668902a29f07949254975806637f49088de70062375460e912100da0f341e7914f1c1225d417292e725d717cc7fd49759c2637e46e4854b12e9492e1e7859c92171a24257c6bd059a242a24fc0311baa00cc6fe8c1d18361a5c9258697006237540198dfd183a306c24f84af022a045c9758de71c12157c35e8e12895f1a5c0188dd5183a306c17f830505e640fc07d449f9246127c34b82c7006237540198dfd007e307435d80eb0efe204c97680331bfa00fc021847d092a12bc704449f8062375424f80331bfa0f3c70983cd1c120b1c01f804300821af418d87c7102612ca977c2cd1b91429e0f290a692eb1af42998974a5db00dc18282fd05e61ba42af9120893f0bcc6f344998932127c33a524b8932127c925417f8f2e05fa975c06b075e0e04182924aa5d3157c2b186e6a5cf06240d552e58d1e17d2971c0db20094b860d782e503d6159a96fc54d03d63fea96ec5f90489217e33d885ea5b71b3436c8674a5b317ac06c8412a5af07c4942c11925094b560f481b2a5a70adc37e91c8a3af1a148eb52d188ee101c23a51c988b24722967c6ad0615451684e84d3228919268b7871a8c8f19242da864690c3149c43052cd8c2a4742965c11301f5411e3809047201d4536380914d0d7d422631084ff211140ce310874120654b263598ff2a58f154c35f839b095612828a9c6030a4e15c48a952c58c421662961c80110d14b06438883f0c550ea61d486b5094120de3518836a1c7198487152bf8d5a3fca95ec5f304854aee2ba86bea5731a2495bc4591fed4076295901ca56b0e1429a4ff38dfa3fca959c87d105a1afa7f8c6931fe14ac630a874323a1209e4138536a55f079c15247b981920a3404490cf0f71454635f91510aa54ab626f8716a55717a482452a98b0e184c31f486b8c2a21aa3d7c8410f5d19564228654a54f13fc2d452a58cca116c37392a387a60e628d0c749209145e62c486ec95db0e7483384f110fe1fc42114ae38df61acc92a4ac983ee0cba563c56b22592a8e339929322f20ce2550c5d5154219fc551870095432a84563834915952b1e2ea87071547135c56a4aa18baa2a8419e87070e06134426b84d9158d2a862ea8aa109a2135c26c8aa30e062b1e33c8aed15c60e5c4218af09547136426b8351069e2b2456b8acf0d2a0e5c2f891a115452a862ea87070e02467c1a886770c962b1c55085d50c0207fc81b836520b221fc41f92a30ad618b41428ad7035217cc11f52a3a54606a456b52a3a51a2b5a42fc5750a69209e413885ea5431994376529f8d020d0c381529d872e11e28d2c5f323494a6e36d86cf0ce94a6612b81b6a3e70b340cc5029875e0eac81491f28da71b9436982f30acd4a5e07180e10ce949ae03c80d3200a025c91a80b307be1894935529581aa060a8d3c5b50b86104220bc59b234e1682207c4170b76103a205c40b080a173a949c2c304120ce2948c0e7062e1f143be528f876e0de40749269070d06e62a881b8a51b17cc2a347e9818e041c076877b0ece42bc000808a8f5b15440dc83a10fd21eb2945c0cb0ea9124e2ae8493075d4a262de85cd08254a1e09f80e8a50b1b841945283825603a2864c04f0096011c86484aca4b30f4c2f59258a503179c2ce527f8a221912220c379070d10ee21d8440a4fb00cc0178e6aa4f7186c39c5279870e49de3ef8768a3c701a48f152758d661cd2939c3cf076149c631090f8a4df195c3328474a4db16d42e18412a4d717e48da52698fbe1dfa933c6291fad49963d181b6a4c71b942cf50638baa418a930c6b70c3e07142b3525f8b76173411f430f83aa00bc08190ae860f0c3c3338306a4bb07c41ea86e50b411eae085848301e501160c38045008e1eac3e287a10376066e18d856f0335496e232846d0ce9496629d8398a4af03a48fa80f4a4ab0ad433a52538a7e06ba928c5410b41))) (q (q (ReplayFast.packedGroup 6 0x1ddc07f91df01d614c416381aea3bf0de43d591df07154e4e095930ca71f046c99142d585aa4e3c9c8c2bb20554e3e00b800f003e006415582d51e26077479581d51dc607240d792530a824d6423b538d8a82167288ec13f26ca354a411c11d26a90b566458c8905aa3b8c0e58f0105ea0b0400c801f001e005c01081d71e56208c2af9387223a19d436e86930da5208e9ac8f21104638e4027804b1e4a120c505ca0b01e54e2609992f685ab208c71c804b00420b5435b82f50d723c040e88f2b26b23c949c38f21090603cc3c187770fb24e249c5c2c701d54e2602781c9003e06bc29885411e3e0de41c55387879e0eba16ac2c10392007c6448c8b08ba0b5433a8693035d4e1621980b4a70704cc6a980d926eb101c04b503ba702354a411c1c91912322c81d8f1305e60bdc78081d103963cac4118ee2a07740ec6448c8b039e07540ee8f011dc63cac1829374a7030fac9bec0d9012d4dd69899296a0774dd4070902a82f7039c81d817aa6eb4df479593750392322464582f30d6e3c0441181cb1dc54dfe06c9004a6eb4dd4795937d83a207749bccf0105e63c4a9bac2c7009e012c0e480191912322c9bc92970d2a1a2c9ba859ca6f702d46eb537981c24dde32b82f705bd4dd603383cf07a63c847918f1f01d61dec3ee844126e70fac1fa9371812e354a411c0e3003e4a5c16a925289f3031420f84cd014e208c27c536f81960fd404553538a1e3cb297bc07501151fde083815b25ed1406358850126411f563fc87f70faa433c9a983b9073d4bf607f92fd01e14db694b80faa6d70bec181867498631cfc6185369879a0eaa9acd3591e52142c79653678f2a06029b2cc891916055c9add26b1bad4d669ad93591d22055479180cf02564bd29b1c07901a6025a9b0c0cf1e454d7e17882e70ce94d760f59012a6b74d640838e90919313340b5813b132d231e46488c700dd1cde3108736a6b3145c7965357890a495a9aac1f106514d4e004808aa6a3003c00b806e85b7003400a806e85ab0b6c16a8674a69f0ee420d844ca69b00bc07f8caca6970df41cc534990aa20cc2ab53478d561aa41d7534580660de48ac534385aa06ba9a0c1f10b394cfe1bd921107564cf630e8566a507041c941533b80f601f42e752f1a5e2060299cc54107314b9e0ef92e6a66f1074053533584a60292999c16324414cc6085932f878a32b2996c231054d4cae26f93298d1e1c52993c993132e13ac4d1532581a64012991c02701b201ba990c6210e7142e628090b8a63f179c5a0426d885a10d42e7426184c209b42e7531d826e4a3a98dc48301e94c6616680e6a62f01a4035855f0b3d4c561e7855f222d49461e99250a62714fc1725311822e124407d530f8f8a0c5a986c101029e21da985c1372613042c983c0e91017202c2565305892e038c07d530388660eaa980c1c7003602ca97fc459096e1a2423b525781fe059c09b9256a5fb47d407452f980fe098405b52f782864bd60be92f1a07603a2956c3cb086645aa918c077014948ae11f824501b6025a909c0d7055a09a4132922aa3430304608514f8c52311a87ac3231b91429e337865b070a11da6fcc2cb0212039a65fc0ff01e12dae5b58cc9077e338a5d9cbb3197e31ca66ec2d12419334631e8596995b42bc3bd80e8992b034c909487790ee05ea641c029004e091263bc0c718b701d40444c218a5214bc91844e189c20e625f5c11324652ece0eb81d118b52dae1e383c319852c5606380cf17e12c3e3bb80e69207035c13482ac9123050409f8bea90cf005402a8096859f17dc167865b25591e6603c80b68e1b1c3464c81cd19051c360ed81d118ed1b8e1e68890859f14ac2968359059e219c587811d25ee1c3437187490e7a142c97a8b77065207240f681e30f3212d41d74799962a171c2df843916d600cc5d98c551206338c64c8107019a106c1dc90af13e6279c3cc84ef02f92ece97d8c210256311c3148bb298a31e1c07a4c21986e050c64a4bb3883614ac5d98c3518ee041c6104b6b96d6310a5d9c41b0aa22eca58acc5119e62c5467e4ca982563102637d2fb1a052fd6032806306512dde035806d06512dae6688cd5162b050c97d417f819a05fa589c57116d5219e16783590bee04644338182859f196c2fb82cf161e145c2898710961f17dc58790489623044c0c1486780b6219a587c70d12152c3607a8a0ba1ea12b2167c5f723420b3c61c8a0b19592bfe2b68b76941714a4295870d0e8e32a42cb8cab0286429c5058a098ae215d450442cf86b217dc97c82cf161a2c3c58892f125ee1c345fa8235045e050c6378c95059a33743148afe962316fc3a4863e961f4be45878749229d2c3e2fb90490e1a1d1c6fc4b0d859e0d64294852b18ae1c343a38749189a4bec0a48be1046a08bc60e8c37161a2c4c587856d16292c36294852b188e18a4586856f16214bee97890a6a29304b48a442cfa5f2340c97c83590e1a1d2439e82cea293031c03a814f01121d8e3b1817c99ef078418648778f261e0407842cf99ee315433186710a5214ac0a189b7059e452416682e5139627344ea89cf0ba614dc184882906ca21da97cc5290a564bdc3a387490b2d4bde2fb9048a5eb14a429581f10b3a01ac1944dc98a5214bc6e4514f8bee453a979c019012d4bc62958a0b25db15c44e6524b85ca) (ReplayFast.packedGroup 6 0x91c33087f9091e3ca49818f231bae054474885091e4e05246a993810899123e0508f252716123a123c44101423c949c58021048e3ca4247c48101e51106010802f010a3cac0508f2507924e2c16a8017001e1e1c3c590af102602f403782471e52120479183c9019e3a4425881190d7a3c4a123d3031e4603146eb42259c724e2c07840a1a716021479582d5044a3a441238f21079a3c8c06783c708824a3c09f8e391aa600bc9b280a0888302147958f23078e089474880cf048e3c841e6938b05aa008422083ab0832169c6eb802d02a246749104441819e12542478e3908823ca22d3ce91019e0b542198f2902aa22148584441805e056c8584247848e3c8a1c4c6d70d964a5a123c03305aa021479583bd2716089474880cf048e018c08b8e3907123c7c656814308d23c9a1c4c033010a3cac1de82d52716033c3ab87d900320de49b984410711091e01980851e560ef416a938b044a3a4406787570fb242bc3bd8019003e091c9a883d11e3e0de49b983890a6214cc77181af058e04ac073444180660b540428f2b077a4e2c06790af0ef61d543c0801f0a6214cc77181af058e4e6c073424780ce091a18dc12b029e05f2123c03305aa021479583bd2716089474880cf048e38e49478cac848f00cc16a80851e560ef49c582251d22033c3aa878105aa03c488e934c844b08942868f28844b091c79082251c7200bc0428f2b1e460f1c08d938b05aa3224645848508360c6c1e88f1f06f20e7c3f0875525160c7e062935b1aa50c6e20d8485005e0b5400b800f264601bc6a980bd01aa4a2c8018dd721b205c499b4247844a38e401780851e563c8c1e3811b27160b5400b800f079a4c8c0378d53017a03549458dd721b201cc2868f2902e2107c05342258236005c00782251e420f34991806f1aa603546eb85130a1a3c9c4648f28844b02147958f23078e046c9c582d5002e003c01982251e3e0f44947806f017a32b2112c033078e0b541128d53026601d40658caf26dd089600c9381263a144c793419d87ea49e49b74085802e1eac042810702163a440ce8f24810b4e54112808505aa03a43ba877b0f461f7418d83eb048e3c7c1e08441071a0e1c790853100160f3c369859d1e02153c0dd431b810a0c6c3d592f305aa169a123c0e90efe204c18d82d5002e3c8c99883c5018a02f40678dd7095a42cc748847d022638e424084831e524ab479042258d7602141128ee305aa03a43be87c5048e3c943728f13059a0c7a123c08501d21dfc40986bb048e12ca2d3c0bd0b4d1eae6a9931b010a0c6c16a93950b4f4cc4791431b805e4e1471c419d87aa4e3a042d1df251e38e40428e91027e354c9b293591e4a4d8412380ff005e0b54050d0af0f0e03c2042d1df251e38e41128ee30b4e354c0a48f27010a4d4405085131e49028679180bd01fe00bc16a83c5215e1dec07582c7059a3c4c9428f2c810b08948ef928f1c72169c6a980ff005e3b8c16a811b02323c9478982cd01d61dec3be879f0f8a02140cc819d241a002c2988f0101423c8436986bb063502861dd80a0810b0b5404290af048f0f14791423d847a16f412345a781fe3b8c16a8019002e4c8c06c9005023604642d3820f1e4a3c4c16680eb0eea1dec3c0879f241a3c04812855f0f563c82947c017025604cc7488d5302264c8a8efc067076a0f3c1ea83d31e423c8c7928f1f02161f5a3efc419083a4dea3ebc2d50032322464581331aa649ac04b8dd707d64a3a112c2d50032005c6448c8b044a38e43eb87df1d22044c9c591df026604dc6a98f2726460364935809727060f3c6eb83eb1e463c7c790928f818a4d128efc2251c724e2c9c287df1d22044c3eb82d50032003c8ef8cad1e3e02f48098f211e464a3c06583eb26e14e2e0859394a70b008401980311e423c0407c924f879e157c1d751df844a38e43ef8e9102261f5c16a80171912322c92790b31e4202f40198cac8fbf3c8c3ef87d7019e04ac08382d5003232b497a8033005a05547908dd7270a3ca23efc2251c7204ac08387d705aa008403380bd195a4bd4019802d02aa3c846eb8f2909364c0a3ebcc8919164e2c790924f0fae3c7a112cc891916477c790924f1e3e08943ebc3bf1e4508966458c8923be3c849278f1f079e007c9cb8531273206ac3ef853d0a620f3c07f802f05aa00640108c8919164e741c687d70fb21e043ab939f044a025c81493a188fa03ca9cfd31b1aa54e7600c83eb012e4e723efc0ff005e0b5400b80bd0eaa014465687810fbe0e349cf939b1d214e7e0319323273b354c1fa8f22a73704fc6a9936501e14e669cb853f0a62322c64491df1e42493c78f80ff005e0b5400c800f058e0aec0d480eb05be1dec3ee90af071a02f41f59013013204646a980c71d214e5e8ef8f2101fe00bc07782d5003e06bc16382bb01d61dec857939705be19740725397801e02f4809811926c23a42913c019002e003c00f9226a49f0f3c00c8017001e007c2a082ab035e0aec34b902b0cea1b44927531b81963c8a050c483005e0b5400c87750ef61f843c090af073e4c6c05e841901424dea8efd1df27170eec1db8f2527163c7a8efd1df272b4d64792538b87aa006400b800f003e32246458541055606bc15d925b25361adc2ce51df81fe007c3d587830eee477c78f8541271606ba8efc7ab0f06)) (q (ReplayFast.packedGroup 6 0x6e28f9c1d523e5498e0f89262a4130cfc9045201869a48024bbc74112ed0abe06d82aea30b07ac8c24f2583d63c92929c1eb24a549960f49342a4a307ac928524987a64ce242fc5d310bd31de0968c7690c3182443052438bce4aa291dc0bf2475482e0f3920aa44703149114dab81a236aa429c6a110a503d607f80f48ddf1a84377426383c2098a415c1ed10554476069911c8beb1d1c2fa52418e924aaa91cc079264948de06b92f885fb00b417e479981a61e628c4c6af24f545ae34a91888b730f2c8b5447b8b7211ea81ec3cb207940b6014902ca42f055c0ad8de4a41b0dc47f64d538576354a8dcc29b23712c5e2768b168fa31f4443a864096131a9c58451df8d661cca866c1ed21990abe0f3822b055d46ae0f785a0a33b0f1406887548a971a4c2a5518587a64e32893c0cb07ea0e3493b808ca23b01e491a86250165127e23f911d093e12b288ec47f08360e7a875c06d00ce0ab2858c1ab235606b281dc6870a8d409630b82ac9fe3081c13a91269fc7185c3218f2b8b7610fa793c4bb09453c962a081ae9e47042c09b80e89e4317b4321448f8222123a78fc7db0cc200141c34f139fc61132024c04924913c063bd80ea9dc745942cb4dd78b6a171411f4d5385720092645c0230359322630b83df0bd6173a5e0c5e107b6134c1fd4b098e7e426a41ec6fd2309202e15c82bb2101098613087e781ae21b23f0c3d907f517d634285f48fbf197433286ea85030a045438a7b09ca2a42140c281174e13b45e0428189e613a45d842798502171413c47d78a4e17fc42047d58b1249823d6c4fd09fe29ba3d0c5ef10791c5e2de87168ec713cc0518da31c0e120c6fd431f863e10323aec1a103211b4e43887cd0a71110633c86488743381c7df841d1f6d0c7e2fc9005081d0b5607f80e88143126c07d4017a69e106c3ea400ba72a028400580171e4211fc794938b00660b5418f8cad26c24d4c748431f825604dc2208e90802f002c010831f002e01b423e83af037e005c0368021001611f41d786b711090c7e010801700da002c23e83af0a9e4e2c16a81e503d607c47808ee31e26061c166924301d5002e9c580170142002c79581eb03e24d647718f131e4a0b3440580ea8017002c78f831f26b23c94050938b260d0c7e00b8065003204dc0998f2726ea354a005c31f1c7203e49ac831f1c720e142b5800b1e42038c00b806d00420e8436988850cae11da369d3591e4a005c0f181df1e263b8c16e86bd059a2c221d0c021002e01b40058f21063e38e46448c8b268e066e34492968143008418f8e3901c603840508f228017002c1dd939480174e2c00b80650032002c09581371d223c9c9c18f1f0fae3c8a005d38b002e1b4c78081df1dc6078c789931900ca00643ae82d527161dec3be87c50f3e1dd43f080170da63c040f18f1303be3b8c16681e51e560e841cf800b03351b4e3b18f132716005c3d081eb1dc60b3407580170f4207ac77181870da6375c03280190166092416a92650ee91e863698dd7002e019400c80b50166092420c82d51e5615441d092370fcd1d8e3698dd70032005c03280b3049202d420c82d503d207c47718f2b030e1eb2369c01700ca0064369875d8fbe3c8a369c0332716005c03282d500323fc41d085511e5607ac0f88ee31e261b4c857875d0ef61e8498c8763200704cc6a94ff180664e2c16a87e10eaa1b4e0628f22863f1b4c18f48c98582039218fc31f272922161d5933d075d1b5e1fb81490d9701cc36b431f863e120479484831e42008400b806d08fa0eac9818dd708321b2c3ecc163247248823d5c5970f1717c47f846d7817e022a18fcf23063e1b4e0829394863f00bc00b82d50da60c7c07990af0f060f1c3bb8f2b03d607c436b4763859a483410790048daf3c4c77182cd01d51b4e3c380f28ac3061c0db44938ec6022a123c3cd00dd089603b933681430ed41e383b91e563c846448c8b077e0f1478f8f2508da124c33a4017802e3c8a042c169266d005e3698247044a021479580a11e4a0f249c582d50032007c6448c8b002e4a3c099813700ce354c793937d24d64dd41f58dd71e3e00b42b04017844a1b4c0898247010a3cac0508f2507924e2c16a8019002e003c65680e9006600b400080050ef63c846eb87670fba035403783cb1e3e4dbc81d83868da7091c11280851e56028479283c927160b54748812b0da63c7c8758cad0d7a00c49bc46d382560f2416a8cad25ea00cc01681551e42375c794849b2559091e6448c8b048e3c8a247c6bd096508960428f2b01423c941e4938b05aa38e40178225195a123c24084831e523c84365cf23019603146a98dd70b4f10cc91a448f81d249043ba42259c72028479282251e42120c79180851e560284792938b07920b5424742259c720064112806707963c8c78f9373063e0284792802f010a3cac1e4938b05aa007c2b0d0af0eae1dec3ec80eb071a0b1c2988533035e3b8a247c02f1912322c12384ae863f3224645824781960c7a112ce39005e021479580a11e4a0f249c58019002e003c00f822508fa123c74882470d72485a247c2d526c212ba123c22508fa38e412384418a123c9a123c0851e56028479283c92716005c0a48d532646046478986bd0ac1089671c802f010a3cac0508f2507924e2c16a801900420eac20c8441044a) (ReplayFast.packedGroup 6 0x50ee1ee943aa89f1304a26c6890dd520962c786468b0720942c1544b8c4210e2a24c60109ea1a8c38d5447887251161e683aea8871aac3765441a3ca0b52a1fc397081d50f670881571d0150ee306915ca8731a8c85054378d5a1bb2a1ac4d7284150ce2729118a8631d2c888542f8d361c6aa16c18f0619432e22c90caa85710fc1f29386a853483c41b542780e60292812c0d70fce409405c52318d0a1c4286dc3d1005600d406b90cc8637055c060831b21b648c27eec3571fb9509604d820b067118d631a933a893f0eec24f54238c2e4292439c75110e5508622b84e5201d100626a8400995f32bc63b541f8bd61912a0ec47308b60e6284cc6fd21313a8e09f8ea2a68708249a1408580ee021227cc16b09f14f5627d9402a56b179c95a46958a521a522abc6a10aad4c662f593d4972317545c85265857e4c62341c5df0d05498e1ea926292ef1a244bb418d831a4992a0dd01300de00d421d4563820a158aa0cc0650b413f762fb8fdca1a7434c76a81491a854f4e35793d2a82f17bc9e7486b8e8613f443548178bae205aa0ac1fb053609f2678ccf10e01504e1bd8398a5d71a4c97554118c2e10f29ecc6010c554ad630993d893bb17842ed89dca363190c206856b256945c6349912d072e15ac8b88470a0e7185c8d84ffb820a2c321fec62b1ff60ff21cac69308f211d41ca9072a81f1a5c23a540d88ea11e425f83989e4b0624792540b8b861052a04c6f70c1e07e442246918d221c5295dc67b2575430637c90c0a80f0f4423c4bbf89ea2efa35ac459096a128c25286570d6a501681e8476a8071164a00c4b507514ffe2788b54a7fb03443ab422d83f609f210ec21d045a173a95ec1ff25794fee1cd84a2a7f3028c27b8df4a7ef07d414385e4a36b07fc152432f83f20cba860c62523690cbe19790c10e114fd62ea8700a7e700ac0138414a2e70f64315917308454fc62b88552a2d31a6c85050598c0220da2d9c5df0b65194e35b8652a0030db482c47cb89ea45a229bc3690c1e07e43e542c98a6e0b243604829a00220a2420c61107b221029dec3dd27794fbe3598c16890f121c43e53ed8b8a090a9f5c5ed04814fa630684f70e354f9e2f682428aaf181c2ab460b8686182a9f2c5d310894f8e0f082a8a47b0afc91e53e19f063e3435e8f54a7bf4d6c32253dd8d6219d216bc2d70ce93b4e01482e290e721cc8984e779da6053c73b47d18c0217548b7460b8fa2182a84cc61921314f6e1e784a2a7934f2419d53d98b0e190a9ebc5eb272d4f561ef8410a7a7186c2b251b58bee0b3c8da53d18d1a17bc2a653cf805600a42a653cd8d6212829e5c0d510d903e607c846101c916be80085aea79307fc1b146538c3a15922d7c5af0ca60cba9e3c125023e281a7c2cf850a0e143c7554f859d5a14547c2468b8d5a1a2c19186ec9fdb0cec7f682b706c54a8632e92a0a78b0f1c33053c3826635027fdc56b070a3fea9e0c3c708994efe0b18e0aa77b184442253bb807200ec2b453b98b9a09023d4c1b70f521e1a9c1c5ff27054ede03681c687ff0f6c1ff46958d2a20f29dad0d708994ece0c481c68aab17fc2b8869d0aa9124e03a80c7025a124a0bdc10702f54ec62b8869d0d814ebe2f88548a6f70af49bd520d83fe48323f0c4430fc1096635b8258a75b180c9d353ab8c4a10e29d4c06b00d216829d3c4430c554e960918a90a61f0ae498753a38c361abc2b347f3873a1fcc430539f89fe4c82987c1fd261d4e762dd85cd04894e6e014802704790dd631183750b314e6608f812514092e462eb85d317214e5e1ef8412a72b2fd480b45e5810e179410c538d9ad204fc755538b9d2e059c70b521783da0a92751c14702923aaa1bec37d07d1365e6cb8ea31c3205c46d64d97a42e392c0af8d96a70b07fc15b8353067145f61a9917c902f180c40b53838ae218b29c0c62121154dee1b8833b0b8a422a9bcc1331ab1102620184090b9d4dce6af812d1d394dc68f191b6a6cb4cec04b536183fe4aaa9adc0db01394d662da85c308191c5e38b8338a68f04dc9a353538d52159a7f4c36f1fd14d4602887ff08994d26033806b03054d1e0958e949ac304cc6b051d5822e03ea8dbc0dd03052f4e35b91d49793090c9b191b6976f2f4c5db84e517911ebe04387aea68b007405a534385860cea0e0c1c104f14b7e96f859f1ff54cfe304839d0fe6155a99cc54d25be06aa8aec83708ae139c8ae887a97fb17b432242598c26190c12c8bfca66f1f3441f8537042218b2101c2b5033e080a992c11501f54c6e6f382ef1b4d080e10181c103214c660e18190a61f067c0c8530783e2168297cc7410d4e1cca85fc61f24c207142b590bea5eb3f6c93092f3879e0eaa955c2bd06711ebe14381f50f5e086294fc01b03fa48aa6a4c087069635228dfc09b00f63fb243ad20f101d1ed61a681f5050e3fbc88787b510e945be8b7905895934a7c86091be867f0acc19f8ac8a553149c9a452a5820e4bc2917c52b245d4a460ea930ea51f041c97a40178196005a945c46525491fa609f87e8a50b042494851538d4a454a3f9c4ed0fe5448601d9120a24f0efc8934085818a021227cc07709f1110634d84408637040418d4aed8c1a2bb2247c3c9091d49ee0849318844b0314112527987964cfa66ec1cb19b945260809148a4ef041c94341b983a2)))) (q (q (q (ReplayFast.packedGroup 6 0x32fc663815929ee3102055c1e320ea09241768cb905e6309c294852f036e1e243c387bd0ee20a4c6468265181605bca1380ab17da106420e920b19823194a3381d719910a4e0f19075049214a4295852f03a6076c6328cc921ea06b42cb820f0c4e0a4a0dbc2ed19720bcc6138165197d05ce337865b0f0606dc17982ed184e32e465f817302b2331c620850908f10cb6294852b19860f145b58cc50dca4d020ddc5290a56189c3148cc90dc2165a0dbcc7900621e9433185bf0a5216dc29793fd006e0bbc08a832d0e7253046658839199253640e881bb0aa2330461081b7030e319487a8dc903d206b416c82cf0e9a51941e68cc30c863314905810b17da032c3ab4c219972198c2df873929821724338836d06d20cec51e4ae5819e05f20ddccb90a5606f40dd825106d2061c6468b2518ca30848be94aa9073331c65c86630b7e332c63c85c70cde1724294852b0dc24d046688cc3079e0f54646827b198210e42508cc504a211fc20d8ae4865b0cb4083810b18821434662432d85de32e43d285290a5e20e486894ef19925364a7a94fd030e31946e481e9035a0b648be8cb1065a302c06180bf29e10cb6295852d065a2c942a88cc10866126c1d954fda53206ec0db8c0b0aa2092405c8433198153be41c82ef1972045401b80310f4a07c4a7e8c65030e4a640db8c0b049202cc03c82db17da0ed4a778756a9fb07c4294852f005201bc1da8cc30eae032c06894f197da482c64650d1839a074464694f1199120e608a80370a5214ac03394fd039607340e88c65191a33248688838a9fb02f403380310a5214ac3ab94d919924d043728cc5078a330a9fecc7900621e0c61380ff197e03cca7c8c8d039a53ec66393fd029e3102a7dc47d0a5614b42408485198a511466053fd8a1a331466183c527f953e6a7c8c0b01ae053c80b8c40a9f3055c0b88c41198e53de2878ccaa9eb00c40e88756a9e700c40178c7905e6309aa78c5290a56332c3708cd097d706d48db831317d553be0658cc2a9b30ed4a6c83bd29db52ec66042df8ce2196ca5682df184153ae03c92e2812b01e404a54e983de18f42cd54e7820e039a0a2d4ad295632c4107814501111a0e48c8683119d53962b7856d16f14f1e9e394e3829e05445ff50618c5a418497954e180d2060a9e3cc1f02c6300a9d2d3c7274a268aa6fc13f17c9537633f9432a9b7536c621521da43a0f241e38cdaa43b487467654db986a154462a46d38bb619fc3699180a9b30f0c1e48cc4a9af120c8ed54658b6e172464185bf00de0a8c7904829965651945c0433f8d0620a419f54d587aa534e0f79474a95714a429794aaa9a3171c29485b70a5a1384a67c4130731532e294852b03e2532aa66d2d10731532e1e9859ca9931d2c00954c797c230dc1098c32a98b06b416c8242a98707940e354c194ba2754a5fc12116d140e63418319904221bc7f7428f987230dc18c9039051d52f6337865b08f14346294852f0052079c86881aca97714ac2968495075d48ce26e839884c7198c338852b0a5e0c2c1319232a9730f5420b4cf199e214d218bc0cd062d52de069806ea96b19bc3b554b383ca41d2a58c06700ca166aa33c52b0a5a519a64dc629193552be331867104d2099418454ad8a5214bc11494ab83ce06b28a7cc55229e30daa54c66f0cb6529e1e88474995f31045f680c7020e32ba3e1c1d90f85528629494a0a94b116425a914b8d1e452a8ecc4bb23b1528e27e8734a93f050ca4f54a188b21a4c7fb521781ba485a77ecefd1e9a084c6c7506ba17a41ac2ab549f8292351a969c6b925a552763a6852095672b541438ab2a7934f2419b549b8046070c1d6549984823cae2da8f2aa92f0d341a8888ca307115c8c152c18bc219e42b892c1226152562c9859500dd524e70284211f654b0e33c92c2a9233f247dd841d1c21523e0998d80a85f1834a17548d8c361abc9dd548ba2463b7aa44c34f25e54d76014935ca90f1a1495f529f8be6068494f50b58bf242d2a42c6b32085520e23f84831d01520604b809d0bda4cea123c03b048d4fce2e685bd27e543868709052a8df067ca37547f89a644c2a3ec74f233d442e1ee9421221610a26b3c13f1acd51ee3409118a8f305446fa4853a0fa41ac42947238d4613d439150538d4a414aa3bc61b0386487a9f2c52527c9517606b82ac8b5f1bdc381887110d216bca2e481b8a4a176c40d8d6ea8eb14ac294859c87ff178426983fea5e7175438145b38bba19fc269870883ef149437b81f70b65159e2b4856706fe4bcaa39c1eb03594ade34792b6a32f0e4423c50538c12414a385c70b232e18b22d1c45709ce1a8c2d154718d2e00a4170546f834651b6816946b8ad251542b3509b8e86426a5bac5750ade2dd260bc743182d3f5e2d48fd6a2a31a7c1ce860922a151a676c872b1da94e9e30193a6a8cf0f3c1d651b98bda46e2963c69d258d51961a489d4a0c715d4302828720c521d634d8874a8c70e6ca30c56f0ddd21d643a92baa2a315bc8a850018c1e40029d3c575274d42b67e485171d910c5e0868181215a0c5a907c69b22d2483c95d545f8d4627eaa2ec1f927793f5e2cb8fd6a8b71804390545988ae411a3f9c6a50fe5515e274909ca8ab0f3c0f585a0a8a718e42e752c38d3a17542b8914c8aab17542aa92c30e01514630684eb0e35) (ReplayFast.packedGroup 6 0x1fd44f44173873605cc05f85290a5a0f4c1cc809f0b7e171c21e8bf1080e2e1c44d932303de07941128c9104a631fa0b9c39b013e05cc0ca824500e60892122c09f073606540b985290a5a0f4c1cc83eb01521db4867808b044b14a429683d3073216fc2e385c9087a2fc4203889b170e26cc1129322832b0f4c015878882e70f4c0158249296631fc1298789192102161cd8787013e16fc2e3843d010a05cc04a8c4d08d20e6c294852d13d209140ca856b07a6138429ac7a513e10916625839b0cc619bc60f84a7090627920cac52b13d614a44f486630cb63154a6d856f13de0bcc3764173810a171c1cd85bf013e10f43c3809502e606545b582450a6a12d44f2453593ce33cc2748992848b33cc1cd86630cde33a4250847f13c9065606c86630b7e19bc23484070da6027416789f10a1214542508731222a279c4f294c1230627ba0b9c787010a171c04a85b702e6104c4ba4173812a0e6c2e385bf013e10f40b980c5005a11a40ca850919d605ac4c94195812a11a428489ab0a5227a41cd86630cde14bc25089e508fe4cc40e48195035a31c20b9c5c70b7e10f429489e9059e27c433f85db0a5627ac2df85b702e60cf438488710f9a14d42b587f482e70b3c4f8852913d217242db8173048902163c38085012925d633785290a5a196ca5383988feb15b42b789ed13de1d2c31f422583ca09f2042c5c7073616fc04f843d010a0fdc1f582250a5214b41cc806b00ce27c4167809d03062f82112c4d313cd02161cd83b9018a11343fa90d9044a0214062844d0ff21de42e385bf013e10f45f584d10b8e16dc4ba841313ad25d62688c0101b225d2600cf2318952fae26885c70a5216dc29683d10732104c41c93c7187a03a4177810918711e1e04a878717d6300409b8c4c9803311c06285290a5a11a42038c4b0da60e640858c55026a019c1e58c3b013a310c11a822f083a3a148a78c0097d704cc5f047878f0e2faa610cd03193633925f5c095013e2fac6108c410b8e16fc21e8c270a120254234813317e62fc45fb841d1815310661084690cc619bc28484a0984f04cc5f74c21805616fc2e3866f0ce214ac01d903d2422446c21f849b01c9302e23f8b4897d752a45f54bed89063fea5f5c5c70a5216dc29694ce973b041424184ae970f046c4854787813e02542df85c70a561e1c3cdd03d242213ec21f47878f0e1e6a5b5c50f19f1223e4478b8709ae2e0a447c4d509b22eba3cdc095111e171c2df809f087a0a5406c879b12eb242c08d81828f37198c337809501b21344234840709420274167851519ae33bc23f81350f35223e06c8cd319c204d4659813719e611a420386d319d6027467e810b046a08bc6388c9703a618a44ba42958a56106481e8295111e143c672488f8a56106481e841d0a1e335a41cc11b200d0a5614a8ce1083a334a3d2c67f0bb633c23cdc5bf0a5216dc2958b9d173e2e942ed867f0e1221c43e685350ad615b42b7863f222a2de23c3c66f0cb614343c347898cc614a4295865b03de4084a69863d21ee015c8db47878a1211d2369c66f0a5214b432d83d329990a5620f8421199d0a4e91f808884c709041b1417383261b4a0a2c7c12031025604a81450f0e32a204ac095193e07640ea8c8d05be31920a2ccc3012a327c0848145184e0a4c5f6829501ce05cc068826319190a5604a8c9f0a5214bc16382cd05963194658823503610a4e0a28c271986025464f81090a52032c0b980e7058e0b349258c6482e700bc6618095193e0424295852d0eea1dec3c090af076a0ee466093a1075d0516661829302e61dec0a28095193e0424294852f052a32343c48c6501ce0b1c16582e5234a06c46588c791992083c11a94f517da433c055478982e61dec04a927b193d0a5604a8c9f05be49ec6324293812a327c05e80d1018a032c0678c8d18162fb46208beb00f231e413280b282e7330c3cf817301a203141498c8d181631e40ddc1e1036f099483a41739986051404a8c9f021242bc0188c79012a327c294817305ca3194166888e82e70b1c9424145876a0f141dc94ed198902ae03a80c9011102560b9879b015631e40188293012a32340e687871882041c0dd824904a6302c64a8787015631e404a8c8d039a00c40db8bed028a32ba0ddccc3037606dc14a41bb8376332a046c3f701191e1e337865b08f21454665432d81b2405a0aec0d5202d0516294852f041e084c9168c64812b02541968c40812b0254605878717da01cc0b9879b015631e41498031036e433c0838145027e31940e586610f2e05f40ae8cb929f20bbc6134787812a302c0f681730f3602ac63c8293006206dc294852f2416036c63281cb0f0e08bc152824900ee405c620810702a219843b780a48f0f14bc294920b18ca02540558c7902e61e6c3bb85bf0b9232c41688cdd041e04d4073810701fe3104613921705de0a0a04ac1730f3602ac63c82930eee1e1c632832d1882041c3c4809519620b440a080e68f1305cc1968c41020e1ddc9438bec8f0f07b40b990cf0a5214bc6e481ad24160b641078bed1962051c62d432d823246da149ccc30a5214bc06880c5019632346058bed012a482ca758cb118ca083c66e40ab836e330c0f19075015603440628c8d04ca302a0dbc3b5065902ae05582f3184e03fc1768cb929e642bc8a0878729f6)) (q (ReplayFast.packedGroup 6 0x4a3a028c12b0109012e04a890b052a0214294852b0a5e06dc02881c9009633b411281db03ae07446498c812416160c14781c6809701440e481b7012a242c90e80850b7e172429485b70a5614bc296819903ae012c203839907960b7c17681c705e614d46e481ad24160b645e4453598c6308c633815917d90b7e294852f0e1a482c5d9404b80a206640e881b7010a012c04280510332075c0db81c903b614d42c1804705e60b7a2c1c891295a537a29ac5c90a5216dc2978c5d298a372216fc52b0a5e071c12482ed010a06ec1478be518c6308c6038159284e3fe465f428f8a5214bc0d694ad21ea46e497d404b80960724294852f17ce2ecc61281ad041e4522025c04b008e0bcc5f38bb31b920b1c09f8244833301440258047036e02140cc8dc9058e0b6465a8141048b2c3c9b34199810a2ecc0cc8c730492074c1798c99185e06ec18d8c18844b33b40eb8c6c80a301440428107036e08941228cdb019e0b7a0c3c757219e196a028d21d036e089402883eb030e0914042810f0da5061e042819526c62c52028c0951216021429a890b012a48740db828f044a0914042810f0eae01443bb87ff0dc61bb4203875b0b061aec22986270ae2061a376cbf117de4d3c5fb850717f51b8e93b80848cb704b497b4245848a0bcc6144583810a043c32d8cce8a6b02f40ca8b1500f24dd2112c095044a242a147c085021e0254294852b0a5a338c0678535207a0f2c9088419073211f41f5828e8a6b3354019808519c6033c08782dfa43a1b4a0dbc0951216487404285290a5a06dc16f85830a6a338c5fc80cf080e0e641e5865b19a914d604a890b05be160c04281b7243a14a42968535194a2fa4067840707320f2c650865b80661b4a29ac2df0b0602140db921d0a6a242c04286e3019e065426e936317e114d604a890b0b06198c32d86ed005a14d435e89228a6b2fcc29a8c128dc70214369c7570eee4a0a16fc6d303b607740eb8c8705be317a369ccab03b2075464c82df18e5160e04280c7254a04fc04242258a5214b411244e183e242ca147c3c5089a43542564245806600c463d41e387ee1b2a0dbc10f021a329a0ccc1c920ea2eca0cac0cf2341061e294852b172a2e5c2ba8b8e810b065404285150cde196c28b8474810b065404280951806061c1e981b703321b84a6541b78a5214aca744199812a06540428c03187204246238529030e0f4c2b5866f0a56196c61b80d103b20664a3a859b0d761b7c3a2862718961b4c23a83c5048a13440db8c33234a0b1c0f18c3500621d5c3bb80ea83c730e461b81d92966092414741b78b9219c429485b70cb6064c16682e104822aa43d28aa6833330e408481eb1866307407592910ef9061e62a8c47078e061c5f080cb033206dc084810b1872436c62541b7836e30cc0dd8c35006231540eb81b98eae1ddc9224199830e06dc2df85c90b6e453c32194c704822f8409989ac830f00d401585bf0a5216dc29680d300f2061c084810b1872312c1e890db073230dc8a786430dc6078a0c3c07901a6311c62a81b71866075c33786710cb613840688c37037630d40c38c95049209a42c1884f0dc61db407387750ef61e8c3cf81b90332310c10783cb29764b448f8476d98660b1c1688c1d187607b44158115045e0ca43a2835c8dc704dc9ba8c4c8b0706ec3318671062113869b18c55036e30cc0eb8c47078e138433087f90eae1ddc1f58407121603ac60e90db229e114a270c66f0a5214b432d8033005e310c60f83cb297653320dbcc55006a16fc2e385290b6e14ac62383c7036e30e40ee86e3189a0b7c4ba8109186e453c321841301a2034c3b68c4b09c21aec2c18cad12fa53944b84583829648e411a8c3a89c30f446238c3701a2453c62a83c7005614ac27084b7098e48440378c4303be00cca6d85828edb30e462a86630cb612ac35e86ed09c11b8e62a81b71872198c32d846918961bb435e82df09c316fc2db914f0c862de20dbcc55188e14a429781e91b9206b416382d909c2312c085890b036e14d62039362836f30ec1e385c90b6e2f8412180cb028e2c3ca7a81b71869138601a802b0b8e14a42db852d07a211a408e8399296e104a0cac085032a315a122c5290a5e083ca3994c683c70fac6238c55078e14ac06884530ff21de407482d501fa042460f806f187252ec0f194db1425065604a8245032a16fc04a86630a12171c33785290a5a13741cc83cb094210e466b8ce519de33fc20d8c0a852b14a429683d32465091660d8b872529065623489750b7e171c2db852b0826143425a921108720652112c3cb2465065691a8c1a82e716fc29485b70a56165ca698644810b02540428173052a02520b9c52b083240f4621841d188d02163c38095010a05cc62185290a5a0f2c1cc852b242240f404f85bf0b8e19bc32d843f0dc6126c60f92d107d62f84a2086ca82e7027c04a85bf0b8e14ac3cd809f0b7e171c294843d13d2171c2df809f087a14a4296809502e60f4c1cc8195044a13745c34225812a0f4c294852b0b36226c29683990ad6171c859932325b253442688534832b027c2df85c903de07946478c7b04fa094c4d94173813e16fc2e38173087a33542df85290b6e14ac0ca41738b7e171c295879a810b1e1c04f80950b7e171c29485b70a560e6c0428c4702e610f4671819593d6) (ReplayFast.packedGroup 6 0x25fc2c687ba807f1c6402e805b00be018401f821109ea25323ddc68909821d2c37345498bce15223dcc34f110d1bb637688da8f0f0d8c6a4453d8a7a1b8e48a88950246243229ec53d0d2e197c3c3820f0f720d8c10283388a7b14cc371853d0f121eec48a84d32306244a3ddc7b912491e260158459096a11da3c3c05f00c214cc37187b90f7614f448a88cf1b82168438c874d124a14cc83884d323061e243df856f0aea25ec4aa91c70f0d1efe4b7894512a215c49ea896c8f7700a401586930a9a17cc46747b98056137c23984ab00be018403c92410b42529437187bb123214cc34d867b0f722554273926112f615bc95990bc8f7314cc02e805b00be01843dc47bb8a66017402d805f00c2257c4b187b98086483a3d4c4e722891b8e4b288a30242230a361c3db09a6457229ec027005614f4361893a8a7b14cc014802b00be018429e875f126201e42a586930eae24f42b5859f0dc624dc33c86010f3a134449791831ffe24b49ea892a8f3b1a6c0158473047212ac49686bf285224ba3afc02700561b0a29ec027005614f4361c4dd081d14f633d85250a661a6c3cd84ab096a1d7c42e886925761b0c49b83131b824904468893d0bbe1c047f784d10a7a23ea3afc92d0a661bcc7ef87fb125e099422b90a90e3e42f43af80ef06ca24d41588bd28f3719ec015847309a2137c497893d2306176c380892d1ffe21c422c892b218611dc9ea84fb0cae24d4a3184a08f13009c0158d911f560fd47e547879292370446a45338a6624a23bec05d00b600a4015805f00c215ac2ba854b0cd11db626e87ce8eaf00a401586930bce1532386c52510ad1bb66e0896e8dc717442ed85d5279e25ba369c1331a7d1b2e01390f28cdf1754383463982d6058c71345839b76059c6c945438a0a144439845338a660dd428388508a6714cc1ba453d80561a5ca3885358ce611e2299c02b08e6142c428452f805610d632b866508f1101e092889c862f47bc70e42df86c2063a149c073017e0a4ca13428d92a2139c4af4265925a139c4974239805612d42394211807e13bc274895a80f31a34a0b4043808601bc03c8914831f1a5c15a8ed281a71d1c8ec4079808601bc03c84ef115101e627183751251010e2718375006e00ec021896b118e13a4843895c808700ec01b84e3210e010c27a84ef129d010e45a84e7117100fe46388b709ce22ca002c6cb083a4ed2001c031005a49f471a8da3031e000c0028d29007e010c2f585f1205a00f47188e7f00f2390410988e305be39ba03cc0d727c5010e0c7927d0086179c18b8e6f006238d401f818f0086179c8168e31000a34a41fa88d31266084c2998e410c7239fa021ce6f008639fc16f80788087010c01f80051a52000c0c7802d1b4600c471a81e50a7614f47328e3107ea234c1098e4101ae0aa203cc03f000a34a44718939010e2282021c03f000a34a40188e3524fa40b401e8e311cfe0b7c4b889390a6614bca098e64807f0014694818f006238d493e85f90bda17cc01e8e7f007e14bc73782df127100fe0c785f30bf249f4a098e651cde49f40188e35031e17b42f9803d1cfe17e40028d2905be0fd449c4005831e00c471a927d1cde00142fc82390bda17cc718803d1cfe0b7c2038970807b07941e7855f0b35001601692391b45000e0168da3000634a4069803c8007000c1078211005a368c0188e3504ca39040c78005007e010c02082131c624b9c81682c705b214c42a18e4b1cca406494287bf010e457a01ec003041e00b49148da2800708440c7802d1b46000c69480d300f208ec21a8098800708440168da3006238d41328e410492063c0018001007a00fc020828d0f721eec3e0879d027e389c06a90171c9640648f982c71c6208dc973452f879639bc1fa8e64842300c471a802d1b46099472082490002010472b82110a5e34a40a387b88a5f00c471a802d1b460994720821126c610d60188e35038a0dd40c780330bf2239c83588de8423063c0168da3006238d41078211042a38c4694902d0be247c2203c533062f3994137c3cb2825063e0168da3006238d493e8c2d1856101c033818f04de09d405783170b9d063e0c7802d1b46101c0328067006238d493e8c2d185609b4a4d81c7205e020405d418f805a368c20380d71cde01940188e3524fa17140c781c70abe39fc32182df123d101e0168da3006238d493e8c2d1856101c297843510d90b7e16f86291c8114be05b801d003601fc040902f276e0eb2203c02d1b4600c471a927d185a30ac1378ff104da02d218bd31524c2445a16fc627006238d40168da304ca0784a2e429595c208961b58aca83771be437e835e836f076418b4199844245da04ac48102ce3fea042d0a7008901463d480f0809701141c294bc808b011402892a5010901160228085019e03346484045812a012c2db846912ea171c0228412832b031c94191e50cb5011606d852f0a52482c04a804b07a20214015866f0ce20664067819518d600d403c81bb21b64a0c8348c7f194a1df407282cd022e01bc0f7804519c5066606d80950096066403c90db295e02ca0ccc0db0a5e14a4905809500a2012c1e88085005606dc8668199044a0a3e0a8928e844b0214083809500960f446048c11180e2ffc0ea94bb181a00cc1dc86d2833302140778198836f021401b8199a9c6))) (q (q (ReplayFast.packedGroup 6 0x1bc4340800d0e061c0400883f905a23bda008c02700520b446a5400d8886175c30883d900b60d6402e800d008602dc47c801100be21c443487f1107e18bc315856b00c21094607839b10824f4c12581c71b9d018622185d7005209541278253108231f465d8c6905da0b34651405d807e003c4c18359129623e4297887110de1fc44168079007e261c340804311ee017402d805f00c208e426e893f12d2110c58b88c6847300fc0158dc5047211cc4c2895b09561df434f86be8a5f00fc007898300f2261c47c868129122292203c68127e90d6601f835912510fbe1b8835e86bb003c48e4359801e2474154831911f2010c47585d506ca2b241b8890c86331acc9cf40a18d4e40ca009c35f2735003e47c803f1252017c02e801306520aa400787571231003e007856b00be0184298859d01422434966863d0c6e0d6446783190d050d6601380290f91028635783ee801f003c1ae890c801f1acc30a805d001e0d6448d856506e2422c15e80a106150d66021801100be153c0e3835886bb1acc1ae891907df176c02188eb15920d9460b435d805200ac2a443598d660dc449342a980f22492009c079124a01e4154873f00264b342f690ef06ba2c246e285090d96220c2038892855300fc494428d8e2217dc1ad4265857a0c4203cc7c1248201e2126c69715c501e603c8265113e010c478803f00be017402d80610cd20934013896f051a24c482484df0a5e17dc82182a911b6251414380870886355a146c24d25c9099612680790086017402d805f00c2099447a888b2482168414692e511d90a36021924111e615d4477802709aa412426f85f71b16021c4654265a48209942928b790ba618144b286f5114609349729049265624ec2fb833d07b61ebc4724265849a2254972805f00c201e492085a1049a010c02d8915121e247415684d50aea412426f8f490bee0a1c467424d807e1cf4494403f807e1f04132403f92421a6c1ac887f107e010c02d805f007e0ab413280790fea183c014891d1232174c2ba862d050e233c126939b20da23e4486833d05190d663e787f485bf0fdc798403f807e4904492428d856614da132c03f12490936021805b00be0d64156939a843700a401593ae831f010c02d80270052017c2fc81ff055a090201fc02700560994207802b04ca11cc255803f04361e241268dc5031e1804014893b0cf21e74907856b0a9624c2132c03f09ba243a10dc03f0d121a4c10d84dd08d624ec3cd893084371a4c34486970cee00fc0c78027005200ac23982390956086c979833d049a099449d890927e63fbc96e88e484cb1a4c907875f12610936013802b081e099210dc18f10de21a44168fdf04361a6c95d828d22d1086e0c7860112ae20dc4b2403f831e00fc10d867727ea51fc26c889c807f245401f821b0d260f6c16f88691fbe21c441f818f0baa1804379804300ba016c02f80611116227c45193e50aea203c126862c85bf063c09086010d8641c410d86930cba195c01f88712186244c25a88af27aa13ec250839b118622eca3088be8437063c30087890ff500fe01592ff0ed6371422a84d1122a21a440a83db007e133a0c7c18f1239065e33f87a8831f1d5c16f818f0eda010c10d88e9119623c40cb8043119623a437f802700521e1c444421b831e0b7c427876d0436236c46687b91ade21a47ef83ef11ae1ea446c43ef80564bfc47288a70d36400210dc2df0056086c3ea8fef10d23f7c1f7869b0d4625cc97f895087df400445d421b80ba016c02f8061292e07d4307876d0de6017402d805f00c235bc40d88710f9a086c04383ef1fce223210dcd6f10e21ecc3b681f50c1e1bcc40d83db0bc2086c0cb88fe85bf063c3ab86510dfe0b7a328c69700523ff419e876d0de6010c48c88cf11d607d4307881b07b624520c7c0290dda1a5c0c783531ff9063e376818f121a00ac8b5876d0bc2010c48c865111d5063e19e818e8ddb1db42f0882b0fea1bb456488f88ddb17b4376833d190607fc48646ed909e1fd4307882b0bda1db42f086ff0e0645bc434869b0d461bb4a6489568ddb3f7c3768920909f19fc34087d49057010c4a088ea8ff7244c36189148feb010c475476d923a1db448747d58eae2402376c6ed0d421f3e80088a88ddb22a48e084ef09ee258438e89428be3428482b93f48a7b4c644884533805200ac2f8854c87db180431642118cfe4512021c7cf124a0844015853d25fe1f5434486ed0baa010c66683ed067a3fa487781fb190617cc48c43ed9d161c1a108c7d50a7a00ac97f85db0422010e02f805d00b60184021853310e221a441f8fdf217a1fd41f686012872516c46b836503f642fa1f6c53d07da24723fac53311ba254c6e0943912f51f5629e802b25fe333402f805d00b601840218533004e1f543fd90bd12a62414351906728721a0438d894712f64c6449a91190fe91fee29e8ccd10f61d3c7f788f88fab178c29e8ccd00be017402d8061008614cc1f687d524c215ac3fd887f10f61d3c7f789071202180433f93371add1fee3fd9039120e50e447e47fb92de50e44a847f58a7a14cc300860712c60fb44b047cf8a7a1f0626f8dc48ddb14f4014802b0dda15142a685f311c11efe354858d0dcd084629e853300564bfc6e2876b09a2137426f86652302259c4ac893d07b6457430086071302) (ReplayFast.packedGroup 6 0x4b2a31cc1510c71231e0958eb2918703bc0a79044917f048c52148bba74a2922421c4df108522e61e284b2916f035c03748b39eba0fdc7ac48af826604dc6c448a98072079403748a782563b722d8c10d0b61229630286030bfe2ba2451d32709de13dc4f348a1914234dc0a38ea4914305046b3489f9ad604fc756489d8d56432a44dca23155a04844d2476d873a1db244ac6011069224e35593db0dcd1c5e34b82b706aa1c5a448c4d70b45223615c81ac8917115c245488b86e249d2444c1d921c5221e15a832305c1220e1668ef290f307ac0f882e0853302bc14c822c8ebb501c23a41fd83fa1d7242fc6b90d6e484242ec0cb2711215e19c92930ce20b14402429382d20a4a202c5bb0b86101499d937c909f058c093484796860a1c56748418e8e455a41ec5290d0e19d23c2c6a114a901462f9903a800f07343c2876f014a001c02845af87b6135426745ad8b5e13b42d684e3107a422c3108b4c907b2c9409189cc8b5f29542d6c4e30c36422c2d785ad09d228f4091898e8b5b52342d68a4f291a16b430d908b024a2c7a2d6d07b280211840e187b50b5916be27185a90b5e20ec276873d16a520ee39e8a5a8b5f138c8c483650b52186c8458375107620f45268a2b0e821d0c52c8a570cf217542d78349131d20f6271861b2116462441d83650b5214ac1ba86fb09d213b45a48ad10e862d3c2ea8ac9065e2be241dcb1d09da28f21c1c2ab070520d61ed915c905f1aac25d943090571a2426087410d4e1baa40dcd2d1b0e120c6bd48178bda1d2c884800d1681203e2c7931e8fdf1a043d4479f99ba0b443cf877b0ea9108e352839d0c1213941ee84570fde108a006c00d2929091e0068246872b00341ca480b801a506a402c00d20e51fee006923c8feb003440547f3801a354a3f1c00d21991f86006917a8fab003455147cf801a48ba3e5c00d21d91f2600690f08f83003486347b9801a211a3dac00d21010f8600683e08557003415547af801a406a3d0c00d20250096006802480df0034037479d8e9646ea16fc79d05be3cf41fa8f3285bf0fe416f479d9ab2355c1f98d548f37134c4e4478989b213545b347878cfe40223bec6fb27b919b6006866d058a0b0c0ff90728ee3188c30d81c680230acc008476d89ca442a378c6f110351d7e33d9150851f04ac147422586da08922b3c5c30acd1d5e30487f28aab19e42aa475581fe039a39fc12b29cd00ae1f3802a8ddb035c90c456183961582374c6b129451b8e05f942681f30b0407c46cb8d2e463a341c69710790b8e34b82e2886f116421b4003805e000a33bc69724a519a62f591b08cb71a8c3e546518d2e21e2317c36d27f1182e340860a8c571d2c323461f8cba4a2a2f2c5d70fc1172600683d503de431a2d8c1d902fd004e1fa8f1f0eca022c0008009002516062b2855f2241159634b9312849f05c407f8485049e3142154c2a906a20d3c5524415801a0e5c22e82ab07c2024420a455988ae122c8d987f110090c4615e86fd06220c242a7924d0b920cea2a7c3110612038c992454b9cfa058c706454982a2368229ed1691fd6217a29bc459096e02da299c5b50b7610f2297c4d9226110de01d8037096e1aac25344258d364acc9f4440d9cd6107473743fd814641321fdd13908764474936439fa84644bc0f785eb0c2e0f7c9eb840d01b60e14022905f21320a921c5c437085e173a1aec237044609b21acc1351bf1009e006803b0756420401342e18d2e0b821abc115260a4932197c2b5065d02ae10a813901550d36266813b07ee276a197c6b923910a3e060828e855348044db424f8ee21f8c0538009073d092e1bc83b7071508e605f875484371164355882e842f019c032859e840f1a7c301839d0ae2154c41a8422831f003433286e70fbe07c48ba40b78d1211d2058c0c70cb501e61df83c71f3d018622b84e509ae411a02eca4f14ae180c52583d90886175c03c8a5d0de613c4576906714aa21fc43d87eb0fe220fc837805d084e205c31583bd0186076c03086bb0d52017c2da861f145616c414393e514a61604343883b07fa2944867942109aa316a030ca571496175c221860314ba419c43f883f0c5615ac3f583d914b21d349d38a530bde1a3489f83fd070a0fec26887a100c20d5c5128087131d018652b8a4b0bae110c3018a5d20ce21fc41f862b0ad60f645768a5524c2018203cca4f0e7a1d0452d8a590cf250cc5284061945628f40fc86f714ae292c2eb844307b2180c52e837720ce0da443f8cbb1089017e301883f0fe2110c8b9405d87b2180c211405b8d561a244bc40438bb207d41438216807f04fc6b6402b840e02c40414029801a01bc86681ef0dd1009e1d58885075e156421f401387ea0efc8ac400d801a1b8a007c4ff0755003601f8929122a0aa40068ccd124219e402188eb0d2e00a47fe8353119e07d42f18895001e0cf437880270056135c38488710f66179448785331232149483193bd0a7a2472007c371001a1acc34b80291ffa0d4c02188eb119e0a1c60b891c801b01e4492800d121e004c467804311d623e4007856b04360d743da8918801f003c48e87f5001a23e403c8605124a243c34085d50026233c1a6828720c1004e021805b00be003c1568079031e004a008c68106860cba006c35912221fd41ae82a90886175c47c80290056)) (q (ReplayFast.packedGroup 6 0x17bc99c43f98d264b7c0d08479291a0aaa1dbc8f5042724f44b840798ae601e47d883b71f45040e01982128013002475c8ebf1d763b1c69e8e9d1c420de41fc81d902064562009c153029e38ea004c033005e39a2000c101127a000449f800900263c5a2bcc96b16262dba009c101127a25cc009408d85aa0232223c0d7116e0a5c05980b9003a02041d7944a888b1ed421c4017890a005a080c10112d9004e78a80131aa102c62b983bf088a111c47680b10af10406080810d1c6e18a47264973927a000400445798af2355249ec0cd127925c649e80d1019234f24aac0bf03c63b2c74e81dd12a925be51582871449211e4238aae91db053c0aa8e7e8fef059c710457d8c5225922bbc43b079a23f203cc3b900f115ce2bb857d0ae62f5a395c72b03aa077477d45358cbe14d20abc8ed12661fdc0ab815f1cdd23b64768db492db04040868e4892d715d457f496986ea32524b3c059291a22c448d912c92cb053c0aa8e6e92c73a543148ed692c3019410b85a10d5e186c2b48693121103b616a80ec92a324248c38ee291fb1884462c43f118310ec1f283ae8f3f23f46e98da51b8e1e7c6f448bd805e254245ac62700b922c646088b5118a22c43af88bc92670334499491d923a24ca47ac8f511f51fa60aa8e4081db1fa4076495f9c423b1c85693571d7d25761c28045046a08ec11385472696173a4adc6fb0e4e242e198867491eb23d475f8e2112163b2a4a7c72524b523d631488f4923b034448e494583de246a2bccd770c5235d2000c93f005e000468c8e3f1c8615e471e493f92b62512004c10d05be257478f91590f2e1d94004893f0116355a49fc10d0026253c49f495d830e355247ac8f507723b0a4adc3bf078e3cd24acc1d503ba3b9a4abc37f075508e611c90d92475255675e934d1c41254e137837b2051254601980311c651cae77681d71ebd05660ad815902ae342c3958d10927f043457240398072078403747e992a238b41688e4683c702fc3f482d50ef61d9c4a9893f1d4234cc0f18dac92a73b5c6de81e31a891fa605f87e91b25254616582cd1c5d253e698814f1a3125366ef81631c89252e74d8ddf02ae39123edce9b029e39122bcc3f526de004c3b285790fb60e3247dce891d32074447d49498212041c07f8e1892571dec3b3938880e736fc6a38073125523fe70f8d3911fe36ca0bdcd3d02f623fc71048b7806a22da4a3c0bd017e00d403749459e820f0c798494390a252148fb494192823f2c1de8fb292830f1c1dc8fbc927f0f1c0ee934c927b24f406380cf1aad24f669880cb1d2502fe49e80bf0196031468340bf9a7a02fc6da493d818e033c0608d0c9277133426d48d7855611e407288d6927336fc0b18e2a926f448421e48fb9d263a6470b83c7269923b671081711d911fa60168d151c52389470c86d7021223b20bdcdad1b6a364c6de8109005e1d540ee83c7231502a6083817b01da365c3ba877b21b202a43fb88fb02b6344470587e91c1d23ee6828da11b4a1fa61fb81dd078e1fa23fbcd9f1bfe1fdc70040a9805a23f447d815f02ae07740548e6f088a42ba49ac6fb01f6244c359903e9267488c6d58dd8848b041c122493183ce07b4170483b9076292c52c8a511fc241945e0405d80ba2932147ce99051e3772497ca590aea294a496cb25163a218458f492b9a8e238c715458987a60dec1378589075924a66b7867f2449249e34b8879201a167a492cd5f1bc623fc72449239d9a053c73949218cca5234a3782aa8ccf199c1e993bb0fe60dec1c891630ad117ee29d85fa91f3041c47c491f833e0aaa48ec0c31b69246e2cf948d00dd24661dc8fb8922b00ec1e5806e92271bec07d8727252d0236695808d1cf524467e18fc70fee39c2024c049121f03340688eca842700b46ce40499d0e38a46a281d3042601249a6490d83220aaa485c3bd269924262dc83ab120f0e0423c4905805e2e72480cab5050e2b5a47fc07311c523f60af81571cfd23ee039815f02ae34a247cc10b01fe388a1c4c38901f523de1fb885c91eb4d3471448ed91da1d920cec3bf06f20672208c5b70b8e1042479c8f31e32074c77648f383aa076477248f191e223cc0ed81cd1e1123ce4788eff03a23c6a478c1cf03ba076478248ef9e16073478e424ba4d2092a476c1dd27890cfe2ba833e91d7481c4db4317862e05a40a981651b250c5e18b8151029e366a003c253000d18e62c18639029e05546d148e99376263c09289c891cf09c48bf44219a0e350c69d8d151a66108408487d88b0718e42c148e59a42107468248e3a8820222470ce691c92398c6918e6d02120fe498e424f8842093a39dc4df0e761a9c34287110e2a16d42fb92f90e621434375832311c5237e46f88e11b1a0fcc6bc48e386e20d6a470c3f507ee3ea246fcfa51b020fe47e2441ba922107c20d8dfc91bb07540ec8ee891b70efc00948d98266357246bc38f0049053676c814d1a8d235609b8ed891a71a5c29586b724a923460fd881d8a5217cc2e7479b8f36270a378c3dd0c061bc216bc69705ad093e05f824e870f040c16580ea824f136c40f881d0fb61e341c38009024d233e5278a5d09ce2942466c541191649222adc0d5260610cc9a2419587320fac0ca44938312156c01c83d30a8240b410e83e1269502c60638493016201349da48cba52e) (ReplayFast.packedGroup 6 0x12628580488113209c34f869d13ed01ee11082330b9d01e627291288093012c02486fb0c4e130c25f80790d2617cc484808900f6523430d918927a6162c489891b016a090c11e82010c5902d62f9804b2676024c94f82ab018101ee04484bf00f21a4c2f980490c4e4b7c1cb807b26c6090c0fd917e80f701e434984bf0be6189c96f83970112012405a80ed042e1b7c04b807b047d03b603c8693097e17cc31392df072e02d4433804b09860234024929f08ca151c0d3806f011e030646487ae816b012c26180790d26145c04684bf0c4e022448480490e7208f436f892d0c72078a046c6fb01f61acc94b4089897e01e434989090a62145c261804b0092083c37d8627016a0224357948d0c3646249e9858b0ad201bc45b80bd01b61ce4176894905f2496c978810081131a4c48485f30096083c31392df1fea0e5c3e38547216e0abc0f389490e7222dc4a3817b03021e5486787770112023448840898c4e0abc10786fb018208741be80710112078c4b2815911ca2712060c729062e078a05ac2d323123fd43e390b7126901e628b84bf0986189c05a80c1246a01e48b285b907560074010837f01f60a1403285a101da0a3e31c898e850b0c7c04b40eda68e1bc43148157125d01e605a92350182145c26180490e32189c25584210b2e0784362828500f223b4392407983c21b14313859700961c641478285121e1d7c03281c90f3207a40ef80ed02fe01e23ccc6fb24be375c07d859900320384393809724b60c7a3afc04b1162189c2cb81e10d8a1c64147890f050a012c6eb859905de0bfc0bf88f100f1078631385970af21bc2060c0b50a2e12fc2618049041e1c6431384ab01b60abc1108233235600e404081e10d8a030491a82850f3e1c964cd8999132a264c3af899e818302d41108627097e46ac119808103c21b1421084c301b600e428b804b0e3200dc03787e303920a5c3cc817f050a03b40608079820e01e20f0c0b50442189c25f91ab0466020428b80490af22132076c7250e5224f407d40b58a2e12fc26180490c4e1ce405a86af0c36459448485b907561a5c010802325c203ec11e91ab216e4e8c4a481e1116e251c0768954816b145c02487390986189c21085970d8a249411e88d7125a249c03280fb003202d2496c2130e72005c476928e924f012c45848b58c7222d2492c4bf0986111c46b40798c4e165c2cc82d308da01e465648d78e32145c313859700921ce43628285017e4a92458c0fb003e117412681ae909b21340a081431f0d22961268bf481db06043ca877701d9030606780c11c052136757814b1dad212e2dd9198802f3b6c6a28ecb1dae005c76147fb8b6a4fb23d7c2ab12e9078e976899e82f71ce40f18ea7124a0b2c0bd47398ff61ebc39c47fb8282050c9c647af82963a8c6a047399d4634d2024c50b00911b1631386c48de304ac09b8ed68d8f04ac0998d448d8b282450c462da4a20fe22d9c5f30d261534120925b072213e610087fa88430f341d8422384464632004c21300123a4a1f4d25b081d0b660998d3c85a7045c48942859d963b5c6de84f91db504062c1842102660402024c73d097e189c024823505b21ce434b82d3050a25442328926850b0b4c34b82270476012c25f86fb01020fa44a7828487d31f1c25f86970a2e130c2558479246a117407d8639116222d4048809311ae1ebc98742d9809208d44b34285844e10244ae40818df64e8c9e98957205d012602584bf0df6189c04080491046498c98382d30d5e496c8b540498102012c261828505b60b64024830988ca093216fc5f90825012625f869712121f1c28b84c3081e11e422e804927a603ec2bc88ed1169012634b847908ba12fc48493d30f8e0b1c26182df01f6257c3148963026e012216fc40f268e0b7c74c8a0913bd0b6e1af832903fe422c0f4897a850b0204189804b097e130c19e86fb09560a1485b86970f8e0d4c16986b306ea242492d93d3081e2e4445285790c5a21344259055105a1d3c49682db0b662d445be8b6516de07e437842db8d8a192c3634081809612fc37d862706121ca43938081015208dc39c8697121245940d485f322d60b8412082010ccd08de2cb86df0b3e1a4c2f9918712da0164120839124b6407c10087f306bd02a602584bf09861bec4a2822923562584349918705f2496a040c0a906121c9c394804b0a2e12fc26186fb12ce088c11b85cf0e720b5c0d2845b08ca103c1f4808101be0b6a4b3c73911eb0ad417043b78426257c47a83b7057718a49a340a986121ca40258517097e130c37d84ab045208c410f85cf0e72012c31382c70d2e1f1c170891305760ae429a934b07c2016401a8055128e0ab44b382490b0604ac054497b8b6a0902184c30908ca012c1268739a6f60d7a184c535086a1ce42e2833b06be0b840cf81a50ee20c224bcc24d06bd0ede1db8ed7029235120d8c18b0361209e2e9867b104e4aea4bac693232e00924b9c693251925c61b891ec92db16ec9dc43838706009249ec0e106110f0e1e183bd1f391b7e36f85ee85a324f416882cd1de125ae1668f56927f0424656493d85960b4247fc68125e516ce5678adf15aa16cc56b42d19dd60b447a8417f806600c40168dcc82034bf447f8d15224e3882058c1010c5202c447688ab02fd005e71483f7002d17be1ea90aa8ae7))))) (q (q (q (q (ReplayFast.packedGroup 6 0x144428b86210c4e0d041b08049015a0f7c89d9139272e103c2e8838508da11949089189201a0d940bd856b24ba0c7c47580b505b60dd45bd8929120102d605a898c82f7484435782f924f102b628b8001002e0b5c147834106c2012426084bf0a22189c05686570cbe1a5c34989bb264223ac0f0836505a202d40ab88230b2e037e2af830c816b267c4c4898b067e2662056c00106820d8400b82d7051e144402584c1098612fc28b86210df6189c06f8311037e1c9c1ba80ad26aa07c4403935f05ce202c05a82e2815b00d4123817b0ce60c3445481c3015a0aaa0bdc035009611e433a88c90bf60afc43687cf015a05ea123c59f048e0794339830c837f005c16b92c481bf005c16b851709820d04000828f06c2012496284c3097e037c01a834d27460be40e181bf201a0aac056806e869b12ac1064247809611e433a88c924220afc22240df81be10ec2bb8247037e4e8a1a0c01705ae4e02188c04b098612fc31086fb01be10ec21f8577048e22a49ae803b0b7617341f283e70b16254ca06853512190c260a9814f1cbd0b5e27f8016851f48e4310843f24e20f9c04d420d93a627343cd92c313a1078602486271dc64594362892c82f7083415f942c81130f8c041401786820c2425f85110a16005c31384c1000205ec3579189062202240f091c522ca0194901936883c31e2c16b913a8113189c260850b02f6462418485110622186c35783410096145c0008017247244b49e9946d26d20074010845b200a4b8c8ea88a501120a3a0bdc3410e7a145c2888627098212ac0bd86df0f5505ee89681e102f50d0628b850b0002005c04d801923aa48e445a4321856e5092184c73d00020d84285937a80f301e44e442d185a23a9a097c12f026204b46b441e394d6135c53140178612078c31384c1002e142c8c485110623186c35791670d2e24249e9856905da0c7a0f1c6270982145c00b869700021084288850b009602341848237058a189c93185110e72142c109837506420ad4171892d0d8a078c0d18157038e23ec74683b686130c2400b80010e7a0d8434b850b068219941b8832121160c449a187708683005c288804b04990c2600b80010e7a0d8434b851100960234184843512e10c2600b8385008a0c2203cc9d313a227144e3807913850c7e16e902b24a214d216bd2e70acd01762dc839722c9005e39e84c10a2e0174000862709560d8c28884bf0a16012c39c840f08da16e41cb808d1dc64594362872511da005a02ec0010a16189c162850b06ea144428b80010e7a0d8c39c850b0c4e017416b89b085b73ca4748815b1c710b5e1b189d3138a271c4d382a909e60a1c79442d39326110c4c842d19d5a3aac1a68d3482f7274c4e889c5138e05ec4e642bb857640aa162c375054d0aee44682dc850b0a1c4d34237856a40aa10ec7f32055069671481671db505ee33c915282b326ec4d889b70c16274a081c02f0205055e476857d0183053c3f440018a220002046c1170119012609a90f2801328f41a48a5a800301242858001001225a49384089909a03041688b010aea2bf2004c0010096012428584c1097e145c310862710ce4d8c47e843b087e1abc8c483a70b760f9c04b80bd01b6002492f82bb267a062415581570d260b4c0444157a5c21a5ca064089a5d61f1c1c291e70112087431c928e811303040ab883b146e0d0451e400980020124310850b26c610fc1f3809700ca16ec25f88fd2312012c39e84c10c4e08d400482c50b41002628584bf11fa46243578621087e4cf4825934b0a6a0bb4170873d07dd000602480010bf24e5a000c50b097e130c0248517050a0004004944b01121abc90884348113189c26184bf09820024a258159273e022407d802105fe22120acc0b1047a5154928935d0be602b41fc40b183de22da044c009289600d402586210df6189c25580b104de14d4044869705c6069423c912100de02d6056892081131ce404488b7216e33da044c23d03260b949d186c5139602244e840b1a5d60e4440e84f924b50026216817b10950006025873d0a16130c024800101f6002432b808c8013188437d92970d2e02d2000c6b3050a012c39e850b098212fc26180490c421bec3138001001202c4a258223074e42241af81592546497429a82e082b320748b582010cce496a058c5bb07ce10b48b2858b116e18b44b640099fea08da000c049273e0a14025873d0df600049e983a7267a0d74844835f0d2e1f1ca06867305da0b82000c049273e1cf428584bf0df60004a2592110a6a0c7c8904001850a00d428584bf0986012428b842d0002111c4b6400187ce012c39e84bf0df605649a5800106be247c16b40018452084c39e850b0982130c1a982e505b622f44788009076e000436280b112210a16024850b098212fc310862711fa10ec21f86af291a46242dd83e7050a4e7415d933d03121ed415582ff11910a1628584bf009223f439e84c105090c7e34b83ee858b1a4c2a6846512b625e215dd25107f25152142c621087e0f9c2e6948d0c4e0a1434b87f5201a0aac4909264850b0fbc8c4421d8b06263a0bdd44b08764e740f388b68013434c9a386c70c520f0c470800926e6056c2d8415980961f1c97581a10f5e0d7c162925a820329542b68a528093130402440ed86820d3c59440c18576213205ad08b06bd) (ReplayFast.packedGroup 6 0x18a476442ad855a033c0668f3e855b3a5c0688ec8834f069c4b9424f93aa06a64e484e7138d066e09a813702563aaa0afc13702563b52046c1e70119026609b82da80a3069c028408d857606ca02ec1331a1d005e02e8155002d017671281671da900a668a81671a85004e0098e2b02ce3b72009c14f02aa3a02000c3d50052045c04680fb0032000406d84dd012d00063138001002616a404683d50052045c07d801902be017461083d080bb017410b83f90131057e01481170002004c37d86a7226a03ec2df819a805306a400080130b52189c1a681a9076e0004009824f0c7206a41ea80290002004c12785a9084213441e14029802600040d48627005202320adc15f02b6369a014c4cb226e036c15681ed005106a61db808d098210441ea8001002616a437d8627083648d488e8c951a021cdc1388663081647c40d483f988d20fe220dc001063d10460468001002616a437d84111a02198c9358576882302341ea92350002004c2d4842109a213041e1c4ab09be00e41e143f98bde165c235918687ab0edc1ea43ef82563a6a1f4c12b1dad0ede41c808c8073106ca49949080531a9c89b84c9005200e432f830c84530d841af823505c108360d0854c82e303140688dde811b004c00086fb041a05c48ea86b301c21cc42df808d0b7e496c2358228869b0edc39b4171841a137400080130a3e046c8db820d0c4e130400080130b52017408d8513081e44b41a69211227212ac054837f029216a431381830e4a1b1406a8e131d0605c47eb43e79c563b740b88dbe876f15dc13482a721d6478c223424f829a44cc64241a591da0692106c24f076e130400080130b5212ac26f808104190f5600980010a3d0f46235808c878729e453b92c314e50ede0008013049e147a184c0c901963d0a127c5130096130408d8001002616a43138183236e035410b80a906fe052400080130b5215dc21084c1076e3f2c12783090d890ede20d83f713ad00fe01f8eb087570a34347835e851b0a341af424f928239cc6c08fb31f92093c70243918baa175c4f0438f91160d7a1a6c51324d90d16702816b1f9100a626584c900510d060998d8c85b304ac16c40c181824e2a19ac34506922ada0cac26f269610f2097c13f1ab9001e74d8dbf1c56001c747405d87aa167c0f587aa8027130400985050a1a13fc0008627097e012c0ca9311011a008434993691dc64f4c91a82d3025e01720cad235063e0176169898e8027004c28284ff0a1a103c2dc83d10002189c260838f072e0174771828f0d8a36440ca8ede863728ac51e8a5b0c1628da17cc0ff0212393a16bc12b0f6108c61188f4e85a704ac46a42af826604d46b642979d0639143148e7284633c1c2a88f3a845316d4a05421f926624720f1c1371f8901666de81631c5100a60148059055905ce3428714825f1b14a45407983c613640f184d5151d004e28284c10026000499484ff025e01e20a6c269190904be25f850d09fe0004009862709820534097935b055e08cc110922b0032475402584c109fe143426184bf029a000400986fb025e4d6c43380db046600e49b2872f0fc60c1a0a6c6270026138c00080b502e60534988808d00421a4c9b48ee2829b0004994812f246a0c7c0a641bf826e0b5a0a6c1bf14b102d605a813106fd04be097814d1d6106a605a814f12461f6c3148e82815335746c886291b010206095833480e7054c8b040138a0a004c00080732092189c428932c80e712fc26184ff0096004c000834100e648dc6428269116e0a5c0bd40738c4e130400080130a1a0d7405f84bf09c613fc0d4831b062e1cb417c820f045208c410f80a900e625cc04082d28637000414743098d2602320d4c28f03510b4e36291228027130400080130d1e455c286804b0c4e000425584ff097e242404691651dc60dfc05a813106360b4a009c6b30025091e0a88df6837f293c5288a5b2252292a0d4c99f132e26444ca91291341004e25f84c30a1a13fc02584c109c600041a08013035248d418f834d026e0c220d4c001051e0c240d4824708ca0c420d4c001063e239c01a804b0df6189c0df869712120e448b281a90b650e4634b890900020a3c31383910bde3b8c4a8853b04810e4605a87c70637053c3628e82837f00040df4309869a265c4c884d31341004e00084ab0e6643142da85c50c460c240bd923500250c2618d8317026e0b4a009c4ab0c4e0a3c12085ef016a0b4c0a98151002620c46fb42d393260b4c4cb89950846266a009c0130612054c3148f9286ff3f147a586291fa90d76117935a863f0c7c49c434d9f8a0b4c095946886834c141a0431b862e0c6c16b898e86370c5c1699347118e3b647068e7d04aa0c6a1a0d1cf12f10cfe4b58ef8863f05440a78da6851f527c147431191be270a17cc2a720f20d82123c62706c60d8434a8683056e14ac12342db82564f0a16bc12b1d8d0b460958ecc858b230c2a49044851f04ac76c4247984221e42cd41e1825602d20dfd1cf06bd05ee7f6836082b304cc6be40b5a0223a6a056c1a9110d005e0a78e788017002c235846308d2104433a400b80960fa2000c73d05ae000431382c50a2e0b5c00b86210002189c28884c300960a3c05680fb011a1a5c236837526f616641b1840f06ca01240ac88eb00161e6c5bd40ad8002005c16b828f0982)) (q (ReplayFast.packedGroup 6 0x24d2496c933029624b249bc1ff22ed24d60a48d6c926704dc7c4414181da082201fc03f0282051c6a3492d826a3e22369c12b0da524ae74d892982863d2a493c12b18b1096e307825a8b07160c492c5bd19cd160e32385ed0b0646141204007843e2524003492181b606649b244038abe530a1bec40306f9104e32e919287c717ac1f184128fb3107c3ec43d783b20f5a1f8c12b07e1089e113823b0b9d02561e2809481bf037ca1b465d8cae1974252491f826635a248ec1371ac11eae1e283b91f69085e3d5855f042d0f5e0e683d68d5f04d43574913820e042c489491b82563aa2135c0db04d64d92433c3c50eb501461bd826f10ce014494f8915011e0092489c1091d3d24461dd83c11f39243e0958ea48c5b481c316490d820e042c754490b878a0efc7b948fb806200b46e546af82563a9a167c2cf0d5d03b607688fa8ffb04d43fe490988b250149e6484b878a12ba316c62d15e91abe0ff85f70ff6212c2e7440b9f02120c72b419981b60664205461b82663592204c40908e5017e30d86af00bd17c634d86790be1241e5598b62920347e416948fb95ea0d2458148ed88fe121472a43b387020eca475cb4b08862cfa473d16911ce2d92278c4f109d6139c5d044f1975613c45dd48e7a0b245a45ac45c78b8e239627584e71691238609581371d41171e9ff8b4a874f185c91c90fb0b8d008e01183ae83871adc329933d074e070a46dc6811601235e33c93f4916b0e7445a48d58bd6104a468c29b0c32507a466d1ff23d2474c55e48c9a3d2467c58547498cf22c643408bde850f0a1c56942198bb20a1c0fa82188bd317a43a4871082e71a140b948c39b1a051c7c4427f8c2e52049b1827e9183199423b48bd89ae136459f48b78d5a513a45ad0531163095c8d941a18f1645c40d08414915322345b248a589e2223244fd16b15712236a17905723d1221e81183b0910b3de47bb84811ca5174e26b857c8aeb21ec3a78aa0882b17e420a42c9905a19f42e9857505921c32441c61d26a5216615e93c8909f0f748279420909b116c8c8483b8c1e428a413c0c51e264882146cf831cb212047c5405f8bae017a0b9c28d02e51a1e354868722f11fd609587f4904719e48a2481d840a46d23fec12b1d5d16161e385850ffa114a407c61905362ff2003c12b000d202e26a8834900f220c7a947f7826604ac69b42b986be0d8415c819f05c11fd60998d328587227c0a381411a8508260958eb0832308241618190847300b411c47e9857a4b3a2ddc1331ab511e62dd85c30c7d09fe2e5843e83af09fc84f41d388f2075c77781d31e351f8e09980a88fb7511490889068e17059c70d46df8dbe1c2c75a47c7839e0764783418b831619da3d8c1d9018624fa3d7c689257e1e7e15e879e8f570f3c98b88a883af076c0eb479f8fc20cea3ccd41d211915e62bc8b6d16ea2de20f4c1e9060d1dc61bd9248834f09bc0d389148ebf07a40d5473394b6293c5288a4b28f628da1acc3590e6605946d1456d8ada3b7239cc07500ee344a055c0ab1e990d660b487328157363c7c58f6306b2479405547378c2e163449b46f18e6e1bc47f147378c2e10fc7f1858d11811b7e38586de8e6737d40b18e5c885b39e40b2842c8e5f3e540b28e7484bf097c1bb472d806200b46e8472982a651e2393c6dd0da219d2392c16702da387236ccdbf02d23ada366c6cd0db204549b6470b82a6053c72e46f1879e10ea106c5f304190236115808c8dbf059471346c784de4ad490846c18c4a2342353c6d50d9219d234acaf71372286c1a189bc8d1b019ca0c467b877a3eb2338c69724a918d631a92e28ccf437c3338a468cdb19e48e5466786da2b32326c5bd04f9192633d86c08c874a8c321462da40e4824552434b8bc211021a3c2a913a62adc1a58b02866b0d1c19a8aab06a22ca21a3c9bb134e0d1c4e946238cba1994373460b8d1246422fdc67f0c9117be2f690828ba316ec2e186448b33185c2cc912e8b8f48e404d807d087d04fe6c7813f1db916ce0998d8e87f304ac0998d4284a304cc1fc825104aa34221fcc3f91a15047608e90b68b634efc73c45a184de4ad481e45838bd6160a2ccc2610879164601a803b0875070e0e180248b170a8c1b1429f82a2382a14ec7b5087d01be14e829f00dd0a8e15082a300dd160e8d386448afb19343208869102a3f7c42c40118bc200422bbc1bb12160d7a2b6c1531f35097e12f826b0b9d15a60b58db08acf04cc6b945518aa205940b48da68aa337dc0b18e608a9f1ed49d5454987be444a0ebc1d703ba23c41728ee08847108c629816d187d0f9e349859682b70f9c0ad943c81e70b543ba878101e50aee15d86290fed151e338866c8a6b032c46d452d8ce6153a002c3b9000913e627593fe89971a9499f40eb81fe03aa264c4ff24e103ce07f80f288f307644ac446d8dca208a234c1eb119910162e5840488cb1d2c40740d38d56034a028c59100a1061e346870a818f031c0c3400581960012223c5ff25811116797816d1e9910b672d81671f2d108e0aa815319790a5614a822506ce2caa20dc159083e0172208c077109d0fe61298d4c87ab032c49543d19f92499c7a643c38d264a721dbcbb7076e13ac2738ba2876f2eb42788bbc869b09bc2c5921085b714b429585c70b7e511a13dc5b50b7a09ea15dcedb1d2e) (ReplayFast.packedGroup 6 0x1d045c080450ed6080411285070e82297433586892202134401392a10d9a01140d2863924d60b640b0862902ae07b416b4027808a1b843a0876b08ba19cc33586892202009c06f80fb046601ac034856912de14b493582950fed037e02286e10c7249ac1fc804902c20a0415c837701be153a013c56b0ed6117422d86650ce619ac34491010f3e1f5419e866f10e221a441f8815063a03ec17f91e100d6018c8f1802704260fc2013c5d526c6025c00d8b47004e4eb421d8bb128ae2e9a133c62526c60d7421d924f04f9089602286650cd6115434484d1289e1484373898106ae138c2b5897f044a2a7c5478a6b0142175c2d78a79103220fc9d642258baa19bc4388869107e205411280a104ce403c2d78a5e84cf298c9d68a70844b2a442d78a6c840301143b5866b0d12440426887190c02193c29082010d9a4a842b58225127a097c133823312d60fe2133c601127a097c22e80fb01fa018c03580ef0c02117422d866508aa1a2435d879f0faa47841fc836505fe478c9b1809d012e1c8439682ad046a006c43f887d230e009c41f8803172210ec9ec83ed0da60f5c351886709110896022876b0cd6148434491010d9a4a8422e80fb00d201ac38c8267064a08cc2b4896f24d614b411287f684671dac95086892202117407d80fd00d201ac33586bb05fe0ddc296914300921abc07693630466242c47d891b043e246425983d7208114b622d867306be0ae41b08229055645ac01592f50b350c963ea833d0cde21a47ef812128922d52133c26705771c644be866f10d23f7c4298a41024629f2133c7af0f3d097e2778bbe84031804344910104be24f413392a10d160c9415d80ed06be055c10042bba5420c944c142678cca19cc33586e10639097e02287190cd61a2488084d10d864a8434583250f0a0d7c15d80490d5e1ff42da85c30c52246412f905104ce14b23c2c32509a21e144c1c1570f3d1e1633988570cde21a47ef87852791214e46794388f0b18041b282ed20b61c84351878509f2220c53746c38c021c6433286730cd61a24880856b0dc2037c967830d06ca06d4429898306ee3f6c139863914fe29943618a88930719cc96786650cd61a2488087af063b011431c926b06391ebe1b286010e321f5419e866f10d23f7c46787208c9f1dac332866b0d124404283944f0dce193c3d74981867a25223d7c60109a246ec0a087af127a25fe0409363063d24f65478a85101629aa3d7c04509c6180449e866f10d23f7c39083650f5d24f619e87d48bff17fc9f849219506419c53b47f589622752331c2b526c618e417782c3845208da0bac17505850aee3fe86af00921fd431486631231055e0d28639120603040ab82ba8feb011402486af0ffa248431489188467011411941e183c21c964a4835d01010a1e1438ab08e17055438546dfa3d229a22dfc5bf0dbd058636f8725029e058449e417582c205d43fa496f809225ae9b18568926729a42218a7690231a6ca2f47f592de36ba3e2c6a315d51ca634d86a315051b4e5c48443174915a62b4816d0ad21ca40b48dba8ad31b4c0aa85688da71ca475a4321a70a0c82135c04501021b249b1936b063d08ce9ad823304d51b26040894526c60f9a258c98f06d626ea06fc6c90dc21b5406f43f185b21b4c1e285210dc21fd448986c90d760c7417f83f10062073c3ad431d8fea1b4c1fc89130d760c3431c81e524260c74240812b223d037e1e780df22410c7616c83c5096220443e282d703b20c72482c04526d5221e02292be90e729e42218a6a90af296c1a78a368cc708cc9ad436986d226ea327c0450dba0d5a025c3bf00950f9e1b283e68b233f64443454f8b22153a305c4dd287d0be618982f88b7f055439245b788b6182a2a3c5ed0a8d14b6332852c86fb01f41be45818e8e24ca2acc4d320ba428432583db0c9e21cc267454381da2732295c6fd10ad14a6272855889e30f3c2c042db87762412025c3f501964dbc86b8452808b0114025408587e6114a022c08505b6144402294d50a2616fc2db863f008a25ac63742db810a1444022852b0a5216fc2db927f0b2e308433185432982141425a8cff05b613c24bec009131d25ee17782e092f327244e6898f138e1d5c4e2497586da263a022c045070a52d24b8c22b255d066606d8199290125be0a38d0692db4ad4321496b8256315a4b4c1331b0d081e5b08b4b16aa2d8c1038b6492b70ad4818895b060d259e30a893892cb490c49c442f8242047c5904261885e185c130864492c7127424b868292c347d4075495f8c66514a4aec07d2821256e35b93b305c1256692c864692230f1448848ef855611d23e3c1331b05160e2c1861317f91b663e388ee8aef18c431b933a87cf054c36c4007863e001c52b830103c20f9c2bb495792de295a4aac1331a5924f670e812d1a391c3e3879084840324f40a981651c35005600d8015003208044024951824629424a7c22726760df24a4c1350411251e0958dae928b04ac75b493d9d4a053c72849398c8e4a043224935803606aa1e9d19507a611ca48cc13502563a42460c3c7078a2462449c8931489166698c83df2422166232bc6571181224e0918a8c8813012c204465d9486048c545418f8d56128c32e84a50076224c0c7414186be0502499c6ab0d0a4412461cf61029235920a5c8c30296))) (q (q (ReplayFast.packedGroup 6 0x84697f89d30a8a138c2818197067a46ec16b82a8832f08444e489c71386065c4e5421193c6281c508821113fd055e8f491d3173101f6022807d02ae0d244be92d310ad0d260ab807d088e0d241a7812116410d3e022834f0dfa0cbc0908afa80fb13e40ab807d075214aa296c39b0d7212821d4c459221a134452d8a4b14b229442e985e123a60f6c33c8a4d10e213ec1d48a550a4e181c83f884506ca07cc2968123147914b62a7833a8a57297427cd4bf00fa134422384f902422cfa27cd1d310d23f7c0908b650d36400456a811f23c22c82245c12111522d2a213c34b111a224a1a5ca5f069629da16cca4d14b6293c4528a5884cf4d8c04d809d0c72006403180fa841728941a88a5a833f0d24511415784ce1534013807d0416099c2688157067a0b5c0cf897c85af17b40ff852a833f20a4213825e82af009c03e82d70a0e082c13384d102ae233a0b0c2d91521055e0ab80450bda1a5c91384770cd619cc22d8015004a4c3c0cf82e105e618e49b182ed02c1055e1ff815706432f2c2748bd484cf082c01382d70a0e01f4268826705ba0c84076897d07f24d8c3318568864313e41938a5b0642122a27cc3f926c615a431c837705fe1864a0a42dd83fe0b7419e92aa85bb4e1426882dd064e16bc245c3b7124219e4446852d14e10b769c2850709a2166c9b1856923c20d9427c82dc84cf009c10582d70a0e01f4133848b085e25f2245c4d1085e0c9c52d8733064345ac1904267808a185c2f684d10a8e07fc80f938506760ce41f28365067a0b741fc936306ba09fc21d8fe317ea0e6c9c382670aba157c18680ef09f21ca438f887d076e200c542848b151d13e627c83b7088d13e638f91c123ba1f121dbc87b0e9e1d4c46442dd9702055e3a481570c81082e01382d70a0e01f4268820b06c20cd416e85ad05020edc63084f90cf214b4596811f14e116b61b083a700910b760958f848417009c16b850700fa1344105854d074e0b7419e804885bb112416e4555950a139c5474449919e0ffe277838389ea2d5216ec3ff17962f542748a9e8417011403e82d70dfa1554224833d068e4a4c3ea9227056e1a0c19c833705e2234c2de85cd04160b741c183b124e601b485844498a0e134422485ad10f61d3c466859b26c6026c04e801900c603ec31c85af94f2183449e45ad8a0e166c9b1809b013a006410580631fda03ec1b286390e521c7a2cdc50707f1155601382d70a0e0e9c1fc454d8b8e0a02296c5a3024229ba224cb8107ff055c46642d7804e14841ff82d6888f04845b3442786922c7c5909183164d0c861908a50864f0c9c54f43ff8a06185c3928bfc87b301142f686fd002a1a4c10682ab08ed0b5e16b83d786c22522190c3212306048c5204321952629a41088a8285af0b5c1b1894885af009c03e83d70a42489c16b8a5b244e0f6216bc2d709c613441ec872901020c8404d833d041605ec466836523590f661ec808085af2e04271832705ae0f669b1809d00c603ec18f42d789c62dfc33c84d100920cf45b4820705ae2e4c2ef8abe87af148428185e70d260e461c8933906c64a4a1c8c0450d26179c2a686fd244e068c40287e108ed0c9e1eb8a9085af0b5c0abc869102a055a16bc7090f0e19e45ed407da5fe009c3a5852108f61a2428182d70f3a0d7c35687bb289e164c19388170ed601243399363013601f439b42d7808a009c3a585210a061a248dd86ad257e513c193881706c61f52103d14505ad06962d692c308fe084a096c9e32306276202fc67927ea21bc4168871107e17549618555088e4e0c9d88031039a112429640278466009c02f89d3139204b44e8898f13860694092937b1375069626884e30a0e13fc27e8206825b13443a6852109c60f64096867927ea21bc4168871218626441c889a3034a18047ff855908b2264c27183a90b36266a103c67927ea21c43f883db2252081c4f243d989a2138c283812d0cf24fd443888690fe23f7c8b489e307b644a44ff84fb13e6081e30184431d9a0544213412d93be156450f405f804e017c5b3805f0242296a02fc12d07fe29445b2805f023e4dec590405f89a219e49fa887109c613fc27e8b4b167e23ac1ec805f040d0ffe268874d0a42138c5b2867927ea21a47ef831da2d22da2096c4d10b5e04b4283874d0242048c9bd8a3c84271a742ff412d8cf24fd44348fdf10e21fac2ea852109c645a410984ff09fa0484192831d0259084e271812114da084c27d8a7b088604b6766812d07fd16be0908a588b3715c435c92c68a9f197c880452d8222212a244ca9f0c0224f21f8d3a5166d0fb654685f115210f5e54e8a6d22522a1a192ca6914c2297c33c9458863b13fc2718933088644a43d642d9824222ea16bc121150d009e013823285732d8c0908a56855b25fc52b4233a3d6295a112c80b1495084e5438a91153e29b48cd85d522b619bc8c08b0506a2227c5b9415794ba2d745b49457168d009e3449101004e055c3a081a5040227544e489c30ab2274a100c20113fe13a4503420189de13d44fa41ed940a278441a89fc834b265c4c889a1132a268c273855882af01143449101004e14843b586650dce19aca2783570d761484271856b01bf037c47c89231cee43a445c40df8722265c4c889a1132a42742ac8819134620fc05093ad1325009e3b58201044a) (ReplayFast.packedGroup 6 0x2961278070813f2044052809f10f64282052ca0116f2286c8c189f8813f1d3c8378211025a19e4898407193fe28844f18a072252287a028c9d313aa27244e189c700e22742003c045004e11bc233800700a213f4358877d212a0bec047d1890a022422028c045004e11bc23380070df6134404785210e861d0402886b3049a19d41af80ed05820afc02486af07b24d8c04f80a512de19740fd85d5149a110c20f832514c5029602286fb0d6619d4126837506ca0bec31c831a813f188414e408f808a001c283802708ce0144126814080a30114013846f08ce4b24003c051000e023c01384d108ce029452d809f0a421d34004815710e2430c0568a5d0d72128484a839b079609bc07b82a30b424ad430b8f210ad61bbc52a40ad82c20664449409f813e2a3c0918a46813f14841c2819f013e1d341b08049074e026c04e935b0b42006403182d90d6a40d425040a5804e11bc2338051000e023c26880a5015a215c02285210e9a065454f81e11fee24f20f0c0450bda17f4307860d0c0e407c51a8a79152e0f9414d896c832b01140568ff714ba06540ccca4f230629420caca6914762a343f78a8282af474c36f40ad808a0adc8be83530d060bc481540a5804e11bc2338051000e023c26880451fee082c29083850e9a027c22483f9074e0b6204fca6d153e2a440ab8a290bc2027a038c6790f51014601380070a421d2c35d808f09a201f403880a50436227413780ad06be012407c80f700a1029652e80a509122a62052c2bb057101c6004836100921abc1ec891b121a026c9ad80c5117201c448c880921b2029c052841f049209541bb8f6e813f021c8328400800f023c0138199000e027c0ca8507101e138c268800906ee05841c889450bfa185c2138666832b06642838027011e001c04f85ed08f60654283846708de11dc2814195808a11ec30b84650329027e116850709a2119c16880811292249c0b0823f124e020415a88d304c2027c0f082ac847f011411d833d09c608fc27d81fb129e0edc2fe871b06961a6c2e98a8c847f1ca432e84890c02428c1f6422d8a0e46ec0a040078332009c03e80070bda0114283846708de1c940298ff70a05001e283938508ce11bc040872526c601144a486fd057a3fcc35b93c926d64d7c00341fb90e62a620ccc50707ae07ec01380450dfa141c233846f1fee140c0cc808083f707ec28383d683f7141c047872507de47844ab409f90f23f92047c31d013e14843a5802708ce0b0c16e830103f60a6c04786191e42168411f93630c7215a417f822c847f0c0414d81fb0bda09047ed9184811f01142f686171e420c841bd8771048208fc9b1827f06be18e42b4808f0fe625ea190c6171e4217b4382843926c60f94190430186ee0a5421742dd86c2012413383a726b61ae42d084a08587009c2378467013e0c74161830105b90c86924824085bb011423784670a423fdc3a582dd050204841c14301808a4e140ff86fd0a8e17bc33a93c907ca478402285ed002a185c42f830306021c1407287e7004a07f432142c3808a0b0c7fb82670a9a0fe2161c045074e0fe47fb826b88922da42748b5c82eb05d44504261808a1a5c15a83570585027e1358507063a009c233846f013e098440783770d91098619a83610092026c04e935b003a019c03286472546259430c8377052a243a0ccc0450c2e4d8c9ef81990d8e14ca04fc04508f611dc3df85032422185c232809f0bda065659182610329027e19a836107b2012404f895d013501f6022807d004d09ae1358026863b0c740138447008a09ac1d4425f84be0c82135c50708de119c37e826a88ef011427d86ab220e016c1ab8589094d10be2b493630fed0ea6290807d0e990d465e884e9178d0c76217802708ce11bc18e888729390c7609083a9167e47ac2ea84e309a20d444348fdf063a2d921a8d15b23a614bc1a8867915864e1458543a9808a01f62378467257d009e1d489d30752270c1d4807d004e11dc3a1852109c621ac4e889c92252271a23bc7430a4213fc435868912ee1efc2b58978888f04849cc8b34833f0d440cf43d980924d8c4a343a980fa009c3a1861525620e464a4872517fa0d821a7c42f032f254451e407d80fa065c4e942a98c0e15bc9634197804e065c290874b00fa0d3c15484b113a2270c26885e1072219b2154c4d113a20aa41c8c98f06d313bc4e442a98552270a1a7c07d13a90d264ea81a906910cde4ea82d793a204b40d482a98bc219b44ba81f7a3c226c20cbc07d004e134428381f7032e13ec4e984e305520cdc16b84b10cda17844e143379346281c09289c08553275416b82a9101e26c44ba866d29422772154c337055222344e2419780fa274c268802700fa141c0fb84e3032e0d261a484b113a219b42f0812c869320a450f89e3140e208c4ff412d825a276a19bc5e30bc226a216bc9df140641c44f7419789a2009c03e850703ee138c28189d5032e0cf41a489dd05ae0aa619e82a9056e27443368365066d0d2634987d508ed065e28184e3032e179c34983d9072108464ef8a03213a27ea0fbd2ff04221a243df854509c60d245108bd913c228145078a1713fa26fc22b83db0bba181c26788190ea250240fb89b5101e26ba1a4c2110d121efc2a284e313ba065c4e58335105219fc40791bb0a8626c43508369235d)) (q (ReplayFast.packedGroup 6 0x204c7a78f37071a15ec87341f183e21e8207bc0f70d7212e42524321881a368a175cb3d09d229b210dc2eb0949058641784bb011e1d2c23d868908b24bfc1378477043501ee2f583df0c2e44bc14e807b25c5023e19b874b0bea0c8426e833702c20c9c2c9874b11aa174406e808e866f0cdc1a4c05700aa060a0b0c161066f1d2c260914686431304003c0070a45058619385930e9603640b0808e844337ec0b18e6a82c3130426e874b02c20884a0f8615225e146421b850282c303643a5847b11a20582110c4c10e961ab419386890c6611ec375921700f608841908408864f1ab43dd428f851e274a16cc0db12e10a3e1a189b6850312dca21427d88161472007c4fd001d099e87f837a81eb258407a425b8a121414003423f9a86054c6b841238d4a048a0f1c5d72759070e37e831a8077194c01d81c283a7102c29141b38cf21a6c3e8417b8816146a091c39d0a4e1bdc22b83dd10aa4aa432a87ed1162169205ac46f06a22a6a04dc6a3106e139c22b8486810f08fc34784df02f61c5404383550e2217dc972912b248212fc26184c1096a02d4147850d236e060c04d8065017a2fd406a868d11be06cc17e81d3073209bc46180210072250496581e30fc60be422840b58bee240204dc23f0d1e137c0bd8715010e0d5438885f725ca44ac92084c3098212d4147850d236e060c03280d50d1a06cc795809b0a9a00045c58a6709da2e1204dc3d11dfa2aea043c23f096a137c347817b0e2217dc38a92e52256490437c84c30982021c116835d013602748fc80190d1a03ec05a831f0cb9021e11f84b509be1a3c0bd87110bee4b9489592410986130412d8123051e14348db818301aa1a34795827d010e099a13ec00107a20a041f84267880a2e2a091c12315820004562425b847e137c347817b0e2217dc8959241098212ac133812304b62b02091c1231135099e11f84df02f64b940438b3f0242292a043c087026e363212dca27155a2b0c55a836b10e908fe26f868f02f61c442da9241096a08fc0008a0104b647444de425b824a267211fc17b2256490426084b50956275412789cf13a2483c4e5417b896a130439e817b040e142c92084df0956093c4e789d113aa263c4e389c911ce23a422b887f10fa3f7438b87b7100620b44d389b72152196c33e91e102ca058c85686bf136218a40fa825a840f20444ff869f143d05ee39e85170a16137c25a815702bd05d60b880cb192a357206fc113082501c684b84dd07be0fec21f8f2b204617042e2835726b100fe33c914c802300fc224840b0022141437f84dd114e037a008c50524ea0d9444588510d66141484d80010df61bfc26884c309ba11ac231837b04220d7c34a870b002100fe26e803f0816141422484d100e2229c0abc26b119d00fe01f840a827f249413e40518d6e0c3201fc50508921bfc26884c309ba11ac23184bf00a208fc34c817b066e04fc01f885702ae21a47ef89490e1e162c32280530bfa153438d8326807f112428284dd097e0144261846309a20cdc37e846b02ea00fc0ff91fb05464f9c482936302b500fe133803e82eb112428284dd097e014437f84c308c605ec09f84d1066e0cf4387858b00a61534245874916d2081c5a3413f89a20cdc2358463047e1adc09f8949057a1bf437f833d06a60d242a682d9064d04fe11f86b7057a1bf409f823705e247ec81b91bf069245fc0ba413f847e1adc15e86fd06a60d24133854d027d0d2630b844708ce035c49882a482f71bf430c880f1fd201bc233836280a3137428284490dfe134402883770692249c0bd43498dfe0d22028c4dd08921bfc30c880f066a0e44028446788ce191a04fc505081501c637f824f013e01c2233c2b511a621e449c417b8e4a252445389250ba205ec1d3854c86a3119c1a84011947228c4521801114cd11be2338a8109ea139c545446789de13d45dd44498982102a223c61711890a064728280884f1d0c2134443a02a440a217c0f90049109e27f85208817137c0034405824222fa200c88511da102a022c04512c50056022801487f301144af43ed808a15da1ecc0450b310f5e02293ca844f0114113427f808a09fa1e5c0450e4d0ede022863487530114353407b808a01ea1d3c0450bdd0e2e02286708713011496d4383808a521a1bdc04526d90dd6022936486af01144a94223808a088a1a5c04507110cbe02288ca864b01142494321808a101218ec04506ad0c6e022832e860301141c542dd808a493216bc0450ef90b4602294808587011495b42c1808a409215fc04510090aee022905e8573011464442ad808a1a0a14ec045267509b6022826c853701149af4261808a1262126c045239109060229296847f01147f9422d808a49aa108c045049907ee022929a83db011492d41e1808a3fda0cfc04524350666022886c832b011487e4161808a218a0a0c045207d04b602285ce815b011433a408f8f9622da03ec0452571001e26e8006804f048c51f4007808a01f437d802708ce11bc00384fd0d62023c9b59094800f001c05680df93a6271c4e4898f09d2270c89489d0815b011403e882b0df6009c23787410a420d5c2338007015a4d7c61840ad8e8225dc2b589cf0a42138c35d80de814b0114964407d800e23a4022802708de119c00384d100fa3fdc05280ad03da183c0fb40ad85ae) (ReplayFast.packedGroup 6 0x8ac153421d878a3dfa067c0cf1efd07967aa8cb7039e07640ee8f0d1e5a07947c641f180660bf49568f7a83cf0bcc78641e59e4a4e4419241c7831207940e38673035e4b9c1e784f107020eb423082ab0d81022e2b281e7196e03741ec8f83078208747aa811905da07c47b88f7b05ea090472c848302ca022c2b1421d87b23e0c08883130032008410e92e704563dfc6b683f507ab0f54922446987d611a221bc6b121290fc607f802f0776535a1c1c02126050b0e0b581671b3509ee13d89ce84df1014291426b878a1204586421988b209ba0c3d293035d010e21b836b24820cf47ee868f05864784052818704d6010c52e898f12ae0a9c52b8a2b144a233c473804710fe143c3d98f4702760862021d1e124823f74235804284d70e0c4208747108617d430f4043830e1a3c05292411fba478415382c30e2e010c13580470a1e04dc7a340439fba010a0c3c68f014a49047ee91e1054e0b0c38b83f108de4d1c021c9b1067a273c4d389b7138e2754300836d03ea1764391887f0f6620fc88780431396064c0c3915688df47847ee846b920e47348f08fdd120e048413d43f1a3c249047ee89571fba49048f082a7268e263a038c4e300e21532052c37107e20292233c4750c3e11ca231c56f0ae22ce2154c6b90551112622c8689120a2272222c137118d0a663128298886f021c8a5442f89f6128220ac2ab218107a614a84bd14b9077e0ef81e888230ad434b937706f5103635c838a88170f141e48fb082f312dc0bc409f8a0e1454288817a806b00d404f4171806a05c213ec03504f9001e01a8006834300d40d0417b806a05ea12dc03504b5102601a842e802300d40084405806a102a201c03508910fee01a88ee87e300d43cf406f806a01ba151c0350545087601a821c87df00d420a43e1806a4e3a1ecc0350b91003601a800c872b00d41ca42bf806a0afa1c8c0350fe50e3601a9322870f00d43f0436b806a1f521aec0350f9d0d5e01a87ca86a300d43e4434d806a1f021a4c0350f710aae01a87b480f700d41f04057806a0aaa012c0350049015649b9288806f01ec1ec4035915a015c01a80370692015428382c5026e226218fcd2902c6344202bc349006a00dc31c405580ae015401a803703060c7a1a5cfd329063eea19bce7502c6381a196c1631b510c567c9841d1f1d04fe30c813e861f374420e8f108613184c90f426fa4de464c23984a10d2609ba182ceb702aa3e6a142cddb083a3cfa13dc2851361098632483130ca107e63078722824707e4091409f8a12027a066c10d019a2222125c16d02ce3942123c1671c8d08c65b28b690a7a2d7a0e5c9c9024a26ea0dec2471d6d062e72b814f1d5905e6263834a82eb0a6c16e85be82e31a24262875d08e6188c27087de825f098425440f5849603a2075c4310b71031e4519327140e13b44f94023879e100c2af802281170b1c07a4047808e022c0858f448117011c04581071d35022e286808b096a11140758f4b1e9a133493a8a91026e06a2045c0470116391408482ef1e39011e075812f008e3d1425a80471e8a14347a180eb1e9604dc1844047895603ac29180eb095614640458e45018e03ac7a58c9d063a3d0c1e281371e464c2c3ba877702f211f43d18d5d05de4b2c00f82f31e0e00c40238cad29ea072c7a786771dd1011e7838c9d008e05d40b8824904f648d42d38561037a0c04774818b0461031e0758f4b018e3c8a0a0c797062a2032063c0eb0eee1e540a08e9b12560d5c0634141861e022c7228f1d02f235743bf8813091e3d3c3bd8c9d1e860f14256847d25960cb417e90af0db2237417f8565060a0502196cc9d04590c3e0bc8d5d193a3d0c1168170818f031c0be41798ef61d9c0758f4b11ee3d0a075c0eb1e8a144c7a183ef1d36033c063928e81d7022c72280370956102c284817908fa3d0c1e28f4d193a042c1878d5d01b208b417e8ddf02e2107c0b59221104e1dbc1f58779013a03ac074430f9e8604cc184cf4d0612377c20f816b1326521412743099286093a0bcc1791e86074e1e29308834f042c25641798116391401b84ab08163d0c1e285091e9a327446c822d1bbe05c420f807702d6029c3b790dd065a12b40888f1c81d70cb40858f1d026a3cb411a88dd0cc1022e7a1808b1d36033c9c9408b9e86022c28485131e9a02547a2408b9e9604dc07f8f4301d21dd43bd90d90ece022c7a28519078a4c2423e84831e7605e479b83f310ba357406c85a702e203ac19b4179a55a16e46ef817108324cca045c0ff026e03a43bf87d30eea1e347a1811b0a1a3d340b384cd24ae24ec045841108fa12141f583f31aba377c79d91f11e6e036448a834d034d05260a492470dad022e184813b00ea0fdc3b0808a825f3a6c494898f018f05e464e80c7129604bc0638e4506ae4c32097c22d025d031e0bc80c7006e074a063c10702f2054c18783511e5e3c74988849100420bfc0a883ef1e0e1b646ef803106ae0d7491a93691aba3cec7a183b90a0a031c1fb8f4a86bb10cc7a18f3b077224fa1abc0cf1e850d460aa8f4c861f054c1778f2e802b17b400a40eb9e8601a4089811b023203f406c8f45078a05c478e8e45061e3ba407587750f02253465f40eb81d60e1c1638f2d201608d449a430f861e0b34780433781fe4d3407481c90ef61dfc3d089150fba)))) (q (q (q (ReplayFast.packedGroup 6 0x4140eb816f03ce0a141f881cd061d079e79c8faf1e1e07341e291da82df18241ce88611bf641540b7887d0e45075e01a8b5d07fa2b820bec1dd006a2c240b0854d03ca03743a581dd0c8e1b740b0847b0da2099c2c69273169200d43a5834a81e7079406e874b01aa0774066813f0c8e1b740b0847b0da2099c2c69273104a02f4032803516120464047817d03ae2ed40798b9e83af075c57987631785075e08186bb09ee0e84190810503ae0c8c14d861f12221d6c2b184831e72073478741d78c5e2b62066c1e503ba1d2c06e864702c211ec368858d24e6035406c803505d20654066417d807229ca067c39d09e60882066c47b0c8e0ba436e86d104ce20944928b0906460bb417281d727d60cec1ad862d0802033c066817d150d07760f2874b011e077406e88250c8e1b7423341dd83ca04643a5800d03b907963a5826e83bb188c05b41db9da23b0c16d8e2883271e6c4e940078982001a012c4c109ba02dc22e8689109a009429b850308e60e4c0ee81db0982137423983970bea064c19a836101ce4dfc0cd41dd89ba17d4949865903b70f7c16f809306ad075613993008327130426e8473134e13742fa833513a6178c1b084c1070a272c6b7867f10e21f347f38539136e064c84982e283a7177c2fd40378bd600da0e8c743283d07260e482d2836f06dc9948043075507261f581b9a2ae4d240438798836f1a441aa834f0d220d54474419d854e09ec02340b98172185c0cc4197850e2d5a0b8c06702e1061631d83b680bb01dc02e4181869e23a20bec71903d1037e08d80de82971bf416741498776102a07bc45901ed050641082c8824f01dc20d411189ca22d2087c6f5109d041e01687b081eb0f6428c40cf819e3dba079c4f5069503a632f8cd881cf04dc48f40cf9eda3dac7b48f6702160de424f40cd8496395c0b28f6e814f13f421b402780ee30540138c4f02a2029a013c0cd182a33d40b585cb0b821bf421f8cdf083e009c53840cd8a1e33ea053c6fd032d02361c8824c80ef01dc11686fd069d021622c82d680ef04cc04c810d1a4e0d0428b87c70216143c457815902ce09aa027c06529c1010609980e6806700cc0468cb7045a03d4019c03300ee013c020828d006a24b203bc07700823e0c0198e5901fe282a03bc041043a3e0a027c04f006603cc72c404f80823e0c0198e59005e013c9988f7e809f00cc72c80ff01d21dfc409877b0fca01047c184831ef60a3423e8cb7009e12cc35d80771d6202147aa93e103b2073c1e78f2d1e1a409c011821704ba0fe2042c04f039204640538f8d03b615fc79680dd122a14247ba8f7f010a3e22053c1190066396407f83cf1efe156c1c68deb1ada05242848f8880ef01dc94740418066396407f80411d62033c053887700822522053c0411d6201de019814f1cb101060198e590a1a3e2c0b3898f0a26046c803814a8067010475880cf006601dc053817d0f2a1ddc02092831d61029e02081071d6100ce0208eb1006605547c54077841201067bf80331f1601dc6f5841f008101de03b8cb7019901060208f8302163dfc1e28113030646dc06a80d9008e37ac6b680a71ee2095411c81d9039a079c7aa40a7808e0bbc17f8f0d0db2094c11c4077808201dc23e8f8303a63dfa045cf230efe08643e983eb127501de0208f8302164b2c071801900663e2c65b8f7f078a043c17e8deb00ee05ac062841f014e209c3b783eb0cc24df40458d6d055e0bbc16e82f31ee20504786410f80663e2c65b8943049e033611682ae8083144c7c480331f1612d47bf8cb72596038449680411eea07b4359824e808300cc7c584cd077e0fcc09384db02da207c7b8877905de03a40848f5480670104286803281173d540e781d903ba07540c08f0d1e5a3e3477a808b1ee900ce01980cd01eb35b40658f7e819b00cc65b822d011b37ac0628f7e80673e0c0668d6d021e3d540888185033a3dec01983bb195a07640ea81811e5a3bd47ba808d0a6203d20cec04101b2043c7aa8111030a044c2d3821d05fa32b40e481dd0f423e32066c10f1eaa3e0c0888185019a3dec24d821d1efe0f541fa8f7503e2060465640cd821e3d547c18111077600cc0dc8075030a043c0c080cd1efd043e087818580821424496414184ae05a434b82930dc6083c3b787a70ac23bd496a875f0a7e06147c681d12531043e0878deb0082044c1778f7105e63c3412b89b1236e09e2087c041021b044c94a40cd833a3dd2020ceb103ca03347bd82f51d62033c4a48f55021a043c7c1821d036e10cc95692351eea3dfc6b68141008214d20dbc10f1f06087475880cf12920bf40a0410f9d623d5408680cd1ef60bd40678949022e043c0be879321b206dc6f5922108324da401080fa836f0f3498180212621043e1e682f51d62054498883831bd503364a48eb1196e00cc0878117048a3d54189815102a64c449828deb1ee2007c00c80e1060602b43768047019a06dc1de8d2f0cee3e32189ceb1019e252494742459d620796067894903ca4a3a087cf8307763ac40878033019e25240a081e502fa1e543bb8f23080a3e220f2c153062505060a08f8283033d540ea81e482833ac408790e31eaa3ac40878181028209120f2c1e51de90c4e1778f7085eb252475880cf08fa124424d8f7b00663e0c1dd8eb11f06043c86484ae8457) (ReplayFast.packedGroup 6 0xc9a02ec4e309fa29448948a4e803b00d42868473070a0024937850f02e2439429b800d011215ac5288a4f14ae296c4c784d7003a292c1cb87a514a50076271909d0ab2206452e87eb09fe17945264009806a14344c7806b0a1e02240048fcf003a296a004c0350a1a263c035850f0112296c004801d89ae2942004c98f0a1e00d42718119023601ac02e8473070a022452d8009003a0e5c52985db0f0e21c43e691550d7a3d8200ec06b0236022452d86790232263c004847300c601a452585e10e1221c443487cd102a00741ca845520ee294200ec385131e0464031806b0732294c00e9155012e1af44614009867a0024365885680bb2964937944e806300c408985151a5a046c01885151b0e00c428a80351b1e00c428a80951b0100c6018898f01a235f402e81131a4e03f40698d890a1e3632069c0c50fb10346018808b826e263a018c03102ce022c6c0850f1afd022e018816502ce058c01781090232046c03480d10a1e022a068c1091b1a046c6c3803102ce058c6898f230efe204c6c78113023603f403583c5095a11f42ad881a811722bc6c28d631a2235c407c8d5b03b2034499840318212044c08c811b01fa01a46928d1b01a6349c791877b0efe204c3e98d2d01da143c694816d12763474247808b1a5603e468c81d91a4622e435d8d1907d60f141f980d1034e347c857847f0062348468b86c7042d03b6682850f01d9042608981090a2a34b2084c167021103e63ac80f92409042628a80351b1d03e648182690bda0b02076c16302d634a2069c1371a4d01e603c800f09be4b940dc400f80f200940c19349009e0e3400791b7008e035405e948f0c36034c076816b0b6600d4078c137068103b60998d1281a7076442b803306be0d8c19582bd23c2083c9e480d305fe0be44aa82fd0e7203c43c187810f1e467409489690a2614341a084cd0b65034e0ec82fd01a61dbc3b990d90f4e1ef40998d131a9e04dc0848253089e46745198291258628d2069c7390266344c99a8d4e816f05ac0b38da6816b05b41614079826e4d24027838d00f2143c28a88ae815b1ae490a830a80f3143c28a8517007a060c06a80bd2692013c1c6800f236e049c48e87c700ba4de40ac8109005a07641e280790a9a08641f5935080f3145428b850f1e564e5c10c815680e342ec1bb403d80e21cf428785152692013c1c6803c80e34d2403880350a1a01e4044d2e522ae1e6203cc071006a4d24027838d239e061a038c0710a32137c01291b72692013c1c68079004a46dc9a4804f0b52259c2cf800f16f2222c04440a98b5242e447e408986be03b49f040798b52259c2cf838f015101c60439349009e0e34289803da6f6061a012c00f1056060c06a9349009e0e3400791b70d5a00f437c86850e8e17d42c086eb065e144c28685e902e607243f4836f23ae211c01285ba807b1ab40c180d52692013c1c6800f236e00f428a944e807b1ab40c3803d115e513c28b868908e602dc29b845b070e0dac03894370a9a0d8c9249498807b1ab4287944e801f46dc9a4804f03060ca41c68147001e01e42898515007a1ab49a488512352473c39894850e7616a417785b50b8a0d7c07691030762090c8018401032d00f628a804702fa145404486ad0a26035405a80ad02fa05bc07c8515028e4d2437c80d3031a06540db803c815b19cc10d403d8d0a1be435680ad007a04bc128843b03820a542b341c194ba28b42758a2e807b034c34286f90d5a0bcc793803d25d2071c9e841b78d0a09e40e281c105e6440ca5884150ae5063634280d526920bbc1768377031a1c4c1ad8299088506362da864c82fb01f405a416f8a2a16ca05ac51502ae16ca044c35f02f901e6007818301aa4d24027838d065246dc4578025030e0af49e482ed26f61bf49a4807925ae0e24224854d0876220c1c083ae80f322bc0a3851908da12ec3f180b4804b1cec3a392310a323cac0b7400f8a1e46dc02783290d5a4d241c690e5001e1a242878035036e143403c80b708ce150429d818706d60e1c131400f809e0ca4356850f21ca1a242868035236e060c0a380d526920e34944860b0b6e0224a5883fb004a003ca3b418786be03b4073417d81da00ca0a3c00d0e9611b432340a98152051c019414b93f22eec26b8bc48207052c260810282df12ec2a6414b82f605bc95e823d02060c8c0a5416f82f61b2c11e92bd0297013c0c3413f83b2073c781410382061b2c09f403980720bac5c6413f847a4af417281ff02de4f9c3fd813f03d64944a2a94b90cad04fe95e81ff27ce040c0b7814b241a1d3411e82e50db21adc09f416f820648340ff93e702961fec95e823d0d960b94a35859711e21d3409fc57900663d946c8813f028e4a1209fc2cb0065040e0ff92bd047a063419c40f3848e3d4a066c25f0aaa2a7a03cc4730a1a10d425a80cd1072103c1a088af11be2cf403c803909d213cc5c6904317050336043847280732cf427a84e714c500360f2874b011e05840068465202e037406a86470de21b7401a8466801b079408c8039001a0c9a01cc1e503ba037406a80cd02c21d2c01a8b090c8e1634939854d0dba11ec368826700721d2c0b0834b14dd033607981e501ba1d2c06a81dd019a04fc32386dd02c211ec36882670d76163493980bd006a2c240be854d020615ac01a83a10642)) (q (ReplayFast.packedGroup 6 0x108c2b4822d00920316021828f068e47ec4dd40af9ede054c75640a9896a1012016c02d00110116098813b17c500b6021825b09f6003c01684e3246a02ba016c043008a0924007850f0a1613ec12d84e30152041409b82c5027a125c24e849b02d206fc0cd84450f560314177891307160d8c107822f046a4d1c479802d1ba9041637e802710ca051c0988105023e0484596414782623122082cc45083a3012022c105008a010c56a84d715bd04160218045001e143c27d825b00ee04f4162849b037e041420e812b1d8104160908ae6808b010c007850f04b6041403b8045027b04ac6dc4045808613ec12d810500ee003c28784fd09c6028c08f8121058a2ec45d78b2d2382011443d947d160d041602184fb015248d40a184e304b6003c2878159028e47040df887b0e9e142c23e81050146223c89e8121027a05ce0218baf1ade2ea2082d1c111021e441b281771b6e04141e28a0a8153010c007825b015105c60218b8082b3010c007850f09fa096c0ac804302b6011442c415b83d211120acc043001e143c27d825b062e48d404c4147808613f45c084fd0283135c5b4412fa3ee148a096c077058904a60218b66801f0024021800f04b6049e09b80770a95003e021825b05a6010c0898491092e503c0074119887612540ad405b8086016a087c0a12909042612091d4820304cc6c240fd80860d8a07ad2bb0d7e2b1c4e540ed968250ac38240e98a3e174407a847881bf1bf415e83390b7a17142e68199087d036e04f804681a702843a640d186ce0e740518dee81634d24027859e80b70cd402d40af915e02a62878098814302840c040a58eae15ac896846281431cf41b882bd27921a5c0524097856e0b8204ac16702d63682045cde502c6392a044c37d044d021e246840c810b290c0518b2e80c32b84030808515a6139c56a4085a0fa2b6403093d515a213ac56a4061a0fa2b64a2d91dd0e3e424456d8add0d462b4438e8ad280bf18c431b812c805f03fc017405da7aa055a02dc361006500fe3fa91e1136225d44ea402f805e449201bc3e70379007606f80788013263c0458009007e007452b8a5100ba1a2402d8a4f2876293402f87bf08f6295401b86070449017e00e8a570e96017202dca51003a295c004805d00be263c04584590d56016c3a28a5b012a15f43a980611499016e02e86ab08b2022c01f801d14ae441c02d847b22220f2c2b58a5301d20e143d294a514b5017e38c816102ad01760048719007e007452b8a5114b21a6c02e84e309d6055c526924100be4f5452d817b14a6295433c85e7212e181c525947f10e2430c042809f1682014c2b591b70aa6044c9fd40858d2600fc8c9405d80122964045801d14ae29440428a4f23060172042c00914b21a6c04281810dfa296c4c7800914a20c6c8f08857107628aa042c01d2482295a030c71d217a295202fc01d14ae490452d808b0012294433f91810b4621c44378a4f218620b422c816109f64f5452c82a914a9002652e801d14ae002402ed24114b5002602f84e300ba293400e8a5714a221ac5278009149644a4a6e8a590112294a004c01d14ae1d0c30a803f228e074400491b680bf0174526801d14ae29445848a590cf221ac3a18a4f0b521394a198a5514960e742f584dd0b223eea02ec03f003a295c0508743084e13fc953908f2692013c05480f912cd00fe00e8a5714a212ac25f9241096a13042618a5b149e296434f867900be29743a1808500c2292c02e85e1286616a401f8a4d14aa15ac98f856f14a5017e00e8a572482296c2608a590cf212d4527805f14a101be1518bfc80c3007452b861514a2507c85282a300de02c40f78a2514560a9426485e303ea036c526860b0c22294c292810e803b00740438a5b14a2034452d801d14a212d42608a4f000229648c18a5c803b29440218a5b012e293c00e8a5d0c0220dc43d906f00c22934053d435131d018600e8a5d0086296c528809702ae15645258a4f212e294c33f805f9122263a00ec0611092017c52c8977014220ac3a0856b149a078c52584dd04de007428c409780be2964355845900c221a40218a5b0baa022c04a870680c3010c030808594a2034452d40619fbe205402f8a5914a201845279059284229740508a4c80c3017c52c86890086296c2ea8a5108b201845268fff14ba1bec41582dd014d018602f8a590d5611644008fdf0d12010c52d85d514a21bd405093d5085e297452a839b074641f42ab86ef06ca06d42b581010502425c52580fd07b607a43eb83570c4a07cc057828280bf060402180d310de296c35d8a51131e135c02f84dd010a28dc0308a4f227a294c4978473070a1e92030c6790baa294437a845700c21a7c5268141212e294a042c05f0086296c528898f01a621a404b886f105a1aec33c85d50d2e0adc0428a4f00c21a7c526909714a624bc130405f8086296c4c780d310d2025c43887b31496017402f8373270a28ac512820b27ed017e0218a5b01a621a404b8a4b00ba29444c784d701da11f402f821914aa027c2d440fd88b20782076ca5114b6292c26980d310e2430c52781a50e65034e52d86790baa294438080d189ae263a04bca5d0d3629447ef880122d251442718157149a11649ea8a550a5a084a021c18109be010a04ac98f10ae0ab44be4025823246ec01240898b1e) (ReplayFast.packedGroup 6 0x7f49a54015849600449c289b703fe1bf40aa830103f210ac17f817f06060bbc28583e503ce00d427d841900d601b41da930501f60dec00f83d30d2606bc0c9872b08a20cfa008c01502f612fc0e48011002a05ec0c781ff0dfa079c9c282bd04960dbc0fc80230076045c18182ff013e055400481f503c600e4053822d017209b41148065047a16740fe853f048207b201cc09f096a064c0af804309b200e201dc09f00121bf401d822d002e00a409d8192807718e40044015a70a0af4125836f002207fc37e81f903ce008c04f818f02aa0f5c07785170876005411481e50ee211ca00ad385057a092c1b7801103fe1bf40fc80230a2e063c0aa83d726920f9400a81b5236e03dc04f86fd03ce089c01d805188ba4652011c18f02aa014c0eb80e9026203740a4819f087609243d08405022603dc076802300a100461258365039200444ea9361007a0cf40d9c1b302ed0046069824b06de002415e93850dfa00449ca80790472018c08981190162085c35b861d280617cc1868199004610ea08cc3d102ce0a5a008c0d30392002437e827d0a3e229c0088119045a0202129c1c90465094609481210011093e090812884970af40ff833a849312fc26181f4848f16fc004413d826e04f20b4c00902d204f2122c11300f1090e7cd81691c2108fe08d8078846700b428141cf8f6e073c11f40dd81ba08ca006c00d046503be07782328457189c115423f84b208ca11ec309046508e631393708163189c05840ed81da08ca074c0e90465017e02f823280df01bc11940b9817208ca0cec627033908a69f58232811f023c119416182c208ca113c4470465089646a823284432564119421d92ce08ca00ac0150465086e1f68232843324e411942178c4e4ea2109c925046508362c1823284170f8c11942098ba208ca0c2c185046507e61d3823283eb0a8c11941f3873e08ca0f8c2d1046507be334823283db0afc11941eb8c5608ca0f4cb090465079e15c823283cb3f8c11941e39e4208ca0f0c62724a1077e313841683bb2d0411941d7a21208ca029c05304650746313859e839f161c11941bd8e9608ca0dac63d0465065630c8232831f185c11941598c2608ca0aac5ed046505462f58232829f189c153414b8c4e165a0a4c2a1046504c631f8232825f191c11941258cf2236a030c1950aea0182091c371023f0af40de411d9c82058c6ed411586da07e203bc0771c1501ee3c581a30786117403d913a802300440214111859a370a062c95b03be23d202dc22d009100fe48b88ab0242225a005c181007e4d84005403f8982002c08d804f06520d4c0c0400b896a00fc17382f10a2e144c80b805b01b21bf400581ed01e20c4201fc11b0a2e144c06280330a1a145c4c7803f04023e6a077c0d904fd034e31380d281bb2ddc0298349023a09ba006c00d0b2a164c2c7808f08f6130400387df01ba20741fc934b0ed50036372800c81d703ac0a7832c81d738540a88d9481a303540c740c585a6401c0784095812a16c2053c0a71b7205ac76a40a782aa0a7a052d14313a1021605089d480e71a4c1cb820d07de11c201ec9d1006f00240908b648067028442880a127de00cc01b8a8b006e00cc05090c50dd20c64042814917762bbc5e7839d0146477c93a807323ee072401e407380e6108413740739bfa3b144188072810b00dc0198319175500de01980a1218a1ba418c80370d661cd401a8085018a029409089ec814b028c052811f1426135c05340c5824226c2052c0a3014a052c4fc80a780ee3832052c0a30d4a0e742658529036a03bc132408581421acc39a80350066431437483191462056454a8a751502263c26b80771f32383412b80c4806f00cc05090c50dd20c6437d80d1010a28c454a8a751502290c30883dd09ca00dc1ce8a39014a1fb4419842902220c541d986b30715029683780a6810b0c640198085024a2cba042c03315b60c6405086e9218a00cc0688611024a2c9459880850eae134c2b58b1b014a25dc5bc40d182b20494098403d8b6a2ccc5458aef175600f41b380a301d6216c6f98df11bda0fcc5c540c5a1c25082042cacb164a0214597876d166100f65998bbb15162bbc5d580d1179d00de1a186810566048a019c00901421ba40008319025e00dc05086e9000207243598319025e1bec2a8832f02261a5c08a803d018a00ca0e4c0a1239d0526050803524e904be09791f708090416460810502923f02095c12b1d9d071e07e81c50065068626e81a0804b0094a26418b9d02058c70840cd8e16062a021c0430199001e02180068327010c0c9414b8086052a0e2c043068d07060218228837b010c9e441b980861e220dbc0431fd9034e02180d2834f010c5b841a580860d820cbc043168906560218ade831b010c50e4187808628120bec04313f905de02189d282eb010c4f0415980862a620a9c04316b5051e0218b9a8263010c59d411f80862f72014c02902aa053c694411580860d7a082c3c7079219ea057c30502da15b2046c11f0086108c2b4822d011a08fc057810523460b1c02487f51d6a1cfc3bd876718ee083c19a408d808616fc2118569045a012405781052346047c3fa81310d2e450c11b811505ee05d419a83050822117c046801501a502be057816d02aa3a92098c11f084615a41168049018d047e0509274820b))) (q (q (ReplayFast.packedGroup 6 0x3e40ae8005001600740858003007e00ec06481d9005e4cbc737403b9e8e3cfc1fb803a805f0764017403f9eb222cc01d402f819201d4017820f11c500be0d280fd06620b1c1708755005e1dec1e483c1078a1d9c7e38fa108d24e2200ec013002e08b406a8183006200140ae80030a2a036c7b181d901924cc47e4400b8026005c11680d5030600c4002815d009e03e400180091e5203cc0ec80f91e5203249988f7c800b00a40058013009e4d2400b8009000a145c1a884bb069a035400e86cf0db60cbc0c5401d87a207aa002c05b00163f4c04f85370026005c00e8d851f7e032c7e9809f1f9a0fdc97b87690ffe1d943bc800b037a00fc3548005009a4f047e886d5065e0b5473a404d8736027c20c86030b72103c4ea8b3d0136276a002c00b0d52004c00b801d1b0a032c97b87690ffe013c9a480091f6e0ee4002844d1c0e1064086815d23ee1cbc343827304ee077c8b6403f8026005c00e8d851f7e032c0279349001201342268419076200fc1d0810d02ba47dc3978e7501fe3d6c13980f9027e1982026c3b9077e3edc63a8fa6801701340058fbe80b7005c009801d02010136009801700163f4c04f80d31f9a04dc00e8d8501960fdc97b87690ffe114c02683d4803b013c9a48009071a08b408983368017004c08d818301aa4d24027834d0a2e002c1f080170012090c0c58181003a004407e80aa80a3004c06a81830236146201bc0a1001200dc10040498636010e34b8013002e49bc19740378012010c1ff81408053028444581808047060415e91e10246008c009804f01aa05748fb80b300fe0ce407e80110d5a0c3402e81d48047008c08f81808047004c004801502ba03540c1811b015a0c1c0198017056a08dc47a80c5206206248f082750cca0694072822305561532009c013002f1bf40c0401382f6002400986390ad200740c080170a22028426084b500220bbc8ea8303048203f40e280230d26066c0d889b70402201a00bc009002615a431c801d0302130400b401d822e1a5c043830306f5005e00881c68027004c25a817a802708b400480170302007412380290026033402d80370182040c10a89a6806f053413480d701bd004e0c0800901fa004400984c10a35004e04f8012803b005c0c0822d00120074949808d00920bec17789b7067216f42e2827103fe45fc0cc81c5021e019410081ab100d00760c080fd0022100c28f81790a35005e028851b00a2060415b8697002e04248f086b706061f6c00e833a802f01441168099098206049c28009048e00a400b89a700be035c0608215019a0ccc01b819303ce082c8f080ba80bf02640048017006e064c2a4822480a3027c0048013013e101434b800902120c0c05740238cbe1a5c3448023067100f67038d111c0200ee08583d4806f034c0094023802203f2010d2cb01c6084434b8021001204349a481810dfa4e144698905036e0ebc2e285cd087a15342818242803b17142e6843922fd005605a835880230044125836f06ca072400482bd270a07fc37e8339067a007401b89b7004608b40a691f704de0054255820d025e15ac4ea89c500760634501907113bd00ee33e84248047072401b89d5003a072401b800904960dbc4d8938500220af40ff8339018e0cf44db803b0a06470443d874f004606346b794a11419008e8e0887b0e9e21f4416869b004500ee70880398146271201bc01d0022092c1b781c900124e1437e8233006e00e403c8113031603dc2a640398392004400e8233114e0724008801d0a9a02a41694037845a47dc040401d857a07fc19c801104960dbc1b281c9270a027c01b82330072153400e84b50a3500e637e9385057a0724125836f002207fc19c833d06ca00dc01c8233013e034c004815f23ee08fc03c8113115e025411a825109ae2da4239871f06fa022443d805f02b21d3c4b98d6f02e62f3493790950b72033c5dc4039801200e434d94be807308cc04f800916fe04845d68af1014613dc09b8076806f034c0aa833d1362031c04291bd0c1e21fc43d874f006e192c34d86a1031a28543818d6f0b56073c5064037810a031c8de887b0e9e21f441689b7067a008e4e289d102ee19f44468d6f032606844e54015807a06cc4ea401184960dbc0e4938503fe1bf400884e309f600d400a80d3004617e415d90b5272e4074218803700760dfc7ea822b00721e2c362403b83c21e2c0a5403984720b4a01bc5f9272e024c01c8037216a0e1484b823109ae05c429e81a68073034c00489b71362081c4ea91c110fa20b44e88039095609bc11c80b11622011c082829705160a249a640398cfa03d2011c3650046064c01d8601007100ee5b484d709aa051a01cc8bd0071008e004802300a200ec030405196d22d745bf817122522d1a01dc605238221ec3a78039024a4fd201cc1530252202c0cb4023936e26c44ea91c110f61d3c203817d030e22540ba4015802200d400481ff0dfa05540c781e7060200549a4850f00de075c08983750a9603c40c9401582aa0054029824904dd005600a81ff00221bf40aa8301006a079c01181370325008e1628008802b004428581ff0dfa079c0c7803504960af417f801503e2019c011401584960bbc008850b12260bfc0ff86fd02aa0c0401a82bd017e026400a802383fe1bf40fc83e503ce0554028847303da) (ReplayFast.packedGroup 6 0xce402a809c800b0004007850f001a0004007850f0009003e000803505a6000401a80070336069437e80fd0d2e003c18e88e123c2026404b82d9268e076491c813d018600b4069850b037e00440b4844506060dec0348063013a40141f5801b043606b41f485310b0a1af40954011800200d40df80070336069437e80fd0d2e0c74285891323c2026404b82d9268e23841638011083206e422581450ff100460008035000e066c12981a4801f000401a8009026e04b2006c1c7000f001c9b081808017000401a82d2800b00d400480050042049a003c00700220602003c0070002143c00380010a1a1ab40124007800e1ab404f80a100160ad41a98323000208cc007800d004e0704022400f86ee056a006c38b06a60ad410181c10056015a005c18103fe0af40dd81bd013e0cec8f08099045e08d4116823b037e087c9a38629001604dc04f82bd001204b41f482ff0026064402b400b813e026411681bd000206fc31480a10466142c35d801b00320a74048835d0862002c0bf800d05de244c470800f0f561f0a007c009117a093a006c6ad001204b4075830d0286073437081da8017002417f94c3025a050c02c400382ee000c0c0800b002206f40aa801f00a600340ee400b802a003c0d481810dfa1c64001801d040a005c4e4905d1386079c005401d802a000c4d8801d011e27244e38009001e045443d906f28ae270a00fc00f002a1c64001800a803b003c004836d134e178c00a81a903021c640018811238621fc3e689d10cf219b42688193003a002e281800a803b000c0a886fd031e425c9cb83df03e6272c0c281ee802b27240c0800302c200444d3800f001213bc00b818110f61d3c7f781c3136d000e0bb818103922754011800909ea50e443d874f005213440c98015003e060419e80031fd2067400891430039005647f8d6f002a26da014c4f5287221ec3a785d5080e1c1c46b89b7067a0292011c9c7003f060403e8003030200440ce89c90012003c2778601030205dc2ea8fe9067a11044e8400f830207244ea40038006003c00f89c7013e034c004818102ee08049c289a7004601ec04286010d46272c0e9833d06d647f2011c01f001208040bb89c313aa15644e4401f81a6002403e81ca801f06040fb800f136e02140bb88ff10d23f7c00483692381003e0078085003e05da007c00f013e14da00fc09f003b271c3518181038a07fc00786010de60cf40e489b702ae272438d84c10ab2115c43e89c300e6272c38682b10671005e00491c103ed005603d89ca80270ea40fd8522801f060400880d3038d00160078000800707240c040018012004c001816702da0054002810d1cc200240018013009e002c00a8001000a005c116810d01aa060c01881330a264d2407c80290232055c06380d127aa0742002c0150012000c0b3816b1b4e007400980010a2600540278009000605b40b3816b002e4b2c002801f01c2038c8dd86ad107a09144db8df7263606bc977401d802a0024001816702d6369c002807d030100160098113030602f49a4804f071a46dc0008513002a0024001816d02ce05ac00282fd1bee0d1470480471a260b1c17783c5021601046f3877b03b242ba000c01500260024001816702d6005c00e8001016e146425d80870009000600a800b0006055c0008518803b014400ac00b01a6005444e80a1003900560018013001200541228369010900560098017013e145c024400b8026005434b800b0a2e027c01191930085008e00180150046002c04f80170012025418d80368017008c004800302ce05ac009800b236e044c6d3400b80460024001816d02d637dc0099349009e002c017821300460054019815900e20adc01180150d2e0024001816702d6005c00986b71b4e0934197403380264d24027800b005e04bc10982090046005434b80090006059c0b58017043216740ca83771b4e044c1778021120a025c1c6845f0346020c204402f8b520872011c00b0026013c9a48023006602842d480f90439008e00980d50306046c086801d0046027c20940238012007400980d50306046c08684a3002e08b40188075009e000c0b681671cc203e40998e730426031c025826d074a0884733401d82ae000a005c00b00050056001800b0012000c0b3816b002600140868022801707a40b08156800b06040279395002203f40e28d992526378412281ab022226da001c0130006044c9a4804f071a002c4e48013005227540bb93490006044c027838d021a060400284ab001247844d891c120ba270c01e84dd24da43e401c40038012000c00b8015045a0074002802f085a3c8c3bd876711ee39bc0b28f90805f000c00480130a2a3a040b28f9a803b34a40b28d708007001400b8013009e000c19e801d045a035407c8183006204e40178215134e040c0c0402f81b600ea00ec003026a004c01780088007004c0048003003a00be0178515031500be0028009012a062c017831f007e032c1fb92f70eca1de4791403f9c02058c737402f800a005c009800901b2405c085808b1e461dfc409848f005e058c7008e0f11721aec0c080d30022086c9bf402f9e461dfc4098da31cde0f1445c81070d76060408e80d30022061200ec0030012062c04f81370129000e0098017045a000c005c16f115d000e0098017045a03540c18031009e)) (q (ReplayFast.packedGroup 1 0x3400581bd001e47840a79347000e00240908ab2801f001c0d2819a8017002c006c001006a0014003850f0a1a46ec07e818100f2071415e806301ce) (ReplayFast.packedGroup 0 0x6000401a8005000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28907 : (runProg 6 (evenMask 217) (s28907,get4 s28907 0) p28907).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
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
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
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
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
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
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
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
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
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
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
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
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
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
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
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
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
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
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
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
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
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
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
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
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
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
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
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
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h10 h13 h32 h64 h74 h78 h79 h91 h96 h104 h106 h109 h112
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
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
  have u9 := (R u13 (R u10 (R u1 Z392 1) 10) 13)
  have u77 := (R u13 Z599 13)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R u10 (R u4 (R u1 Z37 1) 4) 10)
  have good : Claims4 f s28907 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3716,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u117 Z1059 117),(R (R Z4879 u78 78) u109 109),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1949,Z6036,Z1949,Z1949⟩,⟨(R u53 Z2808 53),(R Z7024 u104 104),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3885,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1180,(R Z5025 u79 79),Z1180,Z1180⟩,⟨Z2196,Z6430,Z2196,Z2196⟩,⟨(R u57 Z2953 57),(R Z7291 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4290,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1385 91),(R (R Z5349 u32 32) u96 96),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2444,(R Z6708 u64 64),Z2444,Z2444⟩,⟨(R Z3179 u64 64),Z7568,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R Z784 u32 32) u48 48),Z4714,(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R u65 Z1700 65),(R (R Z5652 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2690,(R (R Z6873 u64 64) u104 104),Z2690,Z2690⟩,⟨Z3422,Z7760,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3749,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1105,(R Z4903 u78 78),Z1105,Z1105⟩,⟨Z1995,Z6176,Z1995,Z1995⟩,⟨(R u117 Z2846 117),(R Z7196 u104 104),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z290,(R Z4035 u78 78),Z290,Z290⟩,⟨Z1221,(R (R Z5060 u32 32) u96 96),Z1221,Z1221⟩,⟨Z2236,Z6506,Z2236,Z2236⟩,⟨(R u57 Z3010 57),Z7440,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u13 Z603 13),(R (R Z4458 u32 32) u96 96),(R u13 Z603 13),(R u13 Z603 13)⟩,⟨(R u91 Z1422 91),(R (R (R Z5513 u32 32) u96 96) u109 109),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u112 (R Z2505 u104 104) 112),Z6757,(R u112 (R Z2505 u104 104) 112),(R u112 (R Z2505 u104 104) 112)⟩,⟨(R Z3235 u64 64),Z7645,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z897,(R (R Z4749 u78 78) u79 79),Z897,Z897⟩,⟨Z1790,Z5721,Z1790,Z1790⟩,⟨Z2718,Z6913,Z2718,Z2718⟩,⟨Z3495,(R Z7805 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3801,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1125,(R Z4970 u79 79),Z1125,Z1125⟩,⟨(R Z2028 u104 104),Z6318,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2907,Z7235,Z2907,Z2907⟩⟩,⟨⟨(R u4 Z339 4),(R Z4104 u79 79),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5168 u109 109),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u112 (R u106 Z2280 106) 112),Z6602,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨(R Z3074 u64 64),Z7470,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u10 Z664 10),Z4520,(R u10 Z664 10),(R u10 Z664 10)⟩,⟨Z1506,(R (R Z5592 u32 32) u96 96),Z1506,Z1506⟩,⟨Z2602,Z6789,Z2602,Z2602⟩,⟨(R u112 Z3296 112),(R Z7676 u104 104),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩,⟨⟨(R u91 Z954 91),(R Z4825 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1833 4),(R Z5795 u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2743 117),Z6946,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3583,(R Z7835 u104 104),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3860,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1158,(R Z4993 u79 79),Z1158,Z1158⟩,⟨(R u121 Z2125 121),Z6364,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2935 121),(R Z7264 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4174,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1338 u74 74),(R (R Z5246 u32 32) u96 96),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R u106 Z2391 106),(R Z6662 u104 104),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3096,Z7501,Z3096,Z3096⟩⟩,⟨⟨Z715,(R Z4630 u109 109),Z715,Z715⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R (R Z5627 u32 32) u96 96) u109 109),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2658,Z6835,Z2658,Z2658⟩,⟨Z3372,(R Z7729 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u68 Z1002 68),(R Z4847 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1903 117),Z5970,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2761 53),Z6982,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3725,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1067 117),(R Z4889 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1969,Z6058,Z1969,Z1969⟩,⟨(R u53 Z2818 53),(R Z7030 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z249 u2 2),(R Z3982 u78 78),(R Z249 u2 2),(R Z249 u2 2)⟩,⟨Z1189,(R (R Z5031 u79 79) u109 109),Z1189,Z1189⟩,⟨Z2212,Z6454,Z2212,Z2212⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7411,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u10 (R u4 Z560 4) 10),Z4302,(R u10 (R u4 Z560 4) 10),(R u10 (R u4 Z560 4) 10)⟩,⟨(R u91 Z1389 91),Z5387,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u112 Z2484 112),Z6718,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3183,Z7586,Z3183,Z3183⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4733 u78 78) u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1735 u2 2),Z5678,(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨Z2694,Z6878,Z2694,Z2694⟩,⟨Z3428,(R Z7765 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3775,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1113,(R Z4920 u79 79),Z1113,Z1113⟩,⟨Z2003,Z6206,Z2003,Z2003⟩,⟨Z2878,Z7200,Z2878,Z2878⟩⟩,⟨⟨Z304,(R (R (R Z4070 u32 32) u79 79) u96 96),Z304,Z304⟩,⟨Z1231,Z5086,Z1231,Z1231⟩,⟨Z2240,Z6518,Z2240,Z2240⟩,⟨(R u121 Z3027 121),Z7448,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u13 (R Z625 u9 9) 13),(R (R Z4466 u32 32) u96 96),(R u13 (R Z625 u9 9) 13),(R u13 (R Z625 u9 9) 13)⟩,⟨(R Z1446 u96 96),(R (R Z5519 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6761,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3246,Z7649,Z3246,Z3246⟩⟩,⟨⟨Z908,(R Z4756 u78 78),Z908,Z908⟩,⟨Z1808,(R Z5726 u109 109),Z1808,Z1808⟩,⟨(R u53 Z2724 53),Z6933,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3503,(R Z7814 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3826,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1129,(R Z4978 u79 79),Z1129,Z1129⟩,⟨Z2046,(R Z6328 u104 104),Z2046,Z2046⟩,⟨(R Z2911 u104 104),(R Z7242 u104 104),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4120 u79 79),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1290,(R Z5200 u109 109),Z1290,Z1290⟩,⟨(R u112 Z2285 112),Z6622,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3083,(R Z7476 u104 104),Z3083,Z3083⟩⟩,⟨⟨(R u10 Z670 10),Z4538,(R u10 Z670 10),(R u10 Z670 10)⟩,⟨Z1510,(R (R Z5599 u32 32) u96 96),Z1510,Z1510⟩,⟨Z2609,Z6796,Z2609,Z2609⟩,⟨(R u112 Z3304 112),Z7683,(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩,⟨⟨Z970,(R (R (R (R Z4830 u32 32) u78 78) u96 96) u109 109),Z970,Z970⟩,⟨(R u4 Z1838 4),Z5815,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2748 117),(R Z6958 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3589,(R (R Z7841 u64 64) u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3873,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1163,(R Z4999 u79 79),Z1163,Z1163⟩,⟨(R u106 Z2173 106),(R Z6377 u104 104),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2939 121),(R Z7272 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R u10 (R (R Z462 u2 2) u9 9) 10) u42 42),Z4190,(R (R u10 (R (R Z462 u2 2) u9 9) 10) u42 42),(R (R u10 (R (R Z462 u2 2) u9 9) 10) u42 42)⟩,⟨(R u91 Z1369 91),Z5263,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2414,Z6674,Z2414,Z2414⟩,⟨Z3100,(R Z7511 u64 64),Z3100,Z3100⟩⟩,⟨⟨(R u13 Z719 13),(R Z4646 u109 109),(R u13 Z719 13),(R u13 Z719 13)⟩,⟨Z1568,(R (R (R Z5631 u32 32) u96 96) u109 109),Z1568,Z1568⟩,⟨Z2665,Z6844,Z2665,Z2665⟩,⟨Z3380,Z7734,Z3380,Z3380⟩⟩,⟨⟨(R u68 Z1010 68),(R Z4853 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1919 u109 109),Z5986,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2781 117),Z6999,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3730,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1087,(R Z4893 u78 78),Z1087,Z1087⟩,⟨(R Z1973 u104 104),(R Z6078 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u53 Z2822 53),(R Z7035 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z264,(R Z3988 u78 78),Z264,Z264⟩,⟨Z1205,(R (R Z5035 u79 79) u109 109),Z1205,Z1205⟩,⟨Z2222,(R Z6470 u104 104),Z2222,Z2222⟩,⟨(R u121 Z2979 121),Z7424,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4426 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1393 91),Z5408,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u112 Z2492 112),Z6728,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3205,(R Z7620 u104 104),Z3205,Z3205⟩⟩,⟨⟨Z859,(R (R Z4739 u78 78) u79 79),Z859,Z859⟩,⟨(R u106 Z1746 106),Z5696,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2707,(R Z6883 u64 64),Z2707,Z2707⟩,⟨Z3465,(R Z7784 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3784,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1117,(R Z4933 u79 79),Z1117,Z1117⟩,⟨Z2020,(R Z6232 u64 64),Z2020,Z2020⟩,⟨Z2890,Z7212,Z2890,Z2890⟩⟩,⟨⟨Z323,(R Z4080 u79 79),Z323,Z323⟩,⟨Z1235,(R (R Z5118 u32 32) u96 96),Z1235,Z1235⟩,⟨(R Z2267 u48 48),Z6538,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u121 Z3037 121),(R Z7452 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u13 Z656 13),Z4490,(R u13 Z656 13),(R u13 Z656 13)⟩,⟨Z1474,Z5555,Z1474,Z1474⟩,⟨Z2560,Z6781,Z2560,Z2560⟩,⟨Z3258,(R Z7661 u104 104),Z3258,Z3258⟩⟩,⟨⟨Z915,(R (R (R Z4771 u32 32) u78 78) u96 96),Z915,Z915⟩,⟨Z1816,(R Z5731 u109 109),Z1816,Z1816⟩,⟨(R u53 Z2735 53),Z6937,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3530,(R Z7821 u104 104),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R Z158 u2 2) 4),Z3830,(R u4 (R Z158 u2 2) 4),(R u4 (R Z158 u2 2) 4)⟩,⟨Z1134,(R (R (R (R Z4983 u32 32) u79 79) u96 96) u109 109),Z1134,Z1134⟩,⟨(R Z2055 u48 48),Z6338,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2922 57),Z7248,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4142,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u10 Z1305 10),(R (R Z5236 u32 32) u96 96),(R u10 Z1305 10),(R u10 Z1305 10)⟩,⟨Z2348,Z6638,Z2348,Z2348⟩,⟨Z3087,Z7481,Z3087,Z3087⟩⟩,⟨⟨(R u13 Z707 13),Z4598,(R u13 Z707 13),(R u13 Z707 13)⟩,⟨Z1520,(R (R Z5605 u32 32) u96 96),Z1520,Z1520⟩,⟨Z2623,Z6818,Z2623,Z2623⟩,⟨Z3337,(R Z7691 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u4 Z980 4),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1859 68),(R Z5834 u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2753,Z6968,Z2753,Z2753⟩,⟨Z3596,Z7846,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z175,Z3877,Z175,Z175⟩,⟨Z1169,(R (R Z5004 u79 79) u109 109),Z1169,Z1169⟩,⟨(R u106 Z2183 106),Z6390,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2943 121),(R Z7281 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z514 u9 9) u27 27),Z4230,(R (R Z514 u9 9) u27 27),(R (R Z514 u9 9) u27 27)⟩,⟨(R u91 Z1374 91),(R Z5289 u109 109),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2418,(R Z6688 u64 64),Z2418,Z2418⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7525 u104 104),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z723,Z4679,Z723,Z723⟩,⟨(R u91 Z1592 91),(R (R Z5641 u32 32) u96 96),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2671,Z6853,Z2671,Z2671⟩,⟨Z3386,(R Z7740 u64 64),Z3386,Z3386⟩⟩,⟨⟨(R u68 Z1016 68),(R Z4857 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1933,(R Z6006 u104 104),Z1933,Z1933⟩,⟨(R u117 Z2785 117),(R Z7003 u104 104),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3738,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1100,(R Z4898 u78 78),Z1100,Z1100⟩,⟨Z1977,Z6094,Z1977,Z1977⟩,⟨(R u117 Z2836 117),Z7191,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z277,(R (R (R Z4000 u32 32) u78 78) u96 96),Z277,Z277⟩,⟨Z1211,(R Z5052 u79 79),Z1211,Z1211⟩,⟨Z2230,Z6486,Z2230,Z2230⟩,⟨Z2999,Z7432,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4446 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1416 u27 27) u32 32),Z5416,(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨(R u112 (R Z2501 u104 104) 112),Z6752,(R u112 (R Z2501 u104 104) 112),(R u112 (R Z2501 u104 104) 112)⟩,⟨Z3211,Z7639,Z3211,Z3211⟩⟩,⟨⟨(R Z885 u2 2),(R (R Z4745 u78 78) u79 79),(R Z885 u2 2),(R Z885 u2 2)⟩,⟨Z1761,Z5706,Z1761,Z1761⟩,⟨Z2714,Z6907,Z2714,Z2714⟩,⟨Z3472,(R Z7793 u64 64),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3791,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1121,(R Z4948 u79 79),Z1121,Z1121⟩,⟨(R Z2024 u104 104),Z6306,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2898,Z7228,Z2898,Z2898⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z4092 u79 79) u109 109),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u121 Z1270 121),(R (R Z5126 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2272 106),Z6570,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7461,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u13 Z660 13),Z4499,(R u13 Z660 13),(R u13 Z660 13)⟩,⟨(R Z1498 u77 77),Z5573,(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2585,Z6785,Z2585,Z2585⟩,⟨Z3263,Z7670,Z3263,Z3263⟩⟩,⟨⟨Z940,(R Z4795 u78 78),Z940,Z940⟩,⟨(R u4 Z1825 4),(R Z5790 u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2739 117),Z6942,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3546,Z7825,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3839,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1151,(R (R (R Z4988 u32 32) u79 79) u96 96),Z1151,Z1151⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6348 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2931 121),(R Z7256 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4158 u109 109),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1325,(R (R Z5242 u32 32) u96 96),Z1325,Z1325⟩,⟨Z2368,(R Z6652 u64 64),Z2368,Z2368⟩,⟨Z3091,(R Z7485 u64 64),Z3091,Z3091⟩⟩,⟨⟨Z711,Z4614,Z711,Z711⟩,⟨Z1544,(R (R Z5622 u32 32) u96 96),Z1544,Z1544⟩,⟨Z2645,Z6825,Z2645,Z2645⟩,⟨Z3353,(R Z7720 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u4 Z987 4),(R Z4840 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1874 53),Z5855,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2757 53),(R Z6976 u104 104),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3881,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1176,(R Z5010 u79 79),Z1176,Z1176⟩,⟨(R u106 (R Z2187 u74 74) 106),Z6418,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u57 Z2947 57),Z7287,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z4262 u32 32) u96 96),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1378 91),(R (R Z5341 u32 32) u96 96),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2425 u48 48),(R Z6698 u64 64),(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7553 u104 104),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z758,Z4692,Z758,Z758⟩,⟨(R u1 Z1663 1),(R (R Z5647 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2679,(R Z6862 u64 64),Z2679,Z2679⟩,⟨Z3415,Z7751,Z3415,Z3415⟩⟩,⟨⟨(R u53 Z1038 53),(R Z4872 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1942,Z6022,Z1942,Z1942⟩,⟨(R u117 Z2789 117),(R Z7015 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3719,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u117 Z1062 117),(R (R Z4880 u78 78) u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1957,Z6042,Z1957,Z1957⟩,⟨(R u53 Z2809 53),(R Z7025 u104 104),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z225 u77 77),(R (R Z3974 u78 78) u79 79),(R Z225 u77 77),(R Z225 u77 77)⟩,⟨Z1181,(R Z5026 u79 79),Z1181,Z1181⟩,⟨Z2198,Z6442,Z2198,Z2198⟩,⟨(R u57 Z2955 57),(R Z7292 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4291,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1386 91),(R (R Z5350 u32 32) u96 96),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R (R Z2453 u79 79) u109 109),(R Z6710 u64 64),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨(R Z3180 u64 64),Z7575,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4718,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1706,(R Z5655 u109 109),Z1706,Z1706⟩,⟨Z2691,Z6874,Z2691,Z2691⟩,⟨Z3424,(R Z7762 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3754,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1107,(R Z4907 u79 79),Z1107,Z1107⟩,⟨Z1998,Z6178,Z1998,Z1998⟩,⟨(R u117 Z2847 117),Z7197,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z301,(R Z4038 u78 78),Z301,Z301⟩,⟨Z1224,(R Z5065 u109 109),Z1224,Z1224⟩,⟨Z2237,(R Z6509 u104 104),Z2237,Z2237⟩,⟨(R u57 Z3011 57),Z7441,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u13 Z609 13),(R (R Z4459 u32 32) u96 96),(R u13 Z609 13),(R u13 Z609 13)⟩,⟨(R u91 Z1424 91),(R (R Z5515 u32 32) u96 96),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u112 (R Z2506 u104 104) 112),(R Z6758 u104 104),(R u112 (R Z2506 u104 104) 112),(R u112 (R Z2506 u104 104) 112)⟩,⟨Z3237,(R Z7646 u104 104),Z3237,Z3237⟩⟩,⟨⟨Z899,(R (R Z4750 u78 78) u79 79),Z899,Z899⟩,⟨Z1796,Z5722,Z1796,Z1796⟩,⟨(R u53 Z2721 53),Z6914,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3498,(R Z7806 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3806,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1126,(R Z4975 u79 79),Z1126,Z1126⟩,⟨Z2033,Z6322,Z2033,Z2033⟩,⟨(R Z2908 u104 104),Z7236,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4110 u79 79),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1279 121),(R Z5169 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 (R u106 Z2281 106) 112),(R Z6606 u104 104),(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨(R Z3075 u64 64),Z7472,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u10 Z665 10),(R Z4522 u109 109),(R u10 Z665 10),(R u10 Z665 10)⟩,⟨Z1507,(R (R Z5594 u32 32) u96 96),Z1507,Z1507⟩,⟨Z2605,Z6790,Z2605,Z2605⟩,⟨(R u112 Z3298 112),(R (R Z7677 u64 64) u104 104),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨(R u91 Z958 91),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1834 4),Z5810,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2744 117),Z6949,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3585,(R Z7838 u104 104),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3861,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1160,(R (R Z4994 u79 79) u109 109),Z1160,Z1160⟩,⟨(R u106 Z2163 106),Z6366,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2936 121),(R Z7266 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4175,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1339 u74 74),(R Z5250 u109 109),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨Z2401,(R Z6666 u104 104),Z2401,Z2401⟩,⟨Z3097,Z7502,Z3097,Z3097⟩⟩,⟨⟨(R u13 Z716 13),(R Z4634 u109 109),(R u13 Z716 13),(R u13 Z716 13)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R (R Z5628 u32 32) u96 96) u109 109),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2659,Z6836,Z2659,Z2659⟩,⟨Z3373,(R Z7731 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u68 Z1004 68),(R Z4848 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1907 117),Z5972,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2762 53),(R Z6986 u104 104),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3726,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1069 117),(R Z4890 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1970,Z6070,Z1970,Z1970⟩,⟨(R u53 Z2819 53),Z7031,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z250 u2 2),(R Z3984 u78 78),(R Z250 u2 2),(R Z250 u2 2)⟩,⟨Z1192,(R (R Z5032 u79 79) u109 109),Z1192,Z1192⟩,⟨Z2215,Z6456,Z2215,Z2215⟩,⟨(R u121 Z2976 121),Z7412,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u10 (R u4 Z561 4) 10),Z4303,(R u10 (R u4 Z561 4) 10),(R u10 (R u4 Z561 4) 10)⟩,⟨(R u91 Z1390 91),(R Z5394 u109 109),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u112 Z2486 112),Z6722,(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3199,(R Z7587 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4735 u78 78) u79 79),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1736 u2 2) u42 42),(R Z5683 u109 109),(R (R Z1736 u2 2) u42 42),(R (R Z1736 u2 2) u42 42)⟩,⟨Z2696,Z6879,Z2696,Z2696⟩,⟨Z3430,(R Z7767 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3776,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1114,(R (R (R Z4924 u32 32) u79 79) u96 96),Z1114,Z1114⟩,⟨Z2014,Z6222,Z2014,Z2014⟩,⟨(R Z2880 u64 64),(R Z7201 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z306,(R (R (R Z4071 u32 32) u79 79) u96 96),Z306,Z306⟩,⟨(R Z1232 u96 96),(R (R Z5102 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2242,Z6526,Z2242,Z2242⟩,⟨(R u121 Z3028 121),Z7449,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u13 (R u10 Z653 10) 13),Z4470,(R u13 (R u10 Z653 10) 13),(R u13 (R u10 Z653 10) 13)⟩,⟨Z1447,(R (R Z5520 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6762,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3247,Z7650,Z3247,Z3247⟩⟩,⟨⟨Z911,(R Z4757 u78 78),Z911,Z911⟩,⟨Z1813,(R Z5728 u109 109),Z1813,Z1813⟩,⟨(R u53 Z2725 53),Z6934,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3505,(R Z7817 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3827,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1130,(R (R (R Z4979 u32 32) u79 79) u96 96),Z1130,Z1130⟩,⟨(R Z2051 u48 48),Z6330,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u57 Z2914 57),Z7245,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4122,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u10 Z1300 10),(R (R Z5222 u32 32) u96 96),(R u10 Z1300 10),(R u10 Z1300 10)⟩,⟨(R u112 Z2287 112),(R Z6626 u64 64),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3084,(R Z7477 u104 104),Z3084,Z3084⟩⟩,⟨⟨(R u10 Z671 10),Z4550,(R u10 Z671 10),(R u10 Z671 10)⟩,⟨Z1517,(R (R (R Z5600 u32 32) u96 96) u109 109),Z1517,Z1517⟩,⟨Z2610,(R Z6800 u104 104),Z2610,Z2610⟩,⟨(R u112 Z3307 112),(R Z7684 u64 64),(R u112 Z3307 112),(R u112 Z3307 112)⟩⟩,⟨⟨(R u4 Z973 4),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1848 68),Z5816,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2749 117),Z6961,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3591,(R (R Z7842 u64 64) u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3874,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1164,(R Z5000 u79 79),Z1164,Z1164⟩,⟨(R u106 Z2174 106),(R Z6378 u104 104),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2940 121),Z7275,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R u10 (R (R Z464 u2 2) u9 9) 10) u42 42),(R (R Z4202 u32 32) u96 96),(R (R u10 (R (R Z464 u2 2) u9 9) 10) u42 42),(R (R u10 (R (R Z464 u2 2) u9 9) 10) u42 42)⟩,⟨(R u91 Z1370 91),Z5282,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2415,Z6678,Z2415,Z2415⟩,⟨Z3101,(R Z7516 u104 104),Z3101,Z3101⟩⟩,⟨⟨(R u13 Z720 13),(R Z4648 u109 109),(R u13 Z720 13),(R u13 Z720 13)⟩,⟨Z1569,(R (R Z5638 u32 32) u96 96),Z1569,Z1569⟩,⟨Z2666,Z6845,Z2666,Z2666⟩,⟨Z3382,(R Z7735 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u68 Z1012 68),(R Z4854 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1924,Z5990,Z1924,Z1924⟩,⟨(R u117 Z2782 117),(R Z7000 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3732,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1088,(R Z4894 u78 78),Z1088,Z1088⟩,⟨(R Z1974 u104 104),Z6082,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u117 Z2833 117),(R Z7036 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z270,(R Z3994 u78 78),Z270,Z270⟩,⟨(R Z1206 u32 32),(R Z5044 u79 79),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2223,Z6474,Z2223,Z2223⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7428 u104 104),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4434 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1394,Z5409,Z1394,Z1394⟩,⟨(R u112 Z2493 112),(R Z6730 u64 64),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3206,Z7633,Z3206,Z3206⟩⟩,⟨⟨Z864,(R (R Z4740 u78 78) u79 79),Z864,Z864⟩,⟨(R u106 Z1749 106),Z5697,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2709,Z6902,Z2709,Z2709⟩,⟨Z3469,(R (R Z7786 u64 64) u104 104),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3786,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1118,(R Z4934 u79 79),Z1118,Z1118⟩,⟨Z2021,Z6294,Z2021,Z2021⟩,⟨Z2892,Z7220,Z2892,Z2892⟩⟩,⟨⟨(R Z328 u79 79),(R Z4086 u79 79),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u57 Z1242 57),(R (R (R Z5119 u32 32) u96 96) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2268 u42 42) u48 48),Z6558,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7457,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u13 (R u10 Z657 10) 13),Z4491,(R u13 (R u10 Z657 10) 13),(R u13 (R u10 Z657 10) 13)⟩,⟨Z1475,(R Z5562 u109 109),Z1475,Z1475⟩,⟨Z2576,Z6782,Z2576,Z2576⟩,⟨Z3259,Z7663,Z3259,Z3259⟩⟩,⟨⟨Z916,(R Z4773 u78 78),Z916,Z916⟩,⟨Z1817,Z5743,Z1817,Z1817⟩,⟨(R u53 Z2736 53),Z6938,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3531,(R (R Z7822 u64 64) u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3833,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1135,(R (R (R Z4985 u32 32) u79 79) u96 96),Z1135,Z1135⟩,⟨(R Z2056 u48 48),Z6340,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2927 57),Z7250,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4143,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1315,(R (R Z5238 u32 32) u96 96),Z1315,Z1315⟩,⟨Z2356,Z6642,Z2356,Z2356⟩,⟨Z3088,(R Z7482 u64 64),Z3088,Z3088⟩⟩,⟨⟨(R u13 Z708 13),Z4602,(R u13 Z708 13),(R u13 Z708 13)⟩,⟨Z1531,(R (R Z5606 u32 32) u96 96),Z1531,Z1531⟩,⟨Z2634,Z6819,Z2634,Z2634⟩,⟨Z3341,Z7694,Z3341,Z3341⟩⟩,⟨⟨(R u4 Z982 4),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1860 68),(R Z5836 u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2754 53),Z6969,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3613,(R Z7847 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3878,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1172,(R Z5007 u79 79),Z1172,Z1172⟩,⟨(R u106 (R Z2184 u74 74) 106),Z6394,(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨(R u121 Z2944 121),(R (R Z7282 u64 64) u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z517 u9 9) u27 27),Z4238,(R (R Z517 u9 9) u27 27),(R (R Z517 u9 9) u27 27)⟩,⟨(R u91 Z1375 91),Z5306,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2419,Z6690,Z2419,Z2419⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7528,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z724,Z4682,Z724,Z724⟩,⟨Z1594,(R (R Z5642 u32 32) u96 96),Z1594,Z1594⟩,⟨Z2672,(R Z6855 u64 64),Z2672,Z2672⟩,⟨Z3388,Z7743,Z3388,Z3388⟩⟩,⟨⟨Z1023,(R Z4858 u78 78),Z1023,Z1023⟩,⟨Z1935,Z6010,Z1935,Z1935⟩,⟨(R u117 Z2786 117),Z7005,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3739,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1101,(R Z4899 u78 78),Z1101,Z1101⟩,⟨Z1982,(R Z6098 u64 64),Z1982,Z1982⟩,⟨(R u117 Z2843 117),Z7192,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4008 u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1212,(R Z5053 u79 79),Z1212,Z1212⟩,⟨Z2233,(R Z6490 u64 64),Z2233,Z2233⟩,⟨(R u57 Z3000 57),(R Z7433 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4450 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1418 u27 27),(R (R Z5509 u32 32) u96 96),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u112 (R Z2502 u104 104) 112),Z6753,(R u112 (R Z2502 u104 104) 112),(R u112 (R Z2502 u104 104) 112)⟩,⟨(R Z3232 u64 64),Z7641,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z888 u2 2),(R (R Z4746 u78 78) u79 79),(R Z888 u2 2),(R Z888 u2 2)⟩,⟨Z1765,Z5707,Z1765,Z1765⟩,⟨Z2715,Z6908,Z2715,Z2715⟩,⟨Z3489,(R Z7795 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3794,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1122,(R Z4949 u79 79),Z1122,Z1122⟩,⟨(R Z2025 u104 104),Z6310,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2900,Z7229,Z2900,Z2900⟩⟩,⟨⟨(R Z333 u79 79),(R Z4098 u79 79),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u121 Z1271 121),Z5134,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u112 Z2274 112),(R Z6577 u104 104),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3052,(R Z7462 u104 104),Z3052,Z3052⟩⟩,⟨⟨(R u13 Z661 13),Z4502,(R u13 Z661 13),(R u13 Z661 13)⟩,⟨(R Z1499 u77 77),Z5582,(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨Z2598,Z6786,Z2598,Z2598⟩,⟨Z3291,(R Z7672 u64 64),Z3291,Z3291⟩⟩,⟨⟨(R Z941 u27 27),(R (R (R Z4813 u32 32) u78 78) u96 96),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1827 4),(R Z5792 u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2740 117),Z6943,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3547,(R Z7831 u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3854,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1153,(R (R (R Z4989 u32 32) u79 79) u96 96),Z1153,Z1153⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6350,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2932 121),Z7261,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4166,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1329,(R (R Z5243 u32 32) u96 96),Z1329,Z1329⟩,⟨(R (R Z2370 u42 42) u48 48),(R Z6654 u104 104),(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨Z3092,Z7486,Z3092,Z3092⟩⟩,⟨⟨Z712,Z4618,Z712,Z712⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5623 u32 32) u96 96),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2646,Z6826,Z2646,Z2646⟩,⟨Z3355,Z7724,Z3355,Z3355⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z4841 u78 78) u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1879 53),Z5861,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2758 53),Z6979,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3882,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1177,(R Z5011 u79 79),Z1177,Z1177⟩,⟨(R u106 (R Z2188 u74 74) 106),Z6422,(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨(R u57 Z2948 57),Z7288,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4266,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1379 91),(R (R (R Z5344 u32 32) u96 96) u109 109),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u112 Z2432 112),(R Z6700 u64 64),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7562,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z779 u32 32),Z4694,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u65 Z1689 65),(R (R Z5648 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2681,(R Z6868 u64 64),Z2681,Z2681⟩,⟨Z3417,(R Z7753 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u117 Z1053 117),(R Z4873 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1945,(R Z6026 u64 64),Z1945,Z1945⟩,⟨Z2805,Z7019,Z2805,Z2805⟩,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3721,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 Z1064 117),(R (R Z4881 u78 78) u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1959,Z6044,Z1959,Z1959⟩,⟨(R u53 Z2810 53),(R (R Z7026 u64 64) u104 104),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z242,(R (R Z3975 u78 78) u79 79),Z242,Z242⟩,⟨Z1182,(R Z5027 u79 79),Z1182,Z1182⟩,⟨Z2207,(R Z6448 u64 64),Z2207,Z2207⟩,⟨(R u121 Z2973 121),Z7399,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4294,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1387 91),(R (R Z5351 u32 32) u96 96),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u112 Z2481 112),Z6714,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨(R Z3181 u64 64),Z7576,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z811,Z4726,Z811,Z811⟩,⟨Z1712,Z5659,Z1712,Z1712⟩,⟨Z2692,Z6875,Z2692,Z2692⟩,⟨Z3425,Z7763,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1108,(R (R (R Z4908 u32 32) u79 79) u96 96),Z1108,Z1108⟩,⟨Z2000,Z6182,Z2000,Z2000⟩,⟨(R u117 Z2848 117),Z7198,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z302,(R Z4046 u78 78),Z302,Z302⟩,⟨(R Z1229 u96 96),(R (R Z5075 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2238,(R Z6510 u104 104),Z2238,Z2238⟩,⟨(R u57 Z3013 57),Z7444,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u13 Z615 13),(R (R Z4462 u32 32) u96 96),(R u13 Z615 13),(R u13 Z615 13)⟩,⟨(R u91 Z1429 91),(R (R Z5516 u32 32) u96 96),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6759,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3242,Z7647,Z3242,Z3242⟩⟩,⟨⟨Z901,(R Z4754 u78 78),Z901,Z901⟩,⟨Z1802,Z5723,Z1802,Z1802⟩,⟨(R u53 Z2722 53),Z6915,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3500,(R (R Z7807 u64 64) u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3808,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1127,(R Z4976 u79 79),Z1127,Z1127⟩,⟨Z2036,Z6324,Z2036,Z2036⟩,⟨(R Z2909 u104 104),(R Z7237 u64 64),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4112 u79 79),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1280 121),(R Z5171 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2282 106),Z6610,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3077 u64 64),(R Z7473 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z666,Z4530,Z666,Z666⟩,⟨Z1508,(R (R Z5596 u32 32) u96 96),Z1508,Z1508⟩,⟨Z2607,Z6791,Z2607,Z2607⟩,⟨Z3301,(R Z7681 u64 64),Z3301,Z3301⟩⟩,⟨⟨(R u91 Z961 91),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1836 4),Z5812,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2745 117),Z6952,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3586,(R (R Z7839 u64 64) u104 104),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3866,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1161,(R Z4997 u79 79),Z1161,Z1161⟩,⟨(R u106 Z2164 106),Z6370,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2937 121),Z7269,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z436 u74 74) u77 77),Z4178,(R (R Z436 u74 74) u77 77),(R (R Z436 u74 74) u77 77)⟩,⟨(R Z1340 u74 74),Z5259,(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2412,(R (R Z6670 u64 64) u104 104),Z2412,Z2412⟩,⟨Z3098,Z7508,Z3098,Z3098⟩⟩,⟨⟨(R u13 Z717 13),(R Z4638 u109 109),(R u13 Z717 13),(R u13 Z717 13)⟩,⟨Z1553,(R (R (R Z5629 u32 32) u96 96) u109 109),Z1553,Z1553⟩,⟨Z2660,(R Z6838 u64 64),Z2660,Z2660⟩,⟨Z3375,(R Z7732 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u68 Z1006 68),(R Z4850 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1909 117),Z5974,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2763 53),Z6989,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3727,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1070,(R Z4891 u78 78),Z1070,Z1070⟩,⟨(R Z1971 u104 104),Z6074,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u53 Z2820 53),(R Z7033 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z254 u2 2),(R Z3986 u78 78),(R Z254 u2 2),(R Z254 u2 2)⟩,⟨(R Z1203 u32 32),(R (R Z5033 u79 79) u109 109),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2219,Z6462,Z2219,Z2219⟩,⟨(R u121 Z2977 121),Z7421,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4370 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1391 91),Z5404,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u112 Z2487 112),(R Z6725 u104 104),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3200,(R Z7596 u64 64),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4737 u78 78) u79 79),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1738 u2 2) u42 42),(R Z5686 u109 109),(R (R Z1738 u2 2) u42 42),(R (R Z1738 u2 2) u42 42)⟩,⟨Z2697,(R Z6880 u64 64),Z2697,Z2697⟩,⟨Z3441,(R Z7768 u64 64),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3778,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1115,(R Z4926 u79 79),Z1115,Z1115⟩,⟨Z2016,Z6224,Z2016,Z2016⟩,⟨(R Z2881 u64 64),Z7204,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z311,(R (R (R Z4072 u32 32) u79 79) u96 96),Z311,Z311⟩,⟨(R Z1233 u96 96),(R Z5107 u109 109),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6530 u64 64),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7450,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u13 Z654 13),Z4478,(R u13 Z654 13),(R u13 Z654 13)⟩,⟨(R u13 Z1450 13),(R Z5534 u109 109),(R u13 Z1450 13),(R u13 Z1450 13)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6763 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3256,(R Z7651 u64 64),Z3256,Z3256⟩⟩,⟨⟨Z913,(R Z4764 u78 78),Z913,Z913⟩,⟨Z1814,(R Z5729 u109 109),Z1814,Z1814⟩,⟨(R u53 Z2728 53),Z6935,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3506,(R Z7818 u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3828,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1131,(R (R (R Z4980 u32 32) u79 79) u96 96),Z1131,Z1131⟩,⟨(R Z2052 u48 48),Z6334,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2917 57),Z7246,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4126,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u10 Z1302 10),Z5233,(R u10 Z1302 10),(R u10 Z1302 10)⟩,⟨(R u13 Z2299 13),(R Z6628 u64 64),(R u13 Z2299 13),(R u13 Z2299 13)⟩,⟨Z3085,(R (R Z7478 u64 64) u104 104),Z3085,Z3085⟩⟩,⟨⟨Z672,(R Z4590 u109 109),Z672,Z672⟩,⟨Z1518,(R (R Z5603 u32 32) u96 96),Z1518,Z1518⟩,⟨Z2611,Z6809,Z2611,Z2611⟩,⟨(R Z3312 u96 96),(R Z7686 u64 64),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩,⟨⟨(R u4 Z976 4),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1853 68),(R Z5823 u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2751 117),Z6964,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3593,Z7843,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3875,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1165,(R Z5001 u79 79),Z1165,Z1165⟩,⟨(R u106 Z2176 106),Z6382,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2941 121),(R Z7279 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R u10 (R Z466 u2 2) 10) u42 42),Z4206,(R (R u10 (R Z466 u2 2) 10) u42 42),(R (R u10 (R Z466 u2 2) 10) u42 42)⟩,⟨(R u91 Z1372 91),(R Z5286 u109 109),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2416,Z6682,Z2416,Z2416⟩,⟨Z3102,Z7518,Z3102,Z3102⟩⟩,⟨⟨(R u13 Z721 13),Z4674,(R u13 Z721 13),(R u13 Z721 13)⟩,⟨Z1573,(R (R Z5639 u32 32) u96 96),Z1573,Z1573⟩,⟨Z2667,(R Z6847 u64 64),Z2667,Z2667⟩,⟨Z3384,Z7736,Z3384,Z3384⟩⟩,⟨⟨(R u68 Z1013 68),(R Z4855 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1929,Z5998,Z1929,Z1929⟩,⟨(R u117 Z2783 117),Z7001,(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1090,(R Z4895 u78 78),Z1090,Z1090⟩,⟨Z1975,Z6088,Z1975,Z1975⟩,⟨(R u117 Z2834 117),Z7189,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z275 u78 78),(R (R (R Z3998 u32 32) u78 78) u96 96),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R Z1207 u32 32),(R Z5047 u79 79),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2224,Z6478,Z2224,Z2224⟩,⟨(R u121 Z2981 121),Z7430,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4438 u32 32) u96 96) u109 109),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1409,Z5412,Z1409,Z1409⟩,⟨(R u112 Z2496 112),Z6749,(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3207,Z7635,Z3207,Z3207⟩⟩,⟨⟨Z877,(R (R Z4742 u78 78) u79 79),Z877,Z877⟩,⟨(R u106 Z1752 106),Z5698,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2710,Z6904,Z2710,Z2710⟩,⟨Z3470,Z7788,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3787,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1119,(R Z4935 u79 79),Z1119,Z1119⟩,⟨Z2022,Z6298,Z2022,Z2022⟩,⟨Z2894,Z7224,Z2894,Z2894⟩⟩,⟨⟨(R Z329 u79 79),(R Z4088 u79 79),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5121 u32 32) u96 96),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u112 (R u106 Z2269 106) 112),Z6562,(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨(R u121 Z3039 121),Z7458,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u13 (R u10 Z658 10) 13),Z4494,(R u13 (R u10 Z658 10) 13),(R u13 (R u10 Z658 10) 13)⟩,⟨Z1495,(R Z5564 u109 109),Z1495,Z1495⟩,⟨Z2581,Z6783,Z2581,Z2581⟩,⟨Z3260,Z7665,Z3260,Z3260⟩⟩,⟨⟨Z917,(R Z4782 u78 78),Z917,Z917⟩,⟨Z1818,Z5746,Z1818,Z1818⟩,⟨(R u117 Z2737 117),(R Z6940 u104 104),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3534,Z7823,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3835,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1137,(R (R (R Z4986 u32 32) u79 79) u96 96),Z1137,Z1137⟩,⟨Z2083,Z6342,Z2083,Z2083⟩,⟨(R u57 Z2929 57),Z7252,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4146,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1316,(R (R (R Z5239 u32 32) u96 96) u109 109),Z1316,Z1316⟩,⟨Z2357,Z6646,Z2357,Z2357⟩,⟨Z3089,Z7483,Z3089,Z3089⟩⟩,⟨⟨(R u13 Z709 13),Z4606,(R u13 Z709 13),(R u13 Z709 13)⟩,⟨Z1533,(R (R (R Z5617 u32 32) u96 96) u109 109),Z1533,Z1533⟩,⟨Z2635,Z6821,Z2635,Z2635⟩,⟨Z3351,(R Z7696 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u4 Z984 4),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1864 68),(R Z5837 u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2755 53),(R Z6970 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3620,(R Z7851 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u13 (R u1 Z180 1) 13),Z3879,(R u13 (R u1 Z180 1) 13),(R u13 (R u1 Z180 1) 13)⟩,⟨Z1174,(R Z5008 u79 79),Z1174,Z1174⟩,⟨(R u106 (R Z2185 u74 74) 106),(R Z6400 u64 64),(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨(R u121 Z2945 121),Z7284,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z518 u27 27),Z4242,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u91 Z1376 91),(R (R Z5327 u32 32) u96 96),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2420,Z6692,Z2420,Z2420⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7530 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z725,Z4683,Z725,Z725⟩,⟨(R u91 Z1597 91),(R (R Z5643 u32 32) u96 96),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2677,(R Z6857 u104 104),Z2677,Z2677⟩,⟨Z3412,(R Z7747 u64 64),Z3412,Z3412⟩⟩,⟨⟨(R u53 Z1027 53),(R (R Z4868 u78 78) u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1937,Z6014,Z1937,Z1937⟩,⟨(R u117 Z2787 117),Z7006,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3742,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1103,(R Z4901 u78 78),Z1103,Z1103⟩,⟨Z1984,(R Z6100 u64 64),Z1984,Z1984⟩,⟨(R u117 Z2844 117),Z7193,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4018 u78 78) u109 109),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1215,(R Z5055 u79 79),Z1215,Z1215⟩,⟨Z2234,(R Z6492 u64 64),Z2234,Z2234⟩,⟨(R u57 Z3001 57),(R Z7438 u104 104),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4454 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z5510 u32 32) u96 96),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u112 Z2503 112),Z6755,(R u112 Z2503 112),(R u112 Z2503 112)⟩,⟨(R Z3233 u64 64),(R Z7642 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z890 u2 2),(R (R Z4747 u78 78) u79 79),(R Z890 u2 2),(R Z890 u2 2)⟩,⟨Z1782,Z5719,Z1782,Z1782⟩,⟨Z2716,Z6910,Z2716,Z2716⟩,⟨Z3491,(R Z7797 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3799,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1123,(R (R (R Z4966 u32 32) u79 79) u96 96),Z1123,Z1123⟩,⟨(R Z2026 u104 104),Z6314,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨Z2903,Z7230,Z2903,Z2903⟩⟩,⟨⟨Z334,(R Z4100 u79 79),Z334,Z334⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5135,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2278,Z6592,Z2278,Z2278⟩,⟨Z3072,Z7466,Z3072,Z3072⟩⟩,⟨⟨(R u13 Z662 13),Z4506,(R u13 Z662 13),(R u13 Z662 13)⟩,⟨Z1500,(R (R Z5589 u32 32) u96 96),Z1500,Z1500⟩,⟨Z2599,(R Z6787 u104 104),Z2599,Z2599⟩,⟨(R u112 Z3293 112),(R Z7674 u104 104),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R Z942 u27 27),(R Z4822 u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u4 Z1828 4),(R Z5793 u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2741 117),Z6944,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3550,(R Z7832 u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3858,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1156,(R (R (R Z4990 u32 32) u79 79) u96 96),Z1156,Z1156⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6354,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2933 121),Z7262,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4170,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1335 u74 74),(R (R Z5244 u32 32) u96 96),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨(R u112 (R u106 Z2385 106) 112),(R Z6658 u104 104),(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,⟨Z3093,(R Z7487 u64 64),Z3093,Z3093⟩⟩,⟨⟨Z713,Z4620,Z713,Z713⟩,⟨(R Z1548 u96 96),(R (R Z5624 u32 32) u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2647,(R Z6828 u64 64),Z2647,Z2647⟩,⟨Z3357,Z7727,Z3357,Z3357⟩⟩,⟨⟨(R u4 Z990 4),(R Z4843 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1885 53),Z5864,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2759 53),Z6980,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3883,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1178,(R (R Z5021 u79 79) u109 109),Z1178,Z1178⟩,⟨Z2189,(R Z6425 u104 104),Z2189,Z2189⟩,⟨(R u57 Z2950 57),(R Z7289 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z546,Z4278,Z546,Z546⟩,⟨(R u91 Z1381 91),(R (R Z5346 u32 32) u96 96),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u112 Z2433 112),Z6702,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7565 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z780 u48 48),Z4695,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u65 Z1692 65),(R (R Z5650 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2683,(R Z6870 u104 104),Z2683,Z2683⟩,⟨Z3418,(R Z7756 u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u117 Z1056 117),(R Z4874 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1947,(R Z6028 u64 64),Z1947,Z1947⟩,⟨Z2806,(R Z7021 u64 64),Z2806,Z2806⟩,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3722,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1065 117),(R (R Z4882 u78 78) u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1968,Z6046,Z1968,Z1968⟩,⟨(R u53 Z2817 53),Z7028,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z248,(R Z3978 u78 78),Z248,Z248⟩,⟨Z1186,(R Z5028 u79 79),Z1186,Z1186⟩,⟨Z2210,Z6450,Z2210,Z2210⟩,⟨(R u121 Z2974 121),Z7409,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u10 (R u4 Z557 4) 10),Z4298,(R u10 (R u4 Z557 4) 10),(R u10 (R u4 Z557 4) 10)⟩,⟨(R u91 Z1388 91),(R Z5365 u109 109),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u112 Z2483 112),Z6716,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨(R Z3182 u64 64),(R Z7577 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4730,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1734 u2 2) u42 42),Z5661,(R (R Z1734 u2 2) u42 42),(R (R Z1734 u2 2) u42 42)⟩,⟨Z2693,(R Z6877 u64 64),Z2693,Z2693⟩,⟨Z3427,Z7764,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3763,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1110,(R (R Z4913 u79 79) u109 109),Z1110,Z1110⟩,⟨Z2001,Z6202,Z2001,Z2001⟩,⟨Z2859,Z7199,Z2859,Z2859⟩⟩,⟨⟨Z303,(R Z4050 u79 79),Z303,Z303⟩,⟨(R Z1230 u96 96),Z5082,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2239,Z6514,Z2239,Z2239⟩,⟨(R u121 Z3026 121),(R Z7447 u104 104),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u13 (R Z621 u9 9) 13),(R (R Z4464 u32 32) u96 96),(R u13 (R Z621 u9 9) 13),(R u13 (R Z621 u9 9) 13)⟩,⟨(R u91 Z1430 91),(R (R Z5518 u32 32) u96 96),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6760,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3244,Z7648,Z3244,Z3244⟩⟩,⟨⟨Z903,(R (R (R Z4755 u32 32) u78 78) u96 96),Z903,Z903⟩,⟨Z1803,Z5724,Z1803,Z1803⟩,⟨(R u53 Z2723 53),(R Z6916 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3501,Z7809,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3823,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1128,(R Z4977 u79 79),Z1128,Z1128⟩,⟨Z2042,(R Z6326 u104 104),Z2042,Z2042⟩,⟨(R Z2910 u104 104),Z7238,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4118 u79 79),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1288,(R (R Z5195 u32 32) u96 96),Z1288,Z1288⟩,⟨(R u106 Z2284 106),Z6618,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3078 u64 64),(R Z7475 u104 104),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u10 Z669 10),Z4534,(R u10 Z669 10),(R u10 Z669 10)⟩,⟨Z1509,(R (R Z5597 u32 32) u96 96),Z1509,Z1509⟩,⟨Z2608,(R Z6792 u64 64),Z2608,Z2608⟩,⟨(R u112 Z3302 112),Z7682,(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨Z966,(R (R (R Z4829 u32 32) u78 78) u96 96),Z966,Z966⟩,⟨(R u4 Z1837 4),Z5813,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2747 117),Z6957,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3587,(R Z7840 u104 104),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3868,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1162,(R Z4998 u79 79),Z1162,Z1162⟩,⟨(R u106 Z2167 106),Z6374,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2938 121),(R Z7271 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u10 (R (R Z461 u2 2) u9 9) 10),Z4187,(R u10 (R (R Z461 u2 2) u9 9) 10),(R u10 (R (R Z461 u2 2) u9 9) 10)⟩,⟨(R u91 Z1368 91),(R Z5260 u109 109),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2413,(R (R Z6672 u64 64) u104 104),Z2413,Z2413⟩,⟨Z3099,Z7510,Z3099,Z3099⟩⟩,⟨⟨(R u13 Z718 13),(R Z4642 u109 109),(R u13 Z718 13),(R u13 Z718 13)⟩,⟨Z1567,(R (R (R Z5630 u32 32) u96 96) u109 109),Z1567,Z1567⟩,⟨Z2661,Z6839,Z2661,Z2661⟩,⟨Z3376,Z7733,Z3376,Z3376⟩⟩,⟨⟨(R u68 Z1008 68),(R (R Z4851 u78 78) u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1913 117),Z5978,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2780 117),(R Z6991 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1076,(R Z4892 u78 78),Z1076,Z1076⟩,⟨(R Z1972 u104 104),(R Z6077 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u53 Z2821 53),Z7034,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z257,(R Z3987 u78 78),Z257,Z257⟩,⟨(R Z1204 u32 32),(R (R Z5034 u79 79) u109 109),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2220,Z6466,Z2220,Z2220⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7422 u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4422 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1392 91),Z5405,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u112 Z2490 112),Z6727,(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3204,Z7615,Z3204,Z3204⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z4738 u32 32) u78 78) u79 79) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 Z1743 106),Z5693,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2703,(R Z6882 u64 64),Z2703,Z2703⟩,⟨Z3443,(R Z7781 u64 64),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3780,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1116,(R (R Z4929 u79 79) u109 109),Z1116,Z1116⟩,⟨Z2018,Z6226,Z2018,Z2018⟩,⟨(R Z2883 u64 64),Z7205,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z317,(R Z4078 u79 79),Z317,Z317⟩,⟨(R Z1234 u96 96),(R (R Z5115 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2266 u42 42),(R Z6532 u64 64),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z3036 121),Z7451,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u13 Z655 13),(R Z4482 u109 109),(R u13 Z655 13),(R u13 Z655 13)⟩,⟨Z1469,Z5538,Z1469,Z1469⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6780,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3257,(R Z7659 u64 64),Z3257,Z3257⟩⟩,⟨⟨Z914,(R Z4766 u78 78),Z914,Z914⟩,⟨Z1815,(R Z5730 u109 109),Z1815,Z1815⟩,⟨(R u53 Z2732 53),Z6936,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3527,(R Z7820 u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3829,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1132,(R (R (R Z4982 u32 32) u79 79) u96 96),Z1132,Z1132⟩,⟨(R Z2054 u48 48),Z6336,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u57 Z2921 57),(R Z7247 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4138 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u10 Z1304 10),(R (R Z5235 u32 32) u96 96),(R u10 Z1304 10),(R u10 Z1304 10)⟩,⟨Z2316,(R Z6630 u104 104),Z2316,Z2316⟩,⟨Z3086,Z7479,Z3086,Z3086⟩⟩,⟨⟨(R u13 Z706 13),(R Z4592 u109 109),(R u13 Z706 13),(R u13 Z706 13)⟩,⟨Z1519,(R (R Z5604 u32 32) u96 96),Z1519,Z1519⟩,⟨Z2613,(R Z6817 u64 64),Z2613,Z2613⟩,⟨Z3331,(R Z7687 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u4 Z978 4),(R (R (R Z4834 u32 32) u78 78) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1854 68),(R Z5828 u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2752 117),(R Z6965 u104 104),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3594,(R Z7845 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3876,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1167,(R Z5003 u79 79),Z1167,Z1167⟩,⟨(R u106 Z2179 106),Z6386,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 Z2942 121),(R Z7280 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z493,(R Z4222 u109 109),Z493,Z493⟩,⟨(R u91 Z1373 91),(R Z5288 u109 109),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2417,(R Z6686 u64 64),Z2417,Z2417⟩,⟨Z3105,Z7520,Z3105,Z3105⟩⟩,⟨⟨Z722,Z4678,Z722,Z722⟩,⟨(R u91 Z1590 91),(R (R Z5640 u32 32) u96 96),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2668,Z6848,Z2668,Z2668⟩,⟨Z3385,Z7738,Z3385,Z3385⟩⟩,⟨⟨(R u68 Z1015 68),(R Z4856 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1931,Z6002,Z1931,Z1931⟩,⟨(R u117 Z2784 117),Z7002,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1098,(R Z4896 u78 78),Z1098,Z1098⟩,⟨(R Z1976 u104 104),Z6092,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u117 Z2835 117),Z7190,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z276 u78 78),(R (R (R Z3999 u32 32) u78 78) u96 96),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1209,(R Z5049 u79 79),Z1209,Z1209⟩,⟨Z2228,Z6482,Z2228,Z2228⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7431,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4439 u32 32) u96 96) u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5413,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u112 Z2499 112),Z6751,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3209,(R Z7637 u104 104),Z3209,Z3209⟩⟩,⟨⟨Z882,(R (R (R Z4743 u78 78) u79 79) u109 109),Z882,Z882⟩,⟨(R u106 Z1755 106),Z5699,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2713,Z6906,Z2713,Z2713⟩,⟨Z3471,Z7791,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3789,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1120,(R (R (R Z4939 u32 32) u79 79) u96 96),Z1120,Z1120⟩,⟨Z2023,Z6302,Z2023,Z2023⟩,⟨Z2896,Z7227,Z2896,Z2896⟩⟩,⟨⟨Z330,(R (R Z4090 u79 79) u109 109),Z330,Z330⟩,⟨(R u121 Z1268 121),(R (R Z5125 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2271 106),(R Z6568 u64 64),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7460 u64 64),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u13 (R u10 Z659 10) 13),Z4498,(R u13 (R u10 Z659 10) 13),(R u13 (R u10 Z659 10) 13)⟩,⟨(R Z1496 u77 77),(R Z5565 u109 109),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2582,Z6784,Z2582,Z2582⟩,⟨Z3261,(R Z7666 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R Z938 u27 27),(R (R (R Z4786 u32 32) u78 78) u96 96),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1822 4),Z5751,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2738 117),Z6941,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3540,Z7824,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3837,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1146,(R (R (R Z4987 u32 32) u79 79) u96 96),Z1146,Z1146⟩,⟨(R u57 Z2095 57),(R Z6346 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2930 121),Z7254,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4154,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1319,(R (R Z5241 u32 32) u96 96),Z1319,Z1319⟩,⟨Z2358,(R Z6650 u64 64),Z2358,Z2358⟩,⟨Z3090,Z7484,Z3090,Z3090⟩⟩,⟨⟨Z710,Z4610,Z710,Z710⟩,⟨Z1535,(R (R Z5621 u32 32) u96 96),Z1535,Z1535⟩,⟨Z2639,(R Z6823 u104 104),Z2639,Z2639⟩,⟨Z3352,(R Z7719 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u4 Z986 4),(R Z4838 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1871,Z5854,Z1871,Z1871⟩,⟨(R u53 Z2756 53),Z6972,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3632,(R Z7852 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u13 (R u1 Z186 1) 13),Z3880,(R u13 (R u1 Z186 1) 13),(R u13 (R u1 Z186 1) 13)⟩,⟨Z1175,(R Z5009 u79 79),Z1175,Z1175⟩,⟨(R u106 (R Z2186 u74 74) 106),Z6402,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨Z2946,(R Z7286 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u91 Z529 91),Z4250,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1377 91),Z5336,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2421,Z6694,Z2421,Z2421⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7540 u104 104),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z730,Z4690,Z730,Z730⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z5644 u32 32) u96 96),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2678,Z6861,Z2678,Z2678⟩,⟨Z3413,Z7749,Z3413,Z3413⟩⟩,⟨⟨(R u53 Z1032 53),(R Z4871 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1939,Z6018,Z1939,Z1939⟩,⟨(R u117 Z2788 117),(R Z7008 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3745,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1104,(R Z4902 u78 78),Z1104,Z1104⟩,⟨Z1986,Z6174,Z1986,Z1986⟩,⟨(R u117 Z2845 117),Z7194,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z281,(R Z4026 u78 78),Z281,Z281⟩,⟨Z1218,(R Z5056 u79 79),Z1218,Z1218⟩,⟨Z2235,Z6502,Z2235,Z2235⟩,⟨(R u57 Z3002 57),Z7439,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u13 Z602 13),(R (R Z4455 u32 32) u96 96),(R u13 Z602 13),(R u13 Z602 13)⟩,⟨(R Z1420 u32 32),(R (R Z5512 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u112 (R Z2504 u104 104) 112),Z6756,(R u112 (R Z2504 u104 104) 112),(R u112 (R Z2504 u104 104) 112)⟩,⟨(R Z3234 u64 64),Z7644,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z895,(R (R Z4748 u78 78) u79 79),Z895,Z895⟩,⟨Z1787,Z5720,Z1787,Z1787⟩,⟨Z2717,(R Z6911 u104 104),Z2717,Z2717⟩,⟨Z3493,Z7801,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3800,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1124,(R Z4968 u79 79),Z1124,Z1124⟩,⟨(R Z2027 u104 104),Z6316,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2906 u104 104),(R Z7232 u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4102 u79 79),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5137,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u112 (R u106 Z2279 106) 112),(R Z6600 u64 64),(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨(R Z3073 u64 64),(R Z7468 u104 104),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u10 Z663 10),Z4510,(R u10 Z663 10),(R u10 Z663 10)⟩,⟨Z1505,(R (R (R Z5590 u32 32) u96 96) u109 109),Z1505,Z1505⟩,⟨Z2601,Z6788,Z2601,Z2601⟩,⟨Z3295,(R Z7675 u104 104),Z3295,Z3295⟩⟩,⟨⟨(R u91 Z952 91),(R Z4824 u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1831 4),(R Z5794 u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2742 117),(R Z6945 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3582,(R Z7834 u104 104),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3859,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1157,(R Z4991 u79 79),Z1157,Z1157⟩,⟨(R u121 Z2123 121),Z6358,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2934 121),Z7263,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z384 u104 104),Z4171,(R Z384 u104 104),(R Z384 u104 104)⟩,⟨(R Z1337 u74 74),(R (R Z5245 u32 32) u96 96),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨(R u112 (R u106 Z2386 106) 112),(R Z6660 u104 104),(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,⟨Z3095,(R Z7488 u64 64),Z3095,Z3095⟩⟩,⟨⟨Z714,(R Z4626 u109 109),Z714,Z714⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R (R Z5626 u32 32) u96 96) u109 109),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2649,(R Z6833 u104 104),Z2649,Z2649⟩,⟨Z3359,Z7728,Z3359,Z3359⟩⟩,⟨⟨(R u68 Z999 68),(R Z4846 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1900 117),Z5872,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2760 53),(R Z6981 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3884,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1179,(R Z5024 u79 79),Z1179,Z1179⟩,⟨Z2194,(R Z6426 u104 104),Z2194,Z2194⟩,⟨(R u57 Z2951 57),Z7290,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u10 (R u4 Z548 4) 10),(R Z4282 u109 109),(R u10 (R u4 Z548 4) 10),(R u10 (R u4 Z548 4) 10)⟩,⟨(R u91 Z1384 91),(R (R Z5348 u32 32) u96 96),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u112 Z2435 112),(R Z6706 u64 64),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3158,Z7567,Z3158,Z3158⟩⟩,⟨⟨(R (R Z783 u32 32) u48 48),Z4702,(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R u65 Z1698 65),(R (R Z5651 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2684,(R Z6871 u104 104),Z2684,Z2684⟩,⟨Z3420,(R (R Z7758 u64 64) u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u117 Z1058 117),(R Z4875 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1948,Z6034,Z1948,Z1948⟩,⟨(R u53 Z2807 53),(R Z7023 u104 104),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3696⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28907 ok28907)
