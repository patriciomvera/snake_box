import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s34300 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391835) (lf 8560226100085774745656) (lf 90117)) (node (lf 1384489) (lf 8412553066105004310580) (lf 1384489) (lf 1384489)) (node (lf 6107521091) (lf 1022425978070679588) (lf 6107521091) (lf 6107521091)) (node (lf 1958059) (lf 855787287454646292) (lf 1958059) (lf 1958059))) (node (node (lf 1646761) (lf 918829990421299246) (lf 1153049062720471132) (lf 1646761)) (node (lf 91277957943850287122169894) (lf 1144052852273938486) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027432081) (lf 1022438074980466758) (lf 14027432081) (lf 14027432081)) (node (lf 9445818464106941382832) (lf 8191237156723686408214) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14161240211) (lf 1080966174210916410) (lf 14161240211) (lf 14161240211)) (node (lf 101167217918116) (lf 8855464095949909688410) (lf 101167217918116) (lf 101167217918116)) (node (lf 104576584825608357357961290) (lf 7674692288364302270476) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68727329366109) (lf 882802294725836848) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10805797007) (lf 1135039056553410672) (lf 10805797007) (lf 10805797007)) (node (lf 4228325425) (lf 124807186710548) (lf 4228325425) (lf 4228325425)) (node (lf 107598678076773038304280612) (lf 7674692289463813898254) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227927) (lf 1153049058962374692) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335431) (lf 3457383) (lf 1153040264479834172) (lf 1335431)) (node (lf 12416524453) (lf 8412697181293080428596) (lf 12416524453) (lf 12416524453)) (node (lf 51132458639373) (lf 1044959919260631078) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175177933) (lf 140751447654420) (lf 16175177933) (lf 16175177933))) (node (node (lf 1206973497100812292) (lf 1144009971924451374) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 8781505959783715618958) (lf 8855419042361449857082) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698569923) (lf 140754334580840) (lf 14698569923) (lf 14698569923)) (node (lf 2023603) (lf 1153049058022850582) (lf 2023603) (lf 2023603))) (node (node (lf 1677910037) (lf 1135019264605519877) (lf 1677910037) (lf 1677910037)) (node (lf 1531963) (lf 9372026979807314968678) (lf 1531963) (lf 1531963)) (node (lf 8389369947) (lf 8560280119092047478796) (lf 8389369947) (lf 8389369947)) (node (lf 14093884496544365527102) (lf 855787294031331388) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14966841495) (lf 837765192095285294) (lf 14966841495) (lf 14966841495)) (node (lf 11953940559313576148996) (lf 1022424877619511318) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407143297191) (lf 87970996731924) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309863) (lf 8117423167627042734118) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1105927) (lf 3391859) (lf 1153040264614051902) (lf 1105927)) (node (lf 11745452171) (lf 963872580610506806) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898132620) (lf 1044959920468590648) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114734831) (lf 846764700942696470) (lf 17114734831) (lf 17114734831))) (node (node (lf 11745239183) (lf 1135006071204577332) (lf 11745239183) (lf 11745239183)) (node (lf 3691421747) (lf 8855401037858544992332) (lf 3691421747) (lf 3691421747)) (node (lf 52232641372183) (lf 6936651388628737638412) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798647) (lf 7305766421785276301338) (lf 7986798647) (lf 7986798647))) (node (node (lf 1270046982567772170) (lf 1080981567373705302) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 9224227823600260169882) (lf 1022424876948422668) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14967070935) (lf 720660612304289806) (lf 14967070935) (lf 14967070935)) (node (lf 3293443) (lf 972886381901316166) (lf 3293443) (lf 3293443))) (node (node (lf 12013854883) (lf 7896125293534955274286) (lf 12013854883) (lf 12013854883)) (node (lf 14430052551) (lf 140754333941786) (lf 14430052551) (lf 14430052551)) (node (lf 132506789404873) (lf 96767761055764) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359035) (lf 1153022671488221232) (lf 3359035) (lf 3359035)))) (node (node (node (lf 598057) (lf 3359103) (lf 8560262136579375169606) (lf 598057)) (node (lf 15906349221) (lf 1135024762163740726) (lf 15906349221) (lf 15906349221)) (node (lf 16040648847) (lf 1130517868430622782) (lf 16040648847) (lf 16040648847)) (node (lf 13577312604388730732592) (lf 7969786155846221561878) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10805715085) (lf 131950455947318) (lf 10805715085) (lf 10805715085)) (node (lf 33538661834789) (lf 8412697199984778100822) (lf 33538661834789) (lf 33538661834789)) (node (lf 9076798002144061472918) (lf 999887087602483212) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 15638143161) (lf 882795697656070180) (lf 15638143161) (lf 15638143161))) (node (node (lf 12684894363) (lf 1144034161046044762) (lf 12684894363) (lf 12684894363)) (node (lf 4228341807) (lf 1022418280012775438) (lf 4228341807) (lf 4228341807)) (node (lf 193520355475536) (lf 1153012773601722382) (lf 193520355475536) (lf 193520355475536)) (node (lf 3260685) (lf 140752387833950) (lf 3260685) (lf 3260685))) (node (node (lf 8412526037914533249156) (lf 9371972905825460846638) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973352521) (lf 124809066578008) (lf 5973352521) (lf 5973352521)) (node (lf 909411) (lf 828759092217905172) (lf 909411) (lf 909411)) (node (lf 3162439) (lf 1153043562209460272) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548871) (lf 3539291) (lf 7305766440476973973564) (lf 548871)) (node (lf 7046766631) (lf 9371783757939645825076) (lf 7046766631) (lf 7046766631)) (node (lf 14698520779) (lf 1022413883576811558) (lf 14698520779) (lf 14698520779)) (node (lf 2056363) (lf 140750105313300) (lf 2056363) (lf 2056363))) (node (node (lf 1812045835) (lf 981880385204600878) (lf 1812045835) (lf 1812045835)) (node (lf 105015240155303) (lf 8486421110491804434490) (lf 105015240155303) (lf 105015240155303)) (node (lf 132505178579089) (lf 1130524466708447312) (lf 132505178579089) (lf 132505178579089)) (node (lf 958547) (lf 8560181045397803286550) (lf 958547) (lf 958547))) (node (node (lf 10182836929063844724740) (lf 1144016568389681159) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638441930775) (lf 9298194960918998990938) (lf 34638441930775) (lf 34638441930775)) (node (lf 104576584825607806998102042) (lf 8117423153333391573004) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14020088513050675216444) (lf 1044931881311469616) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12819112087) (lf 1144052852273938437) (lf 12819112087) (lf 12819112087)) (node (lf 175926021685296) (lf 138001863180308) (lf 175926021685296) (lf 175926021685296)) (node (lf 128108474179749) (lf 8560145012202737745934) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162395) (lf 8560081975002093977638) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597579) (lf 3309929) (lf 1153049060572987452) (lf 1597579)) (node (lf 15637881001) (lf 9371927873127721943092) (lf 15637881001) (lf 15637881001)) (node (lf 100344827939107644646129676) (lf 1022425978875985968) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941733) (lf 1044957166320730132) (lf 1941733) (lf 1941733))) (node (node (lf 1155211) (lf 837768495797583924) (lf 1155211) (lf 1155211)) (node (lf 7583703081) (lf 8855464078357723643962) (lf 7583703081) (lf 7583703081)) (node (lf 14832787653) (lf 7674485122781442850828) (lf 14832787653) (lf 14832787653)) (node (lf 1859795) (lf 8560027925209495666714) (lf 1859795) (lf 1859795))) (node (node (lf 5972893717) (lf 1144026463994478597) (lf 5972893717) (lf 5972893717)) (node (lf 94905178124558541550665754) (lf 1022395190134030348) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353243) (lf 87970459844622) (lf 16980353243) (lf 16980353243)) (node (lf 141304358756543) (lf 1044938478381236284) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 999903581619568790) (lf 1035923578652377134) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 15369543875) (lf 1022439171270885398) (lf 15369543875) (lf 15369543875)) (node (lf 8781695141208057757862) (lf 891795194289242132) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3457327) (lf 1153029267886997542) (lf 3457327) (lf 3457327)))) (node (node (node (lf 581639) (lf 3539315) (lf 8560289153779092930622) (lf 581639)) (node (lf 12685025451) (lf 1080966172666970166) (lf 12685025451) (lf 12685025451)) (node (lf 14966989003) (lf 1022424880169648188) (lf 14966989003) (lf 14966989003)) (node (lf 1958119) (lf 972865490509299734) (lf 1958119) (lf 1958119))) (node (node (lf 1433743) (lf 102258474139655) (lf 1433743) (lf 1433743)) (node (lf 3959873587) (lf 8855419052257054507084) (lf 3959873587) (lf 3959873587)) (node (lf 119311441748119) (lf 8559964867118130970636) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023639) (lf 8560145018799807512602) (lf 2023639) (lf 2023639))) (node (node (lf 1532059) (lf 1135024762902249558) (lf 1532059) (lf 1532059)) (node (lf 68723570860085) (lf 1022438071088152588) (lf 68723570860085) (lf 68723570860085)) (node (lf 1827035) (lf 747685508603494414) (lf 1827035) (lf 1827035)) (node (lf 3514795) (lf 990906277968969808) (lf 3514795) (lf 3514795))) (node (node (lf 10773132748219717271556) (lf 9298077843139431333934) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 15503777987) (lf 124806382223408) (lf 15503777987) (lf 15503777987)) (node (lf 132506789388489) (lf 107762877497364) (lf 132506789388489) (lf 132506789388489)) (node (lf 3506491) (lf 7674701315354766327856) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1253511) (lf 3473791) (lf 1153049061244076102) (lf 1253511)) (node (lf 1062952877965000868) (lf 1080983764853276726) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 1071978771065159822) (lf 140752723623998) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 132507191877809) (lf 6936804516513626652694) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14027071633) (lf 139646432886791) (lf 14027071633) (lf 14027071633)) (node (lf 31339638464533) (lf 9371927891819419615318) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973401625) (lf 6494001588452941152268) (lf 5973401625) (lf 5973401625)) (node (lf 135255501242552) (lf 140748495519780) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 14832607387) (lf 1080989263820882020) (lf 14832607387) (lf 14832607387)) (node (lf 8523341871) (lf 1022431474152505358) (lf 8523341871) (lf 8523341871)) (node (lf 843875) (lf 7305703364793423233038) (lf 843875) (lf 843875)) (node (lf 3244303) (lf 1153012775078117412) (lf 3244303) (lf 3244303))) (node (node (lf 88858040197222780681601030) (lf 9372080992216517935150) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027399367) (lf 124809469231198) (lf 14027399367) (lf 14027399367)) (node (lf 811083) (lf 972874282441244692) (lf 811083) (lf 811083)) (node (lf 3375437) (lf 8560136028093227171896) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 286739) (lf 3440993) (lf 8191210156016643063868) (lf 286739)) (node (lf 3825606697) (lf 8855355988668131672116) (lf 3825606697) (lf 3825606697)) (node (lf 1663115) (lf 1022421580158320678) (lf 1663115) (lf 1663115)) (node (lf 7584194661) (lf 990896377800671252) (lf 7584194661) (lf 7584194661))) (node (node (lf 10403029131) (lf 1035923580867362862) (lf 10403029131) (lf 10403029131)) (node (lf 131404458762415) (lf 8043744288718243676218) (lf 131404458762415) (lf 131404458762415)) (node (lf 6107586627) (lf 140754334384208) (lf 6107586627) (lf 6107586627)) (node (lf 974899) (lf 1153035863883120662) (lf 974899) (lf 974899))) (node (node (lf 10256632912558071889926) (lf 981896877879017548) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 93696104730989123407855638) (lf 9372081016405773746266) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610245001371) (lf 1153029266142167052) (lf 122610245001371) (lf 122610245001371)) (node (lf 1153060609606910172) (lf 882806692772347960) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14966841505) (lf 810743594062610478) (lf 14966841505) (lf 14966841505)) (node (lf 4765294659) (lf 127558583386132) (lf 4765294659) (lf 4765294659)) (node (lf 1062975421309026468) (lf 1153030365788028942) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3178789) (lf 7231952430489609371686) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 1153030369009254462) (lf 7158066364012550996100)) (node (lf 3959775267) (lf 9371972909123995729972) (lf 3959775267) (lf 3959775267)) (node (lf 114912724033677) (lf 140752723509296) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 6936669408524805292054) (lf 1957999) (lf 1957999))) (node (node (lf 1679501) (lf 981883683873701940) (lf 1679501) (lf 1679501)) (node (lf 11879702673) (lf 9298194943326812946490) (lf 11879702673) (lf 11879702673)) (node (lf 14497235140) (lf 792710503452540940) (lf 14497235140) (lf 14497235140)) (node (lf 8389566565) (lf 8560081968405024210970) (lf 8389566565) (lf 8389566565))) (node (node (lf 14563877015) (lf 981902375437156438) (lf 14563877015) (lf 14563877015)) (node (lf 105016045559979) (lf 124805308317708) (lf 105016045559979) (lf 105016045559979)) (node (lf 1810637) (lf 936826793187508238) (lf 1810637) (lf 1810637)) (node (lf 9445881521099197104318) (lf 990896382364319806) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1319065) (lf 7527109347266800336942) (lf 1319065) (lf 1319065)) (node (lf 8412634141899923931268) (lf 124805308432410) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454243941) (lf 87971265200148) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408183) (lf 1153035864956862502) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1630343) (lf 3219847) (lf 1153035866970128452) (lf 1630343)) (node (lf 12684976269) (lf 981896874993221686) (lf 12684976269) (lf 12684976269)) (node (lf 14027382927) (lf 1130522266342981692) (lf 14027382927) (lf 14027382927)) (node (lf 1958063) (lf 140748227002390) (lf 1958063) (lf 1958063))) (node (node (lf 5435957263) (lf 117656670355510) (lf 5435957263) (lf 5435957263)) (node (lf 12148170915) (lf 9298185946023162839116) (lf 12148170915) (lf 12148170915)) (node (lf 135804250415255) (lf 738678309214519308) (lf 135804250415255) (lf 135804250415255)) (node (lf 17249001689) (lf 8560226083593100328986) (lf 17249001689) (lf 17249001689))) (node (node (lf 12550627467) (lf 1144031962157006934) (lf 12550627467) (lf 12550627467)) (node (lf 1548475) (lf 140752723214348) (lf 1548475) (lf 1548475)) (node (lf 17114587351) (lf 882793497424855054) (lf 17114587351) (lf 17114587351)) (node (lf 3211529) (lf 990910676015480920) (lf 3211529) (lf 3211529))) (node (node (lf 10773348927599102173188) (lf 9298122879135705120814) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1646665) (lf 138001327063100) (lf 1646665) (lf 1646665)) (node (lf 16175145161) (lf 120957017227284) (lf 16175145161) (lf 16175145161)) (node (lf 3408193) (lf 7674728336952530599984) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1253509) (lf 810743599364210734) (lf 1153042464845299792) (lf 1253509)) (node (lf 1062952877964951692) (lf 1080989262411497526) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 5436448841) (lf 1022435875822960708) (lf 5436448841) (lf 5436448841)) (node (lf 141303419314385) (lf 7010609507207108591638) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1543675923) (lf 963872583764852794) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 9371972927815693402198) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14564384921) (lf 7674638245168773726220) (lf 14564384921) (lf 14564384921)) (node (lf 1040507) (lf 891803996422455334) (lf 1040507) (lf 1040507))) (node (node (lf 14832607373) (lf 1144039658604183652) (lf 14832607373) (lf 14832607373)) (node (lf 69823216672815) (lf 140752723230734) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892579) (lf 8560081961807954444302) (lf 1892579) (lf 1892579)) (node (lf 3178773) (lf 8117414159328276348964) (lf 3178773) (lf 3178773))) (node (node (lf 127004935774371) (lf 1026919677798301748) (lf 127004935774371) (lf 127004935774371)) (node (lf 14564270277) (lf 17181728928) (lf 14564270277) (lf 14564270277)) (node (lf 1958125) (lf 140749299908628) (lf 1958125) (lf 1958125)) (node (lf 3244369) (lf 8191210153817619808312) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1204357) (lf 3424613) (lf 7969885255928744820796) (lf 1204357)) (node (lf 11879653543) (lf 8412679166894570913844) (lf 11879653543) (lf 11879653543)) (node (lf 44535388921869) (lf 1022431475763118118) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315693645) (lf 936857579513495572) (lf 7315693645) (lf 7315693645))) (node (node (lf 11476885643) (lf 1135002772535476270) (lf 11476885643) (lf 11476885643)) (node (lf 7010555477762724118670) (lf 9298122885732774887482) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1728659) (lf 140752723869788) (lf 1728659) (lf 1728659)) (node (lf 111830139851395718072385586) (lf 8560280124589605617686) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14429659287) (lf 1035940073407561804) (lf 14429659287) (lf 14429659287)) (node (lf 11511025036863824265240) (lf 9298240002412830916708) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9224362949183415074970) (lf 8191291194421656813580) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2089087) (lf 990893083829436472) (lf 2089087) (lf 2089087))) (node (node (lf 12819062927) (lf 8412526041208705155118) (lf 12819062927) (lf 12819062927)) (node (lf 14161600707) (lf 1022407285433204758) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798886) (lf 1153042460416114702) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309861) (lf 8117414160427787976742) (lf 3309861) (lf 3309861)))) (node (node (node (lf 565253) (lf 3457393) (lf 8560226103384309628990) (lf 565253)) (node (lf 1532075) (lf 9298239976024551850036) (lf 1532075) (lf 1532075)) (node (lf 121509793800333) (lf 1022424879901212728) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735143) (lf 738678309885607958) (lf 8523735143) (lf 8523735143))) (node (node (lf 1215997189231337478) (lf 1035926879402246196) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 16174686377) (lf 9372080998813587701818) (lf 16174686377) (lf 16174686377)) (node (lf 52232775721031) (lf 1044912086343385100) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800679) (lf 1153022670011826202) (lf 8523800679) (lf 8523800679))) (node (node (lf 972878685320454294) (lf 1035945570965700694) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 9224227824150620029098) (lf 1022413881831981068) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6376087639) (lf 6789077437138304417806) (lf 6376087639) (lf 6376087639)) (node (lf 17249067249) (lf 936856485370658884) (lf 17249067249) (lf 17249067249))) (node (node (lf 11208532131) (lf 8486340039101441851438) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821732469624815622) (lf 1022425977399590938) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282160193960214593576) (lf 936833390257324052) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3178809) (lf 7010591507102250238000) (lf 3178809) (lf 3178809)))) (node (node (node (lf 204817) (lf 3441021) (lf 8191291226307494019142) (lf 204817)) (node (lf 12685025421) (lf 1144026463994478646) (lf 12685025421) (lf 12685025421)) (node (lf 14966939847) (lf 140752723607612) (lf 14966939847) (lf 14966939847)) (node (lf 13577312605488510992464) (lf 8560036930209727168534) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9731956877) (lf 126452763508790) (lf 9731956877) (lf 9731956877)) (node (lf 837768498751226002) (lf 9371981929517390020684) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9076798002144061571270) (lf 882793497290637324) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577667257) (lf 1153049058291286042) (lf 16577667257) (lf 16577667257))) (node (node (lf 12550627467) (lf 1080983766262743130) (lf 12550627467) (lf 12550627467)) (node (lf 16980091061) (lf 124805308334094) (lf 16980091061) (lf 16980091061)) (node (lf 6376071249) (lf 140748226936846) (lf 6376071249) (lf 6376071249)) (node (lf 3326217) (lf 999920074293493852) (lf 3326217) (lf 3326217))) (node (node (lf 125906229436579) (lf 9298140893534214635566) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047028807) (lf 138001863934020) (lf 7047028807) (lf 7047028807)) (node (lf 893027) (lf 846766893925957652) (lf 893027) (lf 893027)) (node (lf 3195205) (lf 8560226095687728234544) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1384593) (lf 95666571755566) (lf 1153042465382170712) (lf 1384593)) (node (lf 26941189316623) (lf 1135033558256894006) (lf 26941189316623) (lf 26941189316623)) (node (lf 7583965257) (lf 140752723673156) (lf 7583965257) (lf 7583965257)) (node (lf 9445818464107210014928) (lf 8117423158830949711894) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10403111059) (lf 1026922978682372154) (lf 10403111059) (lf 10403111059)) (node (lf 103915996995749) (lf 9298239994716249522262) (lf 103915996995749) (lf 103915996995749)) (node (lf 52233044189211) (lf 7674674273965792755724) (lf 52233044189211) (lf 52233044189211)) (node (lf 2089211) (lf 140748629737510) (lf 2089211) (lf 2089211))) (node (node (lf 990895282853200012) (lf 1135033558995271782) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 17114325167) (lf 16845635604) (lf 17114325167) (lf 17114325167)) (node (lf 59930430971973) (lf 8191183109130111352846) (lf 59930430971973) (lf 59930430971973)) (node (lf 3293461) (lf 8191246171619522560036) (lf 3293461) (lf 3293461))) (node (node (lf 8486285992611741450374) (lf 1144013269854765108) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638143177) (lf 1022418281489170468) (lf 15638143177) (lf 15638143177)) (node (lf 1941675) (lf 972878680487821332) (lf 1941675) (lf 1941675)) (node (lf 3178841) (lf 1153029269094957112) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 90119) (lf 3440987) (lf 1153035866164822072) (lf 90119)) (node (lf 2751782949) (lf 8486340042399976734772) (lf 2751782949) (lf 2751782949)) (node (lf 6107521035) (lf 1044959919126413348) (lf 6107521035) (lf 6107521035)) (node (lf 1859787) (lf 882808885621522452) (lf 1859787) (lf 1859787))) (node (node (lf 7379454317793767374980) (lf 918829990555516974) (lf 1153049062854688862) (lf 7379454317793767374980)) (node (lf 91277957943850287122169870) (lf 7896125300132025040954) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16174948553) (lf 1044959921408114758) (lf 16174948553) (lf 16174948553)) (node (lf 9445818463007429755056) (lf 7674737329858134196246) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 945853788618670227) (lf 1135009369605242938) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 103366241173668) (lf 9298185953719744233562) (lf 103366241173668) (lf 103366241173668)) (node (lf 104576584825608357357961242) (lf 8560136003903971360780) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329366077) (lf 936845490254381104) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12819112091) (lf 1144046255673950320) (lf 12819112091) (lf 12819112091)) (node (lf 4094107697) (lf 124807320944660) (lf 4094107697) (lf 4094107697)) (node (lf 107598382910851810972958756) (lf 8560136005003482988558) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3277079) (lf 6789194543922755797030) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597575) (lf 3539303) (lf 8191345264005464424508) (lf 1597575)) (node (lf 15637749925) (lf 8486484157588052852788) (lf 15637749925) (lf 15637749925)) (node (lf 100344827939109294114947140) (lf 140752723427366) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1974509) (lf 1044953867785797652) (lf 1974509) (lf 1974509))) (node (node (lf 9887797105876965343236) (lf 98964972421172) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8781505959233624260750) (lf 9298140900131284402234) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14698569875) (lf 720654015100207116) (lf 14698569875) (lf 14698569875)) (node (lf 2056419) (lf 792721505682587674) (lf 2056419) (lf 2056419))) (node (node (lf 3825410071) (lf 1135019265209892940) (lf 3825410071) (lf 3825410071)) (node (lf 34638710399003) (lf 9372081023002843512934) (lf 34638710399003) (lf 34638710399003)) (node (lf 68725718605901) (lf 1153042460281896972) (lf 68725718605901) (lf 68725718605901)) (node (lf 115457101795695841518534718) (lf 936852087324147772) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14966841487) (lf 918829986595913774) (lf 14966841487) (lf 14966841487)) (node (lf 11953940561512800755716) (lf 1022425977131155478) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 135805189808295) (lf 792716001010696212) (lf 135805189808295) (lf 135805189808295)) (node (lf 3326247) (lf 8191210143922015158310) (lf 3326247) (lf 3326247)))) (node (node (node (lf 122887) (lf 3424627) (lf 8191345265104976052286) (lf 122887)) (node (lf 12550758563) (lf 981886979388424246) (lf 12550758563) (lf 12550758563)) (node (lf 8707854107422429315212) (lf 140752723574840) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1974511) (lf 882793497961725974) (lf 1974511) (lf 1974511))) (node (node (lf 11745222795) (lf 1144013270325116980) (lf 11745222795) (lf 11745222795)) (node (lf 3959857203) (lf 9298122895628379537484) (lf 3959857203) (lf 3959857203)) (node (lf 65426780905495) (lf 7010438364923710062604) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986667575) (lf 7969849208440028119066) (lf 7986667575) (lf 7986667575))) (node (node (lf 1270064574753816586) (lf 1135024762163740677) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1548349) (lf 1022425976460066828) (lf 1548349) (lf 1548349)) (node (lf 140202699612375) (lf 6493947546356924235790) (lf 140202699612375) (lf 140202699612375)) (node (lf 3326211) (lf 1044943975939375174) (lf 3326211) (lf 3326211))) (node (node (lf 12013887651) (lf 8043699246124900122670) (lf 12013887651) (lf 12013887651)) (node (lf 15503794375) (lf 124805576917028) (lf 15503794375) (lf 15503794375)) (node (lf 15638257865) (lf 101165807632404) (lf 15638257865) (lf 15638257865)) (node (lf 3391803) (lf 7010609521500759752752) (lf 3391803) (lf 3391803)))) (node (node (node (lf 79791760605869320014184452) (lf 3383707) (lf 8191345269503022563398) (lf 79791760605869320014184452)) (node (lf 15906152589) (lf 1144031961552699446) (lf 15906152589) (lf 15906152589)) (node (lf 1071978771065159878) (lf 1130522266477199422) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 141303419363561) (lf 8117360108436166410262) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 11879456909) (lf 138547391594550) (lf 11879456909) (lf 11879456909)) (node (lf 29140480991253) (lf 8486484176279750525014) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798001593970114710) (lf 1044923083876270092) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140753999036632) (lf 891802896910827556) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 14832378011) (lf 1144034161180262490) (lf 14832378011) (lf 14832378011)) (node (lf 8523341883) (lf 1022421578547707918) (lf 8523341883) (lf 8523341883)) (node (lf 193520355442768) (lf 6789194530728616263694) (lf 193520355442768) (lf 193520355442768)) (node (lf 3293453) (lf 140753058922600) (lf 3293453) (lf 3293453))) (node (node (lf 1368103) (lf 8855473078959908634670) (lf 1368103) (lf 1368103)) (node (lf 7047094345) (lf 138003206111320) (lf 7047094345) (lf 7047094345)) (node (lf 1007727) (lf 882802288551657492) (lf 1007727) (lf 1007727)) (node (lf 3211591) (lf 1153049059767681072) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 155659) (lf 3318163) (lf 7674701321951836094524) (lf 155659)) (node (lf 3288670245) (lf 7896125296833490157620) (lf 3288670245) (lf 3288670245)) (node (lf 13758980235) (lf 1022418281623388198) (lf 13758980235) (lf 13758980235)) (node (lf 1663147) (lf 891817184522125332) (lf 1663147) (lf 1663147))) (node (node (lf 1812062219) (lf 981880385338818606) (lf 1812062219) (lf 1812062219)) (node (lf 97318524477583) (lf 8855355991966666555450) (lf 97318524477583) (lf 97318524477583)) (node (lf 1080978823225868432) (lf 1130525566220091472) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 958515) (lf 7969930271034297679894) (lf 958515) (lf 958515))) (node (node (lf 1243022085866012676) (lf 1144016568994218042) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 31339772698647) (lf 9371981937213971415130) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610379350171) (lf 8191210129628363997196) (lf 122610379350171) (lf 122610379350171)) (node (lf 14020088513050138345532) (lf 140749300826160) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 14966595735) (lf 1144052852743716988) (lf 14966595735) (lf 14966595735)) (node (lf 175926021652528) (lf 124807857881108) (lf 175926021652528) (lf 175926021652528)) (node (lf 1062977070778040516) (lf 1153025967741452302) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3195163) (lf 1153018272770555942) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335443) (lf 3359083) (lf 7969885257028256448574) (lf 1335443)) (node (lf 8560118009301034123428) (lf 8486529193584326639668) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912724082885) (lf 1022431476434206768) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980484301) (lf 140753058463764) (lf 16980484301) (lf 16980484301))) (node (node (lf 13758472331) (lf 918833288956182580) (lf 13758472331) (lf 13758472331)) (node (lf 7583703057) (lf 9298185936127558189114) (lf 7583703057) (lf 7583703057)) (node (lf 14832836805) (lf 1152999579327774732) (lf 14832836805) (lf 14832836805)) (node (lf 1859763) (lf 8560036932408750424090) (lf 1859763) (lf 1859763))) (node (node (lf 5973155865) (lf 1144026464464650316) (lf 5973155865) (lf 5973155865)) (node (lf 94905178124558541550600218) (lf 124803965157388) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810651) (lf 792711602964168718) (lf 1810651) (lf 1810651)) (node (lf 9445881521099734106334) (lf 140750106132540) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 999903581619568782) (lf 1080959575597170734) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 13758963909) (lf 1130525562327777302) (lf 13758963909) (lf 13758963909)) (node (lf 9076843046387410583718) (lf 936831191234035732) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309873) (lf 8560181054193896308774) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1171591) (lf 3252619) (lf 1153043563148984382) (lf 1171591)) (node (lf 11879669901) (lf 1135009369000722486) (lf 11879669901) (lf 11879669901)) (node (lf 14027415695) (lf 1022425979681292348) (lf 14027415695) (lf 14027415695)) (node (lf 16040911023) (lf 990879889018814486) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187857) (lf 102263641554998) (lf 1187857) (lf 1187857)) (node (lf 3691405347) (lf 9298140910026889052236) (lf 3691405347) (lf 3691405347)) (node (lf 122610110881991) (lf 6493947545257412608012) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114783975) (lf 1153025968546758682) (lf 17114783975) (lf 17114783975))) (node (node (lf 1794203) (lf 1144031961552699397) (lf 1794203) (lf 1794203)) (node (lf 8389107765) (lf 1022439170599796748) (lf 8389107765) (lf 8389107765)) (node (lf 17114587355) (lf 792721504877281294) (lf 17114587355) (lf 17114587355)) (node (lf 3547567) (lf 999913477223727184) (lf 3547567) (lf 3547567))) (node (node (lf 10773348921001831055364) (lf 9371864819434403758126) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 127008023044291) (lf 124806919094328) (lf 127008023044291) (lf 127008023044291)) (node (lf 132506789388457) (lf 108862389141524) (lf 132506789388457) (lf 132506789388457)) (node (lf 3522875) (lf 8117423173124600873008) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1384583) (lf 3506559) (lf 8560262142076933308496) (lf 1384583)) (node (lf 1062946280492531852) (lf 1135026961187029046) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 1071978771065127054) (lf 140754334236734) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 141303419347177) (lf 7674674279463350894614) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14027202705) (lf 139647037456438) (lf 14027202705) (lf 14027202705)) (node (lf 64325255864341) (lf 8486529212276024311894) (lf 64325255864341) (lf 64325255864341)) (node (lf 1549287205854838808) (lf 8560036924712169029644) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 140753059381432) (lf 792724804620124198) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 12684894349) (lf 1080989262411497479) (lf 12684894349) (lf 12684894349)) (node (lf 34638576148527) (lf 1022438071222370318) (lf 34638576148527) (lf 34638576148527)) (node (lf 811075) (lf 7674638246268285353998) (lf 811075) (lf 811075)) (node (lf 3260687) (lf 6789194542823244169252) (lf 3260687) (lf 3260687))) (node (node (lf 88859811084653856798556166) (lf 837768490630168628) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270279) (lf 138003608764510) (lf 14564270279) (lf 14564270279)) (node (lf 811051) (lf 990888681219162132) (lf 811051) (lf 811051)) (node (lf 3391821) (lf 1153024871048380472) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 548899) (lf 3473761) (lf 8560145037491505184828) (lf 548899)) (node (lf 7046832169) (lf 9298077846437966217268) (lf 7046832169) (lf 7046832169)) (node (lf 14698504387) (lf 1130507971215212582) (lf 14698504387) (lf 14698504387)) (node (lf 8389533805) (lf 999903577189629972) (lf 8389533805) (lf 8389533805))) (node (node (lf 11476770955) (lf 1080959577006932014) (lf 11476770955) (lf 11476770955)) (node (lf 105015105904807) (lf 8412679170193105797178) (lf 105015105904807) (lf 105015105904807)) (node (lf 1761491) (lf 1044959922616074328) (lf 1761491) (lf 1761491)) (node (lf 811091) (lf 8117540252421261557782) (lf 811091) (lf 811091))) (node (node (lf 10256777027746147745798) (lf 981896878013235276) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 93696104730988573316399126) (lf 8855473108646722584676) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224371956933029675210) (lf 7674737324360576057356) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609606910140) (lf 891813892027105336) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10403111055) (lf 6862999539014284247086) (lf 10403111055) (lf 10403111055)) (node (lf 5570617411) (lf 17181925396) (lf 5570617411) (lf 5570617411)) (node (lf 1892455) (lf 8560226076996030562318) (lf 1892455) (lf 1892455)) (node (lf 3195173) (lf 8560118003799113007142) (lf 3195173) (lf 3195173)))) (node (node (node (lf 106501) (lf 3375473) (lf 7969930293024530235454) (lf 106501)) (node (lf 3959775243) (lf 8855473082258443518004) (lf 3959775243) (lf 3959775243)) (node (lf 130306960662733) (lf 140754334122032) (lf 130306960662733) (lf 130306960662733)) (node (lf 7584211047) (lf 7010456384819777716246) (lf 7584211047) (lf 7584211047))) (node (node (lf 1171471) (lf 1026919680013271092) (lf 1171471) (lf 1171471)) (node (lf 16174686383) (lf 9371981919621785370682) (lf 16174686383) (lf 16174686383)) (node (lf 14765670596) (lf 828739301008375820) (lf 14765670596) (lf 14765670596)) (node (lf 8389566517) (lf 1153018271965249562) (lf 8389566517) (lf 8389566517))) (node (node (lf 12416458905) (lf 981902375571374166) (lf 12416458905) (lf 12416458905)) (node (lf 105016045559963) (lf 137999447851020) (lf 105016045559963) (lf 105016045559963)) (node (lf 2072797) (lf 140747017977870) (lf 2072797) (lf 2072797)) (node (lf 9408965512754617893054) (lf 999903581619077182) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1319057) (lf 7896044228741662457902) (lf 1319057) (lf 1319057)) (node (lf 1630279) (lf 137999447965722) (lf 1630279) (lf 1630279)) (node (lf 62129454227529) (lf 792718200033984532) (lf 62129454227529) (lf 62129454227529)) (node (lf 3424567) (lf 8560262118987189125158) (lf 3424567) (lf 3424567)))) (node (node (node (lf 139271) (lf 3375485) (lf 1153042464039993412) (lf 139271)) (node (lf 12685025445) (lf 1026932871938015286) (lf 12685025445) (lf 12685025445)) (node (lf 16040845521) (lf 1130525564877914172) (lf 16040845521) (lf 16040845521)) (node (lf 1974385) (lf 8191093041535610290198) (lf 1974385) (lf 1974385))) (node (node (lf 3288473613) (lf 119855693643830) (lf 3288473613) (lf 3288473613)) (node (lf 12148170899) (lf 9371972922318135263308) (lf 12148170899) (lf 12148170899)) (node (lf 118211661586583) (lf 747685508469276684) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249001657) (lf 1153035864151556122) (lf 17249001657) (lf 17249001657))) (node (node (lf 14698373275) (lf 1026940570734198874) (lf 14698373275) (lf 14698373275)) (node (lf 16980091067) (lf 140754333827084) (lf 16980091067) (lf 16980091067)) (node (lf 2089183) (lf 936836692953399310) (lf 2089183) (lf 2089183)) (node (lf 3227913) (lf 999917875270238296) (lf 3227913) (lf 3227913))) (node (node (lf 125905424130211) (lf 9371909855430677545006) (lf 125905424130211) (lf 125905424130211)) (node (lf 4899528773) (lf 124807321747518) (lf 4899528773) (lf 4899528773)) (node (lf 16175145129) (lf 127554087092244) (lf 16175145129) (lf 16175145129)) (node (lf 3473729) (lf 1153029268558086192) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1384581) (lf 810743599498428462) (lf 1153043564356943952) (lf 1384581)) (node (lf 1433647) (lf 1135032458745249846) (lf 1433647) (lf 1433647)) (node (lf 62127843418185) (lf 1022438074846249028) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419314353) (lf 8560136009401529499670) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1812111379) (lf 963872583899070522) (lf 1812111379) (lf 1812111379)) (node (lf 93091568025198314593222676) (lf 8855473100950141190230) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1777865) (lf 7969786150348663422988) (lf 1777865) (lf 1777865)) (node (lf 1007707) (lf 936839992696242214) (lf 1007707) (lf 1007707))) (node (node (lf 103364831690892) (lf 1144039658738401380) (lf 103364831690892) (lf 103364831690892)) (node (lf 12819325103) (lf 140747018821646) (lf 12819325103) (lf 12819325103)) (node (lf 1859779) (lf 1153018271159943182) (lf 1859779) (lf 1859779)) (node (lf 3195157) (lf 1153024869706203172) (lf 3195157) (lf 3195157))) (node (node (lf 127005338443943) (lf 1035926877187260468) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638012101) (lf 17181925536) (lf 15638012101) (lf 15638012101)) (node (lf 1941731) (lf 846777889042399252) (lf 1941731) (lf 1941731)) (node (lf 3260753) (lf 8560145035292481929272) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1335429) (lf 3457381) (lf 1153030368875036732) (lf 1335429)) (node (lf 12416524455) (lf 8855401024664405458996) (lf 12416524455) (lf 12416524455)) (node (lf 51132727140421) (lf 1130517866820010022) (lf 51132727140421) (lf 51132727140421)) (node (lf 8389501005) (lf 999907975236206612) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624369291) (lf 1135002772669693998) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959783715651750) (lf 9371909862027747311674) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698602707) (lf 140754334482524) (lf 14698602707) (lf 14698602707)) (node (lf 2056439) (lf 1153042460952985622) (lf 2056439) (lf 2056439))) (node (node (lf 14429642899) (lf 1035940073541779532) (lf 14429642899) (lf 14429642899)) (node (lf 12416622761) (lf 9372026978707803340900) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956382669815962) (lf 8560226075896518934540) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14093884496544902529118) (lf 999900283084193848) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14966546575) (lf 8855247898978539700270) (lf 14966546575) (lf 14966546575)) (node (lf 8338874188302428700867) (lf 1022408384944848918) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563297027211302) (lf 1153043559927758862) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3162407) (lf 8560136018197622521894) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1155205) (lf 3482023) (lf 1153035866567475262) (lf 1155205)) (node (lf 1400971) (lf 9372026952319524274228) (lf 1400971) (lf 1400971)) (node (lf 8707854109071898132676) (lf 1022425979412856888) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449927727) (lf 747685509140365334) (lf 7449927727) (lf 7449927727))) (node (node (lf 1215997189164187654) (lf 1080962875541815348) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 16174686353) (lf 8043744298613848326220) (lf 16174686353) (lf 16174686353)) (node (lf 52232775720983) (lf 720658413146783756) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800663) (lf 7010609509406131847194) (lf 8523800663) (lf 8523800663))) (node (node (lf 1269787) (lf 1035945571099918422) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029082) (lf 1022418279878557708) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8523604059) (lf 8191029986742780477454) (lf 8523604059) (lf 8523604059)) (node (lf 17249050865) (lf 1044942876427747396) (lf 17249050865) (lf 17249050865))) (node (node (lf 11476967587) (lf 8855274920576303972398) (lf 11476967587) (lf 11476967587)) (node (lf 12027736550504451858438) (lf 1022431474957811738) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 132506789404901) (lf 1044919782924828692) (lf 132506789404901) (lf 132506789404901)) (node (lf 3211577) (lf 7231952435987167510576) (lf 3211577) (lf 3211577)))) (node (node (node (lf 335889) (lf 3473789) (lf 8560226107782356140102) (lf 335889)) (node (lf 15906349233) (lf 981902372551442486) (lf 15906349233) (lf 15906349233)) (node (lf 13624729743) (lf 140754334220348) (lf 13624729743) (lf 13624729743)) (node (lf 13577312605488510992432) (lf 1153012774138593302) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10805715087) (lf 126452897726518) (lf 10805715087) (lf 10805715087)) (node (lf 1482805) (lf 9298239989218691383372) (lf 1482805) (lf 1482805)) (node (lf 8191327264458147414166) (lf 891800696545394700) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17248887001) (lf 792723705108496420) (lf 17248887001) (lf 17248887001))) (node (node (lf 14698111115) (lf 1080983766396960858) (lf 14698111115) (lf 14698111115)) (node (lf 2072765) (lf 1022407284896333838) (lf 2072765) (lf 2072765)) (node (lf 6241853521) (lf 1153011674090078222) (lf 6241853521) (lf 6241853521)) (node (lf 3178765) (lf 1044956070567280732) (lf 3178765) (lf 3178765))) (node (node (lf 12148088997) (lf 9371927869829187059758) (lf 12148088997) (lf 12148088997)) (node (lf 5436416069) (lf 124807858618438) (lf 5436416069) (lf 5436416069)) (node (lf 1007725) (lf 1044925280483049492) (lf 1007725) (lf 1007725)) (node (lf 3227973) (lf 1153035865627951152) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1646737) (lf 837765197128482862) (lf 1153043564893814872) (lf 1646737)) (node (lf 61026184060967) (lf 1144040757645852726) (lf 61026184060967) (lf 61026184060967)) (node (lf 7583965201) (lf 140754334285892) (lf 7583965201) (lf 7583965201)) (node (lf 9445818464107210014896) (lf 8191210135125922136086) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12013723795) (lf 1035930177802911802) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447589) (lf 9372026971011221946454) (lf 103916265447589) (lf 103916265447589)) (node (lf 51133398278171) (lf 8560117989505461846028) (lf 51133398278171) (lf 51133398278171)) (node (lf 2056411) (lf 828759099197292592) (lf 2056411) (lf 2056411))) (node (node (lf 120958896783500) (lf 1144040758115811430) (lf 120958896783500) (lf 120958896783500)) (node (lf 139650796044462) (lf 124805575901204) (lf 139650796044462) (lf 139650796044462)) (node (lf 64328477483045) (lf 8560117990604973473806) (lf 64328477483045) (lf 64328477483045)) (node (lf 3326229) (lf 7969930278730879074340) (lf 3326229) (lf 3326229))) (node (node (lf 1035920284480454790) (lf 7527109350565335220276) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1663051) (lf 1022420480512458788) (lf 1663051) (lf 1663051)) (node (lf 1958115) (lf 999900278654697492) (lf 1958115) (lf 1958115)) (node (lf 3211609) (lf 7674737348549831868472) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 155655) (lf 3473755) (lf 8560280143281303289912) (lf 155655)) (node (lf 3288670247) (lf 8855274923874838855732) (lf 3288670247) (lf 3288670247)) (node (lf 1679563) (lf 140752723410980) (lf 1679563) (lf 1679563)) (node (lf 1859755) (lf 936852081955274772) (lf 1859755) (lf 1859755))) (node (node (lf 1138699) (lf 963865986695086126) (lf 1138699) (lf 1138699)) (node (lf 91277957943849737030778894) (lf 8043699252721969889338) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16174948497) (lf 140752723689542) (lf 16174948497) (lf 16174948497)) (node (lf 974965) (lf 8117459187627968741398) (lf 974965) (lf 974965))) (node (node (lf 10182836929063844724740) (lf 1135009369739460666) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103366442524836) (lf 9371972930014716657754) (lf 103366442524836) (lf 103366442524836)) (node (lf 104576584825608357357895706) (lf 1153024868095590412) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14020088513050675347548) (lf 972874287273410608) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14966595739) (lf 1144046255204073479) (lf 14966595739) (lf 14966595739)) (node (lf 1441185969646010416) (lf 107758783856660) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 107598678076771388835266596) (lf 1153024868229808142) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293463) (lf 6936768496512700645414) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1204363) (lf 3211625) (lf 1153042463503122492) (lf 1204363)) (node (lf 12416589993) (lf 8855419039062914973748) (lf 12416589993) (lf 12416589993)) (node (lf 100344827885064449117683724) (lf 140754334040102) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16980484325) (lf 1044956066809085972) (lf 16980484325) (lf 16980484325))) (node (node (lf 1207006482650996740) (lf 98965106638900) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 1450033) (lf 9371927876426256826426) (lf 1450033) (lf 1450033)) (node (lf 14832836819) (lf 6493893502061884063756) (lf 14832836819) (lf 14832836819)) (node (lf 2056403) (lf 140748227035162) (lf 2056403) (lf 2056403))) (node (node (lf 5972893719) (lf 1135019264605519879) (lf 5972893719) (lf 5972893719)) (node (lf 33539064487979) (lf 9372081028500401651824) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389369933) (lf 8560289126291302236172) (lf 8389369933) (lf 8389369933)) (node (lf 141304358953151) (lf 972880884343177276) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 855771900466610318) (lf 963865983540707374) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 13490495683) (lf 1022431474689376278) (lf 13490495683) (lf 13490495683)) (node (lf 9076870068535266394310) (lf 828744798566531092) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408175) (lf 8560145025396877279270) (lf 3408175) (lf 3408175)))) (node (node (node (lf 188423) (lf 3473779) (lf 8560280146579838173246) (lf 188423)) (node (lf 12550758539) (lf 1026922976333217846) (lf 12550758539) (lf 12550758539)) (node (lf 8707854109071898083468) (lf 140754334187576) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175194287) (lf 891800697216483350) (lf 16175194287) (lf 16175194287))) (node (node (lf 1171595) (lf 1144013270459334708) (lf 1171595) (lf 1171595)) (node (lf 3557187619) (lf 9371909871923351961676) (lf 3557187619) (lf 3557187619)) (node (lf 103367511432038939215151174) (lf 7674521151578461880332) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2089207) (lf 8117423161029972967450) (lf 2089207) (lf 2089207))) (node (node (lf 1269907) (lf 1135024762768031830) (lf 1269907) (lf 1269907)) (node (lf 4094124085) (lf 1022431474018287628) (lf 4094124085) (lf 4094124085)) (node (lf 14967070935) (lf 6789095451536813932558) (lf 14967070935) (lf 14967070935)) (node (lf 3416479) (lf 140750777221190) (lf 3416479) (lf 3416479))) (node (node (lf 8338730055520019054755) (lf 8486421103894734667822) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023060679) (lf 124805711134758) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257833) (lf 103364830920724) (lf 15638257833) (lf 15638257833)) (node (lf 3440955) (lf 7674692308155511570480) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1106053) (lf 3408255) (lf 1153042464174211142) (lf 1106053)) (node (lf 15906349197) (lf 1026940568519524406) (lf 15906349197) (lf 15906349197)) (node (lf 999913480043151502) (lf 1130524465500487742) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 132507192074417) (lf 8191147084731138834454) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14026940557) (lf 138547525812278) (lf 14026940557) (lf 14026940557)) (node (lf 33538930286629) (lf 8855419057754612645974) (lf 33538930286629) (lf 33538930286629)) (node (lf 1777753) (lf 140748226920460) (lf 1777753) (lf 1777753)) (node (lf 140753999036600) (lf 936838893184614436) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 12684845197) (lf 1035953267547095140) (lf 12684845197) (lf 12684845197)) (node (lf 4228309039) (lf 1022424877082640398) (lf 4228309039) (lf 4228309039)) (node (lf 193520221225040) (lf 6936768483318561112078) (lf 193520221225040) (lf 193520221225040)) (node (lf 3162383) (lf 6789149506826970382372) (lf 3162383) (lf 3162383))) (node (node (lf 30239724216359) (lf 9298194936729743179822) (lf 30239724216359) (lf 30239724216359)) (node (lf 7047159881) (lf 124809335013468) (lf 7047159881) (lf 7047159881)) (node (lf 909387) (lf 891809487940616212) (lf 909387) (lf 909387)) (node (lf 3260743) (lf 7010609525898806263864) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 286731) (lf 3375457) (lf 7969849227131725791292) (lf 286731)) (node (lf 3825541157) (lf 8043699249423435006004) (lf 3825541157) (lf 3825541157)) (node (lf 1663171) (lf 1022420480646676518) (lf 1663171) (lf 1663171)) (node (lf 9224444023323630321834) (lf 936853181466918932) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 2885902347) (lf 1026916381478387758) (lf 2885902347) (lf 2885902347)) (node (lf 131403519221927) (lf 9298077849736501100602) (lf 131403519221927) (lf 131403519221927)) (node (lf 1728595) (lf 1044959922079203408) (lf 1728595) (lf 1728595)) (node (lf 974947) (lf 8191291199919214952470) (lf 974947) (lf 974947))) (node (node (lf 1243022086067363844) (lf 963882479369502796) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 34638307581975) (lf 9298239996915272777818) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066955) (lf 8560145011103226118156) (lf 122610245066955) (lf 122610245066955)) (node (lf 114852565098911132447113276) (lf 846777895753318456) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12819112079) (lf 1144052852273938439) (lf 12819112079) (lf 12819112079)) (node (lf 175925887434800) (lf 124808529051668) (lf 175925887434800) (lf 175925887434800)) (node (lf 1062977070778040484) (lf 1153029266276384782) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3244315) (lf 6936804525309719674918) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597587) (lf 3391851) (lf 8117459209618201296958) (lf 1597587)) (node (lf 1400875) (lf 8855464075059188760628) (lf 1400875) (lf 1400875)) (node (lf 121510062301381) (lf 1022439173015715888) (lf 121510062301381) (lf 121510062301381)) (node (lf 2072813) (lf 6493947550754970746902) (lf 2072813) (lf 2072813))) (node (node (lf 13758472331) (lf 918833289090400308) (lf 13758472331) (lf 13758472331)) (node (lf 11216124826914795094032) (lf 9371972912422530613306) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 120960776290500) (lf 675616911396077580) (lf 120960776290500) (lf 120960776290500)) (node (lf 1728691) (lf 7231916395095520575514) (lf 1728691) (lf 1728691))) (node (node (lf 10805780631) (lf 1144026463994478599) (lf 10805780631) (lf 10805780631)) (node (lf 94905178115550791936065562) (lf 1022399588180606988) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14832853197) (lf 828740400520003598) (lf 14832853197) (lf 14832853197)) (node (lf 9445881521099734106302) (lf 936853186835775550) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 999903581619536014) (lf 1135002771930923054) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 15369576645) (lf 1044959918186889238) (lf 15369576645) (lf 15369576645)) (node (lf 9076870067985174806694) (lf 972859988789870612) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375413) (lf 1153030367398641702) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1237127) (lf 3449251) (lf 1153049060707205182) (lf 1237127)) (node (lf 12684976293) (lf 1144016568389681206) (lf 12684976293) (lf 12684976293)) (node (lf 14966988999) (lf 1130512370738184252) (lf 14966988999) (lf 14966988999)) (node (lf 2089199) (lf 999887088273571862) (lf 2089199) (lf 2089199))) (node (node (lf 1140973581) (lf 112159112134710) (lf 1140973581) (lf 1140973581)) (node (lf 3691405331) (lf 9371927886321861476428) (lf 3691405331) (lf 3691405331)) (node (lf 135804653084887) (lf 6789095450437302304780) (lf 135804653084887) (lf 135804653084887)) (node (lf 17114783959) (lf 8191246166121964421146) (lf 17114783959) (lf 17114783959))) (node (node (lf 12550627475) (lf 1144031962022789206) (lf 12550627475) (lf 12550627475)) (node (lf 12685107381) (lf 1044959917515800588) (lf 12685107381) (lf 12685107381)) (node (lf 17114587351) (lf 828750301896310798) (lf 17114587351) (lf 17114587351)) (node (lf 3383707) (lf 1044949473497514064) (lf 3383707) (lf 3383707))) (node (node (lf 88255274414891845003001860) (lf 8043744282121173909550) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15503909063) (lf 138001058627640) (lf 15503909063) (lf 15503909063)) (node (lf 15638241481) (lf 114359947362324) (lf 15638241481) (lf 15638241481)) (node (lf 3350935) (lf 8191210149419573297200) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1646727) (lf 3539327) (lf 1153040265822011472) (lf 1646727)) (node (lf 1062952877965000844) (lf 1144034160575987766) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 1071978770662473870) (lf 1022425980218163268) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 141303419347153) (lf 8560117995003019984918) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 7674638256168252850316) (lf 918836587491065914) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 33538661720085) (lf 8855464093750886432854) (lf 33538661720085) (lf 33538661720085)) (node (lf 1777879) (lf 6789194529629104635916) (lf 1777879) (lf 1777879)) (node (lf 2056315) (lf 828753601639153702) (lf 2056315) (lf 2056315))) (node (node (lf 14832377997) (lf 1135032459349426276) (lf 14832377997) (lf 14832377997)) (node (lf 69823216705591) (lf 1044959917650018318) (lf 69823216705591) (lf 69823216705591)) (node (lf 811043) (lf 7969786151448175050766) (lf 811043) (lf 811043)) (node (lf 3293455) (lf 8560081973902582349860) (lf 3293455) (lf 3293455))) (node (node (lf 88859811120682653817520134) (lf 918833285130797108) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638012103) (lf 127558583844968) (lf 15638012103) (lf 15638012103)) (node (lf 614443) (lf 999895880608120852) (lf 614443) (lf 614443)) (node (lf 3457357) (lf 7674701319752812838968) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 1153025970828460092) (lf 77978150488493595035746308)) (node (lf 7046897705) (lf 9371864822732938641460) (lf 7046897705) (lf 7046897705)) (node (lf 14698504331) (lf 1022424878693253158) (lf 14698504331) (lf 14698504331)) (node (lf 7584194637) (lf 1044939574134423572) (lf 7584194637) (lf 7584194637))) (node (node (lf 13624254603) (lf 1080959575597105159) (lf 13624254603) (lf 13624254603)) (node (lf 96218744414351) (lf 8486466146488078221370) (lf 96218744414351) (lf 96218744414351)) (node (lf 1794259) (lf 140754334449752) (lf 1794259) (lf 1794259)) (node (lf 811059) (lf 8560262110191096102934) (lf 811059) (lf 811059))) (node (node (lf 84023517546404981246148614) (lf 1026932874152804428) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1515577) (lf 9298194966416557129828) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675162) (lf 7969885229540465754124) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606779068) (lf 936849888300892216) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12819062935) (lf 7527082325669036064814) (lf 12819062935) (lf 12819062935)) (node (lf 13356277955) (lf 124805308399638) (lf 13356277955) (lf 13356277955)) (node (lf 57731273252903) (lf 1153035863346249742) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227941) (lf 1153022670817132582) (lf 3227941) (lf 3227941)))) (node (node (node (lf 172037) (lf 3408241) (lf 8117504245614475083838) (lf 172037)) (node (lf 1433771) (lf 9298194940028278063156) (lf 1433771) (lf 1433771)) (node (lf 121510062301325) (lf 1022420481854636088) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523751535) (lf 7674539171474529533974) (lf 8523751535) (lf 8523751535))) (node (node (lf 1215980696489771014) (lf 1026919680147488820) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 132503030849705) (lf 9298239979323086733370) (lf 132503030849705) (lf 132503030849705)) (node (lf 14765719748) (lf 846753699786293260) (lf 14765719748) (lf 14765719748)) (node (lf 7852564533) (lf 7674674281662374150170) (lf 7852564533) (lf 7852564533))) (node (node (lf 14563942553) (lf 1026938371710943318) (lf 14563942553) (lf 14563942553)) (node (lf 103916399648923) (lf 1022407284762116108) (lf 103916399648923) (lf 103916399648923)) (node (lf 16980353229) (lf 720658413281001486) (lf 16980353229) (lf 16980353229)) (node (lf 17249067261) (lf 140750240350270) (lf 17249067261) (lf 17249067261))) (node (node (lf 1335331) (lf 8043618181331607306286) (lf 1335331) (lf 1335331)) (node (lf 12027664485213765386246) (lf 1022421579353014298) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 62129454227497) (lf 828746997589819412) (lf 62129454227497) (lf 62129454227497)) (node (lf 3473719) (lf 8560280133385698639910) (lf 3473719) (lf 3473719)))) (node (node (node (lf 204807) (lf 3391869) (lf 1153049061109858372) (lf 204807)) (node (lf 11879620749) (lf 1080976068271767606) (lf 11879620749) (lf 11879620749)) (node (lf 14966988943) (lf 1044959920737026108) (lf 14966988943) (lf 14966988943)) (node (lf 62129856913457) (lf 6936723451720333836310) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5435957261) (lf 119855827861558) (lf 5435957261) (lf 5435957261)) (node (lf 12550824099) (lf 8855473095452583051340) (lf 12550824099) (lf 12550824099)) (node (lf 122609976533143) (lf 792721504743063564) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577798361) (lf 8560262112390119358490) (lf 16577798361) (lf 16577798361))) (node (node (lf 12550627475) (lf 1026940570868416602) (lf 12550627475) (lf 12550627475)) (node (lf 1548469) (lf 124804099375118) (lf 1548469) (lf 1548469)) (node (lf 6376104025) (lf 972865489972428814) (lf 6376104025) (lf 6376104025)) (node (lf 3260681) (lf 1044953871544025176) (lf 3260681) (lf 3260681))) (node (node (lf 12148056227) (lf 8486484154289517969454) (lf 12148056227) (lf 12148056227)) (node (lf 5436416071) (lf 138001461280830) (lf 5436416071) (lf 5436416071)) (node (lf 8855486620552901755048) (lf 17181179924) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3522881) (lf 7674737344151785357360) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1646725) (lf 95666437537838) (lf 1153049061915164752) (lf 1646725)) (node (lf 26941189349415) (lf 1144039658134208566) (lf 26941189349415) (lf 26941189349415)) (node (lf 7583965261) (lf 1022439174357893188) (lf 7583965261) (lf 7583965261)) (node (lf 132506789224625) (lf 1153024868766679062) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1812127763) (lf 981886982408585274) (lf 1812127763) (lf 1812127763)) (node (lf 103916265447603) (lf 9298194958719975735382) (lf 103916265447603) (lf 103916265447603)) (node (lf 1777817) (lf 8560081960708442816524) (lf 1777817) (lf 1777817)) (node (lf 1007675) (lf 999890387479543846) (lf 1007675) (lf 1007675))) (node (node (lf 120957017735308) (lf 1080990363466727526) (lf 120957017735308) (lf 120957017735308)) (node (lf 140200551866543) (lf 140754333843470) (lf 140200551866543) (lf 140200551866543)) (node (lf 1859747) (lf 7674674275065304383502) (lf 1859747) (lf 1859747)) (node (lf 3227925) (lf 8191210142822503530532) (lf 3227925) (lf 3227925))) (node (node (lf 127005338427555) (lf 1080962874132054068) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564335817) (lf 1022408385884373028) (lf 14564335817) (lf 14564335817)) (node (lf 2056429) (lf 891813885987192852) (lf 2056429) (lf 2056429)) (node (lf 3408215) (lf 1153025970560024632) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1138823) (lf 3408231) (lf 8560226102284798001212) (lf 1138823)) (node (lf 15637749927) (lf 9298122882434240004148) (lf 15637749927) (lf 15637749927)) (node (lf 44535388872717) (lf 1022435873809694758) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177957) (lf 972891874627551252) (lf 16175177957) (lf 16175177957))) (node (node (lf 7453250302387237781643) (lf 1144009971790233646) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781442908838841073806) (lf 8412697184591615311930) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134467) (lf 140754334498910) (lf 14430134467) (lf 14430134467)) (node (lf 2023651) (lf 8560289131788860375062) (lf 2023651) (lf 2023651))) (node (node (lf 963853893275631750) (lf 1080976069681348684) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12416622745) (lf 9372081021903331885156) (lf 12416622745) (lf 12416622745)) (node (lf 1810525) (lf 1153035863212032012) (lf 1810525) (lf 1810525)) (node (lf 14093884496544902529086) (lf 1044936279357980728) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14966841499) (lf 9297969756748374245422) (lf 14966841499) (lf 14966841499)) (node (lf 1613893) (lf 1022413882503069718) (lf 1613893) (lf 1613893)) (node (lf 131407277777063) (lf 1153049057485979662) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227943) (lf 1153024869840420902) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1351813) (lf 3539313) (lf 8117540274411494113342) (lf 1351813)) (node (lf 11745452195) (lf 9372080995515052818484) (lf 11745452195) (lf 11745452195)) (node (lf 8117504253868195217548) (lf 1022431476971077688) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735087) (lf 792721505414152214) (lf 8523735087) (lf 8523735087))) (node (node (lf 11745239183) (lf 1080962875676033076) (lf 11745239183) (lf 11745239183)) (node (lf 1080961229026295952) (lf 8412679180088710447180) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 48934106488855) (lf 6493929530858903093260) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800631) (lf 7674692296060883664922) (lf 8523800631) (lf 8523800631))) (node (node (lf 50031738707987) (lf 1080981567239487574) (lf 50031738707987) (lf 50031738707987)) (node (lf 9224227824150619963546) (lf 1022420478901846028) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8523604055) (lf 8559964868217642598414) (lf 8523604055) (lf 8523604055)) (node (lf 141304291885296) (lf 140750643003460) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 12013838499) (lf 9297996778346138517550) (lf 12013838499) (lf 12013838499)) (node (lf 118210990497987) (lf 1130517866014703642) (lf 118210990497987) (lf 118210990497987)) (node (lf 15638257893) (lf 90170691190804) (lf 15638257893) (lf 15638257893)) (node (lf 3277113) (lf 7674674293757002055728) (lf 3277113) (lf 3277113)))) (node (node (node (lf 598033) (lf 3506557) (lf 1153035867104346182) (lf 598033)) (node (lf 15906250893) (lf 1035945568885194806) (lf 15906250893) (lf 15906250893)) (node (lf 16040845511) (lf 1022424880303865918) (lf 16040845511) (lf 16040845511)) (node (lf 13577312605488510795824) (lf 6789194535126662774806) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11879456911) (lf 131950321729590) (lf 11879456911) (lf 11879456911)) (node (lf 31339638579237) (lf 9372026965513663807564) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798002144061571222) (lf 936836692819181580) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17248886969) (lf 828752502127525924) (lf 17248886969) (lf 17248886969))) (node (node (lf 14698373275) (lf 1135026961791287386) (lf 14698373275) (lf 14698373275)) (node (lf 1564735) (lf 1022408384407977998) (lf 1564735) (lf 1564735)) (node (lf 1585318752055656528) (lf 6494001589552452780046) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 3195149) (lf 140752253616220) (lf 3195149) (lf 3195149))) (node (node (lf 15369314469) (lf 8855464071760653877294) (lf 15369314469) (lf 15369314469)) (node (lf 5973286981) (lf 124808529707088) (lf 5973286981) (lf 5973286981)) (node (lf 893003) (lf 936839987327189012) (lf 893003) (lf 893003)) (node (lf 3260741) (lf 1153040263674527792) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1384601) (lf 837765192095219719) (lf 1153049062452035672) (lf 1384601)) (node (lf 34637904994319) (lf 1135039055815114806) (lf 34637904994319) (lf 34637904994319)) (node (lf 12396716465226405969936) (lf 1022431477910601798) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8892402629997261095088) (lf 8560145016600784257046) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14161207443) (lf 1035930177937129530) (lf 14161207443) (lf 14161207443)) (node (lf 846777897163571364) (lf 9372081014206750490710) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 52232909905947) (lf 1153022669072302092) (lf 52232909905947) (lf 52232909905947)) (node (lf 2056379) (lf 846773497706807344) (lf 2056379) (lf 2056379))) (node (node (lf 120958896832652) (lf 1144040758250029158) (lf 120958896832652) (lf 120958896832652)) (node (lf 4228358201) (lf 124806381305876) (lf 4228358201) (lf 4228358201)) (node (lf 57731139018789) (lf 1153022669206519822) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162391) (lf 8560226089090658467876) (lf 3162391) (lf 3162391))) (node (node (lf 1035923583082487942) (lf 7896044232040197341236) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 6107537483) (lf 1022421580024102948) (lf 6107537483) (lf 6107537483)) (node (lf 2056431) (lf 1044936275599491092) (lf 2056431) (lf 2056431)) (node (lf 3277145) (lf 7969885253729721565240) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 286727) (lf 3490139) (lf 1153042463234687032) (lf 286727)) (node (lf 3825541159) (lf 9297996781644673400884) (lf 3825541159) (lf 3825541159)) (node (lf 13758980291) (lf 140754334023716) (lf 13758980291) (lf 13758980291)) (node (lf 2056395) (lf 1044938474622779412) (lf 2056395) (lf 2056395))) (node (node (lf 1006739467) (lf 963865986829303854) (lf 1006739467) (lf 1006739467)) (node (lf 97318524510375) (lf 8412634134196832010298) (lf 97318524510375) (lf 97318524510375)) (node (lf 132505178579145) (lf 140754334302278) (lf 132505178579145) (lf 132505178579145)) (node (lf 958563) (lf 8191246163922941165590) (lf 958563) (lf 958563))) (node (node (lf 1243006692703223812) (lf 1144016568860000314) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 34638441930791) (lf 8855473103149164445786) (lf 34638441930791) (lf 34638441930791)) (node (lf 104576584816600607743361050) (lf 7969849200743446724620) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 14020088513050675347516) (lf 999895885037682736) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10805764239) (lf 1144046255808168048) (lf 10805764239) (lf 10805764239)) (node (lf 175926021685304) (lf 124807723646996) (lf 175926021685304) (lf 175926021685304)) (node (lf 130307766132933) (lf 8117423154432903200782) (lf 130307766132933) (lf 130307766132933)) (node (lf 3326231) (lf 7674638259462424887334) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335435) (lf 3260777) (lf 1153043563014766652) (lf 1335435)) (node (lf 15637815465) (lf 9298140896832749518900) (lf 15637815465) (lf 15637815465)) (node (lf 100344827939109294114947084) (lf 1022424879364341808) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906676941) (lf 140752253059092) (lf 15906676941) (lf 15906676941))) (node (node (lf 9731940491) (lf 837768495663366196) (lf 9731940491) (lf 9731940491)) (node (lf 7583703087) (lf 8486529196882861523002) (lf 7583703087) (lf 7583703087)) (node (lf 14564352197) (lf 6789041407241773760524) (lf 14564352197) (lf 14564352197)) (node (lf 2056371) (lf 6493992588950267789338) (lf 2056371) (lf 2056371))) (node (node (lf 3825410069) (lf 1135019265344110668) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124558541550665770) (lf 124807724097604) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832853197) (lf 1153049057351761932) (lf 14832853197) (lf 14832853197)) (node (lf 141304358887615) (lf 990895282852692028) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 999887088542466190) (lf 981880382318624814) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 13758931139) (lf 1130517865746268182) (lf 13758931139) (lf 13758931139)) (node (lf 9076870068535266394278) (lf 855766396733407252) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440943) (lf 1153025969352065062) (lf 3440943) (lf 3440943)))) (node (node (node (lf 319495) (lf 3506547) (lf 1153042463637340222) (lf 319495)) (node (lf 11879669925) (lf 1035930175722176566) (lf 11879669925) (lf 11879669925)) (node (lf 14027415751) (lf 1022421581634715708) (lf 14027415751) (lf 14027415751)) (node (lf 17114718439) (lf 936836693490270230) (lf 17114718439) (lf 17114718439))) (node (node (lf 11745222795) (lf 102263507337270) (lf 11745222795) (lf 11745222795)) (node (lf 3557187603) (lf 8412697194487219961932) (lf 3557187603) (lf 3557187603)) (node (lf 103367511432038389123694614) (lf 8191029985643268849676) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023655) (lf 8191210137324945391642) (lf 2023655) (lf 2023655))) (node (node (lf 1269899) (lf 1135024762163740679) (lf 1269899) (lf 1269899)) (node (lf 8389107771) (lf 1022435872064864268) (lf 8389107771) (lf 8389107771)) (node (lf 17114587355) (lf 1153006176531857422) (lf 17114587355) (lf 17114587355)) (node (lf 3449251) (lf 972891879459455056) (lf 3449251) (lf 3449251))) (node (node (lf 1351717) (lf 8855355985369596788782) (lf 1351717) (lf 1351717)) (node (lf 14430036163) (lf 137999850668070) (lf 14430036163) (lf 14430036163)) (node (lf 16175145189) (lf 104464342564884) (lf 16175145189) (lf 16175145189)) (node (lf 3473723) (lf 1153024870511509552) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1187975) (lf 3441023) (lf 1153043563685855302) (lf 1187975)) (node (lf 846773498378748044) (lf 1035947767908483126) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 1071971074081079438) (lf 1044959920871243838) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 141303419363537) (lf 1153018271696814102) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 11879587985) (lf 139646903238710) (lf 11879587985) (lf 11879587985)) (node (lf 33538930286613) (lf 9298140915524447191126) (lf 33538930286613) (lf 33538930286613)) (node (lf 5973401673) (lf 8560027917512914272268) (lf 5973401673) (lf 5973401673)) (node (lf 140753998905528) (lf 1044925284241702948) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 14832328845) (lf 1035953267681312868) (lf 14832328845) (lf 14832328845)) (node (lf 8523341879) (lf 1022425976594284558) (lf 8523341879) (lf 8523341879)) (node (lf 827491) (lf 7231916388498450808846) (lf 827491) (lf 827491)) (node (lf 3211535) (lf 7010510435711887654948) (lf 3211535) (lf 3211535))) (node (node (lf 56628540203047) (lf 9298239972726016966702) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490512069) (lf 138003474546780) (lf 13490512069) (lf 13490512069)) (node (lf 909355) (lf 936845484885409812) (lf 909355) (lf 909355)) (node (lf 3342663) (lf 7674692312553558081592) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548875) (lf 3408225) (lf 8117423179721670639676) (lf 548875)) (node (lf 7046766629) (lf 8412634130898297126964) (lf 7046766629) (lf 7046766629)) (node (lf 1794251) (lf 1130506871703568422) (lf 1794251) (lf 1794251)) (node (lf 1941613) (lf 972881979022753812) (lf 1941613) (lf 1941613))) (node (node (lf 9597722763) (lf 1035923580733145134) (lf 9597722763) (lf 9597722763)) (node (lf 105015240155279) (lf 9371864826031473524794) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107619411) (lf 140752723771472) (lf 6107619411) (lf 6107619411)) (node (lf 974931) (lf 8560226081394077073430) (lf 974931) (lf 974931))) (node (node (lf 1237015) (lf 963882479503720524) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 9372026973210245202010) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610245066907) (lf 1153025967607234572) (lf 122610245066907) (lf 122610245066907)) (node (lf 141304224522429) (lf 855785095008075832) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14966595727) (lf 1144052852877934716) (lf 14966595727) (lf 14966595727)) (node (lf 1597507) (lf 118753900298260) (lf 1597507) (lf 1597507)) (node (lf 1044961022799544484) (lf 7674737325460087685134) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3277083) (lf 7010591501604692099110) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597603) (lf 3457387) (lf 8191246185913173721150) (lf 1597603)) (node (lf 3959808043) (lf 9298185932829023305780) (lf 3959808043) (lf 3959808043)) (node (lf 130306155323589) (lf 1044959919931719728) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941709) (lf 6789095455934860443670) (lf 1941709) (lf 1941709))) (node (node (lf 1187981) (lf 981883683739484212) (lf 1187981) (lf 1187981)) (node (lf 11879702697) (lf 8855473085556978401338) (lf 11879702697) (lf 11879702697)) (node (lf 14765719762) (lf 87970325626892) (lf 14765719762) (lf 14765719762)) (node (lf 1126035161941164210) (lf 7969786158045244817434) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 12416393367) (lf 1144026464598868044) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124557991190806554) (lf 1022401787203895308) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16980353229) (lf 846754799297921038) (lf 16980353229) (lf 16980353229)) (node (lf 9445881521099733975230) (lf 972881983854805054) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 999903581216882830) (lf 1144009971319881774) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 15369609413) (lf 140754333909014) (lf 15369609413) (lf 15369609413)) (node (lf 1908841) (lf 1044917583901540372) (lf 1908841) (lf 1908841)) (node (lf 3424565) (lf 8560226090190170095654) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1368199) (lf 3187075) (lf 8560226106682844512324) (lf 1368199)) (node (lf 11476967565) (lf 963882476215304246) (lf 11476967565) (lf 11476967565)) (node (lf 16040730823) (lf 1130517868296405052) (lf 16040730823) (lf 16040730823)) (node (lf 17114718383) (lf 1044923084547358742) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288473615) (lf 112159246352438) (lf 3288473615) (lf 3288473615)) (node (lf 12550840499) (lf 8855464088253328293964) (lf 12550840499) (lf 12550840499)) (node (lf 119311441649815) (lf 8559982881516640485388) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 7969930273233320935450) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698111123) (lf 1144031961552699399) (lf 14698111123) (lf 14698111123)) (node (lf 12685107381) (lf 1130531059214909452) (lf 12685107381) (lf 12685107381)) (node (lf 1827031) (lf 846764700405825550) (lf 1827031) (lf 1827031)) (node (lf 3178761) (lf 140751448309840) (lf 3178761) (lf 3178761))) (node (node (lf 10773348927598900822020) (lf 8855401021365870575662) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8486466154191170060422) (lf 124807187529788) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241449) (lf 118757993938964) (lf 15638241449) (lf 15638241449)) (node (lf 3375425) (lf 1153025970023153712) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1187973) (lf 9060139013) (lf 8560280156475442823248) (lf 1187973)) (node (lf 1062952877562298508) (lf 1035953265466703926) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 1712209) (lf 1022431477776384068) (lf 1712209) (lf 1712209)) (node (lf 132507057660081) (lf 1153022669743390742) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1204243) (lf 918836587625283642) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337380) (lf 9298185951520720978006) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564384969) (lf 7305703363693911605260) (lf 14564384969) (lf 14564384969)) (node (lf 1024123) (lf 882796797167697958) (lf 1024123) (lf 1024123))) (node (node (lf 14832607393) (lf 1135032459483644004) (lf 14832607393) (lf 14832607393)) (node (lf 69823216705583) (lf 140747018625038) (lf 69823216705583) (lf 69823216705583)) (node (lf 1876195) (lf 8191147080333092323342) (lf 1876195) (lf 1876195)) (node (lf 3326223) (lf 1153018272636338212) (lf 3326223) (lf 3326223))) (node (node (lf 96218610196643) (lf 981883680853508148) (lf 96218610196643) (lf 96218610196643)) (node (lf 14027399365) (lf 138004279853160) (lf 14027399365) (lf 14027399365)) (node (lf 109412288176133264657432618) (lf 1044931877552914452) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3211601) (lf 8117423177522647384120) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1138821) (lf 3391845) (lf 1153029269363392572) (lf 1138821)) (node (lf 11342766245) (lf 8043744285419708792884) (lf 11342766245) (lf 11342766245)) (node (lf 1679437) (lf 1022425978204897318) (lf 1679437) (lf 1679437)) (node (lf 8389501029) (lf 140750239547412) (lf 8389501029) (lf 8389501029))) (node (node (lf 10403045515) (lf 1080959577141149742) (lf 10403045515) (lf 10403045515)) (node (lf 105015105872015) (lf 8855401027962940342330) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728707) (lf 140752253116508) (lf 1728707) (lf 1728707)) (node (lf 679987) (lf 8191345243114743496726) (lf 679987) (lf 679987))) (node (node (lf 10256777044238889312262) (lf 1026932874287022156) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 3825655861) (lf 9371981942711529554020) (lf 3825655861) (lf 3825655861)) (node (lf 9224371956933029609626) (lf 7969930265536739541004) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1139548160517701820) (lf 972878685319921720) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 14966546583) (lf 8043591159733843034158) (lf 14966546583) (lf 14966546583)) (node (lf 13624713411) (lf 137999447932950) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798918) (lf 1153040261392826382) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260709) (lf 7010609516003201613862) (lf 3260709) (lf 3260709)))) (node (node (node (lf 303109) (lf 3441009) (lf 8191291221909447508030) (lf 303109)) (node (lf 1400995) (lf 9371981916323250487348) (lf 1400995) (lf 1400995)) (node (lf 130306155323533) (lf 1022421581366280248) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584210991) (lf 8559982887014198624278) (lf 7584210991) (lf 7584210991))) (node (node (lf 9961448974183116652550) (lf 1035926879268028468) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 132503030849681) (lf 9372026955618059157562) (lf 132503030849681) (lf 132503030849681)) (node (lf 1761367) (lf 936825693675880460) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 8560117997202043240474) (lf 2023543) (lf 2023543))) (node (node (lf 14564139161) (lf 1026938371845161046) (lf 14564139161) (lf 14564139161)) (node (lf 105015911211163) (lf 1022408384273760268) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826911) (lf 6493929531958414721038) (lf 1826911) (lf 1826911)) (node (lf 141304359002353) (lf 891820489096872004) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 2617548835) (lf 8412553062806469427246) (lf 2617548835) (lf 2617548835)) (node (lf 12027736542807803314182) (lf 1022424877887946778) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13282160193960348811304) (lf 855768595756695572) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3522871) (lf 1153049059096592422) (lf 3522871) (lf 3522871)))) (node (node (node (lf 335877) (lf 3416479) (lf 7969930297422576746566) (lf 335877)) (node (lf 15906250917) (lf 1135019264605519926) (lf 15906250917) (lf 15906250917)) (node (lf 16040730767) (lf 1130531062436134972) (lf 16040730767) (lf 16040730767)) (node (lf 62129454063665) (lf 8191102048734865047574) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5436219409) (lf 125353251864630) (lf 5436219409) (lf 5436219409)) (node (lf 12550824083) (lf 9298194953222417596492) (lf 12550824083) (lf 12550824083)) (node (lf 135804116066455) (lf 828750301762093068) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577798329) (lf 1153042461221421082) (lf 16577798329) (lf 16577798329))) (node (node (lf 14698111123) (lf 1035947770123173978) (lf 14698111123) (lf 14698111123)) (node (lf 16980091061) (lf 1022399588314824718) (lf 16980091061) (lf 16980091061)) (node (lf 6376104017) (lf 1044923084010487822) (lf 6376104017) (lf 6376104017)) (node (lf 3293449) (lf 140751985180760) (lf 3293449) (lf 3293449))) (node (node (lf 15369281699) (lf 8855419035764380090414) (lf 15369281699) (lf 15369281699)) (node (lf 5973286983) (lf 124807724400708) (lf 5973286983) (lf 5973286983)) (node (lf 909421) (lf 792723697592205332) (lf 909421) (lf 909421)) (node (lf 3547567) (lf 1153030368069730352) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1253521) (lf 95661135872007) (lf 8191345279398627213400) (lf 1253521)) (node (lf 34637904994343) (lf 1080990361923141686) (lf 34637904994343) (lf 34637904994343)) (node (lf 5436448785) (lf 1044959921273897028) (lf 5436448785) (lf 5436448785)) (node (lf 141303419117745) (lf 7969849206241004863510) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 5570256915) (lf 1026922978548154426) (lf 5570256915) (lf 5570256915)) (node (lf 101716973740197) (lf 9371981935014948159574) (lf 101716973740197) (lf 101716973740197)) (node (lf 1794139) (lf 1153018271025725452) (lf 1794139) (lf 1794139)) (node (lf 2072827) (lf 1044926383753330726) (lf 2072827) (lf 2072827))) (node (node (lf 120958896832666) (lf 1135033558861054054) (lf 120958896832666) (lf 120958896832666)) (node (lf 17114325179) (lf 15235022868) (lf 17114325179) (lf 17114325179)) (node (lf 1876069) (lf 8117396132835138928654) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 1153025969217847332) (lf 3277077) (lf 3277077))) (node (node (lf 783718705347707014) (lf 1135006070465806388) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15638077641) (lf 1022413883442593828) (lf 15638077641) (lf 15638077641)) (node (lf 1941707) (lf 936849882931986452) (lf 1941707) (lf 1941707)) (node (lf 3424599) (lf 8560172056890246201400) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204359) (lf 3424615) (lf 1153035866433257532) (lf 1204359)) (node (lf 11879653541) (lf 9371909858729212428340) (lf 11879653541) (lf 11879653541)) (node (lf 51132727140365) (lf 1022439172344627238) (lf 51132727140365) (lf 51132727140365)) (node (lf 16980517101) (lf 1044949469739221012) (lf 16980517101) (lf 16980517101))) (node (node (lf 1155085) (lf 1144009971319816199) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715651726) (lf 8486484160886587736122) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430134419) (lf 140753059471464) (lf 14430134419) (lf 14430134419)) (node (lf 2023635) (lf 1153043560464629782) (lf 2023635) (lf 2023635))) (node (node (lf 1253401) (lf 1080976068271767559) (lf 1253401) (lf 1253401)) (node (lf 101716906541208) (lf 9298240003512342544486) (lf 101716906541208) (lf 101716906541208)) (node (lf 6241869901) (lf 8560262104693537964044) (lf 6241869901) (lf 6241869901)) (node (lf 14093884496544902398014) (lf 140749837697080) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12819030159) (lf 9371756733043346669614) (lf 12819030159) (lf 12819030159)) (node (lf 11953832472922519257092) (lf 1022420479572934678) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 128108608413863) (lf 693636807732150292) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260711) (lf 7231979452087373643814) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1613957) (lf 3359091) (lf 8191327250706466537534) (lf 1613957)) (node (lf 12550791339) (lf 918836583665713206) (lf 12550791339) (lf 12550791339)) (node (lf 8707800064226900869260) (lf 1130517868027969592) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175194343) (lf 828750302433181718) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187983) (lf 1135006071070359604) (lf 1187983) (lf 1187983)) (node (lf 1466419) (lf 8486466156383682871372) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 6789077436038792790028) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986798679) (lf 1153024869035114522) (lf 7986798679) (lf 7986798679))) (node (node (lf 50031738707979) (lf 1080981565829988359) (lf 50031738707979) (lf 50031738707979)) (node (lf 9224218816401005428890) (lf 1022421578413490188) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364451415) (lf 1153003977508569102) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260675) (lf 936857584882286662) (lf 3260675) (lf 3260675))) (node (node (lf 11476983971) (lf 9371783754641110941742) (lf 11476983971) (lf 11476983971)) (node (lf 127007083520195) (lf 1130531060154433562) (lf 127007083520195) (lf 127007083520195)) (node (lf 16175145191) (lf 91270202834964) (lf 16175145191) (lf 16175145191)) (node (lf 3309881) (lf 8560118009296671146032) (lf 3309881) (lf 3309881)))) (node (node (node (lf 598041) (lf 3539325) (lf 8117540278809540624454) (lf 598041)) (node (lf 12684927117) (lf 1080981565829988406) (lf 12684927117) (lf 12684927117)) (node (lf 14966907023) (lf 1022431477373730878) (lf 14966907023) (lf 14966907023)) (node (lf 13577312605488242360368) (lf 7674638250666331865110) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14026940559) (lf 131948911968263) (lf 14026940559) (lf 14026940559)) (node (lf 31339638579221) (lf 9372081008709192351820) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076770979996205891734) (lf 972865489838211084) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17248755897) (lf 846766900637040676) (lf 17248755897) (lf 17248755897))) (node (node (lf 10805797005) (lf 1135026961925505114) (lf 10805797005) (lf 10805797005)) (node (lf 4228341815) (lf 1022413881966198798) (lf 4228341815) (lf 4228341815)) (node (lf 193520355475544) (lf 6936723447322287325198) (lf 193520355475544) (lf 193520355475544)) (node (lf 3244301) (lf 1044957170078908510) (lf 3244301) (lf 3244301))) (node (node (lf 15369412773) (lf 9298185929530488422446) (lf 15369412773) (lf 15369412773)) (node (lf 7047028805) (lf 138002669240400) (lf 7047028805) (lf 7047028805)) (node (lf 892971) (lf 1044926379994693652) (lf 892971) (lf 892971)) (node (lf 3342661) (lf 1153042462697816112) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1646745) (lf 837765197262700590) (lf 1153043565162250332) (lf 1646745)) (node (lf 34637770711055) (lf 1144046255204073526) (lf 34637770711055) (lf 34637770711055)) (node (lf 16174948557) (lf 1022435875957178438) (lf 16174948557) (lf 16174948557)) (node (lf 9445818464107209818288) (lf 1153025968278323222) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12013756563) (lf 1080966174076698682) (lf 12013756563) (lf 12013756563)) (node (lf 103366442524850) (lf 8486529214475047567450) (lf 103366442524850) (lf 103366442524850)) (node (lf 52232909840411) (lf 7010609501709550452748) (lf 52232909840411) (lf 52232909840411)) (node (lf 2072701) (lf 855780696961564720) (lf 2072701) (lf 2072701))) (node (node (lf 10805797015) (lf 1135039056419192944) (lf 10805797015) (lf 10805797015)) (node (lf 4228358193) (lf 124806918242324) (lf 4228358193) (lf 4228358193)) (node (lf 107598678076773038304280644) (lf 7010609502809062080526) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211543) (lf 1153035864822644772) (lf 3211543) (lf 3211543))) (node (node (lf 1035923583015338118) (lf 8043618184630142189620) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5167996939) (lf 1022424878559035428) (lf 5167996939) (lf 5167996939)) (node (lf 1958091) (lf 140749836845076) (lf 1958091) (lf 1958091)) (node (lf 3359067) (lf 8191246182614638837816) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p34300 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb5c8af435386a61bf431590928f13213c3c4459d8b3a018a844c6fd0c16090c12290888f7f202c3df519f8c4219e2417c6350e3517be41785eea33b1904395519b8c46103c8b951998d9a1caa8cbc6ef0d761c7a8aec6fd0d5a0b5416b915d0a351d163a28854a28b1bcc1fe861b2289465635891938e9a214c3835191819211a28c7c6ad095d462e317918aa31b08e41a8918b816209b28c4c8630ffd461e3788720a30b203c2b051838712460642a88570fa145fe32190fc902b1af438f48018dde2184432874d0e8a214c400917e8e931d2440a517f8a0a140c2ee86890e0945f631a86bd0e3545ee24b8499006145e637e83770e6545de059846889c307bc15144db89c21a7c26d51758c7a1bc435e83710e3945ce321860ca2e310442068030a2df1bc4382916da25645ae37886b90c721c722cdc5690b3545a62b88649079a1b3c2d65167880a45228b2c21d042e1632416c5710aea07e2415c74d105617ba3d2c5ef050220b442b87a4a2c717bc42988631055201e3a48806a2c3215c400515f882a45762098030880f102c2038030a10f421c400515ba266219a8acc5730aea00c28abc49b0a8a146a8aac85b0fdb20ec3f6515388de11a20acc15502b200c28a8c65b229f215442b8834a29b4254419514b8926137a8a4c62f21f9451e1fe86f1228b21943a2880110c21d3442985230e0a1a2428051438c6a4506378871ca23f1bf488f513f838207fa89ec0c9047e0dcc14f513b8ade18a487e5139816209aa895d11b10c11d1e378872310ce1d1c3d988650e8a1f0c11782c922560c9c89bc383061d44d63d39133909a207a898c22f0501426e84d85eea25f09bc896c0e3057944ae3919119050144a6058826ea24f0b241935125845e0b24197471b8de21c6a891c501084e1ffc43187e8a24308bc1538280a23f05241a0511d8ffe446e43188528f5320ec3d451198f5220ec434511783ee192c0fd5115809e07dc32590da8b3b20c43aa428d809e167414681f8a22700f410b81b903c1444624d851480af016c02b80890141442e16783389e83442c7a083d51e8d443e8878efb042a3c22887c21104263c72886d10d1eaa0f8c7a3510d87ca0f847a6510b87ae0f8479f51098b3e0fb487845a18ae2168430651078ade15cc1d851058432085c1345103a1fe3cec1ed8f4ca20344047a183d31e7544061ec83df1e6d43fe1f183df1e7143f637e82390c1943b611a90ec8003003c000839ea1f708141098ef6a1e3013c8784edb8426083c76d50f9809e086c04150f782ca371287ac00d000208340e445118a221832879c4090c1943c60fd802f079d43be338848aa1db192c14e50eb80a20fb404150e99ec6439e32b8f4ea1cb15c437c86cb0d5d438e181831ea1c30bec18f50df8c5e09a286ec8510f25436e10b804f037207ea86cc0e301ca3c0a86bc0e101ce33b2666c16b02c233323f0c84f0fc1435637787c10f921d343a48853100e140c28286890bba1c32869c3f701054346429874d0f8220fc19385eb0d3117662ec85df0d320c9c421884d0f894336328846ca1971b2427784d8a18b055c0ad8030a183218c3e050998de20b2435e832f215e1c72846d0c70ab9421e3a288649643421c28d4b13878e00c2583c0c9053d28ce18b83868fab2c8437890cd219e2c7c51988530e9a1f043ff886115aa2c1c846868f21321f5256ac6fb0a56432a519d0cf163e2c8437890d314662b5486a835521822c4c30b87050a3a149486290d0a183077c18182cf218143561aa86b116260d1c0ef8aaf21670b3c1814ad5a1661ac4589856f0c52077c2c883af15aa186c292870aa1a71acc1a590b38e1242cc2908b06a1a3433c58f8b21219a0d540be817b0292061439e8aaf068e409a860d0c1155d429637b90a4a19f18b437b835b2149433629b90cca197052c2a4840f0a2d42d62b7858a95e71e0442587688fab1f5486686f112ea42d457986bb0e364234318863d160e278c37d840f0192146c234846d09420fa41e750b58faa42d48658b06a16b1f5486690b52119433629d853d160e2bcc37d909f8296427a84cc13b02962c1c2908502a11b1bc438d85e50e3e0d742908501211a426455747d58de214dc2a48b070a42153c57986bb091e1f52865c6fb213d1f5638d85e50a011d2e3a587d4a1930fc437150c7a12a2032847c6f7211d43160588ad4a1871c2c2ef8326a18343041a38708a18314845838347216542fe37d849b0a82103c28950bd8df6126c2a0840f0a3542ee0ef90b98ade0ebc2c850b78dfa08e419f50b58d7a29da859c7090e0e1474292860f0c2e2b5458980b1075e102422150b18de242c2855c6f121561d3442990a30f861d1443290b18e3e1c8434285d70e0d428e194868b214542be43290ad90ae1f0a855c6f10f82218419486910e3d42a61618326a14f14cc38850a58a661c5a851c32b0bbe1c1a850c6f10ffe20043a6874510a6219438285d70e35423637e86f10e3642342f2863d0a0a278c09d823f0681427e207849b0a3542762f788652137215c41650998d2e179c2f19099068e0c9a84cc36d14ed425e3e7909590c62182849c52f0e2d424611c833ca11f18b438b508d94ee1af416a89750e3e1c6c1ae83710c62278c11f80c905460a7c10c81faa1171464356833ea1131464843c4a1094600c2842c5290a25) (ReplayFast.packedGroup 6 0x3da42cc857d1f511ffe2dc803f0c8619e4237847f0dc613b44a28c9109ca248c3ff895d92ba427e24a852b09651ffe37883fd091e147c28087ff10c620342ae4c918a6e14ec29e895d213e25124b7c56f0b8e162a48cc35104dd1bb629884428b7318244b786ed007a00ec2dc9203007600fc303843f1922248a2dcc6ed007600fc4b785bf0b72181c30b86b1240a10fc01d803f0df22464648892a923300ec01f86fb0dfa324448c88ed12220d8c290916ea40b1bb401d803d12de1824901c67504d547b627684d8903720ec40d4c91992231ec20e8b52908318e42cb475390961d4c03147f18fe2018a376c69b23da25bc2e985fd0dda19fc4208c2517e5477603191dd0391480635886170ace0c0417f81c70686160438391ff9032213442c51fd825e020a8ecc28903f130966038b150dcd1fe63fc877d909e1df258ac133162921062fe860700960144233479390ae210434c46ed8b721e4c4b785af23da309435886170ace1bb435284b1095e0e7428e857f1032213442c87048eab1d54031477390a21dca8e9c063014231163ae8750984b30940748bf2984b1b8433a85d3184a474c0414c258bfa012c304804f053a01346228c33175e2dd4612830b04f221e2626c0f102251e4e4b785bf0ba616bc2dc91ed0df61be4376869b0c1217f4626867f0f261b9c8fe91d9090a13d404151d98ace012c027895f131e25e414e86390d72226c47281e70a7647642cc4793a3fa1e4a62bcc5715720da44de4c5786c6315a8fec6f90dfa478c55c91fb86be2a028fcc6b90d822a028fac2c3059227da8f8c31110ce31ae42687b28f2725bc37085fd189a19fc2df85d30b7247b48fc879300d231ac8f881fb005e15dc352847f23e947e62fe8c4d23ef121433f51f5876212c23c9c6f90c1217f404190f90096263c14e8792a3e71ad4421c84d10861a623b2c84f0ec947c630485fd190f032414e4c6b8df21bf46354c4d92de16fc2e986f90dfa321c8f18c4c98d70dec63551e386c60d9c52551d9a2b61c8a3c9c6f90dfa0dec4bc889b11ca0da43c94ca1a36a1f1a643c2b30df21bf455c89e906c22c8c4c791d91501315e1b089e88ebb21443ae4c4d98d6304e159837a980f04d458ac0e7010525be2dc91ed0d461a6c2fe867b0cf21b9458a822501d6304c603808321f201442d3896f12f1304e6098c07807a00fc6508c070afa31ea609c0eb0d361b9411282a5162a020c87c85fd0d461a6c2d380510d62185c37283150df21bb437e896f11fa25f41a38363070a4604383496f994230942ca8c868f27079c60945b9a3da1a8c34d85fd0b72478c3c985c70cf619e42c586e50b1a0894075803f010643e44b786fd18b6303e1a5834703be22a24b7c5fd0d461a6c2d380510dfa25e4482896f068a077c460496f98ae303c2ca8c4c8f2747b42fe879312de47be11285d30cf547b634d85fd0ba219e48f4c3f50dc525be8f185b90c1217f48f4867f23da25b44b7808301ca09b28f6c6fd18b60d1c47c88f717e647ae0748082a3d3478c2dc86fd23d2316c1a388f911ee20928f4d1e312da25bc4124793a3c616e434d86e50ba6174462d8c4507062fcc61986750f25479e057826ca3c716e434d86fd162a316c8f191d30dcd478e2e3831d23c62aac1a28a2ea3c70c742e3834b068e280258ac69b0dc604dc37245b98d3616e43738b1523a704d45f94b158d3616e437285d10ba6474c58a8bf30f26478c0b78c9a8f27181c2fe867f0f26039c04190eb0096119a8f2c53b15c1478e37d852123be12242928ac6a3c313d437351df92aa254c04151d983ce1be437e837b23b1477686e8750a3b307f460945b98b721b845f9816f23b11d563aa810710621dda8ecc6a5095d1fc63a9884b0fe1209615d80828f273244303803f007610fc63d8b53083a24522dcc69b0bfa194c33d86790dc6089407583f5026e328412c825316a6301c019820f23b216e441288510f2607448edc2db063d47661ec83df190e31ec028803f01051e564258794a3af25c44b98082a3a71a8c2fe85c70cf6094c2c651cf81be020a58ad1cf0bfa1bb437c8b1d0df62c0c37e8aab06c61a6c8e986e70dca174c2e885bf162a475c33f896f12da13d404182b706f5475e35c863912de25b423f848515a2020c29d851f07fa13c43918aef10ca45848d451d5890a020a8e9c5fd0686473c8e9867b0b7e19fc37c86fd0df62c0c304837b08fe0324568829d0a3e436c64d817104d5474e4b7896d0d360a9411291d30cea03ac37183f52399474e18a86f9163a1bf455583630df62c0c2fe86790b7e2c5431c872123a3425c1c251cf8df22c7437e8aab06c631aa8e6c1370105472e1598645053d472610581c8a38f0524848c3512121471616b82d5080d1f2e3e587d71011470e37c86cb0c8e1cb28e0c6f506da20528dfc6fb0a521c42118c2310391429e37b90a68e431bcc29d87208fef21343fb5085892a42128dec137044a46ee0758082a3731f5c3e551b78f6a46d641d8820a24f1bd41b691268e430d8c39051b3879a16928d8c8610f8246be378871d0d220c9a8d6d0c110a546ae37a835f224d46a624785390a011d363ff874d101a15828d3c857101d469635c86390e35468e30186a90a3146861d38030a2bf11fc233509387e6020a845c409092a149c28c50898dfa422419f908b05aa)) (q (ReplayFast.packedGroup 6 0x1dd23dbc7d70f6d17be41d85ee903320ec41c47af909a1eba3efc84d10311f363e687de8fcf1f343f3480b901620a23d5c80b0f551e8640587a08f33202c3cc47d990a21f623c5c8510f151e6e427879a8d33212434c483f908e1a623acc8450d311d5e41f869880c71d6403147518eae018a3a7c75100c51d0e3a78062802b1d0c00a473f8e7e00523a0c74100290c9e37a8326865f1bd419743298dea0ca2196c6f506591c1637787048e1b1bbc386470b8dde1c2a391c6f10e45141637985048a131bcc28445018de61402281c6f30a05141e37985068b03159c2c045838ace160a2c2c5670b09432631190c892cb1be44b252058ae24812918c47f246147de31091f6a31b18bc8c645b98dee16e2848c6fd2121471e37e91c6a39708d48e5519d8df246728ccc6f9233144fe027913e851b08641465115842e445288bc04f222d45962b79164a27b194489e51578df6455a888c6fb2221442e37e910aa213087488450d981c243620fbc04f03ed07e602781f883f7013c0fd41ff809e07fa1e7c051079d1cbe37c872e8e5b1be439647318df21cc2395c6f90e551cce37c873283fb013c0fe45178df6145a28ac6fb0a290d0637e83408a371bec28d45138df6144a28cc6fb0a31421637d90848e2b1bdc38a41c58aea07121cdc573073516b62b885ac823b013408e458d8ade16322c7c56f0b1d16ae2b885aa8b5315c42d445a78ae2169a2d2c5710b49078601e81e0876300fc1d843398dfa0ce219dc6fd06750cf637e833c867f1bf419f45918ade164238bc6f70e2d1c4e37b87128e231bdc38852418dde491a901c6ef2481422e37d908aa34700f4901496f8c3a25ba3e1c6230f85441e37d91a2905b013c4164fb7807e441a082c063020a1dcc3a84fb19f6e195c7d85259879e15cc1cc86aea4af1abc0819250a4ab181412282430d5e494e24e849f006149463028603013a4562927c6390b31493611a80df01ca0a7486d826aa4971a7437152498096013c14e52478de61bd455152458ade163437282212469490e2e386e2a4831bcc3788b10a3671b2432185710b7e46ca8cac05109b5432615d91948b1743242c5523f8d9213b4373523d8c7a18e44f2523b89da136a91cc411018a027291bc6a1246b1b8c3728137063d48ce25486aea463190c917c40508d148b627884daa4471254357520380d600840f051f78c8611fc33f51a789e61b8a8cac64323ed446e32185d1090619e23e0c6ef0f813ea62b4863b0d823ea27cfc22f06de3e7a42ad1a710a93ea60f385989f3f18f47c8c6ef22353e3e89a82809ecf1ac430b87078dde1c1a650c571244525963628f908e3b1f0c38e48618f8a1ece42687b306211e9e7b98e0905d23faa38ec7a7007e25bc2dc871d103e1a742b888611f22328490e8c6890c31a747d4837a90430d0c137471d8f4e00fc4b785b91f1e3d9c410871900ca006c039921d03ee0dec9118fa70e3a223443d888f0c2e1ac41a3916c8e3b1c741a388fb03ce231a38ec63d0dde3e7c35e81e70e3a2594430861723293246321867a90433d9c01f896f00ca006c03981f7244620841b3836910e920860328073003607dc410888d111e21c430b86b1244e0d0c8b648219042207445b48218c7a1ae48b588691076208464892270686480a648c8b31146079c6485227807a42ca901d16b10d220ec41086b90c7a3e7c0f38c911f3a0d3c4594f9f91ae1ac49134f67a45a0194039801b03ee488c01f896f240632860328073003607dc01e803f11ce22744b8897b06f6241c1b285670c761b040f38f9f1ece0d1c117857d235632842cc522da4521b141bb8f90a45300f43ff88c29f1f1e9c01f896f00ca006c03981f724463e3c914922ca12f425c1c3522d8e3201c416d8073063e0dec359834b243a489c18b8ff4a45301c416d8073063e48a2915c789028148a6359834b2452223443a888f0c2e0d9c8b6522986961acc1b49227062e0d447f5522791ae236430b916c9ecb25ec1b282c1062e159c31d86c103ce3d9418785af0f6e16643eb88229f1f0194039801b03ee488c03882db063e16e440f920311ce0dec44e897b06ca3e3a912c22f23551c263778708a15308bc85452238b7e1b1c90252218492183290fc1e3054a0a028d8c48f0a7e140a88dc707223646c290ec36906c621ea8c9c53f0e351f068c987c0a437217c3a58384a2db1bbc8b68706a4331b8425847a78f861e9a90bc60b0885483e16c86aea40f0b3c1a182bf12061bd4117836b064d3e3e0f383171f1d24668db9214903f00ec01e8918903b00f43ffc2cf069e0c0a3e1c03b007a0acc11a826a8f4f1ffc2df8977113218ec2d7803f12de25b42b385b9240e238c36081e70b32207440f882110ae213441d87c30f4e1ed490a88bf241e226401d803d054a0a04116822f04de0d34481521585820c5c18752138c0219fa908c7a90f8d481e1b492070d8a262a907c03b007a09ac138822d04720d0c48191ab11c548361018c20988b3114031520b80c63114052520986a2240a48cc2391231481e1ae836913163e46320872c9ecb00f401f8f651f2615f47c852058c7e169a3ffc5b90ffe262c901c6c51f53154c8ce4f69a1821f3a3ffc6430cf211bc3ff869f0d6e1b1c3648977128a18e429e871b10c2218c406803f096212cc272851d0ab932462b3803d007e) (q (ReplayFast.packedGroup 6 0x1a7c25747318c9e0de439853a18be217fc220525d8c5e49723adc4f90eb51dee3e6877aa73f04a49ba539d8f9e0e1a9cdc16b04d5420e32b9082a3d30fdc8f45399843e09ba9aac61326a94e5e1ec8752a72b020415e5181a5e646049c9c6130d660d2c38353918bee182c134538f841a00dc02281230b394e3602c805b0f7e0c629c5c4a70d5d4e2609080f1020e4e1405a53878c5e110a9c2c7750ed103fe07f86aea70703c40835381837a07823b1c05f00ba01840e487990ef21d8c9bfc109001602829bdc05f00ba0034008937aa6fb4db40e4537b81424de698c8106a6ef06dc0e5537581e6041a9b9c77f26e31dcc083536f8f361e429b6c7990ef14d860439360a6d71d743b3536982124c94089536785a600c29b2c087016d4d8605a93610ecd4d8e07a814302261e043c653618eba028a3adc0890142050c3c4875aa35f425486091aea6bf1bd434685ef0f8e21a48d7468d8d1a1a549aed14126b742bc1935359881e152428d4b13a4a64cf426c811b16254d5e10f81e0a6ab4544382535385820c5c17753518ed21e040895093807e424a5c4c03500722e229a7c0c906f54d3654a834715e94d2e29d89cca69345ec2585347a3fe15fa9a2c691064d314e6298559189d4d0e0678f02a683022c05a533f81a2352a649c63d045e3e4260ecc7f183a1654649533da4a61372420c6b922d6456c420533b8d421ab426e5339820600c299bc22f050544961f39124a66b06dc0e453338d6628828f2d1e515e145be358916ea66314c4257532fa30e4cb68638560a65708e419e5329a2561c2a993c109264b1dcc3bf53238c921832990c63d0e454c7e1748cd6a63b083c2ce531b81424c663b08776a62f0b0c1a28328a62b01dc15e47fd8b3a1ff23fcc7f909d54c4e09d833e8ffb1ff427553118d761c7a987c61b0e154c36347930b8bca1402984c31705820c42976c23f25da49ba983c86b10ba4c168c3871f0bae4c0e3428704a6030d1c85152ff8c921b3c1e685a4a5fb17b419752fb8692215a97cc23504d94bde11a829ea5eb077c181510b869e442a96ac34f25a94bce1a58a32a5e3087c15e52ef8c8e16b2976c16906814bae8b8860ca5d31c14895871ea4cb192493245e98bd21402973c34102d20ce2972c6c50e5d4b8e0478030a5c31b1c2d652df83be0c12936c61b24d94b760ef858ca5b7456c7d452d9a36e0c3a96bc5690d82210a96ac2cf06754b4e400871ea5a316bc2d352cf8d661c22966c75710a54b2e3a98768a593182c13652c785920ca2962c21b03f94b0e25e9062a5830e9c25652bf816205f295ec40f0a254aee03b848aa5730b3c17f50b786a242da130c2610c194ade3b9874ea56b077c959c6290b2142260a99088a5631474957c62d06b61c5a956c6510c194aae11c8338a55310242968518a54f0b3c35747f18fe211f2952c49309da12ba951c6170d621c12950c5350e2d4a7e11c910aa53b090c94dc24522f54a660ea8268a51b1b1c9465265879a118a8dfc40924c9421684285f7237d4a5e36586470e554a5631780b10881428685085010bba1794382912b0e354a4e84a85010bca1c6a948c5af0dc54a362de928ca51f201c281528d8b4a16ac2f8864b250f459494381f6a51744ac38352898c961692943c1b90b19468616891a109654a163839283a35a0ca2940c4930d5d49fe10e81f687471f5c1d1527da2c21402031c39f0f9a018a2e6c5310875162e2e6858aa4f71e4c43242e185c2160293cc23f054520fe403883ea4ef08a42ea5275869e0cfa939c225063d49c614f82a1047a07ea937c23f067149b688e870ca4d7103c24a852b0a2549a627286eaa4cf147c1fe8848a4cb149c24a8512a4c741fc2988a54a4c3147c900525f8c52183292ec2350c19496e292924f8c361c128e4c6272391493630d85232416491e88e8704a33319348cc52238c5614d4388520b891e148c900c3fd0a01476611385d4a3930ebc85a51b18c3614948b751a9845e0cba8a3c6c52253193439544658bfe1192892c395079d448e31690a6a1ef00cc90550e18dde4802861c6f322451d1e1b78746a1531bbc8614b21856249322edc6fb164117662ed85d8a1471bbc851458b8ade162a84cc613228d31361b69098962b15a492748638df6488a42bc6f5215121460228c4c908315a4420484f809e4762426c2251629212e37891b0846300dc11848498de646a2423c03723912116097831e907718bc89444e1847a138241cc36b22492056378881490630f74000482982be43da413c22121c10cae37a832a8aff159c2bf45978ad2165a0e7c037039d072e01b81ca839b00dc0e641c9806e07221cfc039073d0e8601c83a0814300cc05040a38066028a052c033014904560228114822701140894117808a045a088c0450221042601a8108816f010c05b40b5808602d205dc043017502e602180b883d7011c0f541ed808e07b20f4c04703d1043601a810c874700e41d141d1806e0742085c0350215041e01a8106876f01241db43b980920ee21dac04907690eee02483ba8e3f1bc438f45998ad216623f5c8570fd5205e42b88168eaf218c3ab473f90621cfa3eec8310fb91e7e418879e8f2f20c43cb476190621d823f9c831104d1dae418876a8fcb20c43f947db90621f923ebc84b0fb51e76425879c8f03212c3c047759096) (ReplayFast.packedGroup 6 0x4e0aa6bc26329ad53ae30e858ca9d34dc41da537da6fa04229b8d3710fc50406a4c83ce81ff040407f54e7883e539604394e4a173189c85c54e5819a028aa71c1b703d1538601c83db0b39537e1c883d3073d53761f58082a9b70224a4654d981120354622948ca6930fd49a4427187f21fea133c2670bf209c2a6bc24f0c194d2609a80e929550066012801f003200ac9a454d58dae1abaa69caf302211fee09a948a89d713ac9b887faa9a3167c0fd54cfa84a0782a66c2db0211532e04380a0a99303c40908775020d531e32791c328460a6aa46c0d52919531604480a2a9871b342a69486a98308a404154bf8a564dce24a8518a41b04849b9920ca6c303349b054bd84360c7aa5dc5f708d952e604380cd016952de2e3861d0cf552d636c86aea9671b449df49658e722592a58c41b073d52be1c884c1076952b624a8514a72f01249cb54ab8032007c04154a9837a0b6200bc017003a020aa53c2f70d5d4dfe3ae937ea94b108405154a380ee01e417a831ea9430e5c1d8549f8d921b1c1e750ef87ee43ba3cac06126f6072c3ca87970ebe1ddc050800b020d527617b81e0a9374494a4cc6490b4d024e04980950c19525e2c483b0a92b03446a6549384fe02da3aac0350ea9524601a812907c21d52a47c3910b2a0edaa46c41d0145522e01d80e10105112e22584570c1952261fa848a8fb30f4c1c883b5073e1f643f154878c9a1ccaa42c34506c2215aa41c37903ed46662a69198a3a31af41b3831723a24502a40c357211d51fe2a4851288b7116c230860ca8fb12f4089475181e60ba408441ed808e0f642ca87510f4207b2a3dc037024a01141f2931c839b080c0db81cca8f3124c27684b0a1a703ac8695477811602daa3ac09722b12fe6302947496ff012c03382a305792dee5bd8bf9186a0bb45bf547584de2fec13654738cae2f72a38c41d01aa0292a37c16702da2ec2a33c2e7024e0422a32c121241b03c40884c8da8ca31dc1ed8c8c9807519c9068c02a8db00440e4533585da4cd2a35c03d007609baa34c08901412fee2b7857526ad2e060c782a296f72fec5c082e516f52fee17382e917f5519e107820917e951961f183df18dd518e0db91dc98971654625545fa8be1d3aa30c7530e9e1d7c9bfc77326fd517e3b9810ca8bb00d401c8b86851f037414782bca8b71ddc08454458cae5112604cc09185e08146104c098426082460444cb87d6132aa2ccbe117d215645ee54578f06044aa1bc56f0aea50daa2ad0c10f59514e2be8bd6a8a304bca27c69d0d52137c22684dca89b02fc234544b8ade15d411181e0a893088c13554478a72123c2814fb7a4463eda405c80b0ea1132e2b8857309960f3aa22c2790559246636083651f52079c48c5443885a51061f783b0a87f300c5c882e9188150f61f780e50862122aa1dcbf90afa30e221ac0e5086950e609b8083044a0884135415782b6055c8ac543784420782a1ac6b50afa0bbaa19cbcb17860ba45bb5431856619eaa17c07f00fa1752a16c53d152149a602292691a7d4f0e2f885f9053d49a65ba8b710092011c6c88d6124d2167c2d186e30dca133c9e1542b83820b62a14d113284b18a485a5269808e35840248d9116ea2dc493481fb005607042699425023949a60248d91010201f49348d97099e0f3c016811ca4d3011c6b0821b043a49a2a13c49309320472269c4d309ae1abaa12c07f00fa43c2a11c21b03f53e1613f8f84a843086411385aaa83f1acc3588998a83b078488982230b4d506e16a8243067150662d6927f0b49505e317826ea82b1b4c357466f8cde19a43065413809a012c0d7515d82ba45740ae824506814576356915c848b182c12182450bb550462478508a81f1af48a0540d833a0cfaa05c4b1087212baa04c76b0f1d501e35d848f0d0549b6905852324d95016945871a8d07148485046818d0617c43405403a23a141aa00c64d0aa645e29ffc85b103219628aec51b082a45729fec3cd0d9e13628c9c6bb23254fee3a28706a7f318a413653f78b5e19629fad09523494d9e11b823b26cd4fce8dc886d22814fc60ae93588e6f1cdc38953ef86ce45029f6d1410bce0c9a9f5c6cf0b494fa62dd863f0cf14f9e34f84970dc64f961f983b0a6bf18d41b1935ea7c7043c18853e1900e217438553df9ed20e129eec6350c2a4f6e23a8658a7b30ebc4b753d7837207da94dc6ad276e4a6c19f50bb8c5e42ea9eac40908260ec29e9c1df0c5209a29e8c8171069426631a853b21321c6a9e7c2d305fd4f36138826d03aa08ec01853cb892a14ac25753c98d660d2438352dd88ea14942ae48238c524b723dbc8230f6e0c4a9e3c48b01be11b29e2c2e903914c8e1e7840526454f0e09786d9278304749dfc0fd01f61aba92ec4050ca249729dec3b50edf1f9c3b753bba7621d0a9dcc0f10211111697085d4887b11142fb843ca76f0b54121833ea76b0f4c1c881070ef60e7a0f5c59503d54ece314858c8f4716540f583bb0fce1e8a9d8c77d02214ebe2fc860b08813a1e09980db212511ae3f3878688cb1194235489f8092011474347ab8c8e1cca156c7510f560ab243ec36906c20d945264877913e21f41b68876a75b03ac2454435886a122a98ac07d26294eae088801103d14ea6326860ca74f089c37247678ece1d7405053a5857a089411386eaa747)))) (q (q (ReplayFast.packedGroup 6 0x166a296c52d2ab554b61a4952cac030b0c96693c8abff18442f755fdab9e020aa83c0cf2a0d57ee0de86aea6e70d8c85551118d9a1aba2a2c40f26e5150e2a2911085f30be4357451b8936150c28d55f9807a0c0aafbc3cd0d9e1924a0c55f586d2579284ec639213957ce3508732abe3217492747a58ad218ec0f387a4abdf16ec97f55ed81920a62af5c64308fe19f234cc6f10d3157a6a939548abc71bd485695e2abcf032491855e58c7a4502acdc7c52b351a663468699108646e4acdc86727d91a362f5868caa5b54b442b54178c8a505a24fc4dd09b61a94354849f093a0144acd539580f64e52397c5510e5d578e34a8792abc30d54aee454b8a9646faacdd59b0c190dd6167834f06e910fe23f8405087d577e33b843eabbb0acc11a918aabb711fc2029294ab4303c409095a0abb30de4937c553290d0dd61ba926eabaf191c2d25577854e55daaeac46f08c95716366864f2b89574e40c8812aba30a9cae855c58aa25712ae8c6370cb9573e01f803d0b2157361bb929eab971b3426c55c986ee471aae3c64f2b8b0de439955c3815e05f2ae0c1b904d556fe2048440ab7b16ec41150d1854a19f22ecc3470dde0d7c16486c30bb2434438355bba9fe1aba34ac5eb0d2a0c9aadcd353070a071c152826aab6f16bc18a86e8a4eb0b3c93a55b587c61d4aad9c23f2b630dcc19e55af838e4d4aad6c6a10dd156ae18b82f0ab53013c02885acab4f182c135479f8f3e1e0aad2c3fd084d568e0a99550ab434c9c088559f81e60422acecaa71046280a3a0c7a10e81483e016802f241d566e120823d0061566620a841329fe00c4acbc1d505f956561b0822f06554ebe1aa80b1275e462aac9c35f258d564628385ed0655563e328840f0c194a8631592a09e530e0c794554d84360a6289ac3452a99166614091350b314b463d488190502196c0f192d0ab1b16bc411555985a25562ac5c6470d96169aaacc2372ab156262fb860b04dd561e01e803b04cd561623483fb0bdd560e2028440a1e71884879558186ca0e22abfc1d504dd55f653e82a7135955ee0f19214a53f0d3494f55798d9213729b5d36b2a7955de31b865aaaeb16f4ab9c6c70b4d0f2e02883cb006155c62d88b22aadf013402581aca32319448c8556d86ce503aab5c23f06e60d0293ed193091e14fc93e8864905720ac41955698c4619faab3c22f059255960f39563861e0a043d487b4a43f18fc33e921f24094a6611b92989f1f18ec1538f8eaac31af484a90c12282179c8d552859ece214c86090950d62185c942832b0d22179c8a0555f8c2e1ac42c054f58c6e53d228bd55d218a145428b84a3082a00c2aaec4a10826144aaadc40901624e1aaacc1d50389555e354860caaab0decaa9c1492aa30b3c85b554f8c46551611c82689f1f079c7c79544aa9b0c5c1af8fe4aa970d1c1178f67235a46aaaa4c3470e0e214c86083630d7a46ac2f3928aaa8f191411a82b30c460a6c8898268aa53214c2f39528a82f08d4311860ca2ff188c207917ea6af18bca0b935704d94a2e9459140a5b31b040f392d92a894bee9e491ad25f555162d88fa89627153c589509d8de24272a98c6132a6113ae09484ea83db08240f64b7f80d62dfa9f3c4a727cd1e8e1ec87a2a4ab1bf492a525980a24962861c3fd21851d1e31e8746a7e71af49f953df868a4f7a3ebc3e50fad53d630994f4a85b14eca16468d8bc21a32a9bc6472a6d503e31a940e899304c42645509824e5422a82c3ef2a0947ae02691ea8ea3049c3a8554381a24d02aa0c0d10169523e1ef948ea8fb0494a3e533584064cd28f7c62323dd3a1e1148e8683d708240f553c5841a4f12a91c1312a45543e111950ea5430d64950549d84425272a4bc3f3292d534610e94d0aa7f103ca3f4bf98be62fe29f4c61d27d154f60669364a68703449a1533f81ae4cfa58ac6b9162921460908850909f086442748398dea20e29ebc21727ad49a602192688f571b2c3d5553b8c564a822dcc5f50b7144560dc9114aa73194406482a2a7e70db49f99126aa6f1b2ca0c509d8ad242748b55535868a0a9c9ef553386960a9c90d9392a9ff0b4ca7f51c5880e47140a6833eaa634a2ca0753df86c24f7ca42552f85664be2a96d1b910be1c228cec6c5233954ae0d981b1010554a6860832686af0d5c38955278bae177c9ae552594fa2ad41b589e6a39b08948e6552389a20472a90c7930f620c3a264c4c90239547e02281250ea54dde104857d26ed5476040807b0ca2190c15e551b8a9e136aa8cc3e92a2f1b1c2d255158c8619f4a89c5f708d154463288466aa1f16240f047d7842a04ae0958752873f188c33e400980721f5c3a98009073d5436300860b08d9542e9bd8762aa130ba4086550784f251da3cac5f10c0209a202fc05f00ba1e52a82c03f01ca10c4041950380460ec2869c22721a5026e04d80990c195406074848aa9ff0b440185455a8aa0bc2a7ec61b07fa148c21151eb825a47aa8cec73923394a9e37e92a6a9f7193c1bc872ca9f30b441699170a1fb42dc87e94f782a205348ac54f5854e196aa69c69f0dcd0a869a080f529a50a66150860105310a0e31b8282a9e721b48c354f190b6206c2c250c7905e431c2b14c4d845e3132a77c63f0b49146628c81850a2553b60a187890ee14836078920ca95f0f6ca5753838242) (ReplayFast.packedGroup 6 0x1a3cb204ab1901e20348b090952c821a3c38f4aaf8c3a171ca5b92430b1619e48de86e4954f188c8f34a9fa6324e0a54ac3f729812a2631a927c948f154c28d4a038aa6451a26bc53d09a71aec4174157a19e2ac452384d31512186c0ab88532546135c3828aa7155e1acc2e3959c82af134c5448157152a46249338ad5153d134e55884d31566055c54a89b9153e501c35986b1140642ec5534a478a4a14845448a9f1373052c84548fd82964d62269cab109a62abc2a5c5532339134e26986f902ae2a543098553228e13841ae83790e4e26e415384d710b6214c3d488192312574423a8a89080a48bc0598199050608b42f68849153e18bcaab935889af23ec47e93932546135a269c5250a42134c54444e18d8a521a26bca0326ce2a9a269c54b153d070e29f924c82b7187c39d871082af23ec47e854f148e124c8678ab109a62abc2708ab30d7a1b2427684dd09b20f1c26b8a8921322a7c85e815b218a5a640ab8863032a214c0e181c1212a54e48ba89b8ad33149447d88fd24b64a8c3598aa7140615bca7f886289af153c8678ab109a62abc2708ab3148e1af48df8a9f0a4214ec41788650e8a135a269c54f09a6467455944d3948e1af48678ab109a623ec47e8367228221943a2964b153e5a641a58a0326ce2a9cb4dc52125455a662908f67154e23ec47e87090d664d9c501560d8e7655e630f90a6a8b3070c16c53ef826a020c1f583f508c9475635e93ee89c31b342a894870aa213840ca91d4a45f11bc91751d58d9a421e24984ed09b9150e18b953289c357144dc8aaf054e0d742a886f9228e1c9c2708a890a362ac43098543080a135c42d87a910325744237846908c602cc0c68283045a18bc22d84ed28b1135e95184d7075e2a9a2a1c51d0a42150c54f451b8e6a451a270caaf0aa2451cae289b9054e134c30a84750cba20d43f5874509c2146c2a183fb0a3a108c1ce84d70a522ac2270caaf08ea185454f83fd0a3e108c1ce84d70e6a2ac226bd2a327262a9c95a8a0289a7134c55786350c6e2accae289b889a7134c4dc863d156615448ce44d389a6135c0a58a9e89af134c09d95c5156603242a792311512179452383670a76147c28290871029134e2a78631148e134c26b846f2d31135e15a80c908d25454305821d2c99134e2a780c911fa23ec26981a709ae0f0427081b301051386064854f034e04d4249957889af153ca8d846507ea04d48ea44d38192153c47d88fd0232134c23284852c19134e08d81190a9e032447e88fb0c620f0426b808308d20adc303860b0c0645c4b2681c109a5135e26783c109ae291c08c80c90c6223ec47e846f090a020c15a9699032a138414f824116255a66ae28ab30d7a03242a79231151242f454f853b0a3e0d9c996871ead2f03242335695a5fe2902a31c6c50e654eae10194628f3b1e043ce93aaad270fc401f804b01ba4732b48c3512b615a3e1ce84b4820b04a40798104907f1bcc933848f107d5a3639f878f028156c611f81492b614716317823906a220ec05883af03ae4714221568b829242da95cc34f2571467e23f8643233d4ab611f92acabe3201caf856898b5e47feaaf91ff25455a1e1d784b4acff20643e3536786aa4ad4b3f92f507524d9ab42c0f10ea9563e1a3958ead070ff42f750a58c3e4292b40c48f0bb1563e85687452356177c38351ef857247baaadc6fb2b1d43ce37d90f2a80f14eca03549d8d72556a397c6cd0e5d10fe310843e899303f42644e8780963a1a0dec1bd29394eee02393baacff18a41aa92b503be09bc97a83a9015253fab3ec3fd0a3e109ab0dc2c92c3648923d2c22f0f49575e36595d6acf706fc0ff46258c4a573ab3cc0c9219959de407855caceb18cc32c567381164d8aadec5670ad22c0cade8b08a6d303c49b45671a56a2c12b37c22f064d4a0e1a392830e1158fe367963eacdb078cb26566b8a762c32b34cc6b2b35599e8ff8704accb0acc1cf5663846e07dab30c3950761142685691610a112e060c88b80a863188c3229430acbf190c23346938d264982b2ec4750c2a1972b2dc6350cb1485e90b918aa5d7190c97556598a5652b297ec53b0a424ba2284d2fd0a11595e0dc950eacab159c30c9650aca70ec425956518dea18f411785eeac9f0fc425943578c5a0d5ab26c651190d592e29590beac9308d432282b30535591e8dc886d0f92201c247853f0e46179428456458c8a0a72b21c60b0539590629d9260ac7f0f3427155e985920db4af4563d846a0a72b1dc24704ae1832b1cc63f0b5158de2e086cf0c7e58d61e285a4989b18f4626561d88de58722b6c56d05961d5a205c0ab081611029fcc23927f158cea93928aac6308bcb1653eb8c964faab17c6230cf558b619391ad0e19582e31f960aac5708843ca56298bfe0a72a98c6352a61589e11b950e87970f2c2d656258c261c12b11c567259a4a8ab10c3c707350696026804b0349587e01f803b0885587604f8426a3df08843ca91eeac37079c3e28c6b061d17a642c8853108646242f4454582961512b0cc12f0239582e30e960aa7a708d49e956178a3a42fa9aec36f0c7a08bc9ae561586b21c5ab09c5370e3d584642188030a01583e305829eac1b120c041560b8b7619eab04c60104d942d630e90b4ac0f188c135560590a6425486093ecac07188c136555b8c72)) (q (ReplayFast.packedGroup 6 0x5c360b884b2a1fb17ec30186ab0be6282446290fcae171aa4258570985f609b2b83c21d03f15c1635486050d5617cc2ba857304d602a40b29338ae0708644164c3b9816165461d5701807a18142f9826d03b6039404156ff88620ec2b7ec6a90965209601e821f10495bee2b88573099e0f3a5facbf50afa3052b7cc61b0a4a1c2ab7bd0c5161551462b7897312e203ac112869d0d561a8c2b883e923ae4734a289258adeb15bc4b989710bf6180c35585f3068e43f455656f38882038c8e656f18e3a5bbe36f84b0a437486c7b356eda9ee0cfaa29d45317855bae28f8b10add318142f9826b05660ae44165571aae22c72b1ac56f0ae258d2b3bc5392499599e290852515992c2e2908b0aa18b15d42b990c4ac6b28c42d88a36abab599c2bf551381b2020a177c2c306920bbaa5dc21d1059527634e86a90d561a8c0c4818324ad441e03d80790ba943168629106a8eb14e458254738d560c029fac73d0dc94c2e5e78bcb07062f2291dcbed28e62f228e7c6a922bf0fc4257515b8dce0fe48ec508d81f251d2842c3f90ba917062e09634a0cf17e4300867a902f137426f85370766205a74fc3f5239d205e8d2915b293917361b482a71f9d15362f895128a8318a42de858c8a1313b437144cd868e1c2a21dc5d10ba6020a032c5f12975007600e805100960194485919d079710240338051009601b4284406580ca241400e84e5087623cc26688ef0a8214f4028804d1d3e419c84284bf11ea498428f9189101a0f2a2a0c01d00ce0144025806d0e7614262458464899b10ec4798065120a0074028804f0096488c39d86d10db624048e485ab0c6a135c47c815710d216c430888192baa196221dc01d00a2013491d43cb80a2012caea855c80cb0074028804d00ca23d41e5849b0d92138a1e5c06511ea0f2c485801d09ca23cc35d853d237e103c9fa43cb803a0144025840f0a11019600e80510096019447783cb0a76242c204c64d080a11b21e5c06511de148400e805100961394232840508de11b42ae864d0c9220348af890a80cb0074028804b08ca0074272846f003e14e429d88f312161b3424996da803f14842939676803b139429b90cf120a102447a8521087623bc8de801d0c9a4234485401d89ca433c482840911ea10ec47785210a6e0144027801f003a0194010804b228a149c407855d08de11d423389010a82214c8c4920b11e6153426683cb1216151e8d281568a8317dc30d852125461c2c40b88f88a4f45843a292610d125b5a21dc5210a6e01440258405181e2404309843b08ce11bc2ae8813101e20648b087450e0a1a2498596e88877101429085370be2193432484531216055c8d288650e8a4a8c47c83af0b99102686789050a6e13942a0840f0a8e23cc48586bb27ea149c60789010c2620bc31a886910ca2064b7485f10c92114c21d8157075e23e42d88408add3303c4808051009e012c233846f0cb216bc8e485a92dd223e29fac06700a2013c025806d11de1494846846708de122c2ae8ca1101a457e9fa8156a11b18c4321871b211a2402607c64300a2012c202915e902f171c607858c8813185c35888170e8a15fc951839d0a3a148421d840911e95ba62d881568d97191c36595a8adcf190c2fb84490cf15b961f583f508c55b8e2df9516adc3499c55084d715495b7e29e853b15c95b7635e836724295b6e026805109c55376a6e935982ba4d62a6ed647156e14f4b258a96a6b312549ac5287aaea18a42de9286a26f0144a6e5131a26e44c2b0fc60b0bf2587ab10c405074e5882b6cc15321211ede298817c8b371edc2cd56c78c765b1a7c8c63d1f215b5e291924eac8f125429585128a131934236432f8a7e123cb238509065e21942f38722adab45ac8ad8b14ab770fa41e744158df6180c20a95baada71ae4391471586b21c52b0dc6c12c3550ae2b886cf079a1924b1f86af0b5a4efca1556d18822031423655ff8ace57fa8b1c0dd05791f062b3861722c63d9a196c7c106595b3e2c287df10b23d9ab5ad4852cfe55daad2c61b0a465692aa4d6b510a54d6e35895489f233e44b67868b26b55b3e8a086851f215b361b6940ead97184c38356c985864fb2b56c80710d620248dc96acad8f0dac91281e724220a02121c2d504860d0227fc4ff0bdd140e28285030bca1a3c39156c58d725012850c48f0a7e1aec85056c386ca54ca8b7c61722dd58ce34b868f0d120d1ca94c3632a4e58cca948706ad8300f4180544d89025132b5fc14924e9437e11c834d21bd0cde3179138848b0cdc12256bd8c7e5062a97c6232a5d5aee155874ead6f5adc2b056b99fa615f47b756b790aa4a8ab5ad09522e95ace28e92a2a527462494956b1878e118ab57c36710295ab61b19344ad5718f41b49186ad5344ac8c356a786de461ab52c36722d6055a983c807260d4d168c3871f0bce4d12b51c6bd0e454c9e0788121264d5a863cb87bca50b0d8c942569f8c6a461ab4ec5b12ce95a66153834706c256768c18f66aaaf0f24a0c54f58d7a57a2a60c3471925434623790d0a45748ac3b84aaf90b62064a7a46418c821b14557480b901616da846c47521194af6231924787d60f3a289c40f0a8e144a917c6c90dd1479e2958495095e13942af8537257914b61d3852ca37b186c28f868f0d0a491c9304ab38a3e4514983871f100e) (q (ReplayFast.packedGroup 6 0x5c34e86e4987716bc60e4c0d8bf6181414d8bad18cd068616d8c05146e06846064c238c0a15bc2f9857304d605c405883b12df9068600b83171886005c18b8c370b5e433c51b85fb180a0d0c34e86ab0d4617cc2b8873d0dd219f43e183f509da49640d086b31845068600b86050bf649243018571164630ec86d82972e0a06848664c23862e563c60fc7d1070d307616d8a37180a303618b86050bf6492400b85f3186e3104a258bad04d60a7401d819f2e0930166028351146d30164bd8a37002e0dec61b831706aa267a5d6c5710aea2e7e10e81fa946f28dc6238bad173e06245e74bad802e30d430285f30ae215d41858c0d220a07ea51bc0170ade28dc5d691a316f623125d6ca37219e2eb44c58a3d068a5bb455c4bad869643f25d1c6330cb52e6e5cd8bad0b2a2e8a600d6890cf928de00b86ab05fd25ee2b8857504e607fc4bd837b1822079c6008a37188e0d1c601d0cf164528de2b8857504e607fc4bd837b1822079c00b8c37062e28dc60183591645300e2b8857504e607fc4bd837b182215bc0f38b172a9630024bdc6ab216e15c42ba827303fe25ec6088183178925ee13985712cee079c4bd94f69803055c0f389be96171b0431d836b2acd19ee611971918d1122624786c3259910b603f8081063d005e8678016871b1aac1ac8302802f307c00b8c052e2e1aa43558571071a263c5918489085a19ec03f808107ce2084257816f21c520866018bda8cf7005c2b78573076214c400b9717071a263c24494ab085b00fc2b7857309560fc421683b089132c9439e9451193d10b62fd86030be610b4b79867c871b5c5c2fd85f3071a19ec24486df0cf1122600b838d07e212aca06803f180a5c5c34e86ab0d4615c4244467b8ade15cc00b838d07e20ec4255940d007e3014b8b869d0d561a8c2b8842d09131cf464c84ed24b243146258b0a885b17ec2f98489239a1b7c33d438dae2e492c00b856f0ae60e341f383b10a6252aa1c6c73d085a300415282250cee0e3460f8017062a1aa42b7857310420c7c03f970e90433074355834306050e362b78c1f002e0c5430285f30ae60e341d8807f063e208460e438d8ae215bc58b8c1f062a180c30285f308821474951885f0e960e3460e8343107530762b8856f162e29ec302921b06ba0d7c8858156871b0c5451b834b071930062b78c1f002e5c5c2fd86050be615cc600867c885b3014b8b8c1d085a510ca554c0187de30041d856ef81a643daa55c6a9095d510e39e940d180a5c5c60f80170bf61aac2f98c810cfa0894a21807f21c605bc6015443807e21346014c818ade15cca214c03978a16545f6442d983e1cf400b97170bf618142b785f30ae610b40408225076219f4600c43104d510b6b8b873d281a005c01f86a90ade15cc9e58c010762300c21684ae980717ec2f9867d109a2f6a600cc1f180200dc6028c17008e5c5c64183e51806005c355807f07de0eac18f8c7d2cce0b6c64090e3171605c40b48b4317720354082540d802e3014b8b856f0ae215cc036805112fa0ec46258c0f0e7932160ce82a298975c8464f4c1f8d3a1aac00b8c4b07e21a8c2b884ed24b212ac60f90cf007e3014b8b8c9f18463264642859512fa5bdc5914c4b983e5c5c9254c1f84421b7c867943705f6071c00b839d180a5c5c2fd85f30ae21cf418e8c4b295653c44c78b2315025c041f783e70cfa307415989e903ce0d9460c8c110ab2503460f54f18c2e1ac4a7892a2a9571aa428e84ae989715bc11090cf286e0bec00b8c052e2e15c44b98b17163a5c04b7a83e7189631528f4c3df07ca31c2602c5710aea508a00bc6a92dde005a590cc6d0afa300200bc0172e2e17cc59085fb0cf6094c33c80eb044a1a748f4856f2e1604dc60291d6802f005cb8550fd91860d1c87e401796425c5c2fd85f30dbe005c1fa8678802f04dcb8f8b212e2e17ec2f985710aea15cc36f86790cf61c4c11280eb03f652ac00b871d006244dc4be972198461654642571fae2e327cb8ec6df2e155c062f9860528d617ec04182bb073e5c04134567791d625f40f388a09897312c6064b21a19e5c5c590873d193d2c862b78b21219e50dc17d857121b600f4b8b869d0d521aac351873d096614c42959479234e4964b8e8b1b164a2b745878afb0d6259dab8ec57128a231646118c85068e16544be96ed02ad51462b785712ae12c86590873d0a661aa436f84ac980b327c63c857d18092c8659085710aea08940fd97170c0615bc64f8c79180a308c2be924b162e29d40f3859513c23214a2884cb2321323ea298bec96435c5c34e85fb0c0a15bc2f98571193e31e46028c310afa25c458d8b170cae0a9c9258c8f13c204dc8f48b2121f2308c14e859508a23212b76c6050d565bb2b8dc35f120d503630286ab281a0deab8bd7170ae215d411481fb2e361814a9c571bae2e18142fd85710aea08a40fd971b2e3a19d414e818d0dba2fc2b8ed7170dba180c5f8819123215c6eb8b86dd0ae215d411481fb0d3a17ec30186050ade49dc8f48bf117024642b8cc27718615c5eb8d971702b25c6443e41598c0a1aac2ba8573113a26bc450835f137e05641a0571b8dba31a4b8bc6dd04521814b8b837aae33181411486dd2e2f5c5cb5f831eae2f04cc5f857159682107c6375713868a2ae2b88c34b068e2822b87d40b0761) (ReplayFast.packedGroup 6 0x2ffc174946d021100460f48c6f17ae00d43c88c231872049c0028b6500861d3c3ae897b0eee013435585750ae600f400882db05fe042407780f300622edc0488b4117465392008cc230e22309c0218c39024e00d42b7911328963054a228c76800b07a46378bd712f61ddc3c8804d184630e409380350ade30ec613800517fe00f48468bb701e6042416d82e72226512c6248c1518ee097c3898b410eba30ba002c97b0eee07a46378bd70f22308c61c8127006a0ba408480050022477261dcc2318721c445ff875103262eda5ebc0d116ca061c5eb497b83d231bc3cb897b14f7035c0688a7b184e2d9460a8c35843220b6145882c92f707a46378791184630e409380350d3a16740248c6d12f60fac1f686e892f700d40f48c6f0f22308c61c81270b3a010c5b2804918da5bec22f8c710ab231d23c8c3d107c20f543c88c7083d3308c35581e90f370d5417f41e997ae308c61c81270f3607a451d8c148f3725ec5db80f3184630e4093879b02121ddc3b08c27186a30bc5a04c35984e308c61c816b07063122617c08901a602823cdc97b176e308c61c8c2f024e00d434e86a90d561a8c2b782e905ce2ffc624803d0e22512c8d1911304be309c63b8c151682034c02394690ebe1d4c9cb879b18d231b24bdc97b17ad30be2b78571040208541088c77184e19d41fb85d498475c7463c497b8d5225ea60ec13324e5303620f80a4980b05b42594ba3ae2a05a46394a7b98de035c06a8c2716822f5c0b5825518924cd45ff497b82c612ca389c04704121d3a0f4c1e9061625ea0f4c1e917fe06dc103871306325a840e441e983d209cc1038047043e09545fd8b4105b60c643de8c790066039c15e86730cee31bc64680d50b3928de00680a0853702e43ce876883d30c5438881e906162e845c38bff05d2049ca2e8047053631e49d5856f0ae20f443cd867b18ed1e6e1e891e907b21e46b7d8c6c83d32e1c093820717fe06dc17481e90f361ee418c471385b62fec5ff82e9170d0a6e103871317fe06dc3c88bd70f360a6c0f4897b97420c1c0c48c5c8f231e443898bff036e4f145c347138e26309c069838317ae2d040b58c488e270c54388c6ab04a60bfc5fd467b844e19cc2ea429b840e0c2c0f441a1828e45620acc3671341005e4bd81a106ba17ec3028159002e012c02782a2802f068433d8a372e3625ec1ae81590e26433c00b85fb0c0a15c41af8a0915720d2c18b8c350e220a6c14f90db2e0a061c5e54a3783420d7430286ab223d25ee33d836503411c4e33d81a106ca1c4c0d0835d02b11c5e27686e88e27433c0d0835d0bf618142b88c0d21b60a6c159873d18391c462b78aad219e2ae435886170ae2055c15282b3156e16c4319865b229e5b2a33dc713219e19ec3888a37135d1c4e33d8711184626ba33dc57114f615bc53a81a1002e19ec38987170b6229fc4bd873b150125ee00b81a10e261c5c34e86e909ca15bc53a85710bf60d743028711135e0a6c86d897b06863d9c42e87490be629ec2d88a7f0cfa11bc60285648e2f31041c08c2e8e2706841ae85fb0c0a2eb414d8711135d19ee0d0835d0ae215d438981ff0cf626ba389c01703420d7434e85fb0c0a0a6c5d686e48e23239c47581a106ba1814355887d29ee0d020d0c5f30e2e1c4c5f88c59034205bc38841a18ade068453a8a810e262e8c38b8c430b5e3d9c42d881b2abe071c62c8bf10c0a17cc9cd47138e2e068447388eb0be60d0c3898c3b15012e8e0d08c4b0ade068453a82a52b391c5e2b881a114f615bc53a8c470b5e1c5c1a190cf1502185c7b3885b1032319c1528673174629fa633c6050be615bc0d08a75219e2a0462385af0e2e0d0c7b3885b1036557c0e3826b0d62185c2bf839d0d525c3238bcc4703421c5c62585af0ae229ec2b78a750d6247fc0e3897b054a19cc53f863326a91c5e0d085f30a3a1c5c6028a80988f15c40d08a7b0ade29d462385b114fe1cec5408c99180a068447388eb2dda0684540856f14ea185c358870510be1d2c42e87490d3a005c2b88a7b0dd213942d88a7f149a0d1c6334c99834215c453d856f14ea311c2d88a7f0e762a0434e80170dd213941a18f6710ba217c3a4874b180a319a634c45124ad301647388eb1809319e2fd85f30aca43441c44c478342311c625d0cf1501311e0d0856f14ea311c1a18f6710b6206caaf81c70ade29d400b86ab287e43844fc4c478342239c4758c5518770d1cb768a4c980b147429090c514d925ee30285f304d1068660281a112f6308e1598c1d802e1a742b7857122b61b9251dc5710aea08640fd4a3785661cf24bdca370342433c4bd856f0e7a28ec1298c0d802e51ca51dc2a506860acc4f089e9133e0c5c90d41a1946e005c2fd86a90c0a1aac2ba8573180a49240d08c47147630346118c1d0539308e2b890db175a2fb40c49704947728dc60281a10d56005c6238c3b0b5e005c34e85fb0c0a17cc2b8963514761ba433e83f51846436c6434c47ad82230a61dc0170d560c0430285fb24921aa435585710aea15cc86d829d05363076061819f03324ce20d0d0cf146e068460e8351157130768678c3b1886307439e869d1876005c60281a10dd217ec2f9867d07ea1acc1608605146e0d0c2b78573062e30dc6238f6710b21ebc9a99435038e30e489c83b0988f15bc1b98aac9887))))) (q (q (q (ReplayFast.packedGroup 6 0x180c0bd897b08cd135630186a90a3110e60028b3b0db61352005cb3b017200143548b5908720fcc33d86dd001632045b584ae8cf715bc2b8867a8017001459d80b916b22ddc5e5812717ba00d42b7857308720fcc1d884171792035c10886db17c21e441f08b3116ca2f0ca2582db170e2f14023874f0eba1dcc051800b02112e1e5e58bc929760a5c1c08bd296cb18142f981c704d510e621c897b1902012c01f81a102e9202e1b1815688732fb45ee83e316ee202c59880d516ca10e4093812917965a4c5f0443988722f0c61a8bc5008e2fb41078037007e1d3c3b98b8726ea2ec25c3cc35178a012c2ba8573012e42340188b9501de4eec186819917a52d964058439105b18142f9826a90172ddc405812702522f2c36f8be09017012c2b98575007e023c01880ef16ee2f745f684391786083c40580d7179230d45e281b726fa2ddc5e182ed04b22f3a405cbed08722f0c1078bdd07c6202c02585730aea00fc047803101de1d545bb480b8d5215bc2b98049008a2f6c5ca83e72df65c3a21ccbed0096180c2f98ba308722f2c10a882d16ee1c445b28035024e110406c8b8717c20fc45ee8bc901ae48ec5f683e3007e15c427684f5224a020c5ed8217009220844054b878d3a1394374482d88721a7425586e888732fb45d18bdd07c615bc2b98221286e0b6c17d8b77006a2edc5f08129170e20b421c825507622f241f3946f01ae084c5ed8049020920b601a83e30c0a17cc598826d01aa4dfc389882d17892e1e3018b86976f012c01f86030ade17cc2b983f1095604dc1d8951308812e8e025803f0d520fbc64080df174608840418137095d2e8e5e5821508a22f6c1ec80490ade15cc1f783b1082e25ec5988b770e22049cb778bc8967702e459d8bf096d725ec1f78bad16622f24069856f0ae60ec420b86e116ee2f2c09380a50ebe1dd408682db289650ca5a4c5750ae6012c0478ba29677001401f869d0c061aa430285f30ae22cec1f884ab1f6e2d245b580e912f613b437291250a320ab4a1c4ba380622e3635486ab030e06040814b8b80961aa435581a1030e040a5b5c6030bf615c45b54b498bf6180c2b88b4916d713b4892846716cf063c2314b4989562d941f88bad12f618142b785f30ae211fca2485d4967700149258b3b1d0e2dc259dc69d0dcd13561f986a90ade15cc99883b0855b15c4025804f16ce2db45b58b5d0b2a0ab20f5c12126d102e6002856f0ae602e40f58bdb07ce0ec420b84d512f64d8459844d58ade15cc1f383b10ae2449405985fb0c062f7423484cb09aa2f845ca8b3b0872156c5f24b3b882e2cc4a72875f29922dda0f5c0050ade15cc0f583ef12f60ec420b8b3b26c22d0a59dc3ef12f63204059803f16762d06028869d0d521aac35184af2df6495a59dc051034305140d041eb800a07ac0b680b116c907ae05987a1171607ac068856f0ae62d0c0438b4107622d941f88c7f0252058c5dc931b26e929ee3b080a08f4317ec30186a90ade15cc1f384690762132c99841eb816617ec30186a90ade15c42b98c7d07ce449423483b10996135420b8ba5171a502c9c18b450eee1d84a7240b9800a29ec5db80b9174615bc2b983ef0762105c9b0897b00862d341ec8b491672033c10981eb02fe25ec5968b2b0edb0484b4241eb819e0fbc4bd803f165e07ac59693410ed21dd461141eb965e022c10980cf07b203a402180b3009a47ac096925101de2cac3aa8127167643e41108b37166a09e40db80b703d61e843b64b4992f60fbc059803f17fe2cbc0458b4900b202d43b4877518462cb4026884d1676049c5954b4992f632045a48bd704e65c0c59b827f167e0624597808b165a30540c88b4a982b13e4260936297ff0ecc2fd8603030a11b25ebc97b016600fc597808b01761da43ba8c23165a013492880ef020e2caa05cc3f3017203340678bff12f62eb459c40b98ade15cc1f983b1082e2f5c3af876929ca2ffc4bd8bad167202e4139827929762cda5ebc56f0ae60fcc1d8841726c22f5c4bd8c150ce22d42611d383165530563ba856f07e615c42ea927704462cec59a950916552ffe2b7857307e60ec45ebcb450872180c94a4bad8ade15c45d6412b87ae04aa5dbc56f0ae62f741f7897b07622cc420b9360975b19d48ec4ba38c060ecc2fd80b308cd2e862b7857307e614c41d84b418a622d025c3d29516cb1aa42b7857322be0ec25a0c6030ade17cc2b98441239e0ec2593c6530ba929ee30183b30bf602cc237846694e3185c358916c92f715bc2b983ef2dfd1f0635886172ba91e46354856f0ae60fccb87441987d65bea002c005170d0ab64ab852112f109ee186887884eb012c97141e98cee4eb2048c5710ae656ea008c75d28d100160028c23187208441068c270e222ffa002c1e918de308c61c8127000a2e840788091168209d4084877700221e5c53d4275984630e417482e717fe097c6244091800a2e84078804503d231bc6118c39024e00d459385fb0ade17cc06a801102120b6c17482e717fe1c44889944b184e305463b8c8d0cfa433c185865721ee29c41568a7d083209ec13a87c0802303c40228c6f184630e409380350ae215cc3b887770efa16741e88c8d07aa31b41e784b7022a0c2c5d68c14800b07a46378c231872049c01a879112f61ddc5eb800516ca010c3a790dd0022) (ReplayFast.packedGroup 6 0x4694432916124c210fc46644c591a200ec01f83b3098a10fc3fa88cd22c24982491c7850a3a4a8c29988e2915f201c43596ae8f0b18ac35e803f28f21bc4594896110ca21ac3a488af0f0a00fc4ae803f28f225148b09267124614c48b09267124600ec01f84b5087a13942378562915f159c01f86b125463d9c28e8521068612cc24686ad092a1e4cafc82c1115d2586315803f28f22584594c53d0f861254294953f2d6625124b8c6b124b52586b57862a8f8714f429d89308c5b00fca3c8853212a18ac31688d10f86135c46e462d90a6430484a862b0d7a25841b696cd05924fb48a083430bae1f0c316935b12fd258631586bd007e51e442990950f860d9c38f914329ba24f429f895892a70ff4291927c929b1a3c417492b807a00fc30e85908a53125401f85288c5700fc84f862a8a5f00ec01f852e8c5726144b0803b007e239c4a9892b129a262c297c52f0c561014221494d930a00f485c8971007e51e44a686c3091e1bcc29086b12c465a041609229120d254e4c28961130a254c3c2898a92a7261401f9479129a499c403885d0a3e186c98784cd12a6241a575c56723e528ee3e189688a5314a425949858d8a57623a6c74d24cd25ae30786170c26573c4b44953868656c249fc6130e1524e623a801e923f3b741768f0c91bf1ab4259489f8d3e12ca44ac03f213d213e317826a904b235c31288e28fc7021c066876726c91e8649a853f12a51e660b0953b0e791e161ad862d846a18b4a3545c9809e012c30585ff0545168e30e85c92bf90a163c28cc7050a011c72b889f0c5e188c31487a11d3a1f8c1f487991d1a168c48f47e3850a18a431780431a76227cb308e810fc6114474647e3913e011c72b82850c4618a43d08e9d0c5e1e1466385a3083a247a3c2c285008634ec0238e57113e1144746862f04c6188c3148e530f423a742d1878512d51e8610e83ed0b3e17523ccc3e907ce3a3420e8e808f0b15f4740829587ce5982142c0431a76011c72b889f17562ea414a845b037e0a140fb45a38f0a195c7324285913e011c72b87990b3e3a745d580431a760a541e685a31752116c116846108a23a3410c8e650cfa195c44a893f11be1b0c1428985290e063472642858086011c1b8863d050a44643914799913e011c72b82951756010c69d8ba92cf6116a14ac0431a76011c72b889f17562ea414a845a8f0b194c0238e57008634ec145821922c515e69e2936d0ea10e3688b92f703ed09d606894e0822f0ba47034109800a0e743548117021230145ca4109822e00141ce86a90212059c2594109822e0164002839d0d521aac0818275071a2ddc5ac80f101a2033c5ee8bc904aa2bcc51d8bc3191e2f143c88171179e0bb4084936d03990e363548117000a0e746024275807615d42b98274834330841858c40822f2cbc2bc80d3019a035406586ab03422f745b48c2b026a012c1c683eb022e08948e6803d21c60d5418f41178d3a1aac1c686a30ae20fac92c84b70af203540d080d3185603345b48c3518322e9461e830b01aa2f740668b6900b21a740c68181022e317c9378bbb0efe005c07a80890f160d8c0a0438d8af2033406a81a116d22f742fd860316cd068600281a10af2034c0668b5f08a230a41c88b9d00ba115461684c1076a1f8c3b9938316f906862bc80cd01961e141c6845115e62db4028809116ae1e845b08a3b16ba0c2c3cc869d0d521aac35181a124ad1e66002856f007a1e6446b47a1896e04d402c822516aa476c9b4438d94760e343d04821800a0e742be8bf528760c2c5cc47a195e61a743728005073a180c2f986770dda52221c6c22507ea1e8433b838c8f4317ec3018605057a2e04b3c438d871a2dc23ccc57d16b50e3609a82250be6012c8e68825063e0e3438e47858af2034c0668b59179211542288af3186a20845f68bdb00962e541fa80cb000a0e7434e86a90ade15c45f484e309822bac49c9453239a1c422bcc57916862cc43c284cb031e2ca40688b45289e02423c2c579168601445968b310196001434e85fb0c061aa42b885750f4212dc26e8b2b10a21e143cc8b3b165211a40678b3915e62d3459e949d109e00f459b937716692cf6002839d0c0617cc0d78b510cee058c221948896770144598869d0bf6181435585750ae606340c08b8d018a032459f83410e6600c490e80168f432d2c34e86ab0d4615c40489259168a0fac2ac8b468af32cb459580f10af2130400283910f412cbe002839d2e1515e65988b4b0af2063c5944579800a2cb41ce86a90af212cc59880cf16722cac02c816f167a4da416d82ed17f62cd22bcc0d1168a033c59c8af3169a2cc459580f1000a0e4402c805d073a1aa425f84b30a3a058c597808b27064ed43b887770f121f740a183a10af2430a3d0c05900ba1e82590c005073a2c842ca8bf495e70fdc5d647a18f42044a4bdc39107691e863c187db07691e46002839d2df919ee98c94c48a330f642ce44d58c0a17cc5fb9709286d10e65799464855b08a484940b98092011c60b400b8346118a002c005001602e4025803f0c0a15d42b9818116922e2c91c8030817310e400580b9000a17ec30182ad19021e8423342ad89aa00fc156805107ce1e840d0897b16810ab628c90cf0559146601f869d0bf6180c35486ab0d46068428c816b24ae062c23645198bf6)) (q (ReplayFast.packedGroup 6 0x99c13681bb03c101c600d8083239a4e9a037c61d0b8e1632031c01b009a47f201fc01b0a620bfc9e786ad234100f601c841d07b6018a01dc5f10c0209ba00dc01b0e3a13140378073057a00f401d401b887e00ec038806f007e01cc03a92b50036475a01ec3552b0d006e00d803d087e241c262889d2a96239a01ec81d0075006e2e6843f131600ec01f92b500361c744bf401b8b9a131444c82a70ca613140378073057a17344b68611003616bc2e688e3098a226421f898b2aee20d4856803d0dba280a01ec5cd098a226401d803d060a481cb60401b8b9a238c03984c5003607dc44c843f1316562c4bb85b103ce3e2240fcaaf27251ffe35983492c611fd635996248077207c21f87ff130613143fa806f00e60af421f84c5113a17344c5939310a64304a428907007600f443d481f90e2207c2e684c510ea0a9c44c48758aa621c432687f50c26518c1ae86c5230221d243dc35104cd21c640f82a50ffe00ec01e887b04ce21c43fa87ff0b9a25fc35984c5112600ec01e92fb2a5a183c30d851d04d6587c48e487b8ffe1314449836511b921c61a888fe903f1fd43ff85cd098a01c40378073057a207c44c897f063e238c18b83651f720ddca9a8902903f1fd41a5881f2726217c3a58871071121d632684c50aa645e443a92fb118d21c6362835d24dd207e36287f50ffe1314449881f27be500447f481f8ffe1fd418b88dc8feb1314438843f1186228c039801b03ee19343ff88bb054e173445f86c52802229c1a396990fea22ccaba88b68fff10fc3ff871d11851ffe01f896f087e1314038806f003601cc03a81f7063e32843ff871d11ce3d948eb471d8b9a1c723ffc4c50b9a10fc44e871d8e72188c38e47f5845e5b1a08bc1171fd20bb46fe45cd898a01bc039835b2b0e429415e443f898a01bc039887b057a1ffc2e6887b098a01bc01e8073087e0af44428f6e887f10fc43d897f054e207a2e6c43f10f625fc40f82a7110a10fc43d897f103e1314037803d007e01cc15e83691be2173445f82ed05d20e143fa87d312da206430896b90c491736262806f00e621ec15e881f087e25fc2e68719103a0dea442c87b0e321cf2440c2c326b921ee43d843f214a561c31182a50e3a51ac3398677110208e44814881a14a207c31e843f098a006c01e807306de220445f830503ee238c18a8ca10d7a559c4bb4881903e08bc1b7863d087e0b0c1a2948526ba1f1c35b86b90f52487c4bb487b903e18f421f834306b621ec11793f311c521ee21f9208903f131421f90cf11311ffe1ad9586822f0b9408b47c3868e134e1b78934887f13143e1843f10a64254269888122ea2332269c53109a510fe3e184d30a3a10fcb1292a30d6614c401f8915256a22aa3e1c43f0c6a134c28e87c309ae131401f9479110a45d446847c388ea184c434886510321d1432e870b054a0d0cac344d38ffe00fc25a84e5087e51e425984950f86207c26989391261207e435874925b91ffe21f8613007e1ffca3c84b3121a1ab424a84d712222194a0385210e8a1acc38588ab068657e23ffc03f00761e162029386887f13143c288930c7a10fc01f9479127a254c44a89588f0b00f440f87ff103e00fc95a8623087e186c26288890f0a21ec47b863d06d21ac494586bd118d1e1621f861b098a48741aa803f256a1314a358785045a3e4444648898dfe00f401f83432bf20c1435696f0903f10fc30d881f1112223ca60862311b20d0ca3582390696229a46cc88f111210fc30d870710a62364478488f8d621acc47d4889903e10fc30d84c510e21acc495888d06963d9c8b68853111e4254860857111da5b2443d917f25fa2222476c4c5007e1aeca3c8884903f0d8c31184c506d2207c43d45918d7614f4a02443f898a16444918623087e220445583691256245430b84c5110218f401d803d25f623b411c826b06960a948e888cc887f00ec01f843e928b18fcb7149238b2200f401f891d117642e431789690c2e251449186bb28f224f24a2c4c506d2224a491c6b3098a224c31e92fb251623fc1a1823928d51646262803d007e248c3118591128a220448a83690d62185c4ae8343069a324c476495da44e1e141a388ec928b00f401f86230dfe00ec1aa95872b12577c38e4935845e3e42491c4c500de01cc48e82bd007a42e44b486b112d61314449803b04ce437c1a18f9f11fd23ee49588b291e34254262921d22d618f4afa86bb11e208bc1a391ae91e323ec8d988f091b3188c40f48d783ce5b72457c2c115d5209641787a1a25658923c2c03d2b0e0c1415283152435196e35e83472bd118ae237965a8c4b18d432d452f8e1e1cf2294c6c70b7e48d2262c62b00e201bc01f807300ea1314a3c88250f0a1894294893523be1e842978915091e18ac4579260904b00fca3c862b007a235c41288d10b1e42e44b785af119a23744b5863509ae21a440c93da8f0b13143c2803d007e2364959896c91b318ac038806f007e01cc03a86130fea55b44328745272622cc40e88f7099a1474259849511a714848ef47f5807e00f49594785807a00fc9598a3a8edb01143b6462d8d8e16fc37144c58c5a18ac01f94790f0a234435d853d124612d425984e5091a125446984c511ba135c432916124c2233429788e30d621a0a262c62b11a214f435d803b007e191426296e311b2) (q (ReplayFast.packedGroup 6 0x30a62d78fa9282e2722612c48d0a5614cc24985310d3e129438285a11596147456186bb252620cc56d863524fa17741fd873d184a1b8c4e485af0ca21964312846f054a5a5c11a91092c99309656d873d252255da382c53d0a762b9a2d0c52b0a66123434f8493094a16846129261100e21ac3828c2922fa135c5304c2986ce29f2612cae7161a1aec30a8475105e21a440c965b0b5e301639e86e28b4314ac299848d0926480c2548a3b100e5904573896f16061864405886710ca31ac2d085330a5612a44b78b0309262b9c35d848d14d61e4c513895f094a1a7c6028367184a1ba418a8c291942078c18782c902a22a8a614c52b0a6629ac1b3849315ce1aec2468793144e257c24c86a90d5a1a94584909d045a188c1aa8b37184f07541814c258a5614cc254896f1606124c57386bb091a29ac3c98a270d5a1b743cd4c058a6614ac254896f1606124c57386bb091a29ac3c98a2712be129434f86e70dc60c74864843a8b4314ac299848d0d5a28ec403964107f61aa435285a116123014a0b89d8980b29ac0f3803d2d162a8a2d0c4a50d3e1a944a285bf19421ba410d8623180a168251dc4930a6621ac405886b2d5e2982405c6bb0e3e1c6c8d2835d0c621ab42998a3b247a4bb44054a3b86ba1a7c35685332b52478c51d92e698470524ab595f51399305e60b8c1912d2051c054817a9833593c2574c17968a570c0414c0786c645048579316980b08d4b314c01844a08841334bff85fa0b440fb4bf781e2519a5fac0cd28d12fb601980d30b392fa606a94c497cb0d9c84b96ae97c30cfc9db86ab05ae2cda466c34911992f6e39a919897af17942f09610979f03d40a14bc582b614ec9474bbb8a76056c38f9187100e4c3214dc20505352ede559954c976306a49a781a68fab0dbc990415b8a7621ac38f853b10d6461c5e2853b10d62ec4b4f87191776056c3ea86c70c6256a435d86bd176d2f1629d886b2d3e2eec0ad863d0d7a26aa5ddc86b10ba14ec290930482b72f140ad886b0a761c7c40a86bb17752f160ad853b10d62ec440a8a7882b71c140ad4bc38d2e0ca2382c5330a3a14ec435969f10ba2f0c5e28bcf0e3e461c34285d70e0a2eec53e4bcf8a7621ac9884bc58a7621ac40a4bc38a7621ac40a853b10d6461c28e886b10ba14ec2eb8bc326061c7a5e1c53b10d62ec453c4bbba36629825dcc5bf2d292ede2718a5e976318e4b694bad87fa5b5c2919402975708bc1a38637054e184c96887c710b659bc5d4c68b2d951d9ea5c80870ecd2e9611d80a9028e48e25d1c2270432481242bc3891ed2215a5cec3f709151d06023874111e10d361a682cf25e92e6630982a723061c2a5c6c6f32d052e2e058958925292e1e309932909ad2dfe2e3867896db4fdc3714b6b8bba14025b4c63923252d9e2e3882296cb088418f4b61868e0d8c8a08865215a1d145aec7090d1642a25adc36722d52d66b21951096af4b2c05a4b5586960d1c4fd4b4d81ea05025a5c30b2b412d266228c2e968f4cd417687970eee23fa00dc01b1d3d10ee00d843a882b006c20a4b45803654aa5a1c01b226d2d0600d9088848b006c12246418036190259ec01b27dd2cee00d91c49673006c9b34b3780364baa59ac01b22b9127e00d849e965b006cacc45178036145a595c01b23d52ca600d94f89627006ca7f4ab380364732558c01b21a52abe00d9438952b006c9e64a3b80364a724f4c01b2535262e00d8b129307006c99e497f803646824bdc01b24a925de00d8c2492db006c603484d803621324b5c01b22e1101e00d840692d3006c8bd45db8036176a4b0c01b21f1257600d90ea8063006c01840838036020a4acc6f9222124f600d86a705ae0b5411c92ea9273006c94e86ad25360ce409d835d25a51e4e2b386b505821e4a49ac01b069a5bb416786fd02a24ae4a5a84ae92635aa4b65492b80360fd48dd492382460442459c8b327ad1ffe16187fe82570124095432f8d760cba48ec53b1561245629d8ab291db1ac447644e38a9e138a488c6fd255909d60218274921b185c9ad42ef8d660bba483c4052899240e1b5961a91ff04849dc48fb81e6519a47bc3d312f5031e20880c691e3080ca7145c18c7e170224ec49d2c410a16022828491db1bbcb1145e98de617a2473c6b32a59238e1b28f8e91bb0d9cab048d987ee54623d1c04f16fd1d1e10487a28d0714ec341403d8d7a1d1a007c01b07f2089c6034009883a00243af80a30006003c01e48d1824203c4260889d28ad23363a290ad05864f242ef832682a3006caa8834d02a242cc0ea917a918f552492748c38d7654a245fc051009a1b24276914a917717c42fb846689bf1b2426f48b78ab63d2a459d0db0b7e50c2455c1b70af1229e4538d1707ae344a453c3d507c23452451c01b152922763b587db016a003c1da489981e251f244ac6110c2629ca449c20b04ee538a447c39107a60e82446c3912961222624986c923d92216064865106e649e2271c01b0ca21b3c1e685ad2cf25b440fa917124a6046c271487b8da603fa0f4c3f503d121d601a8033195d21c6867873c903b433c4f445098d92142238ec62304da099c30081c71801173679a83811e3d02b6317823b015a09aa262c037263910fe16983028483049408940c78482031c04e41bb8f9246e4403885f0a0e01d62ee870a80e7) (ReplayFast.packedGroup 6 0x23b606493c290ab11d455b47f78d7a0c3a3e6c0f301e238ca16cc02d005e0b623d0ca4d05822822380c3fd2ca91a262ee86890e021402386c15b100e5902382c6b3069253d20e5c1cb26da4e0a195c22f06de0caa348c651160d10561618345064d104e20984148d07149417945e18ac2215438545078a46141a2c8c39d00090b1e16384ae80ef01dc18f415585ae055419d456b925e11d44c344d7a832169c14a921887bb0f740fb44c7874a13cc25843dd8436087437242f386ce1af41a382c911ba549c42984cc85c301fc95d42c5844608a418041ab890a0adc06088bb0cfd005600a84d70a660b141ee853115be499c4018805103206ac2959203094a12a434f848d05c20bcc95a8a3c85e70bcc54042e1802a135c29982c507ba14c456f926710060b8455c81ab0a56480c2468b1d098e30ac51e44c78a660b141ee898f0b210f7626b82e1002a06ac16284a9091a14c428e856b0a7217641a38151098e0f722ecca8f155a1686358924c898f1ab428e8531058a005426b83550606054449784c68b231ab41aa856d898e0c0a2b5c539256a0f74b88815087bb2a3c5aa8a150d660b0c1ee4507868e054226bc2e1002a06ac162852b0a6612a4246851d16222a9426b8a2914da0b24476967089af123435985d914d9131e0ea8ba512d10f762f487088743185423a967485e70b045758b1d124225bc5918b250e7a11d4319861516d90b86356968a82a3186c9f09266802b0b142498a630a560b142498ae90a622b141fe89511296253c2998afd0356480c25284a9091a14741798a1f02a2216442991890a0e04ec1638a9b05c215b4164813d027e210c2b3856b0e7e00543bb87cd02162e145c783dd07410b8635882e082a3186c2498951099a054454d42f387fa186c2498951091a1acc16082f315ee4b5c40188590a0e1c3409d8343069227a454d42f3858223b457882dd8b7a50920d5c2c5092614c4299852b05e62b145748afd237a0bcc24982c5091a1ab424c82dd0a622b142958ae90a662bf453183fd0c361a1428e8537098e274c06484d715360d24386885310be46243a58507027606ac1ae92f2835706ac0d781b10239135e1b992ec898f0bcc24982c50d5a0b742988ac50a662bf4531861b0a3a131cb458a9a898f0dac3ff42f38d860b142998a81058a14c429586c314da14e48de8a5885bb0b1424985330a560bcc16e8ae90d8629b2179cafd0d862a0216ec53109260b1416e8ac50d86296216ec685058a14ac2999203094a12a4249848d0a3a496c8de8bad10b2214c29c813b143e25441638a9b21820b74170d2b515e10b7635683470d221a1434f848d14c64b5c9128af713a60d5418182dd038e1cf494891fe85bb1aa435286430c46505c15985bf128a111c33e42c5892614c429582c50b420b7417086bb14161c1450b42e185ba0b142d084a909261ab4298852b0a3a0b8450b8a0d0a7a186c1798a210d624a8c974885306ba425438d863d132e4bb44f7890d13fd0bce29e896f144a135c23a932c85c3123424984a9058a168416e853b0d061ac4179909905c2286c4b78a1885e7123428e929310a612a429888ad141e25bc50886130e160d0c49c8b5485c3123428e82c50a764a4c42986830d6212a42d082dd0d5a186c4a99099228a1c2c31e871f06860d741708a2d2a8e507a170c96f13364bb450291c113e90b76162852b0a66480c25284a909261a7c356848d0a620b7417086b90d760bcc29d91bd157e248455e42f395c6248457042e18d66147434182e10a7a0b8c179925b10b2214c84a871b0bc2210c1608a6912de2992179cac712de2b22171c7a109ad0b86359868315762b8492d896f10a62b948c4909522860b8c1b682e114b50b76162851d0b4214ac2999203094a12a4249869f0d5a123429882dd0d7a1aec52d92a310a64624170d641149d0b7628e92a310a6425442c87f70aee1acc34188ed05820b0c16e86e9062a0b8c29e91a505c21c6c3188a670b4a169c1d99113098e48341a58e031c0e15f46ec42e18a3a4a8c42990950a7a469430b86b311da0b0434188590fee1ebc1a1816f05c20bcc2c8863114ce16941d9920d098d0b8e6118a9085c30b8c6e9857d1b910b7628e88ed2546216c40d88590c2e1acc2d791ff05c20b8c16e892502de375436e8dc2924b382436e8df285c30b84575492192de16f4602480b8c722d822d0c2c509261234298852b0a3a168434286bd0d76293c92788532312590452d47058a7646f22d0c2c50b42124c356852b06aa4bd43828853212a202c29e91e51846212e52d890d1521202e38f96af06ba0d8c94f8a428e0b1ab41aa92f50a6214ac28e92a312aa2b1c0a8861b099a2a722d0c6ad091a14c428e853b0d061ac41aa92f50e0a21948a2880122c204ec28085e50b411c1629d8bbb2d5e0d741b1929f1489168697a90b716c22a1a162c5330a6214ac249869f094a1c142d08acb158614746128a3b100e212c09d884908061004405886718d612a44b78ad10d76249c24c86a90d4a30a43748315058a284c52b8367058e2a34164830f03c6188caac8b37047625a2163c34f13d10b162988533124224942959203091a2bac16282c3058e5a32614c5330a6214ac24987050b422b2c561851d184a28ec403884907f6202c43491b50d521a942df8ad71852295a615c2c315d5)))) (q (q (ReplayFast.packedGroup 6 0x2e9c2578b4f26f630bc3b18ea9177e3b6436882f8969f05bc257879102c205ac1ac82db169e333c6908d270da21cf417c872919ce349487a8bb389f2050a5d3c04f0d5a0c040dc93d7018e25a25c9c653197236ec71280d31c561d6c71487290e791d6e07a875a8133252c3ce804f05fe4f3c18286a10d5a0b4488a821721b64f5c2d28b8901320a5c5c993830eee1d8415583831a06532c6c14b938706381a04cc2a501322cce5c993830eee1d841c08b32971305b460c8b8897270e0470a409982c60264259839500612cce6868c2f1d91252e3ce82db12962ccc093810d0eee1d845c9816b02c22e9a5d7ccc9185e38da5d3c189031a332471b8bf51a792e4e1e283831ce52e263fd84ae966706246d7494b8f3a0b6c4a58127021a1dc43b282a705560e041c18e7d2026061c0b08d8928ee3b224a5cdaf06aa0f16096804f279e0c1408e821721b64f5c0d993eb078a020a3cec2db12961e746fe8f9327061dc43b28b331fe6060c0c68eb72a0e35ea3cec94b054a323416d81230f3a4e0c3bc87bf05560e0c5c4831986160c625c4cf9b02d605846758eab01122a7a3cec94b02460a946468ddf06160a9c15583831c0e05ac0b08cb91b760224050879d0ebd2cce18695a09297252c6fe8daf0702062470a494b85b62e244a58b3297130b6c1c08127021a1dc43b28b891cb22e4c73e4b8983122e225cbd38502152e4e0c1818d1c6e541c69e4b899f4a061c0bf8d892a0e3b22599cff3031239b24a5c37f05563fa40b5816119f63adc37bd46901e61d7c3ba810a8b83374c3b68e4e89b311ac3af43bd89b20ef45f986fb0df21a9c5ef8beb17c6155c5f386f70b820354599816702e21b7c5d98b7917a20bfc5e688fb05ce1dc43be8939096e133c4288b969273252c49c46f78dbe2f340938b788b832f7c30486070bfa17d437b85c1172e04c436d84690956064c05f8b7922062f645d98b43001203cc599875502e2011c8828bc68b831bdc5ef8b8907b617025c4c76d16f12a06428932527051bde36d86df17de08545e645c189562f6226cc6070bfa118a1dec6a50c0e17f42e083bd09620f9c23143bd89b21bdc37c873d0bfa0ef42e08a810bea19f42df86a50c0e12c4892846295031be434d86070bfa1bdc39e86730dd2213402584688b83136430385fd08c65b9402881350df21bdc39e8c4f183513665408ba70c0e17f464e8559192a118c23496e5026a12ac02880db0302061c5c98c7b1712020c5e08baf040201140908c9902da2d4a1ded2a5077a05bc62984ed18a10ef6654817f19522ef4352869b2db630fc1de84d906861be430485fd0bea1bdc39e867d0ba6522c13643bd86862ef4352869b2db61be435386090c0e1bdc073873d0876313c0c3811b010213bc86585c10dd20ef493990e321b6556412a809d0061313e07382b90105136637c85fd0bea1bdc26c867d0e7930fe5408ba7177a1a9434d96db02da06cc61f808309b213bc37144d98d4a1a6c1fc83ed09b130fe1a186090bea4e641a186090bea09b260dc6f90bfa17d437b873d0db619f25d3cba719352ef6352869b025a04d426e4ba78aae3272540cc9f03022ef40c3818d18c2322c37d86f90c0e1bdc8c88d11174e0c8c627835f150229b4290816f19112e9e6458d11174e1bec37c86a50dfa29345c2830d061258fc60d92c5187d344637d86fd0a7634445218371136934461b6836f134d331e552835f14d932a634d9086993f181c2fe846899330f6ca6c4be397d615645f1476faa861dbc47b474381aa1d0c649c7652971323e02380431a9132366468c8f042608147c94c8f991a3e0c1048fbe991b081c10a82111f1131fe7ca82051f8131f610482151dd931e677b82071e391dee3bd888e98ef04c45a1446b842a56d21ddc4bd28fa11ac1dd4c75851608640fb4c738112021c6a0429b84fa0c3414d4c7187aa234254fca9f014131be09387548e5b33e43f18d7488371cb46378d2308363442637c41d083e414a636c079063d1cb68288d1d084241c2395c72b03221cb2415c6f5045e18dc41595d098d30e9c0184c6787de122a3c9c53b2d5e1af43c988648c831ce43204c5fa52e06748e14c5d8d6646c262cc13301d2228a624c56f24bd311e96d91748d271bcc23a83fd0cba20d48b08693213528de35d853d0e3d006e025801a839f23fc3bb87610f2e07440e7805b146d310e1f793ac987b180c2fd846688b7092412d845a853f550c3b783b68133025c04c829e987704c410d8b4303f6445ca9185a4987300d4a304c35809e070461181f70562170c041428d83720a3402783f30b1258ec20394a0985b04849ba87710eca0f8406a8c290ab24024808934108be35fa614c4bd01e213aa5ffc6ef2c01230e16183450d66230a42bc361068a215a10ed3d7043a2ffa612c64b2ae92afe3288abe984707040fd42d9a4b20b641e74c05824e36825d6c2c3059227e252ec6bd0d721aec52e4b8f93da0b244fd4b85953614e45524b6d81ba020a59bc0d3019e33740c78ca896472c8c65b80d31bcd2c8e06a80d719612c1e65780d51b99218616486bd10c24b1a574c04f043a020a55fc0c924e12aee32e914d228528ee2d7850893d317dc2f8804b00a211b24a7d479052a22224a5c53b0a7a285a49cca290a72287a41fc6c3107d2496364908692433acc76986571db1) (ReplayFast.packedGroup 6 0x264257849909260c7408e8dcd1c8e44347a380f10eda30a427580cf1e7e12ec6a9845f1e95154602980990ca6318429985310e7a1be4644804d18f6025624986cd09620e740028959294e1544ae58395052a2c4c2c68095011e17c42344c8997ea443415485c098f714cc639c12f023a0b4c00c839d000a2d5a630c0531e9a3d542ad8f5a98a70aac3b64c39809e30fa5fac0d71e992f8e08688ff02523a525ecc31b01052d5e39e86d30df248ca2b6cce301a610ba08ac0f10229014e1aa8052885f3b9c7278ce30416542c3b64399873212ca0f5c12f01f1014e329842f0a62014c07483c509161ab4036856c80bb367c6178cac80a710bc329853101322f640b9805307ea12ac24580cb01be1b7c02e8dd509c2084c7288bc71e7901760ca8f351ab2339413e87e280a72f6421786530a620b6c029805d16ae2f742588c670196037c43a8dd518a607aa5eec69f225200525abc05317b205cc329842f0a620b8416d8c1b002a12c463380cb01be37547b1821324d23d5c672812907ca30e202ec05317b20b6c22a805d10ea37542708bdd18a513867278d5719c6033c628405d832e05ca029cbd902e610bc329853105c214cc16d8be30e7a306c270819910ea2d5c0f5821318a601740298bf498a7084c6298d551a6a0f943b64c538426010c5fa83e519be3924628c087153d07ae7af8f551c9e12ec0f54b5790ea32bc6e98da11b9e34a406980870426011409283e516ad313e69787e3196930fe589803103720c0a270c42f0ca62f8c29984e10e79306e0ca94c301f12fd65fa810d0eee16745f680cf19452f8e329842f0a662f8a5fac129024239225f1c5530e792f760678d5897b310bc3298763002a10d41f495d70d5a0c0c03690db0eb755640548968885f026415286530eb62f04217865301d20fd40bd82a509160614099818106362d0ca86918a885f2f040bd80e9026612bc9d184b50d5a124c1f78c670606258421782212936020c025826d030a54325e0c0e9178212bc25a849707de10c441183b08f3303a45ec943d18ce05ec3cc8183030a13825ecc6df09691d6e329817d01ca1d6c5e0c3f516f302c4245475b82fa12bc25a86ad092e0fbc21892f50761026616d86530132195c5bc875b0a622f040b1816d02de0bfc35683c517ba37da5e0cb790132195c78a83551781252e37c894a97830bfc35086530eb62f642988b790dd2522406f82a719ae1f8c6a64b338a72007a3adcb790132195c16d875b1bee2ccc5e0816b02c22f7667c8eb50def034c37b4bc18132195c5bc875b17822ccc09a82ff060a1ab460c8bdd019e034c6ba8cf90096076ca454bdd8eb62de404c86571fce2ccc1098bdd02f60dfc0c18fec97bb0bfc35684b30d420c149e78bc1026a37dc01a82db02be038475a80f3254a0be40858e6b0eee048428c8ffb1686085ca4d4b338132195c5bc875b1e29146602485188eb72de416d8653166603a43ad8dff200e2e9c0b5816119fa3ae406980f30112042c3bb87610146529420b8c671ff11d6e59980e916f2194c5e09489082e4a845ee816b02c21cf42a986c5290e06240c68be318362fd49b08d451af234e43ad8d769837033c0698ca697eb05ac6668cbf194e2fbe045938897c732cc9b08d2c97bb2ccc3298ba694f704a41f2810d18721ddc0018a7a97a3034c66b4b798132195c16d865316f2049c08687770ec22f445ee853102c605b40b782ff0d5a0f141c18d01185e3af25efc657054a3474617892097bb2f445bc812705b604343b887650132195c5ee82a705560e041c18bdf06aa05ec0c1900a97bf05ac0af900b1d7a0634a3b8d8097bb2f443298355174d2f465bc80990426195c3298bd10a662f8c5ee90e717be1cf436286e90956129415590ff0d5e1db416982f91c8d2f8e5e885310a662de409382db021a1ddc3b080990ca62f645f1816917de33946178ea497df049c16d810d0eee1d8410986530e7a1b1437486f90956522415580df17d631cc0504beb8dd22cc45e68be7a9660be25f1c65317a22f642988b7901320bfc9e786a10ca6049c16d810d0ee21d9410986e905f212aca4482a705560e0c5e680df2a7a353a5ecc1710ec61ab417f4bd181322ccc32b835517252cce3298b32979b32ec66c8bc787be1db20e8c5b303a12f069d186e897270e0c79140f981f204725bcc0990cae194c5c985330a622de40b782ff0d5a2ef41e2c0e907892de610986570ca637346ea8b7916ee1cf436286e909e612ac2529489086a372435780cb01be32bc43a83df05a634a417c8043010e368409191d297270d545c94bbf8d3e1b925c9cb930132195c3298ba7177b0e0c7024ba785fe1ab460c84b30d4203a4a1e848b02f6060ca9d926f27e92e4e32980990cae3734599c35505fe1ab459943c58916319c1e24b4f87023832599c17d287a12ca04cc3550131252ea59811c8f3b0394245409981323c7404c8f288ec710d4a1e83c587ea12c217cc6e909ea13b408e409985b6194c3ce80991bfa0be40b5816102de33ec75b900501a603cc044810b0eee1d84a6294a5082e107c7fb900101d2319a17ccdfd009e0bfc18286a10d5a445410b90db078a2e242d28e6d19f6034c54f808507922c4a04cc94b04221e7416d865301320d640b5816102de1e445998b93270603c43b887770f121d843cb82ab0eda)) (q (ReplayFast.packedGroup 6 0x7544b44095814e2c4a02fc6db00bd02161aa800d0db6194c006805f860a0bfc35680530a6214cc35382230d5612c42c483f32942175412782630c1a191c39e40538db612ba006c2a505b6014c006805f1242021404a86571c4203cc08587770ec22f7a04ac2db1a4e1bdc715408580a60034152805f1242026404a813305b605b40b580e10142195c1098e21006a03cc08587770f2e02147488121020a10841108b4318e64172210d01f1c420c0c44c8f7e820b028432b805f00a638840428e91008a00d4109800d054a248416d906d07ca0aac082408585b6028432b805f00a6388400682a5124203cc08587770f2e02540b5816d01c202640268085084208842648b888843407c7108303087e211c7bf40a1812a03840b5816d00a60034152805f1242026409982db1c5603cc08587770f2e1f74050842120ea035c8408ea114f608845a1906907aa22343b69055040a0fc42174a7ba05238ac1818f8111331ab499a8c19085f25847d8442181420b6c029805f1c560034152892101e6042c3bb87dd0f2e0254070816b02da0264099804d08424204217889904421fec63b83f120d2223482a4899a05238ac181843f1f02211e168933518763ec2217c3d107aa0f6c031896120d2415411084cf293610fca91442180a6017c83a40a180a6017c04a816d20ea42042ad907c80bf003404a805301320b6c32984210cae028402f8c890dbe10bc42393830eee1d8444c8d17185e3b3a44cd3830eee03c4090804504260f94275876d17da12ec59b8d1880bf028421080950132003402982db02f60bec53d88990dbe084c32b842f108e314c1f285b31a2e017c7bd4847808a084c1528b231b7232dc70e803307ca04945a4442f842636ac66280d3085d028604c86df012a05b43298099014203840b584210426195c0998053095e12d4356830304422fd44238baf006a04849c1877717c6415c639c2ab0a312f8e078821307ca1db40678c2909d6363c25d818f20b12ebe0b6816b01c212bc35683030442433c09984b517ea124c7028e1d1c3212f470c873d2bae573486d934d0b2a3772423c099012a04cc070816d096a05ac25786ad060608845fa82130cae00340298dab1c6a3a2c741803502520f949cf80490ee65aea210c0950132003416d86530842035c4238c730dbe32246458be30eee1d8463d8baf05521db22c8c4b10b221aba645c0d7197236ec6d78e23006630bc022812507c21d74154874e991314cc39e86f90d8a0c6c36f81331132306c258811d0366062c5fa888898e7211c21080950132003416d817b05f629ec44c86df01ae31cc5f187770ec22ebc63d876d04163aa46178ce698f70f842398d1f17d23b52639c0d7197238946d78ddb1c46107c022820b024a0f8487b4a7b8dbe12ba44cc133284d211e04c86df01320254006842114f60284070816b02da035c09982db095e4e8c25a8be30d5a125c24c877106061df41108bf5108e31cc1028899181a3eca44cc8991f5644542d290da98e703c4022876d29220f54830484797ea035c71b8e9501e63a24024884697eb01441f3808294f705b45fa40a18dbe0282210c00d00a60b6c7688e1f01e6042c3bb8761084230bc68d44218556014c04c809508423a3c0b580e102da04cc36f8e1f095e4e8c25a906b092e12642498a7b0eda08147d78c0d815230e253dc3d107ae2584a4d905a884305ac80e818906fe40e2050c16d010b04cca1384ae801b026404a813300a6058c0af800d010a195c1098e211a3a034c0bf8e910eda2a7c1e883d90b66021c82e805f1b2a01447bf80db0442020a042c2db1a4e38ac06990752102107c052875f0eea23fc0bf8ea0801b026436f8421001a195c04a817f02be05840b18053095e4e8c25a84970932124c155821305b610bc9c1876d0eee0f941ec87611a2e415c05080512936021461f442f9d1629ec6624421801a084c32b8095013205fc02982a50dbe057c65b80331b562c8c70e83e52a3e1d7c0508087030234c2006c0990dbe02640298095001a035c606817f02be05840b182db095e2f8c24b84990eee1d84210804501e210bc68f884785525242217c0d7153e0294042841f08e630e43b682051f69108606b842e801b30340af816102c604cc16d8d1b20de05fc0698e8f27062a7c3bb8085001a021c3b08797108e364c0528f7d0096036c21082210106413c1e88c19074a1db424c8c3f040a3eba606c1631c3e2fd636f8e250ab6388a04ac053012a43a22b6cc2321b60c0a270c6f9023a1c949df442f9992303474c41eb84420c0a04ac0950dbe026204ac05321d231cc04a805301320b6c0f5817305f644342b6842e83d7194c04c81eb0a661cf4639809500a64434270856d8cae084c7238cdd1b9a034c3b644e185b62fd46e984e10b8215b4025809721f60bdc86d81b912d24392639c1eb0a66025402980990ca643a42a8c12f0e7a1be42a8817305ea1b1460d811d18c34a042c89478983700642c893be8aa304bc60d41eb83d6026404a817d05f612d402982a505b60c6c18e8551221a10bc32b8f3f1c8e37346148f46885f2fd42178dd28aa301441f38083017e03b20f5c095095e124c0ba81eb0131025602990e900a6026432985510cae084c63080951c8e44346298dcc812b14cc39e86f90a62013404a8c7298c31544109865700a6) (q (ReplayFast.packedGroup 6 0x2cac4b08be3030a060ca8695390579091e64c82c510460d54329846b095e12d465386ad092e07ac18182ff026607541aa8247275e0ec40368c16848f07541aa817b048e060c60b87a300da4e841d8446b801a11ac64e8b3719ee0d540bd8df1193206040bf8b4e966f0034162846b193a37c464a8c99026a208c1aa82db02be03844908b8b01e607540858c170ee2012c3b28b36993b325464c8135058a208c1aa80e7168632b40bd8181030a11925c5c35517163272656c3550162095464e4c9586aa076c18d830488d7326409a82c510460d54867800d05b6194c39e86df192a13cc36882ff060a05ec0bf86ad03b612cc65493af052a0ec4aeb80231846020c64680cb01b611ac5c44ca981ce0af44b682470c9e013c5c095c699330b14411835502fa3264653c0a901620d5425784b5092e126461c83b100da1d6a64cc35502fa02bc05882c51046003464a8c99193a09547854c9d86060c143568137192712cc60c8c92993330ec7854c95815e02c41aa86df09e613d417f83050d5a076c2598c93aa06020a645c73d0d8a49ba626ccb119e632f46148cee96973a9c7588e2d28f63aba44ccfbd1cbe2d2c7c3446b989a31dc0198bdf0eee1d84423846b082e0a546458fbd024e2262645d4e708e61db473148479ad635c44238d3697c703a416d8653026a0fd42458083082e013c63d93611a5635cc69b8d5d0dbe2f8a63dccb119ee32f467486df169633b263bc0cd01aa35aa5a7cb4f0ebe1dd49c18e66989b379c6f58c4d1a5531ce1f18c53842a1db2627d383021a04a47304c4d883e11aa5cbcccb194a32c467880f301162e5caa04c45842a0022235c033008653943af877517be368c6f38def1bc2048c2354c3b843e08941824c2d97be2ef46ae8d3717c72d2c6b14bdfa70604340938e5c977b324c3b84baf86361ba25c4cb4919612d3e6b98fdb29ce3f7a5a4cca519ea33c465e80d1108d2cde7ed95431ae52c8e66a80d51e0529ee6a580cd19a925de4bb80d501a2328a4bbccdd019a354a453c9690966040c63448999fb214647ea488d9e063c2471e884787c61db226cc043006a32ec7278e4b1c7e539c09384d88fb3539c1f1804502460854622479b806a35346a98d351aae049c02288ff042a0f8c95b472d89821f6236bc04b01b2020a330d343267e35aa32fcf051a9633546e08e3d1e123b6c1f280cd0ed907ae0f582fe87774554a7e42c5801a194c1aa865f02fa05ec0bf82c50dc20fe436d84f50daa4b7c18282ff04461ab42ea83bb001e020c06580db088337c47338cf7153e021c6b943bb86aa019c1dd812b05790b161aa865f02fa12bc25a93a308821ab41f983af058a0bfc93b872d0dba25dc073812b2749197e1aa80b1015e110437083f909ea4b7c18282ff04461ab404184b300464f92220c4af096a1ab424b94970605065e18495a0813b226c4728c4d131d021633085d70cbd014e3658647088200c2006c653054a0034029808504521b5c370819706aa1cb4298816d04ce0bdc0ef81d5013a4f5c14b8a0300290a5e258859107e60a5414b409d82c605b411a826d0be217cc2fa85f724921abc4b48015013a0634a63472d86aa12bc25a86ad092e12641f9830325ea525c2ea80b1231618bc30095a91529065e0298a03032d1bde6728dd5153e39420cbc1970d5a021400686e100a6005425a835525ea135e0be80b127cd065e0cb80531405065e0298085001a1b5c37084b1095e2e8437b92a707e64cc418e82a50ca6065c1bd872d04ce1624a5381d527ae49dc2fe84d68e5b12bc2588167015e069415646f785ea2fcc91941978dae1b8425883f326620c7411482a527a649dc9f2812b005e065c0414085810a1786356879a899314842f044418126026c0ba408586aa0212217c5f50c0e1102210cf670d624d1a14bc5fd0889093e09585d4810b003404283f900a60a9432982ff279e0c14350822309ea48fc08e824f25be17541dd808304e2032c14b43bb804656a42f8860104da462c0b69652852f036c14b83831c12341473a8c511b090a5e6ff8e6f19fa31446be424f80a6029a0cbc0af046a09b42fb918b02e6065c05e80ec832f192c06f92f721da53440ce93c68257192cad4410586f61732053cf2b07063c7a042c05300c31b9c350879a80a7003436e805280bb026c4b4405386aa003436d8653001a0c1417f86ad00a614c4299822305a21a8404282a505b612c41f98589292e0a542ea8023071e017439e95370c8e111405e8379071901761f986530baa164c14a90ef0106047c39e95370c8e09cc22280a102c604b4030805d28c60a5c05382a9021a1ddc3b080d702560e0c082412b81ae04ac02280f10eda52441ea9018825733046178e30814f313c1c18dfb0ab237e202ec72900ba04343bb87610552035c0538105820a0114078876d29220f547fe41059c5e30bc65f40a787060e048068ebb19fe30b4738405d81ae01740538db51bf237d407a83e10775029e1c183811c0101766d28cad1b5a36a402e8211006604ac3af406184e60184a318297014e04343bb8761020a1cb41088196814f2ef46fb40618e52029c08687710eee1f843b0810500c2065e155819680c3018410883b71ff5065e3b688a7185e3af41c18eb4820b38d46178cc4814f2d3c6fb40a182e604e40cb95c6810b003436e80848133) (ReplayFast.packedGroup 6 0x17418d831d00be529c030405f80a2017a030c64d2722119a02fcbf5072a025202ec05f0dd100b603082250002091c329802d02c6039c09982bd052e01740258b6d030e030c145955912d212c41d280311626040a14bc531052e0f1202ec65300c2089401680e7057a091c000805d09620a5e34f95d9002901763298061044a00b407382bd046a09cc123813302da05bc00085310a660e742548bf5000a017436b82972126008c9f294970b0e09ba14bc5b5052d1b5e329822501ce0af411a86c70ada54e40c88464852f1abc12ecb530fc62dd202ec73d0dba193caeb83790ada0a8a016c061005a194c11280dd01920af2016c001048e14c432986d7005a310c9d684b106aa01b4a8e86a50d5a0c0c02e8172805b1b5c12e8061044a000412385310ca61d7c01686f7272a0d5497a830302e649dc0ea86c707ba0a5c62f80148def00b43af825d00c200041238bf30dee12c434f94fb00291bde2548ba129a900b612e80011242194c5a49395048e14c444c81df076200b436b806112ee097437b812f0a1204725a4c6d700c2226417d817304ba089400085090dc61b1c2b691252a221944232860b190922663af8898924312c43b1c69f0dc51d7e36b825d00c2089400082470a62194c35086ad05ea0b4417b84b10dc61d7c15e81f70076019c59c84448ebf194c17b82f50d4e089418e803b2b1230d411a8c49088b0fcc14a84448daf097403082250002091c32980e30dae1ab425887630b6a0fcc031831d17ea3d147a08e511eae30a46ea45b58d421b8a12ec653048e097436b806112420bec0b985330e7a1be436980010b2208945a481730e7a1be4327823506f21e8c02e43a3883a5234004875f0b6a0e8a5a4c2bd00ce193402ec6a904ae075402e492184ba22661aa8302908f1db42f08733808634d236bc17104aa0c0a12ec061048e14cc32986dd0da61cf411280010a621ab417a82f7096209740b986d70332066c01d87328daf194c123853100c20894299873d0dba000435684b104ba310c17a82f7104600ecac4829508cd097635586f9225a208c054824b04ba193c3068397294201b4589467b81aa03346ca45e1806a517a220c5e109610186000844100c111ae35086e68883000412385310a66194c39e86f90d8a1ba41aa82ff279e0c1435586ad09620fcc2c4828d23b20a54977443f9792370478494a71db6223213acdc11dd63c24104888c849f09fc3f1410b824e048471f40f998fa31e2000c653048e042c36f80010a620fd424580df01964eb425283c505c21d8c00684ed0db2093c0b980f90881093e329824702161b7c000853107ea4eb4252800d05ea30cc61886ae8217194c1238001001a14c41fa848b01be4eb425283c505c21d8c16d84ed06aa05cc07c8cd51b822f7c3b887652972352a000c24f0dc210fc123824f0dbe09d40b1816d0956003416d8df119ee2484079810b0eee1d843ee80011fb510fe123824f04ea05b40b784a5026a194c36f80e718760af41398b4309e61b645b6843f0dae1f8c5b88b75294d10feac49510849f091c13a816302da05bc255800d049e10fc7e38fdb1f823f4c6f88cf71d6623ec06a841d0cf510fe127824704ea05bc17f86a1279e058c0b684ab0a66003416d86db09da13cc17c8847087e2d3c2358b4f17be22643bb8761169251a4a388eac9693036c5a490d6969f379c7ec8fd11f7a2f0472f446b9bde32c46f08de31b460f8c2354b4999ea08545a44899826a020c025804f185a31ea21fc1350196020c21f804f18f5211e32986db0e7a0c1416d8201042e31ec21f88471132379a423c8471bde37846f18da307c6048c0044847826a0b6c5ef8bbd108e063c0c69486887f31dc06a818d1f7a3f141be8fc8849f091c13a816f05fe1a84255865301ce30ec15e92b5087e0fe4127800e887f194c123853304ea05bc18282ff0d4230ec372873d09e632a213ac00d04ea1b7c7858355087e05cc61d82750dbe04dc27684f301f22d3a36bcb5316a2529a21fc3551876194c13a86e10dbe04dc0578255225a2d0c181843f0d424a2461184ed023a37547748ef91e562d1c7284275848e12ac95a8355001a0b6c32992b905fe4f3c18286a103b609d41fc86db0baa13b48f0811d16be1b5c6f88bdf0eee1d847ed8cf728e23cf236bc6db07f20d540b380af0dae2ba404190ed003a1b2caaa8fc71d660c8c7e74b5f84aa2d3e5b68b5f0def356467280870ded09d65a78355060a076c12384ab001a13cc27a8be302ce1b5c13a4b4f86aa0c140ed82ff0d421a9c9e7824709560b6c12a8b4f1e9e33946ea80d517d52d3e27984f505f22d7c5b68b4f1b9a33743cd8c511c8d2d3e17c8b4e96db012c5b64b4fa2061e645d38b4f0eee1d84a388f3b1c86314c7884b5f819625dc025808280033f8c7e983e3083a0004a46494b809e020a423cb5f1296211a5f1cb231e063c048818efb1b82443c5f18cd484eb3c0c7808efb1b823bf48878ea31a96049c47d82750eed2fae8818f631e3e339479e8f4f042a2f8e0938008978308545e34ba7a70604346028e3e97171dc43b2953c969f338c66b821517d52cde671821519ad1e666e691031b8636846578dd31b9211ae0918c44858b1a843724247858a0d5400686531932091c5e08ba702f630043cc846b27461b8a235c13301d2194c1fa8b430036)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36c46df8dc3024603d418582e506324ec43dc40438216010a030c0091c85017e10682151dcd01765fd821f2bf6533a02dc0450e6500b602782190105006627a86d10dbe13cc27686db00322db410f8219005a11bc6d08dc31ba636f46df8123006e0c2c0db805b160e1e640f6949b1b95016e6e1825902ee37140cc837d1b8d00b65b68219043e080402e805b005a017c06a876d1c7e0ba471c405fa63e3342016c10b006a04343bc87730f7e017c06a802c80bf32ec66b831919a5016e08582590087016c021405d88de440c1f183d529363d0a02dc91f05ce0ba476f4043806a04343b9847b005b1db42e087131c75006627a86df09e61b6c00c8043005a374443a8d291b4232bc6e187d91ba5010e329825504b205dc02d82010432010c4148dc305ca36f2021c02d1b42370c6e98dbd1b7e323c09183e3098a1ef418c402d81a234a200cc4f50dbe13cc36d8019005a11bc4bb804327061ddc3b0805d18e63c6466b94e71a9901767ad8d5729ce338a021c46f12ee136469a402d81c6095412c802d0085016e071912d0106092c32783790f45010e00680430eda0f8c08b8ee6808738e471f82e51c8100b6068949505ce353a00cc6df09ea13cc36d801908de25dc085810d0eee1d843cd802d108e11d4a728b36805b11cc1f194e519c50066071847b0216003423c8846801b08044a580f8800300340168019008600040c38f0a8003010c00c82470a66194c0c3873d0df2010c00c8001048e14c432986c51836016c06f8451173a115444496190dd1016e016800d1e06010c00c802d0002091c299800d05b6194c02e855100be016c6e0405f82d2025a02dcf05025204343bb87611d46016c66a405d8002010c37c86c51836006402580d9011e017418e831b01060474249808480bb0004362824702e2194c02e404385b600340168001048e194c00c804300c2017c0b1816d1be23f6c67b8eb3189e03543bb876101d9018629880df18ce11545ee84b080bf017c021c0190002091c298865300c2025406f8c6708aa12c434f9487031a000432982470032018404a80df0a62319c25884550d3e521c0cc86f900860d540b94095848e14cc3298095003206346454095805a0034123800100321be436280431646194c04a8169012e0c6c36e819b03321eac2b68274812f025c36286f900960bfc18286e90d5a0b44589819b044612c404283950752571c145409585b600340168001048e0064021809481db11d4a6240959646370462787770ec23354a348ea28087012c0b880d9011e010c18e831b0106021424b849918721d6a042c591098e2c4a021c2ff060a04e437486ad03b6424c25840198086091c00c816d005a000400682db1fba37c46b98cf702522ef40864043848e00640b780010ca60184021804d025a322417f83050d421ab437484b10366088c84940618a661cf2021c2470032058c0b6802d000214c400682db0ca6010c074848b07a20fa42a98c4d00c21da4a5c8d2b1ada34dc6148d6880c31dd43c08c4f1bd236cc6d18de51bda049407a84b90225016e23a8be88087091c32986c50df200640b1816d02de00b40008531001a018436e805b010a2df46f48de7196234ac6d18def07c200cc0438043024a0e8c6f184a9294e375c1078742810b00340168247003205b429986530a6200040b7816300c21b7402d82db189e1dc43bb87650ec202540e382f709aa2d5c04280a1a9724d0466540958ec22d2c9a09469194902166b58ca51a86536c6b3405b80b631dc5c440618d8a0b6c37482ff060a1ab4168822309620fcca4b8589072a17545cb95370c8e09cc97b87e30e5235b46b585591add006600c805f805a00347854019848e14c4329805f05c2000404284b10032124c08e824700020214329805f005a003416d809500c20c6c25880150c9a05c421a806d11b215b43ad409580021104042c653048e017c0008533287a02542a892b90ca6091c29984a9190214c46338067287a0fbc170846f005a000428e800d0e7a1be432686c50dd21abc60d926f0b5e154caec82bf05a22ca4050811d06ba065404293c72bee0d0c4c59239106e20d41d9822d226642b43a2832702ae18cc2cb86850d82589452540c38e7a1b143268c6700f20fbc64585532906526c9e340a198ce019c59482d10c9a01e41f783052b5a162414a8445071a1ca49e340958ca6017c16d800d000200b4a1e806199aa37046a58bbd189d017e006802d1e16000402f84b10926125c3568019001a00b416d80950dba0c7408e80a1060603b406193d704e637040308c4e81db047460680c38cc209d2050c247012a000402f80190962124c18e811d0dba0034016817105f6197a04ac0010882017e006802d1e1600b402f80ed073a001412384a9000214cc329873d0d8a1be43578355012a030c36e83f3043a028457440c38d8a56b45d7831d17ea575c2b6409586aa0e7400282470952194c299873d0df21b1435782d100be00b40008531001a025414c80c30dba0fcc1829497044616241ca828baa6e1752061c02d0ca6091c29980010952017c1aa839d000a1cf437c86c50d5e56b4a538266812b1cf439380950dba0c141118589088902561ce80050df21b1435786612b5a154421f406199aa2e2c6a5405f873a001412384a90ca614cc39e86f90d8a1abc000802d02e2) (ReplayFast.packedGroup 6 0x39fc72d83071cdd0aae18b93de852f4d84691428b924e147c4af40e3939214844e140a7814e3c2a038c0e300e10a2667b8d270cae347213ac6af0dca0bd491a40dd81ba01c2130c0091405096e2e2808282a314840a842598ace1ac495186f30911092e24a8512848f0e0477e40d9880e31a406c423185fe0b4c17c421d846e176a107cb1305fd07b623a89fa83af0bfc18286ab29ad074614482bc839f096c910419ba2022f2c6378b768333132c61e4167892a55748df9652822f17cc302826c822717dc964410b8be25822080c24d04c103b678383811e65002636f800881bf284c2908a0c811f11d44d140098aa60022029ce691fca0c347c6400981be03b43298001001206cc27684f30da25004a43818d00a61b6cac586cb168a07c4ae393d703c619345238541011e05ac058939101875224234408f8d9615c40049487030606341ae94012c8e490432695c703661be4000865304ce0d0c0b780f908d25224056862f114e183415f822d011e030c32982a72afa277c4ce89d913a20c5c2b386b50d86123ca9040c3854e507cb65885310be43043a58327070e264c18b89a0811f023c1c487d30fa21ea48568327137a18dc140408fa306023c0618f671756280207cc5f72b4d014e37c82d900a61024a4440ed8da2002427984ed0db606cc09a86f9000200b4ac595c9290e063416c8053081207a202ec4a700b9037e36d80090316062437c86d128c617ec5f340d9806225a41cd40cbaba61972004c5530011025e30993ff011d002600481310df213b4368809728c617ec9e040c393323d9c4ce4097812e13cc27680090262194c39384e10d52180c20c84b30a624f1c23140978da213b400481310df20e7400293c0811f1accb654085a99e4e04047405d80ba0ec202fc40508cd01762b9920e80b7070401840538c9a010e234801988ca10341e7400d8f56193c93840098032014c02e86530032014c021805f0db6025c004910322020f7c2288e4f19c6355c04393891ba5002636d86df0032014c021865300be003488780970186002471f8e4f0cae391ca4480df00b634d460280848013443c3b680090246370a004c76d008a194c0048dcd2912037c0428d288187338c5e68cae812f194c66c8f3b0cae3ce4a4480df0ece3542042c0870066474a02fc0cb01ae033c0698ca319b232ec66e9489082e11542288ce10e5a336a021c0530032010c02ec5310f09010e0298019001a1b7c27986db0002194c02e80431bc23eec72e8fbf02164e0c1ef80450eee1db426280851ed5010e32984f3001a006402e80530dbe1b6c00080431b823c0471e8bc71e110176065848b1645010e042804280a7006400686d10dbe13cc27686db0df20004329839d095600140be817527160cd407f80d9012e014c5e8805d1b86335c78a8e3f153e319c04380df1a99014e000817d02ea0cd4a54873500a6194c9d983b1294200bc061805e80a708441ce80050df2035c32b80f907524ecc31481d700a6449407640f98cae035c108829501db17041ea8f4281b352a4317945904d5025e32986db0dbe1b440068019095605d466a910f1b8238f49c187770ec2025c78180d918ce105c052926f033229ea06cc0cb01be2a7c0438d4a812f11bc06a888c811f15d43574085a8523232021c20d042a3db200cc0190086003436f84f30db6194c04280971b9902163298085221e194c155808f012f03945bc40859e0643645bc40198086003436f86db08de443c8818097010a035c00c40979b82195c6e9408588de170432b888c8087003436f86db0ca650f40218f1500bb3bec32b8f1c8087194ca1e805d00863c0c12f8b928087194ca1e910f04be010a02ec653287a017402fcf03221e391c6e68f4d1dca0ba4a84877705561e5c0e8938e80bb194ca1e805c8087010c32b8f2880bb443c02180d70cae11e42e040439b82006623d888c801b006439a86d10dbe13b436d86f909ca0004006852b0a62129425581e900ba163c6e68f151e9a3b9479c82e90afa283c50c8a2f16662882006c65300020064006817d02ea094c04286db00be010a042c6df19ae3c5471f8dc303d24e0c20b864d0eee1d84a728d4d03321154a3140438f221cd427a86d109e613b436d80430966163c24b8085009e0864016892b01963734047d1030eda391a042d58b02020212021c13b068613cc27686f90ca64e2c15f83352766092412d808f1b9a3d347728cdd012a391caeb8042812b0a541ca9322811f1be4621842b2751010e1749383039e1ddc308857b0b621e5c51a815704620cb2006c4f509e61b6c37c80e304aa00b4ac584f309ea038c01686db0dbe003436884ed008612cc2c786ad24b2021478a8e3f1b863c4478981e9021603c404a4085810a393c6d08e391c8638ec722857d05d216545154085824602140478dbd1dca3b8c07881e9012b105c9da408f811e374c6df8dcb0afa0c2c2ca8a6e811f048c17493830eee1de43ee87bf06323bdc778857d111d02166e48f3b1dc23bbc79b82e9061601862ca89f28087526ca1e8f3f1c8e373478a8f4d1dca3bcc1ec93830eda0ba4185938d0ef1006627a86d10dbe13cc36d86f90002006425284ab00ba11bc881804300c2017c78e820f1db9018623d846f220617043cc810b179a1db4030404382e2059c071800d005a010c6d08dbd1b8a)) (q (ReplayFast.packedGroup 6 0x2ac21e1c6490786170ca8b4b498d8e17140f8949883e707cc2e2957296771eac3734b378d8e1352549c12f278105661b48158837758cc1b181bb214644745494b358b5e5092599c64b03ea16b22a0c1df0a812c8e91289da817b192c05e4b0786c22eaa574c8372aed2a7e25d84b91d092a4e5e1959094f70c5cb614a6f86c22e62515c6492ae5125e24b92c082bb0574a098b349433408473a84bb204d285ea9a95b72d6928260d1963c92ff0b24b3487f692ef1acc5ff40978c6a025a422c6c30592210a414c0c90ca2101c97b47ffa15e20a20d3c845034d0c6e1b087fe84eb1b9418d8274927b07041ee492b9fe224ac73d493191ba0c5c9ce492b86163e8a048c5fb012211b22fbc5f70bfe19e2491d6e72cbd0cd619a8fce8733491c8928398854303341504921840e08447c54011806600443a7491fa41a4e0c1b28b8a885b0a540ee8bf485c310b41708c6d0915229e7e5900f07063fba44cc8a71ead168e2e585a28033006444c95148033190c23495150b7e00621f9c3f315d1236609281291b4d22de085839e914f3d842ac8f4e86fb03cca76959e848f0df479082471e19227e33b873c88c7033423194092681087637d840f043a1cca44ec30912451fa6a5087e891330fb4232488f9c4e483474d479d87ee1e72446c6170d625b3a43ad42d1709211e34f84ac90530dbc8d4480b8c5e044c8c58443047608dc63447e9852a1c9a3eccf2f1e62156c79647d383ea0a720f7c23d03dd1e869f294410cf91d063a087a08f7f123c5e247bdad5e29223dcc6f51855026684780988ef31de47ae45d98bb23d723d5c31d17b11e8ead682fc8f433d447ac85591e911d7e21d86e28e831d043af479b846e00c23ccc2130b39026604c8495095d0df63cc837f06fa3bea3cccf0f07063bfa3bccf570ab63d3a3afc8b71ea51d6e37d919a8bb317647b047418aaa155c7a3456da62a49ca26bc1490c4615b485b4099813205240bb43a586ba471a0ecd267100e056a04cc1d901322a8c54c8ab9074a3d7439e95db151a499c40391e302b502660ec83a51e4e02641a284d681330d143a0809914391d061a28741013228f23a0c48f068a0d8c0ad8bc5100e04ec9338179013202c450943a583b20e94551851f257e2a321d2c3a50e8215547924741874a0764795873d0e822b9c28f95db15851d063a08b1106c61aec38f8865215a05dc09d959314d51d0628f80990e82576c56f474186c61aec38f8865215a576c5098741262d0e960ec8345074a135e04c8a26874b0e9439e80990a3e0d14aed80de874b07643ad8345074a289c59c84af09ae12d21d2c51f074a147c04c8363068a037c0588179027647d4197475b95ce147c95f8ac28bb315547ab43a5a57e2b7a04cc4af02ee1ab41818147013107660ec8f2703b20e941a58f5d0e7a17645488aa513fe14f435d8b67153a1ac430b92e90e070d9c52145d983b20e947ae873d06961c0c54d8b8514122d9caed85d88e070d2ca16870313fa2d9c54992a310a64254b578a408e070d2c35d848f280e4a4c35887030fd21d6c25781770932125c09d8147100230fc5b48ca102ad1d6e50093d912de27ec1ce895307fa10a431e809f2a5e264a1d2c1d9068e3c9a0ecc52103b24afc1d2474390a64254b578a4283b3149429081d9159a0d1c795873d27b22c147b38853218205dc09d959314d907661a383631e561cf43ad81d90e851d6e1a385210eb6285c35994f514b51d6e1b183470a4a148429e88c3232e037c43293d90e8a3d9c51041d982ee12bc09d81470d5a12244b4830303b210d23a1d0ab0e8304ec0bb44c58cce1312399c62322e5036605680d88e5f0da484b95f48d9f1b3cb5e44c58cda18321d2ca850a4a2a8a071c3a501c5102e310840b09891cb62908ac88e4f190c23641ef83de0a7222bc45727411c4e00283df07a6320a37bd1b929e51b5e025805108c90ade35c880a80bf190c02f42b5856a0adc04146cba366055a344c2b90576020a03ac52100e919861bb872e8cbf2a844eb922514d10cce38586890e1106b60d68333034d197637886b924f6469205ec0bd25ed01d6b1983630a762eecb5688650a021d1403a4647a3ee1b6c2f8c6212bd5176e1b0966e8b9b0c5c5f245c18abe1d240ad45b590ca2eea2c8c53b0a42157206ec04b01b9163e70b8fa71fea3ddc4558eca8b0f184c8a8893e853f0f5414f457d86aa444a2bdc851113a1e0a2b6c6ab1279154631a89308a2714c459d41ffa58a07fa0e8c21903a1108630b842089c32eb43d044c7892e131a0d5c645035512261a392848333066424441158242045226cc5cf03b9135631b92d08997153ca1544c58d5a25fa254c417052d0cd619a903a849f093c7e744a78bfa181c23644a59f9e399c1848fc0832b06542e68f0a8913180c2fd846888f3153c23244738c5e03e4221446381162f3a222d07321063f8214bc2971b311106328960f2a2110fea4f8395113d03b60768f1a886b479429e94748833450c8a68624881315cc2b886030bf64af2203c2b1055e020a0ffd3d703fe0b4417e41dd83ba4eca02dc05129320f2402d43c581a2035c6b943a9a4224cda1d2c5250a3e27621d1c4052a210e361c68fe2873702c40bd438d9f1616547eb43358cae41320bac0b102e90cb6317823704d50bee0db874085f30c341858ff485eb) (q (ReplayFast.packedGroup 6 0x42b43a28ba90bb519065418347138208bc4878a4f235646e4860886d0f9e261455e9175158a19045c58ac0930b293c4e0954b150525de0008ac0921b214c8609225130a2702346ca4f0d1a0d1c8678ac28d1b1af41b682c9121e1a34a9390cf158658cc4868977157a2ce45054a2d8d9231824acc2d12b2d21f643e89588a5b0b244c8414fa116053c296879a92b305644ac479b84761e6a14ec5f905390fe61fc85f72dc9010e3218042943725acb588030940b0d2c5064959935e0d7c4df470386c61c0a3dac7b50625248e11686010c1645dc1414911aada290a455c3470696281243dca05152e2d5c55447b393b20a9c586466f8f6621622b9c2390cdd1446284923f045215ca002c0050a210946002825090c700145cc482d800a2a4a13ac00504e90876002821c898b0014262475b800a1d6a399c0050e6520860029414839f00140e74095800a02523f4c00527811f4e00294d682030014080445b800a116a146c00505191e4e002887a8f2300144884767800a58ea3a7c00512b11d3600291668137001404d4729800a4972389c0052ab51c4600290f28e1f0014a0b46f7800a45fa049c005012503fe00280fe88970014225466f800a19ba357c005277d1aae00293228d53001443146a3800a4522306c0050c191a7600286ae8d2716bc18a922e87730e441dc46058d0a5892301c6452cc917ee17996a48be7187433e45e38d661ac450745a18c6a5aa449f4575987255622b9cba1247d15c628f874c83a301e40e8456f8c7a1bda297c92308c906ee1a381ba881348c43f441178102045a0aec6fd02b90d0633a8ab0817b0ac405e4319819a1d9a184c34726e501d61a380748213048c08440918c6e0242180c64b0fa507ce32581f285f7148c8a2882f0d0a0ff434795f10a0101761f8805c85171bcc3c942098c2a1a4a0d0c6fd17c106662f18bd682d30d1c537411780d62eda02dc6a100b50426103831881730f5c614409186c2448201bc03705f5021607583f51565005e14585210a4a244a002c791165e0244028804f009a0014355856f0ae2005c36f86db02de0bfc8d18b7b116a22e44528b2103422e6a00bc605010a1aac0028163067e05b405c869d0bf61cac00b8531000a2cbc048804d0212019c027804b0bf6180c30294890e4e06445c08159167e1d9c5b140b9810a1aac00280b902da05a4597809100ce012c03585fb0be61b8433c82bd16a22dc413987e281231e440488005165e1aac0b680b9022e05a617f8bf8822f0014279884c817300140b6811681231e44042c16f000b02140488bc1165e2fc436d80b9009e05a40288713000a00e4020804d02120c243a787730331066e1a288c083330144027804d0d5615bc2b8871106022dec45288b5117220845cd8c4118aa2fdc5c8416982d208541048c0a82d331041038c2081731e4405c8bc1012202143888605107502e68678b2f17e200141ce8bc101220214a3c84f309ea14ac3888b7b0d560c042b786890e7a09845128a39145a286c5ce85a1142102465978bf1010a1b7c98540858f222cbc34e8bc102d2021457986e50a6207a2042c603033205c459885710ae62cbc0b484ed248e2fc436d8bc10ade2f2c2be8c09017202140358091000a0e742ba8573018a00c4077819a810b00141ce869d0d521a8c2b78355010906660b4855302e2115441685fb0c0a15bc2be829d002e0d440ac837b17a505a659784ed08122f2434e8bc10dca1c3c0b487390e5105a65e0852f0d3a2f243728b2f09da1c3c00b873d02d205c41a08409034606621a0c6ab0e2218141a096e9056605645c18c1117fa2ed44558c368a5f2cbc34e8bc117921b94276870f0bf617cc33e852f08121ca63948b92979717cc0b8860504d514be2f985fb179219f434e8bc10a5e1b925e4cb2f0db62fc25e0cb2f0dbe2fc2598cbc901a62cc25cac22321092d663288b588e6f01b4033848a811f023c4d5461f8c3e1cda184cbcb02462e5217ac2f506122f025e7c969095d144637d85109243248463f4bcd8216099c089913b03c10be67d382f91cfd2f1e81290210ab6407a5e2c6212b7d09b6133962704d9119e085811308cd2e86492850911120fb4031427784ee2e82430c36d10c12f0e10485188537033c14d4bc1861a3e52029cbc100a639c41858f968cff3f6c7eb8d731fa61dbc75945f98bf2484a2a6c6430a9a19fa5e0c05306120c1c72a47178d921c5a0dfc1bf2b812eae2cf970684ef09dc5d54265ac7a0dea128c25104ca18324c1c4db00a2260a5d7c119063d13c612d957289df13c42778082975b0d9c35e91f123a9096e2e1825a975709f46af415986c605625d3c21b222d2e867c28d64973b289429c8a1a80ef01e403b4b99825a4f02039c62f00e52e5e1f495009727154c64592e497170a9cac04b5f8d8218ec5af424580de094ca5b415d8a92103c9f8864302ba1c9c35482450c192e262f688488e9b14e423a874c819711d40654b7fa15a1052065c0cb0ac10c3e164830e8def0dbc37b966e8bd3123c29c85e88fe30f543f84b7d897a15725bcc61d16fd2dde2e286e896472a945918a6c8e4f012c028872696db15a431d8b8c96d300bc1e74b5f83ce0d9416083172ac52d5e36188ae969f192ca8b465d8ad21972113d67f2ba107460e882272b151f4e11e87d29697478c8fd4ab1a62a) (ReplayFast.packedGroup 6 0x1e600d8fe1031e061475981911f9e00e47c58d7304fe022c05d403980363f840c8818f00f2050401c8301157d00e60278079168a050413980e500b2399c00d8fe1030a3acc0c78d73032201140ca8fdd097a3f5c1f483ed07ce3f6c7f18fd3078a00e4a3b87690fae3f045d392f6832b006c7f08191031e05041fa83eb08810506027801b1fc2063c6b981851d6601e40a08fdd032a07e42c981c907ea0fc41f581b4832b006c7f081850322090c00d8fe103223f3c03c819503f906d67eb8fdb1fa60e4414f414180363f840c28eb300b2399c07a81911f9e01e40a08783113a3f040fb92c5048606520a0c0e5096e016473384bd1fae05047f1801b1fc206447e7818f00f206d41f48fdb078a51ec9eb8f6e836b06440c281f7005e090c1e78195a38621f20a0c3ed1756167c5b440e580363f840c28eb300b2399c07a80e51fba09040a08fdb031e35cc3c1876b12b9050600d8fe103223f3c0c78d73032a06d40278140836b06d40e4c079168906d602c8e6700363f840c28eb301ea03947ee82410f061f6c0c78d730116011403c83d107ee0fbc1f48fd31fae00e41c883b90e7e164c1c681b503f5065600d854f1fc1039602c8e6700363f840c281911f9e063c6b98079026a0a8407280e90391039600d8fe1030a063c150807901ca01445a240e580363f840c78fdb078a01647338d731fae0f542bd8df0803701647338079032a3f7409a80e51ae6012c06d801b1686020c7ed8fd707e213047e994af0fce1e1c13d40e5832a3f7402c8e6700f203942608fd700a20fac5a240e58166093c0ca8fdd01ca0a861fa83f107d619fa072c079168a093c02c8e671d6601447eb80e50f0609ee4288df081cb1dac3ed94b92a8623dc67b8fdb01ca3f4a127cdf1030235cc1278fdb078a060c7e781951fba04d402c8e6700f204840788c711fae01441f58b430ff633dca5c87690eea1e0444e8fc1299a01da127c1831f9e06046b981951fba04d402c8e6700f203a41fa81c99296020c7c5829904fe09ea0cac1c91d6606c40ca41c980b2399c25d80f504821dfc3b981c8832b060c7e781811ae6016473384bb09ca14dc03c8df101e215647ed80e90646020c4a5868d02833e2c14c827f110d01e60a08eb300f2065467b815f02ca0c540534195832a093c733419582820654759424f82823acc7858181030635cc7e7891f1be107269cf8df082833c2c03c8059071e399c0e48d73031e06347e7889d0efe1dcc3c5814119ee05ac7e388fb1be105067e780591cce0e3c09d8089049e243c0a041c980f201647338123062a022c1728cf703923f840c884a50541072602c8e6707e63f7c6f881c9177a23ea1f9c4f908c50b9602c8e6702460c540b6816b1fbe3f1c6f882e72b420df425284f905c90ede0448c1485cb06447f0419580f20c5402c8194849f3acc04482e480f33f0403c8f0a81cb50f432180e4814351946f8407980f2020403e89611f1602840c0815f030635cc1278cf681430e3c02c8e6700f2020403e89611f163acc1db816b02de37c467b8fdf024202241f98fe1014213e46b98143031a1e347e7878102210fce02c8e67031e06446b98fcf019a10e21dbc0591cce08847b78079010201f44b08f8b15063f1a1c7c0591cce03c46f843239be20f441fa83ef07d23f747e98fd702520e4425c94e885cb3acc5d98fe080b3062402c41419f8e05bc7ef4059830e35cc6f8812d1f9e05fc0c58eb31fc203cc04580a11f8e0c8c0a0878d0f1e1dd43b588fb1f82022c9a080bb00b209fcacf8f8b05b652f2050ceb3011603cc0b5816f19ee3f7c06684f902861e3c3b580a0839305bc7e3410da6f2539a072c4312c5e03942069497272205ac78540e5986610c41f7870f04a21f4c3998fc71ede08dc2e5829507623f5c1c780e500fa047c6f882ed021a1dc43bb87e10f2e4cd47c581f90b260edc1eb8fdd026a04dc05340e588620fbc1d880231f8e0394b17950507e6228c1008f8b1f8206dc17281c90f2e1ddca848df08b9730cc0728733046e1f4c7b782511f8e1c3cb17960b0b965c1c7c58a4f212601347338a83968e37c2527c3ef00d22d1461987d31ede09447e38df1168e399c09780a6948703c49c782e928b525761e293408e9b08a44ae45138a261d3241dc55b20f517fe1d5843c8a2717fc1a88513283620ec505c531252920ee8c6829106a208e441d821f01d619a415e414d85ae053485b451384720d44058851326ad27ce35e92fc938327dc4f889f914e227ca4bbcb9f28461ba2498d0db0372445ca8b490f86462d32088c0f5061a044221cc30d0872524a2ccc63b03ce1662486cd61061634fa3bcc5310ef1204e35082fe8d1b01348ca43a986c20ea42ed42ef838e0bba320c34506c624c224dc49b0826455a30fc55d1026203c40c916116d657421bac31706961acc8e883850bae4fec3e8435986b22b14320868d2aa62a0a1acc64106ea2b0c1ac861f12ed0dd61ba8a830c820d1c4878b39157a293c4868f6686eb19041ba8a428c83433c4e08ac52b92282c56186b306962a0c3208379149e259448696cb158127064e0868d1505270650590cf13822b0a549c521100127061a886b306965a448e389c106ba293c2a1863d22ea2b048e888670c460a943d795af2a8929be8dc886d0e41290e3628a47280219063208ac2930b)))) (q (q (ReplayFast.packedGroup 6 0x2ca0e0c1d102260d1c30986f50aa61934a31835d038218dc11780b383da1c1c343868b0752176c05987c7103217bcae883fb22a507b611786370dea216c42987a91032430414195d10d2a02cc23795848383044c0e881c10aa61934a31835d0d8a571c8a3861303da031c13086e90b5e082428e824b01c508261a3893f0b0e214c2f38633218246ac4d441ed868e0c5436e83850fa242b43a29301099a04ec28e94ad2392038a0e0c5530c9a518c1ae86c52b8e0d1c3098b072aea16f413f91c9062a086c1c294830fa207043a286a901c613320e8c1d1018e591c089820f04c2154c8a38b9306ba1c940e882df041207b4153822f0c6e0de43269287049d07b615381ed2b6e2c2a127cb0915ae093c57a42098226083c16f82a7045e18dc0e88a612c8e29ac29c8209018e295a16fcb9306f2083c4e881d12c8e2764063857113910746089820f0aa61b14ae3864d28c60d7437a86f92c8e00048fa81d1135a27644e889df133a123c3618567115e1ad43e2883f082a27240ffc22d053d074600081130d8a09840e88895142e27da0e8c2a7022608bcb2385530c9a518c1ae86c52b8e0b9c1558a2f144e159c30888e305be28d450984d5120e1f1c912834303fe074415e420f8aa6193436686f905ce083c20282fd0c5e183411d84ed13150bf6326820f080a1be417542f796261a72175c62f046e1832172c0b10f0907c6afb9169079a0f0c0f8894b023248b2107c553041e0984249888905430a542584241ab12099c9d68468841f530c1ae95c50aa6193436681132b921be417282c9041e0b9c1508a2d111224941d983c7021e1abc3cd8c4916520904a5486330d8209ec9d9899d0b5e4c248db859685cf012c02883ca848327941208a3485cb571432682e5250e29e2172c1132b8a26b42a9864d2c9629ac36686f90ad223941508a570c2a0b7a150c405120e0a8462442df88ea0ff441542a189b208ec11b84ef1315083e1e6928c83ff02c41e1918b04ce08dca0e95570f56083a0eac2d106aa55640ea82fd03fe1b7497f428f8d860a42107c23b041d07b636082a71f52166489985df15d1044e2a986c517260de4ae4864d0df207b4b2392411546044c0008a0684ff1b1413086e88227292c18b82db137a0a9c31b835d04fe0a842028a8d08ea1854b2e8835107a1fac3a5967d070a027c18c8343022656242b69395275a087c1478d7485430b043068c490c5e2aac54685670d6a4b6441f815715320f0c1e693c724c909fe52582c1137a0a9c116823716be055cafb928715322aac361848f0ace184435a84d50eb107b62a98b9306f20d74ae4864d0df21bbc000827f03da264c4d0887f13661acc16093930d86216414889b5081e23f425084a3091a1e6c5ab8c49136d0a4629085e883db184c148854313fa07b4402885b2c8e27fc2909267254627ec0638a0083db0a9c32686f90f522064ae8846f03da248c14fc4050c5e1832148c2a713d60d2c8c1939284ff154c37c8261124a2224516810f07660f3415f815704fe264c4d0831727261b04337427f8c6609ec4f595330d26207a13dc6c103ce166a12fd4dd0a722a82127c5390411090615382410556295a120c61508ea089e113948483fb281c5098a39133a11d430a822f06c257448fa967f064d05969c8816501f107e61a28a3883935c44b8941b5ae2228f20cac623056658f40dc8268828319a4085412f96aa284a091c8c1068e22a208dcf3102be342208ac5312bb504265b687b48197153c3178405093a1834492811b0f35031e0588531075e1e1205dc6150c6e0a9c06540a58f8e21a49a240a18a762014434894d0a01024e04980c680bf132c8b492ff05a249fa011cd59004636140288d91009e35840268d3f02d605bc0b08d33195636646a38121076e366c0c880bb009a34fc9068d3280470294699804d1a7e017c16d88ff0ee21f840278d61004601b45a38d5b03be02c41d880a11b19017e699805f1afa013c6b0804d1a7e01a45a38b651ab50296655805f1afa013c6b0804d1a7e01a46998b471ab604245b2804d1a7e013c6b08d33168e356c033802300d601b45ba82db11fe1ddc3b0811507620d5c0008417014a19ec069842b00361d9c33482bd13020d1c148929f12010456699804d1a7e013c6b08b471ab6017c6be82f706864bd2084c10905b60452084c04d1a7e013c6b08b471ab604248d141159b1a013469f88ff0ee21f84050c0511b220e441e9804d1a7e017c6be804f1ac20ed4a4780a11b3904266c6804d1a7e048407880511b2215dc3bd810681770c346c5405f809e013469f890d00be042405d8d32821304246ad811504be09546c283830035045616d80210212356c02f804f009a24346b082071a7e048c0288d9124d232ac0198d33022a0b9c3c18d8504a6006c0698bed0a320f4c6ce950f1b1904261748d3280bf34cc02f804d1a7e01446c884bd098211bc08484bf09862dbc5b982eb05be210c408856280bf017c3bb804d1a7e4e0c699405f80a236446ca83d5009e0134486886f1a7e3584103812324d2167423d847711c2017c4674109809e013469f8d6102121eec3b988ff1a65039615e801a81774c9c08a40a1897a1b846cb40798e520af202cd3bd2681006e00d8f0a807304bca5e401b80b2399c00d8fe103223f3c01c8f8b061a01e43b487810141) (ReplayFast.packedGroup 6 0xd4090825f08fa1fc43f7820504061d7400d8f7729ca0954687425f80a240c40268e7f07aa012c01180d111a2412c12f876926823b2c2928915208e142c4ab8c5d1161097e02694c91cfd093e028903107aa012c01180d1009e3e9c0268e7f23463ddc101876d1c2d044e0e881a52af2012c028965f0b92093c02580512cbe172444d88e5009e3e9c02881e70225093e44d836511c9092e2b3856912cd07460e88051009614dc232423b92f2226c0f388e483db055c46581e710fd07460d281d103da012c028965f081e14bc60785c7041224bc4b18973117e1ac492689508413069450141edaaf2280c4c741cd839a4dbc47841d1981e01444a2835d034a01a4033804b00d601b4297965f0b8e0fec305840f2af222fc0f6820910ca45843a281d1002e451495191de8413469438f86bb127507b6493891b1226245c1ac86b90c7246943588617091e2194945865d213a45841a182bf064a504498988ee83a307b449341a580a21b5c29b81d10dfe08ec39e8945034a0d741278ad5181e067410480510096597c23c83fb0c16092c4ab89130482317493a88b08497092c983850084971a3c247871f228a0d62104c051128a14dc025897d12c624bc45f89510496597c0a8860b06960822127c6ff049d06960e886ff04761cf436b81a5049f15246078016834b1b5c0e8823b0dfe1cf40d2825f030a14dc13d824f068609fc14192a3261e25cc9ec892e8507013c42990c1238e242c1aa9649118a5214450427f80a2251413f8853212a4694b5788da84ff0d0c951930f0e161c248e385d70d0a2d84477801d2d0e23e213dc5490dad097e0c2816f0a56093e02889450a6e01440258c0f2cbe11e4305833d049625f44ab807502ad092e1208963121624bc283895084831ae431c91a516c223d48a288ee834b014437f873d128a14dc0d2813b02960524120897d0612055a120c13b0a6e09044b1890b0a420d1c86a959311d5090618491a5152623d211dc73903a21bfc006420fa7261acc1608290841349d446241ff92c623d41b7888a83a3433c0e841fd8c2a014402587ed1032109cb2e809f054a119a0fcc535255d07460e8800d0e7907b645f894924ce2b544af41d18dae14dc028804b0e761ce44a2898f12f246944329161117e2524607892724ce257c207965e83830144027897d0c924b82095c531125d044e4a2897881cb1b1c09540cb8ca6019c0358273054e0392059c653011f291c006405f8aa6152c28d800d8aa6070402f800d2c8e2c345c98a7d2b922ad44f385530c9a1be404780b3082e08bc4c0835516722c644a7861915f2499c402880916da46e458f8839078604ec0658173031a2d140ed824081970d5405787ab05fe2ca40eb40b38df21934ae4800d00be29f45c99647161a023c20b8ab50592279c0fc81fd0bb60c5c3e48903100e2c7c9338af90926132a047c98115b614c40478343016202cc0c1817a811f2b6c55a82c92a4a279c2ed90c10f9e023a059c531053e0b941d3879b028a05d2047c53113020e1c1c48315062e0a9451c835501624f3c405405fac8e023cae4800d13762a840598a8b14920d9402f8a971202097c0a8924d11561ac459c8aa880bf154cae4800d1376292437c84930e9e249444482bf00be043c1d981570c7609ea059c4050c9a1be4059862703fd02ce32686f9053e003429095c9011e2aa495188590c9a292437786f90d8a14c4202890105d6032c172823b152e0e9c4b4848f05ee21ea047c00d0aa6193437c8347011e0d8417381132a9648943e491b9100e217cb2381d1080a02cc47384cd0c1e17740f6884903fe032c57641ff875e42e43e986ec83db2c0485d8a248167147429080b3160107460e885250e5907461a392252372217caa5836111ce4c3c5088b39159d044e0478347001a154c0898a69237e092cb2c8a550a3a04ec98791ad2b29044eae4800d011e2e4c1b0822f068e154c37c852111ce27d4089872503a214c452a861b02a24c3c52f885b092631845b6805f14ed07469528a5f0a720d5481141138a42466452f81510a72498a047c00d13560d7c1a385530c9a1be4b2389d7011e271c0898151129e273a089c00d2c8e275c37c864d2b920d1c4d5835f011e271c291861b112e154c0a8870b139e216424989250e9e31ac02f810f13c61b0459c93091335023e20285310a42023c059c627075e42e43e98442811f0b244ee86b10c2e07fcb16400d8aa61934a31835d03da044c0e8800d0df2591c04780b3068e0004a0f96cb10a6430410481ff064d0826161852c811f154c326946306ba098436281ed02260744059834701c624fc42f874b10b61fb442991892182023c00091ab0bce206430982090dd216bc32c847523022652104c315070d023e04789a3134e53f4933839d28f226920f6c55303831cc41bc8c8a81670a9c059400d83820a942a981ed06f20324476800d22ca57b20f6c1c1054e044c0e885530c9a1b1413081ed250e26a410480c7134508261a38525127e216c42c88190f5e0e842d786e910464ecc18a82ef132107b6153864d28c60d741a382c9018e591c00080e3127e216442987af18d6462486091ab0bce17b40f689c3132a4a1c42486b3062e0bc44e28a810d820c420f6c347127e216c40c87ed0c2611d42118659073a2cd2059c3470c261bd431b822f06c2)) (q (ReplayFast.packedGroup 6 0x563447c405180a2013c970408782b2014402789051136239416486bd22ea4d7443488670f5231ac02692e10475013631e828107061fda010c0172aa10076482801d0a424f2c47a4017802e0134010851d010e027404b401781ca0134010851d010e027400b801f0e32019c028804b00d61cf42028113057a1944866819d03f9044e1aa80b1231a4be408940e5809a008428e8087013a18bc00b409d82360102043c021009a021c45481531162148428f88c106a622b2043c12b004201340438097981e005e00b8153120a14944774087803e1c6439e804100ce01b4245802100d6021c04b8651057a4634104801a812f1014028804b0d4611b448289010246055c29b86b30c6a184cb624087880a007c020846f00a2013c32486a30b52241448081230b5e025a010c04d0276007c020806700a2013c025806d06c6021c09581bb262e46e4436916b01ca008424584050c9216b423686b72c25008638c8051004205f40d2809d0d9e1224461893683772304290814b116105f611a82b30c8a4922072c9790a420392095d2b10099046e38a92a12c2a19b439b40e58296255a043c087009a007c09d8309091214dc28e948100d2019c035806d24d6005c85d88d2810f0d54026851d290204ec00f8719010e00044c0926b002e577404e4087809a06141aa851d29020104034806700d605f4058801708a6112437d850f2796075c3e98c930dc24eca026c1490296013429b813b003e433c04388f50612257a043c537010e241440096af1195021e1b181bb0f7e153c4a4404d81ca058c095818300a2012c026811b1c22410c73c902d1b0e021c06680f1024213049a880b48257007c0a4836706c6232a072c13b003e0144026956f029605241ae80e5003a23d426d87bf11e50396ab7814b027604ac299801f01ca257c17988d4825755bc1ae812b237221b400f8041038245ac4ab81cd2d3e41fc0ff895a839b013c29e91691265070629d91b910da1f244038502825755bc1ae812b03823d6203cc0790915070629d801e81cb0d743df88bf01c904ae00f804f262e22c4a40835512be0d1c24482f306563e644aa81cd03be3dc2072c1bb1291007e0e880410256007c0728737125e1c9c28f840f12c5039600f812b03a203948df896281cb1484867898e803f04ac0e8801f008211bc028804b2a1a07044b181f90e6e24bc33b873b131e039430d8539091e05448618343013e580a0fcc1d10382258c020812b08de0144025804d08fe10144c390cd114214c445f89510a72123c74b9063097a187a0e0d26b0257074400f804102561cec4c7853708de303c4978525230a303c497861b0a4a1d1429384cd12c61bdc485412b808207440e0806700da122c09581f9131d04ae0e889870b2601042378613025647244b986b12d3a16c441b88350fbe1d142bf92a3073a1474172412b80d601b409541ff80a2013c338963883a3007c39c855305cd032e0358069063e019c15e804f03a2032c4ba88e1117a225c1a5831703ce0d447c640cb80d601a418f80cb06a221cc43c834b03fd0746027898111ca230418b889b04760a9c7c14123824607441a2890484132404153887e83ff013c0268e751f3a0c2c7f541fd809e012c11a82a283a30d2c09141a580a2013c0ff401f9406007a095c0c70ba9007e072804115aa258c891898f02560694290805120ca013474d846f0a7212f400f80c7125d0696290805120ca013474d846f12e64a8c42e8749117e254429c8b7c8257448c56a8531125e069409588c516ce07f2095c04100ce01b40e89123131e1acc0958ad512c60824020846f0a6242d4497839d0776496a104c5c7025507fe2dd963883fb0104033806d03a314c4245412b95aa448c09581a5931e258c29089732546214c8c4926701cb22fc4a840418412069402081d101960394450804b00a21b5c1d181ff0ad606447a740e580a2012c0fe83a303fa0694020820903a2092c07282a50c6a014402588bb0dae07fc29b835d2d3e21a440c965d214e249a072c1fd04f60694020820903a21bfc00b86d703fe14dc1ae85a106860d1c07295b10482055a125c1fd009e012c0288b5883fb09ec0d280410412074431a80cb00ce01ac15e888b0a76092c44184750a3e0ff417d80a111360d6c0fe424ba31a21fc03a92231135080e36385aa83a3080c4c0805100960742101c6d70a9e1b5c4c3804f128215244ad8075280e24043598149110a22f4aaa92d483ff014402585c92a21074645d90a6822721fc0658900808306940e881130082092c4b291c700960144b2f85c9081e07fc101890b10fe18f423c895311e5080e1b18202849701040e8824b00a2012c607965f125e17241b48882849707444b2404183a2259408981d1034a0104101c04b00a2597c2e488a1081e258c607892f0c36182c1fd86d70a6e190c377894516f2070412589730c761ac445f89510d7e49b4247920b0686201440185ef108608bc15f8339121501060e881a51c2e093c16d81d1034a40ec028903107aa012c01180d1009e3e9c0268e7f0226194c0348067008201ac036803511a2048447f904b0ee21ddc3b287e5178616749a0847d209a08141018ecb0a4a245400d904723fe19942858b7923bd093e0e881a52076014481883d50096008c068804f1f4e013473f81130ca6010412793e91c2e) (q (ReplayFast.packedGroup 6 0x4b40c38189202a38246c2808b01d20fd480d800f003609f406780b700261da41ec87752052083c1118feb0ea23dca007d01b044a003c61d802d05ee50847f590291f3a1e9c1838060802700d46c2808b0402012405a80590ed2004c3a981271fd608a4112821b205209dc3a38f9c81fb05fc75f80ef099e406c25b820d204e407c0c38d850ede405c2ab84ab204903ee0b1902481df04b408e817f1d7e03ec6828e0918b6061c6c280cd26821da40778feb0db2218a07dc0fd01f605fc75f820d204e03840c3818902aa40540b690250a2a13e43818557203e4d2497281eb10fa29b45c28a29022e44d2077c77501de049c083420d83163caa06acfeb041a03547b9428d889a407a0cdc3810035044622884552036409c79581871c1239d42608a8081ab3fac62d8207042208547ce8fc7051a40a2051d4eb2881015e0c68181202a3afc18681110f3e224a019d01f1a0a04cc07387dd006640a43a6819b00ae406a019cd05203e013c05187dd203e3414027901b00660fc402bd017083a537a019d01b1c12408480f8d0501aa00cc094851905fa107c812805702c63afa02bc76100ae3412180d4b91b090bf63b0901f01aa531475f8163178d028e3ee876101aa0fac1f39021202e107441880a2851b595c9e7828c85ef087c02840eb844a0fbc07580628433086402842f1a6d65392177c85b10d2181441742e7820600c20e4c2b3046a581a0dac1c903690b7e1af83172b710b1e1a8954e857b2b8497f8afe843b0874501429d8b8e17ca10ec7390e6a2ad20d5c485039903060a98485018206ac884829c83a3087403f81d0856b0d2c0ebc521066500360eb89b3057a075c4d982b5137658344de82c710a6425400689bf0a760b7a163c2b513760b9c4db93d913620b1c92d42e783ae26ccb4d92a32c2e26d216fd1a50d950ad60eb89b3056a0af6b2589b4856b00044c982b5001a26fc29d82bd0d66209435e89a0857b075c4d9851d217e26d429082b483af00344df853d219e26f435d81d7137620bc43287450579075e00689bf219e26f41639407136a052c2a48ba503ad0b1e35986b113262d9c4db42bda7260af215ad0cf1379003615a919917b61ce400642b5ac8e26d44d985390a9626ec5018735137a184c2b882b4857b00044c942b59362101415a82b788de282a15ac52109925adc1a589b72176264a138c7ff04e10ab629d825e80db08dcabf40298c92555a012c029004a02a403642a381fe05ca14cc6350a7611d49974291888e1832141cf171e2a156478d428183fa01a213fd6df161e14e457d427b868e0d84153827b0fa20e2213dc347130909e62fc820f20cd09c631e96a684bf0b0c1a2856e84b70a9c00d4017802e144a127c0170935053e00b814e8497005c3cd4241802e286a11dc01709ad021600b8084843b005c59d420f802e3162105c017179d082600b84f083ff005c12d41fd802e13ba0fcc017068107b600b882883bf005c2d141d7802e08720e8c0170ebd073600b87aa8133005c04c40d9802e03620e5c0171015070600b82b48377005c20541b7802e1a220d2c017080d01c600b80708343005c163419d802e06820cdc017055905f600b8934807f005c01f415d802e138a007c017001d054e00b843a8257005c2094123802e2d1208dc0170a2d044e00b8b4081cb005c59e40cb802e2cb204ec0171671025e00b8b12810f005c5594083802e09c203cc017155d01b600b8a9480d7005c8494069802e262a033c01712f5014600b896c809f005c426404b802e25aa020c01712d100c600b80308047005c0414021a88e14141fe8358803f1b0c107401d89d2157a00bd0cf00a2008400f88e506ce0074460801712f218e48b5886718d65b7411d8023120a01041a195b28083013c02591d1054a0dcc14c402380420074460801f009e066c9f991d1045a0a94b264021803a007c00b805100420c8403381230d661c14161802311b500860208051003a01ac034831f003e005c237806d117222a445280210c721bf403c836722de475445a886b0b8e1d2485b8239246e56b426284e50892164493588b080db0144359806d1196236c03c801f0082013c23f8885119e21e41b491b080f3014400e801f0e32013c39e888501950146324805080db0d2c359801f0d7a0d9ca98837500f201b48ea96af0c6214dc29d805112ae25d40ab89e902b901b618b82c106961acc43388650f5e31ac3a2935305e24c2490a8f6700d901e61b38375062e0b0435e834b0d6618e48b58a71175a219c3d78c6b26a60bc490a806d841606dc0e5406780420adc45c40238d7254a2010c5210a4a22c484588ac803b008404b801d003e013c025835d02b21944151401d812e0074020806706aa008c8c540678c861cda011c5fd00ce01ac036866900f1007604b801f0e32010400e9249113e012c01182730082019c03682b30fc6122c0588b530e51007604b8021002e007c043890500a20072043c09d0d7a0b24043889b00ea1a0c445908b1105021e117935d068e021a04ec8e510f201d43e188d50c26186c4708711119d025e010801f0e320104027804b045a18041aa823502b20dec0438097119621e41a390151f2e35fc44f82791f85025e00f86bd004208b43008235010e0564028801d068e0b249f9935d0c72224200ec01f003a07b40ab916f2daa) (ReplayFast.packedGroup 6 0x114e013802b0ae9113e31d86c12ac904ae286812a825f433c09741b5a19e06d2221d0cf1381110686787b2887f433c5c940d5a19e035221dd0cf2ae110e68678c5681c7433c0714147a19e051a06fd0cf01bd10ce8678c8a8863433cade442ba19e59aa213d0cf2af9107e8679202883b433c8fa4413a19e478a207d0cf23f1102e867898c880f433c58e43f3a19e26221f8d0cf14f10fb68678a4a87d7433c53543e1a19e29821eed0cf13b10f5686789e487a7433c4ce43d1a19e27421e7d0cf128d0f3686789428797433c54c43c7a19e281a1e2d0cf15450efe8678ae68777433c58443b9a19e28e21dbd0cf13590ed68678af48763433c57e43afa19e2ae21d6d0cf15f10ea68678a7c8747433c58c43a1a19e279a1c8d0cf15bd0e3e8678b24871b433c55a4381a19e2c421bcd0cf16190dde86789f686eb433c51e4365a19e28721add0cf144d0d5e8678a3486a7433c56d4341a19e272219fd0cf15950cf68678a568673433c5094333a19e2a32195d0cf15ad0c968678b028647433c4ef431fa19e2b42188d0cf145d0c368678aee8617433c555430781a6474a180c6df279507165b294bd03890b5e16b803085fb10cc17041ef8c8a07040f742f9a0fe20ec83942f795ee274c0f38a6285eb0d1418b945523550bb642a8a8e856b2c3c0008a28820f03cc9158106853f087c9c0429b8c9a0a7a113c46f0c22089a120c54f04810a6635086d905fd0a3641082fe826304c43f442878e06331a13ec4e50a3a156c3a0818d206d09de16481e70c7644c2131c6c70051047635c811c84af0c5438b4255829652fa02dc05b0b49093e16195e2844b0d54007421390721f2ca08421182de12ba106c64f25e200ea103c059095d07ae25881cb802a12d20ddc6c9049d06e61aa817a833b02c43db40ed807203b20cdc6532729065e2e1807f00f6192c5a78209077e07d401840938ca2024a0c4d553002d05f60be805f14e905f60be90cf14e505f60c48a4502fa4d64532417d82fa294c48a835d032d05f6290853b031229140cb835d1776056c43288070e8a0ad4298817d13e1065e0c491c71489062656a807514c905fe94a80b101f1055612a8172825b04b429e934a81c3385c1768f768187153c444408382aa08e40bf81892aa20cfc1bb8197219e030c131819501060b140ce873c818705540bf818d032e02c407082c727221e54061419782aa062411c833f02da463a0cac13316c906260af815482ff05fc0aa40838446020a0bfc15f265505e60a4817882ab05fc0aa82392c06433c39e823904ce0524aa984f5276e0cfc5b28bcd04460b120bfc23927f2099c0bf81bd02920cfa0bfc2392c0605fc0aa90cf0e7a029a0bfc1550472580c867873d08d60cfca698163095d05de36390da82ab042c1bb95f32555051eb3396eb15bd04b64ed853913a504a60db962e823b16c420c41178d76123c94988530e16175c2ee927c822301bc3b3829c821b147c14c40fd8d62231a07dc049008e3eb2078c6f5108903be322819481ab0c845a540b78d7a02da05ac0b1016902561698094804b0d5401240938136024a014c02f0051034610b8930819f13b49fe40b786da25fa05ac5310395025629881ba81170f9c04a4061921a35f202cc4f309ea008a022c145028e00c201ac3ad03be42d2019c2f505f1004e34d86a509b9003e02b9021001e39d402c8a19097a406c009845f1b09004e02b9021001e39d402c84bd2036286400980d10519004e0078e751c1203c4090810700ae40840078e7500b212f480d8061203e156481383e11c12048401a804518b61ddc2ce80131fd6290c1038211042a3dcc7ce8fc7205206e45d5845d04ae1164143860c8027003c73a80451c1200d409080572042018480f83e10eee167402c84bd203612dc5e38f2b0066006c1098205002501860078057204239d405a901b097a38240458f2b01d203c409080450eaa018480b937111ed02d602b800f1cea38242268a191501022e02b90211c12003c73a84e7150101861f7820101aa04cc0114057801e39d40459027016a3afc02b901f1c1203c40908f2b020e2a0490687710eee13043b2877d20360fac0308feb113a0c2c80a8f9d031a08644ae8d84816b022c8138057203e155c07d8f2a8117015c80f800f1cea3824078812101163cac0c0815f1b0a341408680fa81173cac02b901f1d7e003c73a8e0901e20484083920d0ee21d943c4818f0322361480a808b016a0dac5a640b581a251da019c16d006501860078e751c12048401a8045009e1b8400d902901ae0f8c3cc40579e56003c73a8e0901e2048408387710eca015c0b68d0502220c0202bc0b502ee409405a8ebf001e39d4704812100ae40540c681911b0a409c04584f9182a59cc80d84b700c1015e1fa80e9026a008c0078e751c12048405b808512c207345b2801b1f3a3dcc14d80571b0902de0078e751c123fac0cb87a7043e066a05ac0b5096e016205ac0b5030a3caa05ac0b502c63caa05ad027001e39d405a901b0982016205acf2b00c30fd409a80e9004610fc1cc844f169208240f983dc80b338240078a811ce9004e81491091f39003e795820d02fe3afc00790211c1204a40798059020e1dd40b68d05030e004c6c24059a042409c2aa902480271da4a5c400f81fa0fd4595817f1d7e03bc26884cf096e))))) (q (q (q (ReplayFast.packedGroup 6 0x2a402e88df0966010411b81c480f31b7c0b5807b00ba17d43048078810f015c8e340838dbe1b8434080e709e6021a03dc16b02de106a032c6d90dbe1b848d3804f024614c4110817e80af0194041818d026a1b7c37083c31456015c027896102d6209c07481910c9203e423440658106063436f86d900ae13b40b5819100f603940b7808107325434032807880f701ec07494a308ca327c92c41d781d2075a041c083031a06cc0c881cd01020392102c53b0b81020e36f8083026a49cc00d4083854a063409a81910db2020c0ca94bd0409020e1528343010508161a187950e560992097c12f068a0b1a0ebc0e701b615320e1c60b2c51055603b800e81c30384007414daca221a43ea414180ee14ec106807510ca151a08fc077041a16d208dc64906ad03f6404885f03ad037e03b8150819f04ec28e928280ef033c1378017019e052403b40a78a4a037a03bc26f0386096443880cf01fa0d0cad893b7029a471c08d80770322020a03bc6c9014e01dc1708ba5048258ac140411b8ada48fa07ec343019e56c413781c304b221c408d834b238e42dc1ae82bf0d4224f407e862909b2162c92284a10b12048c0aa84d90686006c9fc80af0f3a3cf477c8f4f0046011c10280d707b6047c2f08dd481fb03f40a3814084df033caa88149019d096611d80ce81fb096450289ef132e288429280fc84b324542f18a0f13da185c4f9421d85762a9a0e1d5c9019d050650f849b146209644fc411b819e0d0c17140cf843a027406784950a5612cc60c93d528fd033e1a3821d013a046c54e80011542050402f81c30a6e21d408a8493058e033c2928157050e45ba0e1c11b068e087404e8a9d0d62000455081c324b64a8c163851d2bb5070e1a3811b0e86050208dc141043a00041a381c30a620b1c08d891506ce292208dc1410386046c29d84b702820d1c29882c7228a5abc8d28bb902ad046e1a381c30a62050410e809d285a046a0e1c141043a0274000834703864a94a1695db02370b1c8a296af148a046c52041c3955214ecb4d8853212a1ef20a0c34700be087404e8aad00022adc1a18141254621743a4811504de0b1c0e1887c828314742928521058e08940588bc5029e0504388426f80be0d1c10e8001156e0d0c08a82c70a4a09bc8f3822484df000455b809d155a045416381c3001a1494358924f10a6462442d87ed0c2e499c54d82ef013e09bc15bc46f056e53f2137c09d155a1ac40008ab7022a0b1c927885b1036188c38e82a5056e1ac430b94f10afe071c2d78305060609bc97f8315057e08b40ab844f14990bbe1fe8429056f0e74a3c41c38a4a1ac4927885b0fda185c31182352a5e0acc389809f04d20894b3e81c708de070c8ff421d868e0d2c10e82b7058e12fc455805f036a14ec17d42b7856e5c4425f808e856f0adc25f8719068e0d2c10e88710a421ca42988c9a856f0d1c00684bf1156184c1a5821d0a4214ec1778819080a0adcae844bf868e0d2c10e834300be06d4290853b097e27ec05895dd001a5aac400813b0a6205ea25fc05f036a0d1c1a5821d122a0d9c4f544b98002005a252c1db00b1128e29f8116876b0d1c31e83b516c2214c342870883ff1b1c0ff86e4869323344328349268a46b485844a1847218a426c912f2a89122629d853d077d0ed6117836f0c7a46ba1d9c3b30b2a53bc1da4333950239e2106d1610e8a075a085c20d02150b8e2958112843b2b544ff41c38b5e180a095c14b27965964a5f86d10255046e171853d0d761c7c163821d0d62070c38c82870d7646940ab871b0c7a003465081f50a56152408d421d8ca608741d786bb0a7a194c10e83af08261c7a171c2c710ca45841718ad524ce0f12171c8650e8a25c4163ca3f0666017c54786bd058e2a1c358848909422a14b25835905c614742a2448995160b1c543805f151e0ccc24488650e8a4a8c28e969b0a8a2a12244c62322ea2d6cb57800d02ae08d48d9871328590b1e02f8a8f066612244fd86b316aa0d9ca988a8b00de071c9a987ad0f5e425442c82c6894314ec29088248913150402f8a8f0d7a0ccc0ab848910462d9c2d78a8b0c26311cb6a8419001a078c152849d8ca208d4643448980be0d9c54742c78e0e175c8ea42b585a6040a0e9c5cf03a61632112c2c7145202741638a29056a0e0424d8aa5068e2c1435886171ece216c429881b218208941ce8585038e29b459191ab045a0d5431182b304d108961c0849b154a0d1c1128b051ece214c860885b0fda185c15a82c7145207ac36d84f309ea29b42448b2323562b340a38645038217b41cf83552c3a54ba112c49b154a0e041a382c7044a28a224dc2c72aa628a215ac2b5058f126c1638b0f093a5a444ed449d870229ec53642c7893a0e0416d849b002e2b3430d834b0d661c1c42c885f0f5e1d2c536831726a60e140e382a5058d12761d2849b850e126c18b8a6c89370e041a58aa5119a307a245c2c12b5512261c08aa5068e5784591447d88fa3a4c54f8e9688fb11f483b84c120bd11f654f92c288f73f341c18ff088f30654133446b92720d1443a40ab8bea182413440958a62188417f803f0d4e02540558667013605ea233cf5d1d36062c233907920fe1564838446781d2144222fc6e7041e1b8a079c0f32456567a22ec38d05920ea222cc6ad184e01020d5c4830355) (ReplayFast.packedGroup 6 0xd401f40a3814600fa0e8c1d1007d0306060803e8393072401f40e581ca00fa08ac115007d010e021803e893715cc01f423b847600fa220c65308810a7614e803e8933304c01f4245848a00fa243c653172d1216b01803e8907194c2b6447f8bee00fa23dc62d007d11e6af3803e8033006401f41df83be00fa170c65305c1117645b803e8813102401f445b8eb600fa22cc7a1007d07060e0803e889f2d9c01f41b7836e00fa222d569007d10fe323803e886717c401f44318ca610ca215c653220d109e329942e88372ee401f43f9974600fa1edc8b3007d01be037803e87b314a401f43c3a9d600fa1dcd637007d054e0a9803e875b251401f43a9adce00fa1d1c6532dc10e86a18803e873f54bc01f439ba33e00fa1c7c431007d0e36af7803e8717592401f437fabba00fa1bcd5db007d0dc6329842686df1c3c01f436daa9e00fa1b5d19d007d0d4e1cf803e869b52dc01f434ba7b200fa1a3c65327590cd632993148667194c9d2432fa36600fa181d0c9007d0bee921803e85eb25bc01f42f1a23600fa177cca1007d0ba68fb803e85c716e401f42dfa39600fa16bc5bb007d0aee2e3803e8573194c43842b58b7e00fa159c739007d0a6e33a803e851719cc01f42898ce200fa142c66d007d0a06335803e84ff199c01f42798cc600fa137c645007d0996321803e84b318fc01f42438c4600fa120c621007d08fe30e803e847b174c01f42298ba200fa0fbc2b3007d07c633b803e83df121401f41ed890600fa0ddc47f007d064e15c803e8313121c01f415f8cfa00fa0a5c679007d047e340803e80c714ec031411d8476471c041c351029200fc04195c906ba21c40aa83b7281e062485b886b06821ab43a4847527e20f74071853b0ac1020eae480831039045e16a82d681f3184408e40f385860bd202dc6a100b5021e2a7808681e301dc8b640ab86da02aa03cc0a700f103be1aa845881db02040f740e98d4224f2072c23d01dd02fe03b8a7081531be414d407f89320ad201ac07f0069023e1a282de809b0da4026408782ba07c2031c521023d00fe047803f00c600fc0438871247d021e01f88710a1208a45d7807b8a9e249201fc08f00f613dc13f803f0a42021c57d811f06ce297a043c07b007e037c03d84f704fe00fc29080870d6202a403b811681532b740638b1a810f01ec01f852121422b74298808703122ada043c03f00f6428403b870910b221c464b848f01e229fa041c07710e20d44007407b95aa00fc03b80bf1542572458780bf1542021c01f8083144a1acc03d885910a631ac84a96dd22ea078c44289d681072c3c05f8aa1010e02a457286c301ca0dcc4eb95f510ca1d1404140e5817e4a7c55040bf811e2c3c05f835f010d02fe04382c901522b943619605010502ae3d88c6b215a219c89385e72d4502a6b2580ab161e02a4043803f00ee02fc4eb917510ca1d1403d8f670d662c041a68a24817f5a4405440abab9202a601f80772c9602a404188532182571432f40a9ac962a84b2584ed161e124c043803f095e1474179408795aa29a203dc03f1ece1c1c580861b00f5020e01f8f672df22c0403dc0c7159101560a581ba80930b3c516403f809201541c6803f068a0ee4031c493013a13b4998854f129d0126047838f10e2003c02483a906aa17341dc4055807e153c02a95c910e1015601f83a902920124330838f06ce1af4b57886718d655441dc9309021e2492024c049011e10ac1c74049ac9600fe1d4803f009257241c74049807e0eb456a837900920e841b881d903120d4a024c03f047e0eb456a83790a7e1b0c1b3871f10ce31ac44281e3242a5afc1dc403f875a023c1c7838d06da00fc1a981d915aa0de201fc08f071e0eb429e838d06da1174361871f10ca4584856803f13720de41978849027617b4298912706860e6a01fc08f071e0eb4317851d137202c41bc848f174a031c172958307460eac240828b07720d540e6803e808f1aec1f04007862a45ac436874b07160a94432916100ee011c8e3816d02be02c456a812f000e499c28f853b208638440c58332808f0d0c23c400786860d6c1a2932b0789000e0238049050a067c06493d700be02fc06482850006086c96283c300c5000e0648003010601ec0038ec71fe23dd42bc8e128007032400140499dea061c1424003850a067c1428047030e3bd404180870006012414292d501d9012637e845a800701240418ecd04860c840018055009207dc9eb821b1ef23ffc70d82e901e5021e1428083033e4caa041c193050901ee43b807b11920dbc474407b90ee0dc41b589088017002cb2f40798672147c1ad40658c86120c1fc889880bb11ec80840578dbe0174042805704f203a409a83f5004608848f7816b2c0d015e02e807901d20fd409a80230db21b7c110820112c202141078057291210fcaf68a2b0a620e6400d91c7066e02c443e8609209a343c70b9031105a034c1ec806480f3017436f820f0a1101963b68e7e80bb1b7c02e86e10a11017637086df0db2469c027806500ba0d6402f808300ae0c5403c800f02d601ec56e853d17ca295203dc01b026a1394153828900f607b44e5407b80361aec29e90c7088a195c0c782f11b3901e600d807706fe0cd41a9405d80ca1b6436f86e1026a469c02780870366048c0e68221276601e413380ab02da)) (q (ReplayFast.packedGroup 6 0x5c7198cc31b4e39f404493750f9a0f943b884eb0f1214e40a1401789762a046db855901ea383401384511c15000e0d480171cf63b1c07a81af000600ac02b8ff11c2600cc81b904b0db641241f1821500ae3fc473d84f3241a31bc49580d704323f32019ce1300ae3fc473d83f5270648343bb892b0ec208647e68383202205ac6178d0a805706bc00b8e7b1d8e03d4821903f04fa40fc0138451205d009e092947d07ae12f43fc4017924a017c0d481af002e52b406480270056148429d83b0805727341df852506b242441bc827b10e9009e013802b1c65009e0d884bb006611440138557206500ce2608ec1005713e429e8224804f015c06280db168611442308399169207fc1048c75008210c421f84b3053a0a5200bc1a9035e036c73c94ad0362032400b84bb098240f48168057168611447088201206a4e0c1cc87770b2617140ff87f3208a10c41f185b6802f005c096853b076201dc807909106aa21d44738938802f08944e683bf076a424454840139502122a008c35102a9002628e8113028d00162988005073a0b92002c02b004e0a940028343002e004c30880090b5e10841e3837506c6189420c88370d0a1f7c2bf4009804e002415782b100b200ac00882b90dc500260138011007600cc00484830dc900ee0138531016218bc0fc95828067009c00884830dd100ae0028027049202a2013c033002200141a180130c22031c29880b10c5e00ec11a81f30c9609ac0f09381038e15f4017802700562ccc2d381970b5e01141ce888d0b061f7c41b806b0df210bc315837480d728b435540458a620b9201dc033002200141a18013018e14c4317803b0afa093417281c7073a22341e982a700360024022806b0b5e55cc10185fd145a022a035c6110b064f44abb4045a70206f45bb403b8a6202c4239884f065a05fc05683a70c12092c02080ff0d3a4cc40ba80092692015c07485c5045500ce00880050686005c0638531016200ec239884f065a02b41d38609046a092c02086af01fe1a749988175227e0984004887d06f6015c01984428013002415c403b800a09340548011016214c4063806b008a00ec15c876280d7088c2158427059e01ac1fb843c808b011411184a10856109c03584ac808b12bc01dc4f505722d9437240118a624e8c36486c5002e0ae401d86c70d3e1a6c00280130db21b5400887290209004615c82a5018e14c4058816109660e641d380450afa03ec4908729057221f41bd8d0f1fea3b2c70b904d01a6049c2d98010808b02c4427817f046a092cb3d822b269100ee362869f000a005c298803b02c2084409a805718321b4400d8253034a086443e837b0b1d00ee36280170572006c01d84f509e6069443e837b1e6900ee29893a2800b005c0098531008a01cc04193a3002e004c022807301060a9430880c70162001401d829f0d520212002c62f0146125495491bf029e0012051c017002618440228073054a020c042c2b9001e1b8c0da85af00ee18d431283c706b620cc84a872081070a9430884f509da13cc15c81a5001e2b540da846b00ee0564b4f83c707a603e4434822f02362cdc1ab40738a6202c405a814502f5011606380b10d8a0984022826d04ce01cc11086e8808b011429880b101ce042c0bd8183030a518a022c53104c2125c36286f901620a8c12580a88027031c1888017140209ec4cc8013144201d40598a30802708d43178712800f01140428007228e004c240808306f62fcc394408386e6020c199825a810b001c8a38137010a0fd4022848112c2028c24e837a814701141fa8481039a028c09b8b65010a034421b95450dfa0cc422581ac81a305e4198884e814714c4022c01300020b82009c23b000e017c132934f06f6004c14d820f176258f417183db02ca0dba009c00700be0e841bd40078dbe001c37e86090df2004c9a7837b094e0ae41f481f10356593410d90f10246069c1e481f50089026e04d843b18060dd448c8c4a81370a9c0334007800e02cc15c40678c6a297455d40078da61b7c36e82b3037609fc0f8828500ce001c1bd934f0c1a070c2068447043603442d28c230146072c34e400780ce07b40d5828504fe0acc36986df0dba182c003837b052659e424f8a2b05b1001e00381a90356019c142827f05661b4c36f87930136133a033c2390dbe1b4c13f828500ce06ac159844b0c1a104420681170d3a065409981ad002a02620cac40d0822045c0e2804080cf4cec26d80670521001e0f781ed026625840f895ed0dba28ac0d5819503760acc36986df0602471c43e892505b2001c17b816f02da099a003c87d062a051c03c80e314ba1cbc003834502ad0bde7d0847d205a41142ca835905ee0ecc48a8ae2899f516434e8015046e082a266c2bb08110b3e1118b2684db18bc058853104da485a10fc34f001e0d3c16786fd03bf000415980150519033e85e80cf217d00d601a823f03be008c2c6821f02bd132e0f182ee80931bf402444c98572003a1cac395293e1ba2262c33d062e0ce2261c35b062e0faa01fd645007d020e32980828017002c01f406580ca00fa0ebc1d7007d042e329810a835706ac01f43b3876600fa04ac095007d087610e803e81db03b401f42fd8ca60bf225fc603007d0bb632982ec896f324401f44a18ca62e52094c129007d0446088803e806b) (q (ReplayFast.packedGroup 6 0x216c40c807f014618dc153965d002101feb4880770c2614843858853212a007c03f814100c62e1cab6835d148202f4043407f81660ae403b84c904e6184c290870b10a642548c4885b0fda007c56a80c90106002417683a32b4a2a6c3f184ed00fe3562051c11d0019020e13980ba803f000419080b300ee184c29080750e16214c86084e10bb6028c05c89af0106007c4e940b980ee184c290870b10a643040598075064213842ed82b9019208d405c8009017702c412e8728817301dc30985210e16214c8608075064213842ed885f0e9621643d7885b0fda0ae423a81512b4a287c531809f0fc61acc18b808f1b32365417e8d7c814701dc309870b10a64304059832109c2176c15c84c909da153c05180c900fe17640b88ce50fc6356203fc16b02de12a403f40a380ee184c385885321820c8427085db10be1d2c4d7808310fa4bca008c0110011020e0b4899e8073078c01c881680230044000800500ee028c0068083103d028e30985210002001418d80750fea01dc42d881b0d6614c406382e50106017c1ce857f13c1020e298862f0162105c290893f10b6184c3798083080a560c05982b9052e325c64d845708a2112c22a81cf05d6040406c822d20fe006c0a2865509fe3b5a041c0b309910046ae4801080e34f2c1d786f5076201540048381028e0ff429c9267100a200c40487ed18d646e45d2808306ea07ac227835501de0e7414a8c4b01aa101c25783ad00e2186460181b1036605b42118153073e11bc22e881d054a1e92041d485103a07dc11a8c4b01aa5934361957a80e30ff41d883af089e0d5420386190852027c0b9839f0276084c40e405580aa592c05982b900e2002423a8147000206d4007807f02de3d3c05982b900020b8491f407f801211d42339071021e546c2a784870bb101c6276805581660ec456a800908ea02cc1f9840b075e18541c0814707fa14e4933848f218620148c487ed1032203421180550bce08ccb2e8659003a0aa403f40558c2a0ff423a9267100a1fb4211839d075e1bd402a8b8d2bfe15a420382dd180501561d78637103a18cc601848f18961b0c02a8c4b01aa10543e28c6b0f72485420381e318490156000837480930f4493383dc808b147c05d40098012011402f839080130154163835100be01140388a150d66012402a82c700ee002426492cf2db20d740418a5880e3015416395a30093017c022814700aa0b1c1d2805f008a296402f80450146217c3a5807700e20d640248a15062e0e141528055058e017c022913d13960a9c11d404980aa0124163407180be01145668055125224b44299189288e212409d8401080601c416582cd2d1901c602f8045159a01541638077051e1acc50a834f2572087c0d086df001d015602f8077008a015452c82c906be2b5456681470a72028c07e8853237246245c4832680ab015428e80a310a6430402f8077008a296491280711395028e02f804500ee4b3c7b38a15013a2b4a038c07700be011452c835f00aa14745ae885918d646ac11682c900e20d6201fc355007d01c6022854f0186057449283c115b2043c08c81a50d8259b41894055a54a0d62022c04500aa08ea030c3690239015602a80450e32004615c8010808b01841638055008a1c140388ad5141901c6163807500a901160308045058e27b402a88c306b20d8c3598075019e2942030c2c700aa1c641aa806100ee01d4264800f14a21bec18093cf089e032c0be836f0c2e1f0c4d14061858e0d5402a82f300aa01dc0008055001e53d4358812b089e1484563405580aa0d5419e8055068601c4163836705921af4acd8c6b26ba0d040308339018a4852038c35100ab02e4aa98061048602e4163844f00aa01c41a0826f046a07dc10e8269004a076c0778059096211641cb84c706de073435382fe807f08d412181f704d2076c94c8025043a1b240fe80a303f60e2c01f81a3033e260a051c3b905de0ad40e680a280e30cf41b386bd0e3e2194856886718d621a43d48061244a00f413b807080ab14ec29e833f00aa0d6205cc33d067202e432082c6818b078c060c23503ee593205cc339017256c41a040b980c20cf41b386bd2bca219c635921511ae01c60f180c080c30cf41b387190c6a0ae406884c901720b1c0a495b106825a2c1539553057e1a84074801b067213145d68483066a066c08786e70dca3ae403880dd018a33f4231806081a30cf4ab6886718d618d41b386bd06860d5419c921523a2078c15282a7093a0d02062c3410dfa0cf435e914310d246d443386f10b5e3ea419586c70b7a0c7c457848d091e1a741ac82d52bed0306177832a81730c84000812e816b06dc22e4097812e0b9a056ca09071502a684a88dd22ea0032051c6e902ee1e8a045c02f08a502269f18924810b01dc2514083862e216442f87af0e964d4c1c281c7054a0db203fc3df060d01ae06082290381011616382c3171d00ee0fb963c80673cac0e7844480570dac00bc0172096410473f84bb1502385a00bc003002a06a40b68925057212c400b8e7b1d8e40fc7098d0b270602e43bb902f0ec244941f38c2f056a0e540278fcc802f000c00a81a909620ae4b2c816d02de249413281af036206cc0628153002e3b0c73b8c631c1e341c80680890242041c5408321098211ac815807f03be016c892401791b2) (ReplayFast.packedGroup 6 0x144103809529a500a6014801b0002147420b851f0a4a019c04380f9254a12241f5802b01c6013401e84cb077500ae0fb823500fd00a628e84951832027425993d504a900663a2820d1ece046cb7c800923922a741b183490612288409d80b10371005e00b81910a6200540668029031a064400081b303620994038803508ca0a5425880590da20062014c001036206cc0a9818d03220994038847f08d1005e00a816f0366005c258805700b200a40ed83048053005400b84b109e600040d881b302a605bc0b680b5000206c42988015002e12c401580290d420afc353805709ca006c03680cd0012058c0b7851d08de07a42b2880f215a015406487e9035d015602a805d0216045c2ed8106805714c400a8017096213cc000816f02da00ac04086d103d21a743048484810300040d8806a805700040d881b302a602d200bc001036206cc00d806d0a62058c0b7816d095603f400b812307de0e7c079802b030e119200bc06d01fe02042558001036206cc0a9816302de05b405a8c01002e061c20440ff800206c40d9815303b903f60a9842c819b00040d981b102a613b4a3c8889129e0f0c917822117e901b6298854f02de05b4000839f0316063c00d816302de05b407980cd00ee05b40b78163031e062c00d80f3019a005400485370a3a00041218ba501fa025c0368237020a12140ec8c1d078a0fac89a835a81fb03cc1e880bd079a0efc1e583e1079e18f401e932f040a0794238847711b21ff204bc0f301fa046c06280cb0176041493386c3012e201440182630f5231ac13b80b881fb03cc0ec83dd078a0fac1a2804d06b60eec1318096819b35fc7008cff1ce23aec0668bee8007006c0c3818f0302063400180c901e5035620980d50175024e68483191b0d01e600480f901c6019c12f8078811f00040eb85d880ab023c07d806100ee046c07e805502a246e434b80d90bb6035a047c10b06c2041a038c01b000206c40f68123031a01c404784b302de05b41cf80d0811f00040f781530d4a023c14280ff0082024c06840ff800203b40684071800213642044017800207b4038812302de06c400a81ef02a612c437583952b5a0a1408180ff0192063400b833b01e503fe132840908da074c0254071800208ec07f405f80be01c200bc05f002d046e02f8224822f017c235411380be0a1a086c05f03d5042e02f812c820f017c43a410580be06d2080c05f093103fe02f8bb081ab017c06a40fb80be10e204cc05f013103e602f814681e7017c43e401580be0052078c05f2aa903be02f843481d3017c20f40dd80be103a06dc05f080d036602f8a9a81af017c4e940d380be287a068c05f06f5033e02f8a628197017c62540c580be207205ec05f076102ee02f83ae8173017c60140b380be0e02055c05f06e9028e02f8aac8143017c578409b80be28c2048c05f162d023e5df80570ec5021e02f8009028e0d8c0334083846a116a01dc26f0075007e35e8083091603cc3d685e70bd6425486087570e4613f400f40838d7a020c540853f091e0664af188652d45020e18b86bd10c24c243d880ab09fa093a03fc24306aa00940458269043a1294105406b8486099418182f102a604a2026c1e7059218f4117916b27e621a443387a918d60132033c5250a3e0f1202ad30f223a4802022c1890bfd010e27a84f3038201ac08f81ab0dc900b600082b505de0f6410d86e4805306cc02b80288033020402183f9003100a60a982c48037000411d401186e60fb2002c48907a2097c1b240018166000400882b900aa00141ba881d054e006c0cd8335005200241a3847524e6312c18b90028053101429880c709724a542038227075d001605982b9002201540148ad5000218d40308045080a14c4063862f0162001425c82e5252a0eac240806701460f7419183450e42184435a935f10ce21b411687af0e9600b4047837080cf019c3088325055a0c2a033c2a7005901160048ad500aa02cc15c801100ce0edc1f5853b0089019e23a86152ada21a4432881922c257449ee8a3b0091015605982b900522b54000801104e60324b48823500fe0154004863500ce020c1ad834509860fac04391d08107004405982b900fe5a4402a8ad5005209cc064800900ce0d8c08640678c2a0f1429d851f08ea2a2405083cb0fda153cb3e87e31b3500a656a8001005217942f6801100fe00241fe806706b501fe06480b30572020a033d6910166004411283c5068a4fcc1f540298bda2b54000801100ce00241fe844107ba0d6c0148857078900a65d28ad500220f74220968b07d61a8408b8b5f00520eea033c5310bca0fec2ee85ed01662b5400080110972031c00282e5252a10e415c83ab090200b415282a7088201cc40e80a306860b0c5378326805b11bc00d833503f200b4515850900ce026c40e401181662b5403b8011044a18d4264807f0d0a1acc0008351000a27fc03c8b6080ff02cc03b84c915aa004411286132d96216c42987a9212a55b403f80612286154407883510d7602e405d916903c6269c0488910817750b43e189cc80ff2b540598011044a01fc0598ad500220894b48870280ff01dcb658853212a55b48a186bb00fe057452d40b993aa134c0ab406180c20562043c2a52cda02da03fc0770c2654c40788a66803f0d8c194401180ee184c00f85210e16)))) (q (q (ReplayFast.packedGroup 6 0x6400d85310012000c06a802d0912011438f886522c221a43f68017002a1474006828d05a60b4401783bf0042027409d830d02e61864380809f07a2007cb3e402f8002006400d80d50006003c56a8489008a1c7c4329161005a003493383eb174a0994025805b06de0eec0268048805b0f140ec83ca8033006c018802d003200242928077261e214c84a803115aa003c51b802f1521006603b80010a62000c1a5803115aa00340078703006621943a280191ece03ba019ca3722d6212c15e403180062b54006800f0023148403180612d220042017c2f314b500b656a81128023021403a801100c60d9cb4a401f88de12fa007c001005e01dc01880090a4a4c3c42e874923ce046c06f800f003e08ec06c401f800200bc06f80030a4a01dc987885d0e92479c00688532182007c0679225097e035a00fc001000600bc2928077261e216c3f680df10be1d2c30d846f050a07c4a7e967d073a027c17a80a1019e00bc03b954b06be035c51992f906aa034a007c02f006200242928077261e21743a491e70236216c3f682b70002000c2a789250232030c1e0802f006200242928077261e21743a491e7001a099402e81b702bd000e56a8001003e006c0018033001e0214031807500220d9c20d400f8002007c00d8703000601dc007803304ca0b8c0188009261e214c84a916b006e1b1c15a832f08f600b40218275026202a400a888e806f17ec53340338002149402b401f80a6007a018c0010229007e0018077001e006c018811b0a42007c01b86172546216c3f68001001e00c41718265048601ac08a82f10362002408683fd073a5284211846f006500de000800300ee003c0be8355008e04540869681052a030c050401f800601dc0078031003e028a018c00104ca091200fc00300021484951803106ba007c07940318002217c3a58853231201dc1c48387054a0c541748009247e499c06c4007865e299a001c00115aa00bc0188059006e014424484e5000e176417c808f036207b422f81530046211c3758221000601bc2044007800200dc01884e515aa005c44c806504ca009479a810d000e067c20484cd069a03ac3754007800207bc00386eb0272054a028c00109ca1b2417d894e806f000402c800905c6015456a802f04ca153c02883a900ba12dc0a5849b01aa00dc0ec81cf0ece0404070835a80bb0004121405180020ad415d85af0a9e099402c800900aa2b540178025006e07640284059800200c42728241073606ec178823d02461de201bc001005e0d941f0823b062e0f2c0028345016e078c00081f7015900c6000806b060601f40d880591ead0096017800106ba018400fc0c905bd004e017835d06c64a7c1e2400d8002007c000800d02360aec15a80250122026c017811b0a4201dc023870910b231ac3d7801b014605f41af96810d82004c9844025805e148436d85af0f820e74086400d8002003400fc6dd0db60a2c140802500020d544ac93cf0062043417f820b072e1a9c1b780f1002e091a008c06302825a44030400d800216bc13c828b0db60aec15a82810452014429d86dd047a0a2400d8141001a0d5c0ab825f06c60f5411a81230022444c0e4833704d202bc00481710e1a12341034011800202b4141831707e1003600082b50b5e09e414586db057608a4028801b028214ec36e823d051203a48d28869236a2c540f1801f078e00341c58123015a004418b8282801b006c0a0800d188e0fb200fc0010b5e14ec8d28869236a2c5443290ad1036219c35c82bb06c6017402f9317290a0d14161813f027a0c8ca938aeb0d6a160424884fb003e00da02fc3d3188e0dda02ec0010b5e14ec8d28869236a2c540f1828b0939014600d87030036013c19283bb06b60f1431c86b92daa45ac42086b5068a0b0c4408c070d32566c432886d2a4e0e4c07b87df215a1d2c2c08327011a28cc01b404f80a2013c8b580bf0bbe21945108b7f1539014651181570d66196c533404f8d7218e403b928b017e4cca017c02f013a014405c805d0036013c0624051800200bc1c68001005e014416b81dd018e096411f9287075a12fc223879103de016402f4051805e014402ec00100de436c0604051800200bc04e80b9018a08ec027c0ab01960c5c05d8105120500be00d800100a2013c0629479022a00040fb826f09da1b24121805d08b20a54017888912ee02b202ec00109da124c15083ac809f000402884ed0926013c08280bb019602ac18b8903017251e499882950759014600080510166013c06d80ab0d6a032c1608567017a20fc02bc11500110146000805101060312028c001009e14ac24a81050176032c055831712060aac05c82a51832059c12c83ad056a11341a9404f80a2013c02ac05300020d54121830305e207440e6881280a7000427a806a80a314c401a404f8002006c05d804f018a08bc06582c901aa036c004861900a204349e5805f052a02cc24984df075a043c05c80dd03ce0422028c0010012006c02780d106aa022c06a80290486032c27684f309ea1b7c14c86db017a06dc12382ff114e0c1411880250d5a14ac0b193d7012e014a027c00100360d54121837f03ee08d401f8269043a129402f40478d621acc04d40458d7a011a01ec243046a441401d40298a3a00a40048035816200041aa819d00e601140738193009e) (q (ReplayFast.packedGroup 4 0x549c85683270bda00740df820a803b027cb478424802f000400a80c900262e94072820a802b004c005801b15aa003c00c84890006003407d8017013200041bc8079002a06cc0d881850322062c762903d1cf203d425a8027085a40b200bc0010036006407d801300162b54007848906f201e400b801d01a2000413287d918ca112422a8251012500760b58191031e024a00bc00115aa003c00c84890036002c1bc807901f600560689042802700045d2800309e613d4272800b00362b5400780190912003412181b7002612fc11a846f08661a44064964d03de00241ae8045004600b438f803d01da085c20e886910ca0d0c020826b2a4e1fb4856809f064e12cc2f6839d0849004e00081b70002006c00c80fb15aa003c2448003001a09942198353001201e4237855d101a247484a8a37077d002e00c80250026002c00d8ad5001e006424480450e3e21a4000815b100e00d404e802b0012012401681d90e020c32009c00100160b6c00d8ad5001e006424483bf00260f1435d8a3710ca21ac8b0874907d60b2401a809d00520e3c0158009064a007406880490c323844138814d07fe0df2005c35500362b5400c8003001a035400a86a705fe1b7c000810d0d4e0bfc18e86090c0e17f42988017043a10b40d5800b17a90056000800f15aa) (ReplayFast.packedGroup 3 0x1e000800f001201d41b18005119a1c14432916b000d00260008ad5001e000c006801113fe0014132832f0a9e055c009800908f210140dd8061077a04440274013801e000c006801102263172005cad5068a0d6a002c01b15aa003c00c84890016004c2988009002a03ec0168017000a076412f83dc802f005c1ad40158002004c29880090016006c56a800f00321224064803b008a03540f1871f005a219c6358015061e5b74261801783b20d9200ac3eb03b20f82009c001002a004c005801b15aa003c00c84890006003406480170686090c5d281f706f212fc01d8009008a0354237802d0e3e029420e88650fda))) (q (ReplayFast.packedGroup 2 0x13b438b8039007500460028257001e14ec40a886718d61af4002854f083a0222005c00100160fac26183bb016e240c0f180c107b90026004800700490026007800715aa0f1429d83c7000a0fb435e881510ce31ac984810f00f5001e002964b0012001c000800f00ea00141978a230d7218e45b08115014d) (q (ReplayFast.packedGroup 1 0x1c0018005007e07543648ba509da01a2003c00f00120d8c000800900062b540068007000a1b24007832f001614ec008837707e2097c1db80c90926) (ReplayFast.packedGroup 0 0x1b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34300 : (runProg 6 (evenMask 217) (s34300,get4 s34300 0) p34300).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6024 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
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
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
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
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h32 h48 h64 h74 h78 h79 h86 h91 h96 h103 h106 h112 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u15 := (R u79 Z705 79)
  have u22 := (R u86 Z1076 86)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34300 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,Z7721,(R u1 Z4 1)⟩,⟨Z970,Z5334,Z970,Z970⟩,⟨(R u53 Z1888 53),Z6374,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2745 117),(R Z7128 u74 74),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z173 68),Z4206,(R Z7851 u64 64),(R u68 Z173 68)⟩,⟨Z1151,(R Z5508 u91 91),Z1151,Z1151⟩,⟨(R u103 Z2060 103),Z6638,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2910,Z7269,Z2910,Z2910⟩⟩,⟨⟨(R u65 Z431 65),Z4408,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1338 u74 74) u122 122),Z5824,(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨Z2316,Z6842,Z2316,Z2316⟩,⟨Z3175,(R Z7426 u16 16),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z733 79),Z4716,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u32 Z1611 32),(R Z6130 u74 74),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2582,Z6995,Z2582,Z2582⟩,⟨Z3425,(R Z7566 u64 64),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3789,(R Z7762 u64 64),(R u65 Z26 65)⟩,⟨(R u68 Z1010 68),Z5391,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1942,Z6442,Z1942,Z1942⟩,⟨(R u117 Z2782 117),(R (R Z7162 u64 64) u74 74),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z4252,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨Z1180,Z5562,Z1180,Z1180⟩,⟨(R u121 Z2126 121),(R Z6712 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2938 121),(R Z7292 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4505,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1447,Z5865,Z1447,Z1447⟩,⟨(R u48 Z2351 48),Z6879,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3235 u64 64),(R Z7444 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u79 Z750 79),(R Z5208 u91 91),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1736 u42 42),Z6202,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2658,(R (R Z7038 u16 16) u74 74),Z2658,Z2658⟩,⟨Z3505,Z7601,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z88,Z3835,(R Z7790 u64 64),Z88⟩,⟨(R u117 Z1065 117),(R Z5422 u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1974,Z6526,Z1974,Z1974⟩,⟨(R u117 Z2834 117),(R Z7192 u16 16),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u103 Z317 103),Z4308,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u57 Z1239 57),Z5676,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2207,Z6754,Z2207,Z2207⟩,⟨(R u57 Z3014 57),Z7363,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4608,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1499,Z5998,Z1499,Z1499⟩,⟨(R u103 Z2438 103),(R Z6917 u16 16),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3325,(R Z7469 u16 16),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z851 65),Z5249,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u103 Z1796 103),(R Z6292 u64 64),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2698,(R (R Z7070 u16 16) u74 74),Z2698,Z2698⟩,⟨Z3589,(R Z7642 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3880,Z7825,(R u4 Z157 4)⟩,⟨(R u86 Z1120 86),(R Z5479 u91 91),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u103 Z2022 103),Z6580,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2885 u64 64),Z7233,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4356 u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1293,Z5790,Z1293,Z1293⟩,⟨Z2240,(R Z6790 u16 16),Z2240,Z2240⟩,⟨(R u124 Z3098 124),(R Z7403 u16 16),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u78 Z681 78),Z4646,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 Z1555 32),Z6058,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R u48 (R Z2478 u16 16) 48) u64 64),(R Z6970 u64 64),(R (R u48 (R Z2478 u16 16) 48) u64 64),(R (R u48 (R Z2478 u16 16) 48) u64 64)⟩,⟨Z3376,(R (R Z7487 u16 16) u64 64),Z3376,Z3376⟩⟩,⟨⟨Z914,Z5302,Z914,Z914⟩,⟨(R u4 Z1836 4),(R Z6330 u16 16),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2726 53),(R Z7107 u74 74),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3642,(R Z7686 u64 64),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3741,Z7734,(R u1 Z11 1)⟩,⟨(R u4 Z980 4),Z5339,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1905 117),Z6402,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2750 117),(R (R Z7136 u64 64) u74 74),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z180 1),Z4222,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1160,Z5527,Z1160,Z1160⟩,⟨Z2072,Z6660,Z2072,Z2072⟩,⟨(R u57 Z2917 57),Z7276,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z464 u42 42),Z4419,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1347,Z5830,Z1347,Z1347⟩,⟨Z2321,Z6852,Z2321,Z2321⟩,⟨(R Z3181 u64 64),(R Z7432 u16 16),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u79 Z737 79),Z4729,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z6140 u74 74),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨Z2602,Z7007,Z2602,Z2602⟩,⟨Z3441,Z7576,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3799,(R Z7768 u64 64),(R u65 Z30 65)⟩,⟨(R u68 Z1016 68),Z5396,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1949,Z6466,Z1949,Z1949⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z7170 u74 74),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z4260,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u32 Z1200 32),Z5573,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u106 Z2167 106),Z6725,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2942 121),Z7318,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4509,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1470,Z5954,Z1470,Z1470⟩,⟨(R u106 Z2380 106),(R (R Z6886 u16 16) u74 74),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3247,(R Z7451 u16 16),Z3247,Z3247⟩⟩,⟨⟨(R u79 Z754 79),(R Z5217 u91 91),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u106 Z1746 106),Z6222,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2662,(R Z7046 u74 74),Z2662,Z2662⟩,⟨Z3540,(R Z7611 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3841,Z7794,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1104 86),(R Z5427 u91 91),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u103 Z2005 103),Z6538,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7197 u16 16),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u103 (R u79 Z327 79) 103),(R Z4315 u91 91),(R u103 (R u79 Z327 79) 103),(R u103 (R u79 Z327 79) 103)⟩,⟨(R u57 Z1248 57),Z5683,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2219,Z6762,Z2219,Z2219⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7368,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4616,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1507,Z6014,Z1507,Z1507⟩,⟨(R u103 (R u79 Z2442 79) 103),(R Z6933 u16 16),(R u103 (R u79 Z2442 79) 103),(R u103 (R u79 Z2442 79) 103)⟩,⟨Z3337,(R Z7475 u16 16),Z3337,Z3337⟩⟩,⟨⟨(R Z885 u22 22),Z5256,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u103 Z1803 103),(R Z6302 u16 16),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2704,(R (R Z7074 u16 16) u74 74),Z2704,Z2704⟩,⟨Z3595,Z7654,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3884,(R Z7832 u64 64),(R u68 Z161 68)⟩,⟨(R u86 Z1124 86),(R Z5484 u91 91),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u103 Z2027 103),(R Z6598 u64 64),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2895,Z7238,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z378 68),(R Z4367 u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1302,Z5795,Z1302,Z1302⟩,⟨(R u48 Z2249 48),Z6806,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u124 (R Z3102 u122 122) 124),(R (R Z7410 u16 16) u64 64),(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩⟩,⟨⟨(R u78 Z688 78),Z4678,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u32 Z1562 32),Z6078,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6975,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3385,(R Z7500 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z938,Z5312,Z938,Z938⟩,⟨(R u68 Z1851 68),(R Z6338 u16 16),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2731 53),(R Z7113 u74 74),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3671,Z7695,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3760,Z7738,(R u1 Z15 1)⟩,⟨(R u4 Z987 4),Z5359,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6414,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2754 53),(R Z7141 u74 74),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4236,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1164,Z5551,Z1164,Z1164⟩,⟨(R u57 Z2100 57),(R Z6672 u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2922 57),(R Z7282 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z514 u15 15),Z4482,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1364,Z5837,Z1364,Z1364⟩,⟨Z2336,(R Z6862 u64 64),Z2336,Z2336⟩,⟨(R Z3205 u122 122),(R Z7436 u16 16),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R u79 Z741 79),(R Z5193 u91 91),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u1 Z1663 1),(R Z6162 u74 74),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2611 u122 122),(R Z7021 u64 64),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3488,Z7580,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,(R Z7781 u64 64),(R u65 Z34 65)⟩,⟨(R u53 Z1041 53),Z5407,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1963,(R Z6490 u64 64),Z1963,Z1963⟩,⟨Z2806,Z7178,Z2806,Z2806⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z4284,(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨(R u86 Z1211 86),Z5579,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),(R Z6736 u74 74),(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,⟨(R u57 Z2951 57),Z7341,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4590,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1475,(R Z5970 u16 16),Z1475,Z1475⟩,⟨(R u106 (R u78 Z2392 78) 106),(R Z6895 u74 74),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3261,(R Z7457 u16 16),Z3261,Z3261⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z5223,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1761,(R Z6234 u16 16),Z1761,Z1761⟩,⟨Z2667,(R (R Z7053 u16 16) u74 74),Z2667,Z2667⟩,⟨Z3574,(R Z7622 u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3868,(R Z7807 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1110 86),(R Z5446 u91 91),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u103 Z2010 103),Z6552,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R (R Z7201 u16 16) u64 64),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4334 u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1270 121),Z5696,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2225,(R Z6779 u16 16),Z2225,Z2225⟩,⟨(R u124 Z3084 124),Z7386,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u78 Z633 78),Z4620,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u86 (R u78 Z1534 78) 86),(R Z6026 u64 64),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R u79 Z2446 79),(R Z6938 u16 16),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3352,(R Z7479 u16 16),Z3352,Z3352⟩⟩,⟨⟨(R Z890 u22 22),Z5283,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1818,(R Z6312 u16 16),Z1818,Z1818⟩,⟨(R u124 Z2709 124),(R (R Z7078 u16 16) u74 74),(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3615,Z7661,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4190,(R Z7839 u64 64),(R u68 Z165 68)⟩,⟨(R u86 Z1128 86),(R Z5495 u91 91),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u48 Z2041 48),Z6610,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2902,Z7248,Z2902,Z2902⟩⟩,⟨⟨(R u1 Z389 1),Z4386,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1311,Z5806,Z1311,Z1311⟩,⟨(R u124 Z2278 124),Z6823,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7416 u16 16),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z698 78),Z4690,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1571,(R Z6098 u64 64),Z1571,Z1571⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6980,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3412,Z7527,Z3412,Z3412⟩⟩,⟨⟨Z947,(R Z5321 u91 91),Z947,Z947⟩,⟨(R u68 Z1859 68),(R (R Z6346 u16 16) u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2737 117),(R (R Z7117 u64 64) u74 74),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3691,Z7702,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3778,Z7749,(R u65 Z21 65)⟩,⟨(R u68 Z1002 68),Z5384,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1928,Z6426,Z1928,Z1928⟩,⟨(R u53 Z2759 53),(R Z7152 u74 74),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z218 65),Z4246,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1176,Z5557,Z1176,Z1176⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6698 u64 64),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2929 57),Z7288,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u79 Z526 79),Z4494,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R Z1418 u60 60),Z5858,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2346,Z6871,Z2346,Z2346⟩,⟨Z3211,(R Z7440 u16 16),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z745 79),Z5202,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u65 Z1700 65),Z6178,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2635,(R Z7033 u64 64),Z2635,Z2635⟩,⟨Z3495,Z7593,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3829,Z7785,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z5413,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1968,Z6502,Z1968,Z1968⟩,⟨(R u53 Z2817 53),(R Z7188 u16 16),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z4296,(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨(R u86 Z1221 86),Z5586,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2194,(R Z6746 u74 74),Z2194,Z2194⟩,⟨(R u57 Z3010 57),(R Z7352 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z595 u74 74),Z4602,(R Z595 u74 74),(R Z595 u74 74)⟩,⟨Z1495,Z5982,Z1495,Z1495⟩,⟨(R u48 Z2402 48),Z6906,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u124 Z3295 124),(R Z7462 u16 16),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u65 Z840 65),Z5230,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1789,Z6266,Z1789,Z1789⟩,⟨(R Z2692 u60 60),(R Z7062 u74 74),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3581,Z7634,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3876,Z7820,(R u4 Z152 4)⟩,⟨(R u86 Z1116 86),(R Z5453 u91 91),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u103 Z2014 103),(R Z6566 u64 64),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R Z2880 u64 64),Z7225,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4350 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1282 u91 91),Z5701,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2236,(R Z6785 u16 16),Z2236,Z2236⟩,⟨(R u124 Z3088 124),(R Z7397 u64 64),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u79 Z639 79),Z4634,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u78 Z1545 78),(R Z6042 u16 16),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u48 Z2459 48),(R (R Z6945 u16 16) u64 64),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3359,(R Z7483 u16 16),Z3359,Z3359⟩⟩,⟨⟨Z899,Z5290,Z899,Z899⟩,⟨(R u4 Z1828 4),(R Z6320 u16 16),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2722 53),(R Z7085 u74 74),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3633,Z7676,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4196 u91 91),(R Z7845 u64 64),(R u68 Z169 68)⟩,⟨Z1135,(R Z5501 u91 91),Z1135,Z1135⟩,⟨(R u48 Z2047 48),(R Z6626 u64 64),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2906,Z7261,Z2906,Z2906⟩⟩,⟨⟨(R u65 Z424 65),Z4400,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1319,Z5812,Z1319,Z1319⟩,⟨Z2299,Z6833,Z2299,Z2299⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7422 u16 16) u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z702 78),Z4704,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u79 Z1599 79),(R (R Z6112 u16 16) u74 74),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2572,Z6989,Z2572,Z2572⟩,⟨Z3418,Z7549,Z3418,Z3418⟩⟩,⟨⟨Z966,(R Z5326 u91 91),Z966,Z966⟩,⟨(R u68 Z1864 68),Z6358,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2741 117),(R Z7123 u74 74),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3725,(R Z7711 u64 64),Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3737,(R Z7722 u64 64),(R u1 Z8 1)⟩,⟨(R u4 Z973 4),Z5335,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1891 53),Z6394,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2747 117),(R Z7129 u74 74),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z174 68),Z4208,(R Z7852 u64 64),(R u68 Z174 68)⟩,⟨Z1153,Z5523,Z1153,Z1153⟩,⟨(R u103 Z2062 103),Z6646,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2911,Z7272,Z2911,Z2911⟩⟩,⟨⟨(R Z436 u74 74),Z4414,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R (R Z1339 u74 74) u122 122),Z5826,(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨Z2318,Z6846,Z2318,Z2318⟩,⟨Z3176,(R Z7428 u16 16),Z3176,Z3176⟩⟩,⟨⟨(R u79 Z734 79),Z4718,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u32 Z1617 32),(R Z6134 u74 74),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2583,Z6999,Z2583,Z2583⟩,⟨Z3427,Z7567,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3792,Z7763,(R u65 Z27 65)⟩,⟨(R u68 Z1012 68),Z5392,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1945,(R Z6446 u64 64),Z1945,Z1945⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z7165 u74 74),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4254 u91 91),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1181,Z5564,Z1181,Z1181⟩,⟨(R u121 Z2128 121),(R Z6716 u16 16),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2939 121),(R Z7295 u16 16),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4506,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1450,Z5868,Z1450,Z1450⟩,⟨Z2356,(R Z6880 u64 64),Z2356,Z2356⟩,⟨Z3237,(R Z7447 u16 16),Z3237,Z3237⟩⟩,⟨⟨(R u79 Z751 79),(R Z5210 u91 91),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1738 u42 42),Z6206,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2659,(R Z7041 u74 74),Z2659,Z2659⟩,⟨Z3506,Z7602,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3837,Z7791,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1067 117),(R Z5423 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1975,(R Z6530 u64 64),Z1975,Z1975⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7194 u16 16),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u79 Z321 79),Z4310,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u57 Z1242 57),Z5678,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2209,Z6755,Z2209,Z2209⟩,⟨(R u57 Z3015 57),Z7365,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4613,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1500,Z6002,Z1500,Z1500⟩,⟨Z2439,Z6920,Z2439,Z2439⟩,⟨Z3327,(R Z7472 u16 16),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z854 65),Z5250,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u103 Z1797 103),(R Z6294 u16 16),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u124 Z2700 124),(R (R Z7071 u16 16) u74 74),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3591,Z7643,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3881,Z7827,(R u4 Z158 4)⟩,⟨(R u86 Z1121 86),(R Z5480 u91 91),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u103 Z2024 103),Z6584,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2890,Z7234,Z2890,Z2890⟩⟩,⟨⟨(R u68 Z372 68),(R Z4362 u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1296,Z5791,Z1296,Z1296⟩,⟨Z2241,(R Z6791 u16 16),Z2241,Z2241⟩,⟨(R u124 (R Z3099 u122 122) 124),(R Z7404 u16 16),(R u124 (R Z3099 u122 122) 124),(R u124 (R Z3099 u122 122) 124)⟩⟩,⟨⟨(R u78 Z682 78),Z4648,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u32 Z1557 32),Z6066,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R u48 (R Z2479 u16 16) 48) u64 64),Z6971,(R (R u48 (R Z2479 u16 16) 48) u64 64),(R (R u48 (R Z2479 u16 16) 48) u64 64)⟩,⟨Z3378,(R (R Z7488 u16 16) u64 64),Z3378,Z3378⟩⟩,⟨⟨Z917,Z5303,Z917,Z917⟩,⟨(R u4 Z1837 4),(R Z6332 u16 16),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2727 53),(R Z7110 u74 74),(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3644,(R Z7687 u64 64),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3756,Z7735,(R u1 Z12 1)⟩,⟨(R u4 Z982 4),Z5354,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1907 117),Z6406,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2751 117),(R Z7138 u74 74),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z186 1),Z4224,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1161,Z5528,Z1161,Z1161⟩,⟨(R Z2082 u112 112),Z6664,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z2918 57),Z7278,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4420,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1349,Z5831,Z1349,Z1349⟩,⟨Z2325,Z6853,Z2325,Z2325⟩,⟨(R Z3182 u64 64),(R (R Z7433 u16 16) u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u79 Z738 79),Z4730,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R Z6142 u74 74),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨(R Z2607 u122 122),(R Z7008 u64 64),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3443,(R Z7577 u64 64),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3801,Z7777,(R u65 Z31 65)⟩,⟨Z1018,Z5403,Z1018,Z1018⟩,⟨Z1951,Z6470,Z1951,Z1951⟩,⟨(R u117 Z2787 117),(R (R Z7172 u64 64) u74 74),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u78 Z263 78),Z4266,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u32 Z1202 32),Z5575,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u106 Z2173 106),(R Z6730 u64 64),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2943 121),Z7330,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4510,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1471,(R Z5958 u74 74),Z1471,Z1471⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z6889 u74 74),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3258,(R (R Z7452 u16 16) u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u79 Z755 79),(R Z5218 u91 91),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u106 Z1749 106),Z6224,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2663,(R Z7047 u74 74),Z2663,Z2663⟩,⟨Z3550,Z7616,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3854,(R Z7795 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1105 86),(R Z5429 u91 91),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u103 Z2007 103),Z6542,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2845 117),(R Z7198 u16 16),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z334,(R Z4316 u91 91),Z334,Z334⟩,⟨(R u57 Z1250 57),Z5685,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2220,Z6767,Z2220,Z2220⟩,⟨(R u121 Z3036 121),(R Z7369 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4617,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u32 Z1513 32),Z6018,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u79 Z2443 79),(R Z6934 u16 16),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3339,(R Z7476 u16 16),Z3339,Z3339⟩⟩,⟨⟨(R Z887 u22 22),Z5257,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1805,(R Z6306 u16 16),Z1805,Z1805⟩,⟨Z2705,(R (R Z7075 u16 16) u74 74),Z2705,Z2705⟩,⟨Z3596,Z7656,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3885,Z7835,(R u68 Z162 68)⟩,⟨(R u86 Z1125 86),(R Z5486 u91 91),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u103 Z2028 103),(R Z6600 u64 64),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2896,Z7242,Z2896,Z2896⟩⟩,⟨⟨(R u68 Z379 68),(R Z4368 u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1304,Z5802,Z1304,Z1304⟩,⟨(R (R Z2266 u42 42) u60 60),Z6816,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R u124 (R Z3104 u122 122) 124),(R Z7411 u16 16),(R u124 (R Z3104 u122 122) 124),(R u124 (R Z3104 u122 122) 124)⟩⟩,⟨⟨(R u78 Z692 78),Z4679,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1564,Z6086,Z1564,Z1564⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6976,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3386,Z7501,Z3386,Z3386⟩⟩,⟨⟨Z940,(R Z5313 u91 91),Z940,Z940⟩,⟨(R u68 Z1853 68),(R Z6340 u16 16),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2732 53),(R Z7114 u74 74),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3672,(R Z7696 u64 64),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3761,Z7739,(R u1 Z17 1)⟩,⟨(R u4 Z989 4),Z5361,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1914 117),Z6416,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2755 53),(R Z7142 u74 74),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4238,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1166,Z5553,Z1166,Z1166⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6682,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2926 57),Z7283,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4484,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1367,Z5853,Z1367,Z1367⟩,⟨Z2342,Z6863,Z2342,Z2342⟩,⟨(R Z3206 u122 122),(R Z7437 u16 16),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R u79 Z742 79),Z5194,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u1 Z1674 1),(R (R Z6168 u64 64) u74 74),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2613,Z7025,Z2613,Z2613⟩,⟨Z3489,Z7586,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3826,Z7782,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1043 53),Z5408,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1964,(R Z6492 u64 64),Z1964,Z1964⟩,⟨(R u53 Z2807 53),Z7179,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z281,Z4290,Z281,Z281⟩,⟨(R u86 Z1212 86),Z5580,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u122 122),(R Z6737 u74 74),(R (R u106 (R Z2187 u74 74) 106) u122 122),(R (R u106 (R Z2187 u74 74) 106) u122 122)⟩,⟨(R u57 Z2953 57),(R Z7342 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4592,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1476,(R Z5972 u16 16),Z1476,Z1476⟩,⟨(R u106 (R u78 Z2393 78) 106),(R (R Z6900 u64 64) u74 74),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨Z3263,(R Z7458 u16 16),Z3263,Z3263⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z5226,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1765,(R Z6236 u16 16),Z1765,Z1765⟩,⟨Z2678,(R Z7056 u74 74),Z2678,Z2678⟩,⟨Z3575,Z7625,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3873,(R Z7814 u64 64),(R u4 Z144 4)⟩,⟨(R u86 Z1113 86),(R Z5448 u91 91),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u103 Z2011 103),Z6560,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2859,Z7212,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z346 4),(R Z4338 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1271 121),Z5697,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2230,(R Z6780 u16 16),Z2230,Z2230⟩,⟨(R u124 Z3085 124),(R Z7387 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u78 Z635 78),Z4626,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u78 Z1536 78),(R Z6028 u64 64),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u103 (R u79 Z2447 79) 103),(R Z6940 u16 16),(R u103 (R u79 Z2447 79) 103),(R u103 (R u79 Z2447 79) 103)⟩,⟨Z3353,(R Z7480 u16 16),Z3353,Z3353⟩⟩,⟨⟨Z894,Z5284,Z894,Z894⟩,⟨(R u4 Z1822 4),(R Z6314 u16 16),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u124 Z2710 124),(R (R Z7080 u16 16) u74 74),(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3617,(R Z7666 u64 64),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4192,(R Z7841 u64 64),(R u68 Z166 68)⟩,⟨Z1129,(R Z5497 u91 91),Z1129,Z1129⟩,⟨Z2042,Z6614,Z2042,Z2042⟩,⟨Z2903,Z7255,Z2903,Z2903⟩⟩,⟨⟨(R u1 Z392 1),Z4388,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1314,Z5807,Z1314,Z1314⟩,⟨(R u124 (R u106 Z2282 106) 124),Z6824,(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7417 u16 16),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 (R Z699 u74 74) 78),Z4692,(R u78 (R Z699 u74 74) 78),(R u78 (R Z699 u74 74) 78)⟩,⟨(R u79 Z1593 79),(R Z6099 u64 64),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6981 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3413,(R Z7530 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z950,(R Z5322 u91 91),Z950,Z950⟩,⟨(R u68 Z1860 68),(R (R Z6348 u16 16) u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2738 117),(R Z7118 u74 74),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3692,Z7703,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3780,(R Z7753 u64 64),(R u65 Z22 65)⟩,⟨(R u68 Z1004 68),Z5386,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1935,Z6428,Z1935,Z1935⟩,⟨(R u53 Z2761 53),(R Z7155 u74 74),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4248,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1177,Z5558,Z1177,Z1177⟩,⟨(R u121 Z2121 121),(R Z6700 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2935 121),(R Z7289 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u79 Z532 79),Z4496,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u124 Z1435 124),Z5859,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2347,Z6872,Z2347,Z2347⟩,⟨(R Z3232 u64 64),(R Z7441 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u79 Z746 79),Z5204,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1706,Z6182,Z1706,Z1706⟩,⟨Z2639,(R Z7035 u64 64),Z2639,Z2639⟩,⟨Z3498,Z7595,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3830,(R Z7786 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5414,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1971,Z6506,Z1971,Z1971⟩,⟨(R u53 Z2819 53),(R Z7189 u16 16),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z307 u15 15) u39 39),Z4298,(R (R Z307 u15 15) u39 39),(R (R Z307 u15 15) u39 39)⟩,⟨(R u86 Z1224 86),Z5672,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2196,(R Z6749 u16 16),Z2196,Z2196⟩,⟨(R u57 Z3011 57),Z7353,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z599,Z4604,Z599,Z599⟩,⟨Z1496,Z5986,Z1496,Z1496⟩,⟨(R u48 Z2404 48),Z6914,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u124 Z3301 124),(R Z7466 u16 16),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R u65 Z843 65),Z5231,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1790 u39 39),Z6270,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2693,(R Z7066 u74 74),Z2693,Z2693⟩,⟨Z3582,Z7635,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3877,Z7821,(R u4 Z153 4)⟩,⟨(R u86 Z1117 86),(R Z5473 u91 91),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u103 Z2016 103),(R Z6568 u64 64),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2881 u64 64),(R Z7226 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4352 u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1288,Z5703,Z1288,Z1288⟩,⟨Z2237,(R Z6786 u16 16),Z2237,Z2237⟩,⟨(R u124 Z3095 124),(R Z7399 u16 16),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u79 Z640 79),Z4636,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u86 (R u78 Z1546 78) 86),Z6046,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R u48 Z2465 48),(R Z6958 u64 64),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3372,(R Z7484 u16 16),Z3372,Z3372⟩⟩,⟨⟨(R u86 Z901 86),Z5291,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u4 Z1831 4),(R Z6322 u16 16),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2723 53),(R Z7093 u74 74),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3635,(R Z7677 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4198,(R Z7847 u64 64),(R u68 Z170 68)⟩,⟨Z1136,(R Z5502 u91 91),Z1136,Z1136⟩,⟨(R u48 Z2050 48),(R Z6628 u64 64),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2907,Z7262,Z2907,Z2907⟩⟩,⟨⟨(R u65 Z427 65),Z4402,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1325,Z5813,Z1325,Z1325⟩,⟨Z2302,Z6837,Z2302,Z2302⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7423 u16 16),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 (R Z703 u74 74) 78),Z4706,(R u78 (R Z703 u74 74) 78),(R u78 (R Z703 u74 74) 78)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z6114 u74 74),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2575,Z6990,Z2575,Z2575⟩,⟨Z3420,Z7552,Z3420,Z3420⟩⟩,⟨⟨(R Z967 u91 91),Z5328,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1871,Z6362,Z1871,Z1871⟩,⟨(R u117 Z2742 117),(R Z7125 u74 74),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3726,Z7712,Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3738,Z7728,(R u1 Z9 1)⟩,⟨(R u4 Z976 4),Z5336,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z6398 u64 64),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2748 117),(R Z7131 u74 74),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z175,Z4218,Z175,Z175⟩,⟨Z1155,Z5524,Z1155,Z1155⟩,⟨(R u103 Z2066 103),(R Z6650 u64 64),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u57 Z2914 57),Z7274,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4416,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R Z1340 u74 74) u122 122),Z5827,(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨Z2319,(R Z6847 u64 64),Z2319,Z2319⟩,⟨(R Z3179 u64 64),(R Z7429 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u79 Z735 79),Z4719,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z6137 u74 74),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2585,(R Z7000 u64 64),Z2585,Z2585⟩,⟨Z3428,Z7568,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3794,(R Z7765 u64 64),(R u65 Z28 65)⟩,⟨(R u68 Z1013 68),Z5393,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1947,(R Z6448 u64 64),Z1947,Z1947⟩,⟨(R u117 Z2784 117),(R Z7168 u74 74),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),(R Z4256 u91 91),(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨Z1182,Z5565,Z1182,Z1182⟩,⟨(R u106 Z2163 106),Z6719,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2940 121),(R (R Z7306 u16 16) u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4507,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1452,Z5871,Z1452,Z1452⟩,⟨(R u48 Z2362 48),Z6881,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3244,(R Z7448 u16 16),Z3244,Z3244⟩⟩,⟨⟨(R u79 Z752 79),(R Z5213 u91 91),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u106 Z1740 106),Z6210,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2660,(R Z7042 u74 74),Z2660,Z2660⟩,⟨Z3538,Z7603,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3839,Z7792,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5425 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1976,(R Z6532 u64 64),Z1976,Z1976⟩,⟨(R u117 Z2836 117),(R Z7195 u16 16),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u103 (R u79 Z322 79) 103),Z4312,(R u103 (R u79 Z322 79) 103),(R u103 (R u79 Z322 79) 103)⟩,⟨(R u57 Z1244 57),Z5679,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2210,Z6758,Z2210,Z2210⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7366,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4614,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u32 Z1501 32),Z6006,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u79 Z2440 79),Z6921,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3331,(R (R Z7473 u16 16) u64 64),Z3331,Z3331⟩⟩,⟨⟨Z859,Z5253,Z859,Z859⟩,⟨Z1799,(R Z6298 u16 16),Z1799,Z1799⟩,⟨(R u124 Z2701 124),(R (R Z7072 u16 16) u74 74),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3593,Z7646,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3882,(R Z7829 u64 64),(R u68 Z159 68)⟩,⟨(R u86 Z1122 86),(R Z5482 u91 91),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u103 Z2025 103),Z6588,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2892,Z7235,Z2892,Z2892⟩⟩,⟨⟨(R u68 Z373 68),(R Z4364 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1299,Z5792,Z1299,Z1299⟩,⟨Z2242,(R (R Z6792 u16 16) u64 64),Z2242,Z2242⟩,⟨(R u124 (R Z3100 u122 122) 124),(R Z7405 u16 16),(R u124 (R Z3100 u122 122) 124),(R u124 (R Z3100 u122 122) 124)⟩⟩,⟨⟨(R u78 Z686 78),Z4674,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 Z1558 32),Z6070,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R (R u48 (R Z2480 u16 16) 48) u64 64),Z6972,(R (R u48 (R Z2480 u16 16) 48) u64 64),(R (R u48 (R Z2480 u16 16) 48) u64 64)⟩,⟨Z3382,Z7490,Z3382,Z3382⟩⟩,⟨⟨Z922,Z5305,Z922,Z922⟩,⟨(R u4 Z1838 4),(R Z6334 u16 16),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2728 53),(R Z7111 u74 74),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3647,Z7688,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3758,Z7736,(R u1 Z13 1)⟩,⟨(R u4 Z984 4),Z5355,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6410,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2752 117),(R Z7139 u74 74),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z192 1),Z4230,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1162,Z5530,Z1162,Z1162⟩,⟨Z2083,Z6666,Z2083,Z2083⟩,⟨(R u57 Z2920 57),Z7280,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4478,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1358,Z5833,Z1358,Z1358⟩,⟨Z2332,Z6854,Z2332,Z2332⟩,⟨Z3183,(R Z7434 u16 16),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z739 79),Z4731,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),(R Z6146 u74 74),(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨(R Z2608 u122 122),(R Z7015 u64 64),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3445,Z7578,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3803,Z7778,(R u65 Z32 65)⟩,⟨Z1023,Z5404,Z1023,Z1023⟩,⟨Z1961,Z6482,Z1961,Z1961⟩,⟨(R u117 (R u86 Z2788 86) 117),Z7176,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u86 Z264 86),Z4268,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R Z1205 u22 22),Z5576,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R (R u106 Z2183 106) u122 122),(R Z6731 u74 74),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u121 Z2944 121),Z7335,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4511,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1472,Z5962,Z1472,Z1472⟩,⟨(R u78 Z2383 78),(R Z6890 u74 74),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3259,(R Z7455 u16 16),Z3259,Z3259⟩⟩,⟨⟨(R u79 Z756 79),(R Z5220 u91 91),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u106 Z1752 106),Z6226,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2665,(R Z7048 u74 74),Z2665,Z2665⟩,⟨Z3563,(R Z7617 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3861,(R Z7796 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1107 86),(R Z5430 u91 91),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u103 Z2008 103),Z6544,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7199 u16 16),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4322 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1251 57),Z5686,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2221,Z6768,Z2221,Z2221⟩,⟨(R u121 Z3037 121),Z7380,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4618,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u86 Z1531 86),Z6022,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u103 Z2444 103),(R Z6935 u16 16),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3341,(R Z7477 u16 16),Z3341,Z3341⟩⟩,⟨⟨Z888,Z5277,Z888,Z888⟩,⟨(R u103 Z1808 103),(R Z6308 u16 16),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u124 Z2706 124),(R (R Z7076 u16 16) u74 74),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3613,Z7657,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3886,(R Z7836 u64 64),(R u68 Z163 68)⟩,⟨(R u86 Z1126 86),(R Z5487 u91 91),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u103 Z2029 103),Z6602,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2899,Z7246,Z2899,Z2899⟩⟩,⟨⟨Z384,Z4374,Z384,Z384⟩,⟨Z1305,Z5803,Z1305,Z1305⟩,⟨(R u124 (R u106 Z2271 106) 124),Z6818,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨Z3105,(R Z7412 u16 16),Z3105,Z3105⟩⟩,⟨⟨(R u78 Z693 78),Z4686,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1566,Z6094,Z1566,Z1566⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6977,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3388,Z7510,Z3388,Z3388⟩⟩,⟨⟨Z941,(R Z5315 u91 91),Z941,Z941⟩,⟨(R u68 Z1854 68),(R Z6342 u16 16),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2735 53),(R Z7115 u74 74),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3675,Z7699,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3762,(R Z7740 u64 64),(R u1 Z18 1)⟩,⟨(R u4 Z990 4),Z5362,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1917 117),Z6418,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2756 53),(R Z7143 u74 74),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4239,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1167,Z5554,Z1167,Z1167⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6688 u64 64),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2927 57),Z7285,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z517,Z4490,Z517,Z517⟩,⟨Z1394,Z5855,Z1394,Z1394⟩,⟨Z2344,Z6864,Z2344,Z2344⟩,⟨(R Z3207 u122 122),(R Z7438 u16 16),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R u79 Z743 79),Z5196,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u65 Z1689 65),(R Z6174 u16 16),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2623,(R Z7026 u64 64),Z2623,Z2623⟩,⟨Z3491,(R Z7587 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3827,Z7783,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z5410,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1965,Z6494,Z1965,Z1965⟩,⟨(R u53 Z2808 53),Z7182,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z4292,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨Z1215,Z5582,Z1215,Z1215⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u122 122),(R Z6738 u74 74),(R (R u106 (R Z2188 u74 74) 106) u122 122),(R (R u106 (R Z2188 u74 74) 106) u122 122)⟩,⟨(R u57 Z2955 57),Z7347,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4598,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1479,Z5974,Z1479,Z1479⟩,⟨(R u78 Z2394 78),(R Z6902 u16 16),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R u124 Z3291 124),(R (R Z7460 u16 16) u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z811,Z5227,Z811,Z811⟩,⟨(R Z1787 u39 39),Z6258,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2679,(R Z7057 u74 74),Z2679,Z2679⟩,⟨Z3577,Z7628,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3874,(R Z7817 u64 64),(R u4 Z145 4)⟩,⟨(R u86 Z1114 86),(R Z5450 u91 91),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u103 Z2012 103),Z6562,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2866,Z7217,Z2866,Z2866⟩⟩,⟨⟨(R u4 Z347 4),(R Z4340 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1279 121),Z5698,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2233,(R Z6781 u16 16),Z2233,Z2233⟩,⟨(R u124 Z3086 124),Z7390,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u79 Z637 79),Z4628,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u86 (R u78 Z1543 78) 86),(R Z6030 u74 74),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨(R u48 Z2455 48),(R Z6941 u16 16),(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3355,(R Z7481 u16 16),Z3355,Z3355⟩⟩,⟨⟨(R u86 Z895 86),Z5287,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u4 Z1825 4),(R Z6316 u16 16),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2715,(R (R (R Z7081 u16 16) u64 64) u74 74),Z2715,Z2715⟩,⟨Z3619,Z7667,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4194 u91 91),(R Z7842 u64 64),(R u68 Z167 68)⟩,⟨Z1130,(R Z5498 u91 91),Z1130,Z1130⟩,⟨(R u48 Z2044 48),Z6618,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2904,(R Z7256 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R u1 Z398 1),Z4392,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1315,Z5809,Z1315,Z1315⟩,⟨(R u124 (R u106 Z2284 106) 124),Z6827,(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7420 u16 16),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 (R Z700 u74 74) 78),Z4696,(R u78 (R Z700 u74 74) 78),(R u78 (R Z700 u74 74) 78)⟩,⟨Z1594,(R Z6100 u64 64),Z1594,Z1594⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6986,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3415,Z7536,Z3415,Z3415⟩⟩,⟨⟨Z956,(R Z5323 u91 91),Z956,Z956⟩,⟨(R u68 Z1862 68),Z6350,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2739 117),(R Z7121 u74 74),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3718,(R Z7704 u64 64),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3786,Z7757,(R u65 Z24 65)⟩,⟨(R u68 Z1006 68),Z5388,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1937,Z6430,Z1937,Z1937⟩,⟨(R u117 Z2780 117),(R Z7158 u74 74),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z225,Z4250,Z225,Z225⟩,⟨Z1178,Z5560,Z1178,Z1178⟩,⟨(R u121 Z2123 121),(R Z6708 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2936 121),Z7290,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4498,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u124 Z1436 124),Z5862,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2348,(R Z6873 u64 64),Z2348,Z2348⟩,⟨(R Z3233 u64 64),(R Z7442 u16 16),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u79 Z747 79),Z5206,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1712,Z6186,Z1712,Z1712⟩,⟨Z2646,(R Z7036 u64 64),Z2646,Z2646⟩,⟨Z3501,(R Z7596 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3832,Z7787,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1062 117),Z5417,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1972,Z6510,Z1972,Z1972⟩,⟨(R u53 Z2821 53),(R Z7190 u16 16),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u79 Z315 79),Z4300,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R Z1233 u96 96),Z5674,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2198,Z6752,Z2198,Z2198⟩,⟨(R u57 Z3012 57),Z7356,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z618,Z4606,Z618,Z618⟩,⟨Z1497,Z5990,Z1497,Z1497⟩,⟨(R u48 Z2407 48),Z6915,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R (R Z3314 u96 96) u112 112),(R (R Z7467 u16 16) u64 64),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨(R u65 Z845 65),Z5233,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1793,Z6272,Z1793,Z1793⟩,⟨(R u124 Z2694 124),(R (R Z7068 u16 16) u74 74),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3585,Z7637,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3878,(R Z7822 u64 64),(R u4 Z154 4)⟩,⟨(R u86 Z1118 86),(R Z5476 u91 91),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u103 Z2020 103),Z6570,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R Z2883 u64 64),Z7227,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4354 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1290,Z5704,Z1290,Z1290⟩,⟨Z2238,(R Z6787 u16 16),Z2238,Z2238⟩,⟨(R u124 Z3096 124),(R Z7400 u16 16),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u79 Z641 79),Z4642,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1553,Z6050,Z1553,Z1553⟩,⟨(R (R u48 Z2475 48) u64 64),Z6959,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨Z3373,(R (R Z7485 u16 16) u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u86 Z903 86),Z5299,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u4 Z1833 4),(R Z6326 u16 16),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2724 53),(R Z7101 u74 74),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3637,(R Z7681 u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4199,(R Z7848 u64 64),(R u68 Z171 68)⟩,⟨Z1137,(R Z5504 u91 91),Z1137,Z1137⟩,⟨(R Z2053 u39 39),Z6630,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2908,Z7263,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z428 65),Z4404,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1336 u122 122),Z5816,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2308,(R Z6838 u64 64),Z2308,Z2308⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7424 u16 16),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 (R Z704 u74 74) 78),Z4708,(R u78 (R Z704 u74 74) 78),(R u78 (R Z704 u74 74) 78)⟩,⟨(R u32 Z1607 32),(R Z6122 u74 74),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2576,(R Z6991 u64 64),Z2576,Z2576⟩,⟨Z3422,Z7555,Z3422,Z3422⟩⟩,⟨⟨(R Z968 u91 91),Z5331,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u53 Z1879 53),Z6366,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2743 117),(R Z7126 u74 74),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3729,Z7713,Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3739,(R Z7729 u64 64),(R u1 Z10 1)⟩,⟨(R u4 Z978 4),Z5338,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1903 117),(R Z6400 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2749 117),(R Z7135 u74 74),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z176 1),Z4220,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1156,Z5526,Z1156,Z1156⟩,⟨Z2068,(R Z6652 u64 64),Z2068,Z2068⟩,⟨(R u57 Z2916 57),Z7275,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4418,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1346,Z5828,Z1346,Z1346⟩,⟨Z2320,Z6851,Z2320,Z2320⟩,⟨(R Z3180 u64 64),(R Z7431 u16 16),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u79 Z736 79),Z4720,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),(R Z6138 u74 74),(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨Z2598,Z7005,Z2598,Z2598⟩,⟨Z3430,Z7572,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3797,(R Z7767 u64 64),(R u65 Z29 65)⟩,⟨(R u68 Z1015 68),Z5395,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1948,Z6462,Z1948,Z1948⟩,⟨(R u117 Z2785 117),(R (R Z7169 u64 64) u74 74),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z256 78),Z4258,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R u32 Z1191 32),Z5572,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u106 Z2164 106),Z6720,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2941 121),Z7308,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4508,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1469,Z5923,Z1469,Z1469⟩,⟨(R u106 Z2379 106),(R Z6883 u64 64),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3246,(R Z7449 u16 16),Z3246,Z3246⟩⟩,⟨⟨(R u79 Z753 79),(R Z5214 u91 91),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u106 Z1743 106),Z6212,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2661,(R Z7044 u74 74),Z2661,Z2661⟩,⟨Z3539,(R Z7604 u64 64),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3840,(R Z7793 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1103 86),(R Z5426 u91 91),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u103 Z2004 103),Z6534,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 Z2843 117),(R Z7196 u16 16),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u103 Z323 103),(R Z4314 u91 91),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R u57 Z1245 57),Z5681,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2215,Z6761,Z2215,Z2215⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7367,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4615,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u32 Z1504 32),Z6010,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u103 Z2441 103),(R Z6931 u64 64),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3333,(R Z7474 u16 16),Z3333,Z3333⟩⟩,⟨⟨Z864,Z5254,Z864,Z864⟩,⟨(R u103 Z1802 103),(R Z6300 u16 16),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u124 Z2703 124),(R (R Z7073 u16 16) u74 74),(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3594,(R Z7651 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3883,(R Z7831 u64 64),(R u68 Z160 68)⟩,⟨(R u86 Z1123 86),(R Z5483 u91 91),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u103 Z2026 103),Z6594,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2893,(R Z7237 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u68 Z377 68),(R Z4366 u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1300,Z5794,Z1300,Z1300⟩,⟨(R u48 Z2247 48),Z6804,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u124 (R Z3101 u122 122) 124),(R Z7409 u16 16),(R u124 (R Z3101 u122 122) 124),(R u124 (R Z3101 u122 122) 124)⟩⟩,⟨⟨(R u78 Z687 78),Z4676,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u32 Z1560 32),Z6074,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6974,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3384,Z7492,Z3384,Z3384⟩⟩,⟨⟨Z935,Z5308,Z935,Z935⟩,⟨(R u68 Z1848 68),(R Z6336 u16 16),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2729 53),(R Z7112 u74 74),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3651,Z7691,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3759,Z7737,(R u1 Z14 1)⟩,⟨(R u4 Z986 4),Z5357,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6412,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2753,(R Z7140 u74 74),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z202 65),Z4234,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1163,Z5531,Z1163,Z1163⟩,⟨(R u57 Z2095 57),(R Z6670 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2921 57),Z7281,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z493,Z4480,Z493,Z493⟩,⟨Z1363,Z5834,Z1363,Z1363⟩,⟨Z2334,(R Z6855 u64 64),Z2334,Z2334⟩,⟨Z3200,(R Z7435 u16 16),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z740 79),Z4732,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1659,(R Z6149 u74 74),Z1659,Z1659⟩,⟨(R Z2610 u122 122),Z7016,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3446,Z7579,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3806,Z7779,(R u65 Z33 65)⟩,⟨(R u53 Z1038 53),Z5406,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1962,Z6486,Z1962,Z1962⟩,⟨(R u117 (R u86 Z2789 86) 117),Z7177,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z4282,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u86 Z1209 86),Z5577,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u122 122),(R (R Z6733 u16 16) u74 74),(R (R u106 (R Z2185 u74 74) 106) u122 122),(R (R u106 (R Z2185 u74 74) 106) u122 122)⟩,⟨(R (R u121 Z2945 121) u122 122),Z7338,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u68 Z580 68),Z4512,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1473,Z5966,Z1473,Z1473⟩,⟨(R u106 Z2391 106),(R Z6891 u74 74),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3260,(R Z7456 u16 16),Z3260,Z3260⟩⟩,⟨⟨(R u79 Z757 79),(R Z5221 u91 91),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u106 Z1755 106),(R Z6232 u64 64),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2666,(R Z7051 u74 74),Z2666,Z2666⟩,⟨Z3566,Z7621,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3866,Z7806,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1108 86),(R Z5445 u91 91),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u103 Z2009 103),Z6548,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2847 117),(R Z7200 u16 16),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4324 u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1268 121),Z5694,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2224,Z6777,Z2224,Z2224⟩,⟨(R u121 Z3039 121),Z7383,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4619,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u78 Z1532 78),Z6024,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u103 (R u79 Z2445 79) 103),(R Z6936 u16 16),(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩,⟨Z3351,(R (R Z7478 u16 16) u64 64),Z3351,Z3351⟩⟩,⟨⟨(R Z889 u22 22),Z5281,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1815,(R Z6310 u16 16),Z1815,Z1815⟩,⟨(R u124 Z2707 124),(R (R Z7077 u16 16) u74 74),(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3614,(R Z7659 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z3914 u91 91),Z7838,(R u68 Z164 68)⟩,⟨(R u86 Z1127 86),(R Z5494 u91 91),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2030,Z6606,Z2030,Z2030⟩,⟨Z2901,(R Z7247 u64 64),Z2901,Z2901⟩⟩,⟨⟨Z387,Z4376,Z387,Z387⟩,⟨Z1310,Z5805,Z1310,Z1310⟩,⟨(R u124 Z2276 124),Z6822,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7415 u16 16),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z694 78),Z4688,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1568,(R Z6097 u64 64),Z1568,Z1568⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6979,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3390,(R Z7511 u64 64),Z3390,Z3390⟩⟩,⟨⟨Z944,(R Z5319 u91 91),Z944,Z944⟩,⟨(R u68 Z1857 68),(R Z6344 u16 16),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2736 53),(R Z7116 u74 74),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3690,Z7701,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3776,(R Z7747 u64 64),(R u65 Z20 65)⟩,⟨(R u68 Z999 68),Z5382,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1924,Z6422,Z1924,Z1924⟩,⟨(R u53 Z2758 53),(R (R Z7144 u64 64) u74 74),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z212 65),Z4240,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1172,Z5555,Z1172,Z1172⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6697 u64 64),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2928 57),Z7287,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z518 u15 15),Z4492,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u32 Z1395 32),Z5856,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2345,Z6869,Z2345,Z2345⟩,⟨(R Z3209 u122 122),(R Z7439 u16 16),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R u79 Z744 79),Z5200,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u65 Z1692 65),(R Z6176 u16 16),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2634,(R Z7030 u64 64),Z2634,Z2634⟩,⟨Z3493,Z7588,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3828,Z7784,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5411,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1966,Z6498,Z1966,Z1966⟩,⟨(R u53 Z2810 53),Z7186,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z304 u39 39),Z4294,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1218,Z5583,Z1218,Z1218⟩,⟨Z2189,(R Z6742 u74 74),Z2189,Z2189⟩,⟨Z2999,Z7351,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z592 68),Z4600,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1487,Z5978,Z1487,Z1487⟩,⟨Z2401,Z6905,Z2401,Z2401⟩,⟨Z3292,(R Z7461 u16 16),Z3292,Z3292⟩⟩,⟨⟨(R u1 Z814 1),Z5229,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1788 u39 39),Z6262,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2691 u60 60),(R Z7059 u74 74),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3579,(R Z7632 u64 64),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3875,Z7818,(R u4 Z150 4)⟩,⟨(R u86 Z1115 86),(R Z5452 u91 91),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u103 Z2013 103),Z6564,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2878,Z7224,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z353 4),(R Z4346 u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1280 121),Z5700,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2235,(R Z6782 u16 16),Z2235,Z2235⟩,⟨(R u124 Z3087 124),(R Z7394 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u79 Z638 79),Z4632,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u86 Z1544 86),Z6034,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u48 Z2456 48),(R Z6944 u16 16),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3357,(R (R Z7482 u16 16) u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u86 Z897 86),Z5288,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u4 Z1827 4),(R Z6318 u16 16),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2721 53),(R Z7083 u74 74),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3620,(R Z7672 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4195 u91 91),Z7843,(R u68 Z168 68)⟩,⟨Z1134,(R Z5499 u91 91),Z1134,Z1134⟩,⟨(R u48 Z2045 48),Z6622,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2905,Z7260,Z2905,Z2905⟩⟩,⟨⟨(R u1 Z405 1),Z4398,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1316,Z5810,Z1316,Z1316⟩,⟨Z2295,(R Z6828 u64 64),Z2295,Z2295⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7421 u16 16),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 (R Z701 u74 74) 78),Z4702,(R u78 (R Z701 u74 74) 78),(R u78 (R Z701 u74 74) 78)⟩,⟨(R u79 Z1595 79),(R (R Z6110 u16 16) u74 74),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2560,Z6988,Z2560,Z2560⟩,⟨Z3417,(R Z7538 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R Z964 u91 91),(R Z5325 u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1863 68),Z6354,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2740 117),(R Z7122 u74 74),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3719,Z7710,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3787,(R Z7758 u64 64),(R u65 Z25 65)⟩,⟨(R u68 Z1008 68),Z5389,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1939,Z6438,Z1939,Z1939⟩,⟨(R u117 Z2781 117),(R Z7161 u74 74),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z228,Z4251,Z228,Z228⟩,⟨Z1179,Z5561,Z1179,Z1179⟩,⟨(R u121 Z2125 121),(R Z6710 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2937 121),(R Z7291 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z546,Z4499,Z546,Z546⟩,⟨(R (R Z1441 u91 91) u96 96),Z5864,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u48 Z2350 48),Z6876,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3234 u64 64),(R (R Z7443 u16 16) u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u79 Z748 79),Z5207,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1734 u42 42),Z6194,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2649,(R Z7037 u74 74),Z2649,Z2649⟩,⟨Z3503,Z7597,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3833,Z7788,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1064 117),(R Z5419 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1973,Z6512,Z1973,Z1973⟩,⟨(R u117 Z2833 117),(R Z7191 u16 16),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u103 (R u79 Z316 79) 103),Z4306,(R u103 (R u79 Z316 79) 103),(R u103 (R u79 Z316 79) 103)⟩,⟨Z1235,Z5675,Z1235,Z1235⟩,⟨Z2204,Z6753,Z2204,Z2204⟩,⟨(R u57 Z3013 57),(R Z7361 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z619,Z4607,Z619,Z619⟩,⟨Z1498,Z5994,Z1498,Z1498⟩,⟨Z2413,(R Z6916 u64 64),Z2413,Z2413⟩,⟨Z3323,(R Z7468 u16 16),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z849 65),Z5234,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1794,Z6288,Z1794,Z1794⟩,⟨(R u124 Z2697 124),(R (R Z7069 u16 16) u74 74),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3586,Z7641,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3879,Z7823,(R u4 Z156 4)⟩,⟨(R u86 Z1119 86),(R Z5477 u91 91),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u103 Z2021 103),Z6578,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2884 u64 64),Z7232,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4355 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1291,Z5707,Z1291,Z1291⟩,⟨Z2239,(R Z6788 u16 16),Z2239,Z2239⟩,⟨(R u124 Z3097 124),(R Z7401 u16 16),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u78 Z680 78),Z4644,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1554 32),Z6054,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R u48 (R Z2477 u16 16) 48) u64 64),Z6961,(R (R u48 (R Z2477 u16 16) 48) u64 64),(R (R u48 (R Z2477 u16 16) 48) u64 64)⟩,⟨Z3375,(R Z7486 u16 16),Z3375,Z3375⟩⟩,⟨⟨(R u86 Z908 86),Z5301,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u4 Z1834 4),(R Z6328 u16 16),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2725 53),(R Z7105 u74 74),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3641,(R Z7684 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4200,(R Z7850 u64 64),(R u68 Z172 68)⟩,⟨Z1146,(R Z5505 u91 91),Z1146,Z1146⟩,⟨(R u103 Z2059 103),Z6634,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2909,(R Z7264 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u65 Z430 65),Z4406,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1337 u74 74) u122 122),Z5823,(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨Z2310,Z6839,Z2310,Z2310⟩,⟨Z3158,(R Z7425 u16 16),Z3158,Z3158⟩⟩,⟨⟨(R u79 Z732 79),Z4714,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u32 Z1608 32),(R Z6126 u74 74),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2581,Z6992,Z2581,Z2581⟩,⟨Z3424,(R Z7556 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R Z969 u91 91),Z5332,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u53 Z1881 53),Z6370,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2744 117),(R (R Z7127 u64 64) u74 74),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3733,Z7715,Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34300 ok34300)
