import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s32535 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408231) (lf 8560262128882793775160) (lf 90117)) (node (lf 8412526040113757855876) (lf 9150566939844758159404) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1035945575395639430) (lf 1022425976996937748) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 811051) (lf 8191210130727875624974) (lf 811051) (lf 811051))) (node (node (lf 1384601) (lf 810743599498428462) (lf 1384601) (lf 1384601)) (node (lf 130304007577741) (lf 1080962874132054068) (lf 130304007577741) (lf 130304007577741)) (node (lf 16174948497) (lf 1022439171941974048) (lf 16174948497) (lf 16174948497)) (node (lf 8892402629997261095088) (lf 7010483406417541988374) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10403111059) (lf 1035930175722176517) (lf 10403111059) (lf 10403111059)) (node (lf 12148170915) (lf 1117024657037197366) (lf 12148170915) (lf 12148170915)) (node (lf 1117012018962432152) (lf 972881979761164350) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3113020) (lf 8191147086930162090010) (lf 3113020) (lf 3113020))) (node (node (lf 10805747853) (lf 1117019160351539302) (lf 10805747853) (lf 10805747853)) (node (lf 1126004372998078634) (lf 9371972930014716657754) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 57731139018789) (lf 5903624714399380570126) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457327) (lf 828752495416639524) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1335431) (lf 3424627) (lf 122060555403324) (lf 1335431)) (node (lf 2751782949) (lf 8043591159733843034158) (lf 2751782949) (lf 2751782949)) (node (lf 14027399365) (lf 1022424877619511318) (lf 14027399365) (lf 14027399365)) (node (lf 1663147) (lf 7010438369321756573716) (lf 1663147) (lf 1663147))) (node (node (lf 13624369291) (lf 837768490630152197) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943849737030778894) (lf 8486466143189543338036) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5570600981) (lf 1044959919126413348) (lf 5570600981) (lf 5570600981)) (node (lf 2056403) (lf 8191102048734865047574) (lf 2056403) (lf 2056403))) (node (node (lf 963853893275631750) (lf 126452897726542) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101716973740181) (lf 8486484160886587736122) (lf 101716973740181) (lf 101716973740181)) (node (lf 9224371956933029609626) (lf 1130525565549002822) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17114800369) (lf 8560289133987883630618) (lf 17114800369) (lf 17114800369))) (node (node (lf 4228128783) (lf 6641611587432091074604) (lf 4228128783) (lf 4228128783)) (node (lf 8523341883) (lf 9372063014101892137072) (lf 8523341883) (lf 8523341883)) (node (lf 128108608413863) (lf 8191029986742780477454) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440955) (lf 792724797909237798) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1613957) (lf 3506557) (lf 999920076709412932) (lf 1613957)) (node (lf 15637749925) (lf 8043618181331607306286) (lf 15637749925) (lf 15637749925)) (node (lf 14832771275) (lf 124804905009178) (lf 14832771275) (lf 14832771275)) (node (lf 7584211047) (lf 7969786154746709934100) (lf 7584211047) (lf 7584211047))) (node (node (lf 79174434898054) (lf 1144013270325116980) (lf 79174434898054) (lf 79174434898054)) (node (lf 8781505959783715651750) (lf 9372026952319524274228) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311441748119) (lf 1022431476434206768) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800663) (lf 120956345876502) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805780631) (lf 1117010364392734806) (lf 10805780631) (lf 10805780631)) (node (lf 31339772698647) (lf 1080981565829988430) (lf 31339772698647) (lf 31339772698647)) (node (lf 69825364451415) (lf 127558584336488) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293449) (lf 7969822190140798730272) (lf 3293449) (lf 3293449))) (node (node (lf 270361) (lf 9150395803058917769260) (lf 270361) (lf 270361)) (node (lf 12416589985) (lf 124809334849548) (lf 12416589985) (lf 12416589985)) (node (lf 62129454227529) (lf 7231844330904412749838) (lf 62129454227529) (lf 62129454227529)) (node (lf 3408207) (lf 8191246172719034187814) (lf 3408207) (lf 3408207)))) (node (node (node (lf 335889) (lf 837764097751072812) (lf 999920078051590232) (lf 335889)) (node (lf 11745452171) (lf 8855419035764380090414) (lf 11745452171) (lf 11745452171)) (node (lf 1062963874826322060) (lf 1130493677161185312) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 1974385) (lf 8191327227616722354196) (lf 1974385) (lf 1974385))) (node (node (lf 11879456911) (lf 131950321729590) (lf 11879456911) (lf 11879456911)) (node (lf 11879702673) (lf 1026938369496236086) (lf 11879702673) (lf 11879702673)) (node (lf 1777753) (lf 1044959920468590648) (lf 1777753) (lf 1777753)) (node (lf 13872496543862660726840) (lf 999920073622405142) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 50031738707987) (lf 1144034160575987719) (lf 50031738707987) (lf 50031738707987)) (node (lf 16711622837) (lf 8486484176279750525014) (lf 16711622837) (lf 16711622837)) (node (lf 6376005665) (lf 7010483400919983849484) (lf 6376005665) (lf 6376005665)) (node (lf 3359007) (lf 7969930276531855818784) (lf 3359007) (lf 3359007))) (node (node (lf 88253503491431971867082756) (lf 9150422824656682041388) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13490495683) (lf 1022431474152505358) (lf 13490495683) (lf 13490495683)) (node (lf 136904835899593) (lf 792711603769704462) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391835) (lf 8191291214212866113584) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548871) (lf 3309929) (lf 936853181466918972) (lf 548871)) (node (lf 88858040197222780681601030) (lf 9150611975841031946284) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973286983) (lf 124809334915092) (lf 5973286983) (lf 5973286983)) (node (lf 1941731) (lf 990900779202691086) (lf 1941731) (lf 1941731))) (node (node (lf 1138699) (lf 95666571952174) (lf 1138699) (lf 1138699)) (node (lf 8707655931444491223180) (lf 7896044232040197341236) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 745555) (lf 1022408385884373028) (lf 745555) (lf 745555)) (node (lf 679987) (lf 990879889018322966) (lf 679987) (lf 679987))) (node (node (lf 14161240211) (lf 1080966172666970119) (lf 14161240211) (lf 14161240211)) (node (lf 837768498751226002) (lf 981886979388588090) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1558297154224275482) (lf 1044959920871243838) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 1720444884563640414) (lf 972862187813437466) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 87971266199692) (lf 1144040757645852679) (lf 87971266199692) (lf 87971266199692)) (node (lf 9224227823600260169882) (lf 9150666044325327929434) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 130307766132933) (lf 5682272792713718054926) (lf 130307766132933) (lf 130307766132933)) (node (lf 3260721) (lf 8191183121224739258404) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597579) (lf 3375481) (lf 7674737351848366751806) (lf 1597579)) (node (lf 3288670245) (lf 9371756733043346669614) (lf 3288670245) (lf 3288670245)) (node (lf 15638077641) (lf 972859989528608790) (lf 15638077641) (lf 15638077641)) (node (lf 925805) (lf 6789122476433113088020) (lf 925805) (lf 925805))) (node (node (lf 1206988890464952324) (lf 963869285229969460) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 105015240155303) (lf 8486484157588052852788) (lf 105015240155303) (lf 105015240155303)) (node (lf 186922480205844) (lf 1022421580158320678) (lf 186922480205844) (lf 186922480205844)) (node (lf 1728691) (lf 7969786155846221561878) (lf 1728691) (lf 1728691))) (node (node (lf 1253401) (lf 136348502523982) (lf 1253401) (lf 1253401)) (node (lf 134702591025301) (lf 8486529196882861523002) (lf 134702591025301) (lf 134702591025301)) (node (lf 1826911) (lf 124809335406672) (lf 1826911) (lf 1826911)) (node (lf 17047683312) (lf 8191093047033168429088) (lf 17047683312) (lf 17047683312))) (node (node (lf 4228079639) (lf 8043564137036567134252) (lf 4228079639) (lf 4228079639)) (node (lf 8523341871) (lf 1022401787203895308) (lf 8523341871) (lf 8523341871)) (node (lf 8781695141208057757862) (lf 6493947546356924235790) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3244349) (lf 828753594928267302) (lf 3244349) (lf 3244349)))) (node (node (node (lf 319495) (lf 3408255) (lf 8560226107782356140102) (lf 319495)) (node (lf 8560118009301034123428) (lf 9371783754641110941742) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14832771269) (lf 1022425977399590938) (lf 14832771269) (lf 14832771269)) (node (lf 8523735143) (lf 7969822183543728963604) (lf 8523735143) (lf 8523735143))) (node (node (lf 1140973581) (lf 102263641554998) (lf 1140973581) (lf 1140973581)) (node (lf 8781505959233624260750) (lf 981886979388424246) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804250415303) (lf 1044959919931719728) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986667575) (lf 990896381692985366) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416393365) (lf 1026940568519524359) (lf 12416393365) (lf 12416393365)) (node (lf 93696104730989123407855654) (lf 1080983764853276750) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 69825364418639) (lf 5903597691702104670220) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260685) (lf 972865486348320800) (lf 3260685) (lf 3260685))) (node (node (lf 2617548835) (lf 963864884029079596) (lf 2617548835) (lf 2617548835)) (node (lf 104465954111648) (lf 1022398488803180558) (lf 104465954111648) (lf 104465954111648)) (node (lf 108807456308923179341512744) (lf 8191075022739054264334) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3244369) (lf 8191183127821809025072) (lf 3244369) (lf 3244369)))) (node (node (node (lf 79791760605869320014184452) (lf 981879285827190828) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1417261) (lf 8855464071760653877294) (lf 1417261) (lf 1417261)) (node (lf 52232238784583) (lf 124805307662368) (lf 52232238784583) (lf 52232238784583)) (node (lf 13577312605488510795824) (lf 6493947550754970746902) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14026940557) (lf 139646903238710) (lf 14026940557) (lf 14026940557)) (node (lf 16174686381) (lf 1144031961552699446) (lf 16174686381) (lf 16174686381)) (node (lf 8120901719) (lf 124807857881148) (lf 8120901719) (lf 8120901719)) (node (lf 16712114393) (lf 6789122479731647971354) (lf 16712114393) (lf 16712114393))) (node (node (lf 12550627467) (lf 1035953267681312868) (lf 12550627467) (lf 12550627467)) (node (lf 16711622809) (lf 8486529212276024311894) (lf 16711622809) (lf 16711622809)) (node (lf 193520355377184) (lf 8191093036038052151308) (lf 193520355377184) (lf 193520355377184)) (node (lf 3178789) (lf 8191327234213792120864) (lf 3178789) (lf 3178789))) (node (node (lf 125905424130211) (lf 1035922479140945964) (lf 125905424130211) (lf 125905424130211)) (node (lf 1630279) (lf 1044959917650018318) (lf 1630279) (lf 1630279)) (node (lf 8855486620552901755048) (lf 828740400788733966) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3539291) (lf 936849882932019256) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 286739) (lf 3285391) (lf 1044939574134423612) (lf 286739)) (node (lf 96218610196643) (lf 9371981911925203976236) (lf 96218610196643) (lf 96218610196643)) (node (lf 7047028805) (lf 1022405086409916438) (lf 7047028805) (lf 7047028805)) (node (lf 1958115) (lf 8191291195521168441358) (lf 1958115) (lf 1958115))) (node (node (lf 9597722763) (lf 1026916381478387758) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 9150422829054728552500) (lf 1433647) (lf 1433647)) (node (lf 14698602707) (lf 1022421580024102948) (lf 14698602707) (lf 14698602707)) (node (lf 2007267) (lf 738672806287671318) (lf 2007267) (lf 2007267))) (node (node (lf 10182836929063844724740) (lf 1144016568860000314) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 29140480991253) (lf 1116994970222968890) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610379350227) (lf 124809335308356) (lf 122610379350227) (lf 122610379350227)) (node (lf 14093884494345342271550) (lf 7969849208440028119066) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 120957017686156) (lf 1144046255204073477) (lf 120957017686156) (lf 120957017686156)) (node (lf 4094074925) (lf 9150621013826612281444) (lf 4094074925) (lf 4094074925)) (node (lf 8707908163813707907236) (lf 6789077437138304417806) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3473719) (lf 120957285400612) (lf 3473719) (lf 3473719)))) (node (node (node (lf 7158066364012550996100) (lf 3473785) (lf 990906279982137406) (lf 7158066364012550996100)) (node (lf 7046832169) (lf 981880382318624814) (lf 7046832169) (lf 7046832169)) (node (lf 6107553867) (lf 1022439171270885398) (lf 6107553867) (lf 6107553867)) (node (lf 892973) (lf 8191075026037589147668) (lf 892973) (lf 892973))) (node (node (lf 11610988683) (lf 1026919680147488820) (lf 11610988683) (lf 11610988683)) (node (lf 131404458762415) (lf 8486529193584326639668) (lf 131404458762415) (lf 131404458762415)) (node (lf 52232775720983) (lf 1022435873809694758) (lf 52232775720983) (lf 52232775720983)) (node (lf 16443547829) (lf 7010591492808599076886) (lf 16443547829) (lf 16443547829))) (node (node (lf 5972893719) (lf 139647037456462) (lf 5972893719) (lf 5972893719)) (node (lf 1098979476296319124) (lf 8855473085556978401338) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 778331) (lf 1044959922079203408) (lf 778331) (lf 778331)) (node (lf 3416479) (lf 7010555469509138186272) (lf 3416479) (lf 3416479))) (node (node (lf 6375858203) (lf 810742494550982700) (lf 6375858203) (lf 6375858203)) (node (lf 140200551866543) (lf 1022413881831981068) (lf 140200551866543) (lf 140200551866543)) (node (lf 62129454243941) (lf 7969687072256372719630) (lf 62129454243941) (lf 62129454243941)) (node (lf 3547567) (lf 8560118003799113007142) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1368199) (lf 136348502523909) (lf 999920076843630662) (lf 1368199)) (node (lf 3959808043) (lf 1116988373153202222) (lf 3959808043) (lf 3959808043)) (node (lf 14832771213) (lf 1022435873004388378) (lf 14832771213) (lf 14832771213)) (node (lf 8523735087) (lf 936830091722719252) (lf 8523735087) (lf 8523735087))) (node (node (lf 2214731789) (lf 119855693643830) (lf 2214731789) (lf 2214731789)) (node (lf 62125695688721) (lf 1116994970222805046) (lf 62125695688721) (lf 62125695688721)) (node (lf 122609976533143) (lf 882806688678707256) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114783975) (lf 7674737329858134196246) (lf 17114783975) (lf 17114783975))) (node (node (lf 14564139161) (lf 1080983764853276679) (lf 14564139161) (lf 14564139161)) (node (lf 66524279136309) (lf 1117018059967332430) (lf 66524279136309) (lf 66524279136309)) (node (lf 139652943790294) (lf 6051198665889813790732) (lf 139652943790294) (lf 139652943790294)) (node (lf 3195157) (lf 7674701306558673305632) (lf 3195157) (lf 3195157))) (node (node (lf 12013838499) (lf 1116987273641377836) (lf 12013838499) (lf 12013838499)) (node (lf 13624729795) (lf 1022407284896333838) (lf 13624729795) (lf 13624729795)) (node (lf 132506789404901) (lf 8191093037137563779086) (lf 132506789404901) (lf 132506789404901)) (node (lf 3391829) (lf 120958090706992) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1646727) (lf 1035922479140667399) (lf 1646727) (lf 1646727)) (node (lf 59927477755949) (lf 9371981913024715604014) (lf 59927477755949) (lf 59927477755949)) (node (lf 100949364644900102929465358) (lf 1130511269347491872) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507191877809) (lf 7674539171474529533974) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1204243) (lf 963872580610506757) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 1144034160575987766) (lf 1466419) (lf 1466419)) (node (lf 8120901705) (lf 15235514428) (lf 8120901705) (lf 8120901705)) (node (lf 16711884985) (lf 7969714100451206758426) (lf 16711884985) (lf 16711884985))) (node (node (lf 120409073868939) (lf 1144039658134208517) (lf 120409073868939) (lf 120409073868939)) (node (lf 33539064487963) (lf 8855473100950141190230) (lf 33539064487963) (lf 33539064487963)) (node (lf 843875) (lf 8191183108030599725068) (lf 843875) (lf 843875)) (node (lf 3309861) (lf 8560289137286418513952) (lf 3309861) (lf 3309861))) (node (node (lf 99517413531813) (lf 8412679162496524402732) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217821732469624815622) (lf 1022407285298987028) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909421) (lf 855761998687207438) (lf 909421) (lf 909421)) (node (lf 3440993) (lf 7674701319752812838968) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 999913472794427452) (lf 1204357)) (node (lf 1035920284480454790) (lf 810743594062610478) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13490512069) (lf 1022418280549646358) (lf 13490512069) (lf 13490512069)) (node (lf 1859787) (lf 1044956069359321102) (lf 1859787) (lf 1859787))) (node (node (lf 10403045515) (lf 1144009971790233646) (lf 10403045515) (lf 10403045515)) (node (lf 34637904994319) (lf 1080962874132250676) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698569875) (lf 1022435873675477028) (lf 14698569875) (lf 14698569875)) (node (lf 2023651) (lf 747680005542428694) (lf 2023651) (lf 2023651))) (node (node (lf 1237015) (lf 119855693643854) (lf 1237015) (lf 1237015)) (node (lf 33538661720085) (lf 8855401027962940342330) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610245066907) (lf 1022431477910601798) (lf 122610245066907) (lf 122610245066907)) (node (lf 17114718399) (lf 7969930273233320935450) (lf 17114718399) (lf 17114718399))) (node (node (lf 6375612443) (lf 1144050653250650117) (lf 6375612443) (lf 6375612443)) (node (lf 4228341815) (lf 9372063007504822370404) (lf 4228341815) (lf 4228341815)) (node (lf 57731273252903) (lf 7305586271203111387150) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277113) (lf 8191246171619522560036) (lf 3277113) (lf 3277113)))) (node (node (node (lf 565253) (lf 3391869) (lf 8191327250706466537534) (lf 565253)) (node (lf 12416524455) (lf 1116988373153005614) (lf 12416524455) (lf 12416524455)) (node (lf 1794251) (lf 1022407285701640218) (lf 1794251) (lf 1794251)) (node (lf 1941733) (lf 990882087907393556) (lf 1941733) (lf 1941733))) (node (node (lf 1171471) (lf 1080962875541815348) (lf 1171471) (lf 1171471)) (node (lf 105015105872015) (lf 8855473082258443518004) (lf 105015105872015) (lf 105015105872015)) (node (lf 103367511432038939215151126) (lf 1022418282294476848) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147495) (lf 8191183113528157863958) (lf 8121147495) (lf 8121147495))) (node (node (lf 3825475609) (lf 1080981567239487574) (lf 3825475609) (lf 3825475609)) (node (lf 31339772796967) (lf 9372026955618059157562) (lf 31339772796967) (lf 31339772796967)) (node (lf 8523604047) (lf 1130525566756962392) (lf 8523604047) (lf 8523604047)) (node (lf 3178761) (lf 8191147090228696973344) (lf 3178761) (lf 3178761))) (node (node (lf 6375858191) (lf 8043591158634331406380) (lf 6375858191) (lf 6375858191)) (node (lf 1564857) (lf 1022424876948422668) (lf 1564857) (lf 1564857)) (node (lf 66528037642343) (lf 6493974567954688507918) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162439) (lf 7674701309857208188966) (lf 3162439) (lf 3162439)))) (node (node (node (lf 204807) (lf 94566925910060) (lf 8560262142076933308496) (lf 204807)) (node (lf 12550774955) (lf 9150548926545760272430) (lf 12550774955) (lf 12550774955)) (node (lf 15906414733) (lf 1022439171539320858) (lf 15906414733) (lf 15906414733)) (node (lf 16175194287) (lf 8191210134026410508308) (lf 16175194287) (lf 16175194287))) (node (node (lf 5436088337) (lf 125351036895239) (lf 5436088337) (lf 5436088337)) (node (lf 11216124826914660876304) (lf 125351037091894) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9076798002144061571222) (lf 1022435875017654328) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66527500640313) (lf 990906277297782806) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6107127827) (lf 1117012562409111559) (lf 6107127827) (lf 6107127827)) (node (lf 11511308765289750265880) (lf 1117024657037197390) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 17047478486) (lf 7010438364923710062604) (lf 17047478486) (lf 17047478486)) (node (lf 3326229) (lf 8560145022098342395936) (lf 3326229) (lf 3326229))) (node (node (lf 8338730055520019054755) (lf 8043618180232095678508) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613893) (lf 124804099702798) (lf 1613893) (lf 1613893)) (node (lf 132506789404841) (lf 7305658328797149446158) (lf 132506789404841) (lf 132506789404841)) (node (lf 3408215) (lf 8191210149419573297200) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1646725) (lf 1116987274514333740) (lf 1646725) (lf 1646725)) (node (lf 97318390292645) (lf 837768490630168628) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465225) (lf 1130517866417356832) (lf 5436465225) (lf 5436465225)) (node (lf 16175145169) (lf 8559982887014198624278) (lf 16175145169) (lf 16175145169))) (node (node (lf 10134659219) (lf 1026922976333217797) (lf 10134659219) (lf 10134659219)) (node (lf 3959873587) (lf 1144039658134208566) (lf 3959873587) (lf 3959873587)) (node (lf 136354006221000) (lf 127558583386172) (lf 136354006221000) (lf 136354006221000)) (node (lf 2056411) (lf 6494001596149522546714) (lf 2056411) (lf 2056411))) (node (node (lf 14832378011) (lf 1080990361923141637) (lf 14832378011) (lf 14832378011)) (node (lf 11584825526706189451290) (lf 9372062999808240975958) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1892579) (lf 8191246158425383026700) (lf 1892579) (lf 1892579)) (node (lf 3309863) (lf 6789194542823244169252) (lf 3309863) (lf 3309863))) (node (node (lf 6641602578041397330052) (lf 9371909854331165917228) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 963880284776317062) (lf 124804502355988) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 909411) (lf 999877188910546958) (lf 909411) (lf 909411)) (node (lf 3391845) (lf 8191246182614638837816) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 90119) (lf 3424615) (lf 999920075904106552) (lf 90119)) (node (lf 1368103) (lf 9371927868729675431980) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 1022431474555158548) (lf 1646665) (lf 1646665)) (node (lf 614443) (lf 8560145012202737745934) (lf 614443) (lf 614443))) (node (node (lf 1646745) (lf 95666437537838) (lf 1646745) (lf 1646745)) (node (lf 130303739076749) (lf 1116991671687888948) (lf 130303739076749) (lf 130303739076749)) (node (lf 131955422724240) (lf 1130525562998865952) (lf 131955422724240) (lf 131955422724240)) (node (lf 974931) (lf 7231844335302459260950) (lf 974931) (lf 974931))) (node (node (lf 12013723795) (lf 1035930175722176519) (lf 12013723795) (lf 12013723795)) (node (lf 12148170899) (lf 1144046255204073526) (lf 12148170899) (lf 12148170899)) (node (lf 136354006106264) (lf 1022435875420307518) (lf 136354006106264) (lf 136354006106264)) (node (lf 25502253116) (lf 8191183115727181119514) (lf 25502253116) (lf 25502253116))) (node (node (lf 14832378005) (lf 1117019160485757030) (lf 14832378005) (lf 14832378005)) (node (lf 1126004372998078618) (lf 8855473103149164445786) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 13134568226422340206660) (lf 666610814203101198) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3506479) (lf 7010591500505180471332) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1597575) (lf 3473779) (lf 1044957166320730172) (lf 1597575)) (node (lf 3288670247) (lf 8486313017503677579310) (lf 3288670247) (lf 3288670247)) (node (lf 14564270277) (lf 1022425977131155478) (lf 14564270277) (lf 14564270277)) (node (lf 9224444023323630321834) (lf 8191029990041315360788) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7453250302387237781643) (lf 837768495663366196) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524510375) (lf 8855401024664405458996) (lf 97318524510375) (lf 97318524510375)) (node (lf 5973254165) (lf 1022413883576811558) (lf 5973254165) (lf 5973254165)) (node (lf 2056371) (lf 8560036930209727168534) (lf 2056371) (lf 2056371))) (node (node (lf 963853893275631750) (lf 131950321729614) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 99517816152213) (lf 8855419042361449857082) (lf 99517816152213) (lf 99517816152213)) (node (lf 9224362949183415074970) (lf 1044959921408114758) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2089209) (lf 6789140497428692369440) (lf 2089209) (lf 2089209))) (node (node (lf 6375612431) (lf 783720896786710572) (lf 6375612431) (lf 6375612431)) (node (lf 4228309039) (lf 1022395190134030348) (lf 4228309039) (lf 4228309039)) (node (lf 131407143297191) (lf 8559964868217642598414) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473723) (lf 990888686185218086) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1105927) (lf 3539325) (lf 7969930297422576746566) (lf 1105927)) (node (lf 12416589993) (lf 8412553062806469427246) (lf 12416589993) (lf 12416589993)) (node (lf 14027415693) (lf 137999044542490) (lf 14027415693) (lf 14027415693)) (node (lf 8523751535) (lf 8191147083631627206676) (lf 8523751535) (lf 8523751535))) (node (node (lf 95667176464518) (lf 1144013269854748679) (lf 95667176464518) (lf 95667176464518)) (node (lf 8781442908838841073806) (lf 9372062981116543303732) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122610110881991) (lf 1022435874480783408) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523800631) (lf 999881586957058070) (lf 8523800631) (lf 8523800631))) (node (node (lf 12416393367) (lf 1144031962022789206) (lf 12416393367) (lf 12416393367)) (node (lf 65424767508519) (lf 1117010363385823310) (lf 65424767508519) (lf 65424767508519)) (node (lf 69825364451407) (lf 1044959923018727518) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326217) (lf 8191183119025716002848) (lf 3326217) (lf 3326217))) (node (node (lf 270353) (lf 9371756731943835041836) (lf 270353) (lf 270353)) (node (lf 1515697) (lf 1022439170599796748) (lf 1515697) (lf 1515697)) (node (lf 62129454227497) (lf 7674566188674247294990) (lf 62129454227497) (lf 62129454227497)) (node (lf 3440975) (lf 8191291208715307974694) (lf 3440975) (lf 3440975)))) (node (node (node (lf 598033) (lf 94567060324396) (lf 1044956074325377112) (lf 598033)) (node (lf 12550758563) (lf 9150566940944269787182) (lf 12550758563) (lf 12550758563)) (node (lf 1062970472298791052) (lf 1022408385615937568) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 62129454063665) (lf 8560262109091584475156) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14026940559) (lf 131948911968263) (lf 14026940559) (lf 14026940559)) (node (lf 16174686383) (lf 1035945568885194806) (lf 16174686383) (lf 16174686383)) (node (lf 729175) (lf 124807320944700) (lf 729175) (lf 729175)) (node (lf 1693419987324829752) (lf 1044956069896192022) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 10404369013426299748362) (lf 1144034161180262490) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 136901614280873) (lf 8855419057754612645974) (lf 136901614280873) (lf 136901614280873)) (node (lf 5973352481) (lf 7674566187574735667212) (lf 5973352481) (lf 5973352481)) (node (lf 3408159) (lf 990906277968871456) (lf 3408159) (lf 3408159))) (node (node (lf 88255274378863047984037892) (lf 9371783753541599313964) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15369543875) (lf 1022435872199081998) (lf 15369543875) (lf 15369543875)) (node (lf 136904835899561) (lf 7010555459613533536270) (lf 136904835899561) (lf 136904835899561)) (node (lf 3440987) (lf 8191327243009885143088) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 155659) (lf 3342697) (lf 972881979022753852) (lf 155659)) (node (lf 88859811084653856798556166) (lf 9371972904725949218860) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047028807) (lf 1130525562193559572) (lf 7047028807) (lf 7047028807)) (node (lf 2056429) (lf 8191246159524894654478) (lf 2056429) (lf 2056429))) (node (node (lf 1006739467) (lf 981880385204600878) (lf 1006739467) (lf 1006739467)) (node (lf 1062946280693907596) (lf 8043618184630142189620) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 680003) (lf 1022413883442593828) (lf 680003) (lf 680003)) (node (lf 1666396739890462770) (lf 8191075027137100775446) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7748434236364146507923) (lf 1080966174210916410) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482805) (lf 1026922976333381690) (lf 1482805) (lf 1482805)) (node (lf 1558297154224209946) (lf 1022425980218163268) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 1720444884563640382) (lf 120956614311962) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 120957017735316) (lf 1144040758250029158) (lf 120957017735316) (lf 120957017735316)) (node (lf 33539064504365) (lf 9372026973210245202010) (lf 33539064504365) (lf 33539064504365)) (node (lf 128108474179749) (lf 5903633721598635327502) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309873) (lf 8560118002699601379364) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335443) (lf 3408249) (lf 990900782423916606) (lf 1335443)) (node (lf 3825541157) (lf 837765192095285294) (lf 3825541157) (lf 3825541157)) (node (lf 15638143177) (lf 1022435872735952918) (lf 15638143177) (lf 15638143177)) (node (lf 7584194605) (lf 720657308266528788) (lf 7584194605) (lf 7584194605))) (node (node (lf 9731940491) (lf 981883683739484212) (lf 9731940491) (lf 9731940491)) (node (lf 97318524477583) (lf 8855419039062914973748) (lf 97318524477583) (lf 97318524477583)) (node (lf 186922882859028) (lf 1022424878693253158) (lf 186922882859028) (lf 186922882859028)) (node (lf 9224480056518695862450) (lf 990888685111476246) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1677910037) (lf 139646433083397) (lf 1677910037) (lf 1677910037)) (node (lf 134702322458773) (lf 8855464078357723643962) (lf 134702322458773) (lf 134702322458773)) (node (lf 6376087639) (lf 138003474939984) (lf 6376087639) (lf 6376087639)) (node (lf 3162371) (lf 6789149504627947126816) (lf 3162371) (lf 3162371))) (node (node (lf 6375563287) (lf 8412499018511429255212) (lf 6375563287) (lf 6375563287)) (node (lf 12819325103) (lf 1022405085738827788) (lf 12819325103) (lf 12819325103)) (node (lf 9076843046387410583718) (lf 6789095451536813932558) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3277117) (lf 7674674288259443916838) (lf 3277117) (lf 3277117)))) (node (node (node (lf 581639) (lf 3441023) (lf 990910678565584966) (lf 581639)) (node (lf 1400875) (lf 1026916379263615022) (lf 1400875) (lf 1400875)) (node (lf 15906513093) (lf 1130512368456482842) (lf 15906513093) (lf 15906513093)) (node (lf 7449927759) (lf 990893083023835156) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214731791) (lf 8926117942) (lf 2214731791) (lf 2214731791)) (node (lf 1450033) (lf 1026922976333217846) (lf 1450033) (lf 1450033)) (node (lf 119311441649815) (lf 124806918275128) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114800375) (lf 8191210135125922136086) (lf 17114800375) (lf 17114800375))) (node (node (lf 14563877013) (lf 1035947770123173978) (lf 14563877013) (lf 14563877013)) (node (lf 93696104730988573316399126) (lf 1117012562409111630) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6376054863) (lf 7010402336126691033100) (lf 6376054863) (lf 6376054863)) (node (lf 3293453) (lf 120957016965152) (lf 3293453) (lf 3293453))) (node (node (lf 87650737709102135901454371) (lf 981879282806997036) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 4765294659) (lf 1022399588314824718) (lf 4765294659) (lf 4765294659)) (node (lf 108807751456828358694338600) (lf 8560009904213916385294) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3260753) (lf 8560118009296671146032) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1187975) (lf 1026915281966759980) (lf 1187975) (lf 1187975)) (node (lf 33538393350181) (lf 9150611976940543574062) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535523106831) (lf 137999447195680) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175194345) (lf 6789095455934860443670) (lf 16175194345) (lf 16175194345))) (node (node (lf 14027071633) (lf 139647037456438) (lf 14027071633) (lf 14027071633)) (node (lf 16174686377) (lf 1026940568519524406) (lf 16174686377) (lf 16174686377)) (node (lf 729161) (lf 124808529051708) (lf 729161) (lf 729161)) (node (lf 16712114361) (lf 720660606801412122) (lf 16712114361) (lf 16712114361))) (node (node (lf 14698111115) (lf 1080989263820882020) (lf 14698111115) (lf 14698111115)) (node (lf 1116994424494424216) (lf 8855464093750886432854) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1585318751787155488) (lf 8191102043237306908684) (lf 1585318751787155488) (lf 1585318751787155488)) (node (lf 3195173) (lf 8560262115688654241824) (lf 3195173) (lf 3195173))) (node (node (lf 99517413499043) (lf 1116987273641574444) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630151028807) (lf 1022401787740766228) (lf 56630151028807) (lf 56630151028807)) (node (lf 9150634525732254580904) (lf 7010591488410552565774) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3318163) (lf 972878680487854136) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548883) (lf 3375473) (lf 999906875724562492) (lf 548883)) (node (lf 127005338443943) (lf 9150666019036560490540) (lf 127005338443943) (lf 127005338443943)) (node (lf 5973352521) (lf 1022407285433204758) (lf 5973352521) (lf 5973352521)) (node (lf 2056431) (lf 990910674807488526) (lf 2056431) (lf 2056431))) (node (node (lf 10403029131) (lf 1080959577006932014) (lf 10403029131) (lf 10403029131)) (node (lf 26941189349391) (lf 9371783757939645825076) (lf 26941189349391) (lf 26941189349391)) (node (lf 14430134467) (lf 1022424878559035428) (lf 14430134467) (lf 14430134467)) (node (lf 2007251) (lf 7010501420816051503126) (lf 2007251) (lf 2007251))) (node (node (lf 12147925139) (lf 1144016568389681159) (lf 12147925139) (lf 12147925139)) (node (lf 33538930286629) (lf 1144016568389845050) (lf 33538930286629) (lf 33538930286629)) (node (lf 122610379350219) (lf 1022439174357893188) (lf 122610379350219) (lf 122610379350219)) (node (lf 17114783967) (lf 990896381961420826) (lf 17114783967) (lf 17114783967))) (node (node (lf 2214813719) (lf 1144046255673950320) (lf 2214813719) (lf 2214813719)) (node (lf 1423171021246464044) (lf 9371981942711529554020) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 9003056068993060733092) (lf 675618013457858574) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178809) (lf 999889283538452516) (lf 3178809) (lf 3178809)))) (node (node (node (lf 106501) (lf 3187075) (lf 8191291221909447508030) (lf 106501)) (node (lf 7046897705) (lf 1026916379263418414) (lf 7046897705) (lf 7046897705)) (node (lf 5302214667) (lf 1130525562327777302) (lf 5302214667) (lf 5302214667)) (node (lf 16175177957) (lf 7010501419716539875348) (lf 16175177957) (lf 16175177957))) (node (node (lf 11611021453) (lf 1035926879268028468) (lf 11611021453) (lf 11611021453)) (node (lf 131403519221903) (lf 8855464075059188760628) (lf 131403519221903) (lf 131403519221903)) (node (lf 48934106488855) (lf 124809335062566) (lf 48934106488855) (lf 48934106488855)) (node (lf 136355885383860) (lf 7674674279463350894614) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 2214797333) (lf 981902375571374166) (lf 2214797333) (lf 2214797333)) (node (lf 9002839869819446395028) (lf 9150620990736868098106) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6376054863) (lf 120960775381080) (lf 6376054863) (lf 6376054863)) (node (lf 3449251) (lf 7674638256163890004000) (lf 3449251) (lf 3449251))) (node (node (lf 4228046863) (lf 6862999537914772619308) (lf 4228046863) (lf 4228046863)) (node (lf 139650796044462) (lf 1022418279878557708) (lf 139650796044462) (lf 139650796044462)) (node (lf 66527500755045) (lf 990876589946519566) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227973) (lf 855775192826740774) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1630343) (lf 783720902088310828) (lf 8560289158177139441734) (lf 1630343)) (node (lf 3959775267) (lf 1144009971320078382) (lf 3959775267) (lf 3959775267)) (node (lf 15906513037) (lf 1130522264061280282) (lf 15906513037) (lf 15906513037)) (node (lf 7449731119) (lf 120956211658772) (lf 7449731119) (lf 7449731119))) (node (node (lf 3288473613) (lf 119855827861558) (lf 3288473613) (lf 3288473613)) (node (lf 11215841098488869093392) (lf 1144016568389681206) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135804653068439) (lf 1022424879901212728) (lf 135804653068439) (lf 135804653068439)) (node (lf 17114783959) (lf 990900779739562006) (lf 17114783959) (lf 17114783959))) (node (node (lf 7969822190145161576596) (lf 1080983766396960858) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 66524279136297) (lf 1144039658134208590) (lf 66524279136297) (lf 66524279136297)) (node (lf 14967062742) (lf 8191020978444014092300) (lf 14967062742) (lf 14967062742)) (node (lf 3227925) (lf 7969849211738563002400) (lf 3227925) (lf 3227925))) (node (node (lf 11476983971) (lf 1144008871808253996) (lf 11476983971) (lf 11476983971)) (node (lf 14161600707) (lf 1022408384407977998) (lf 14161600707) (lf 14161600707)) (node (lf 136904835916005) (lf 6789149494732342476814) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424597) (lf 999895880608219184) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1187973) (lf 1035922481355735084) (lf 1187973) (lf 1187973)) (node (lf 33538124849165) (lf 9150666020136072118318) (lf 33538124849165) (lf 33538124849165)) (node (lf 100949364644900102929432590) (lf 1022425977802244128) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175177937) (lf 7969687076654419230742) (lf 16175177937) (lf 16175177937))) (node (node (lf 1543675923) (lf 963872583899070522) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 1035953265466703926) (lf 3691421747) (lf 3691421747)) (node (lf 8120901657) (lf 16846127164) (lf 8120901657) (lf 8120901657)) (node (lf 136904835801273) (lf 8191075029336124031002) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 981886983751221386) (lf 1144039658604183652) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 11584834534455804051498) (lf 9150621006130030886998) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 811075) (lf 855760899175579660) (lf 811075) (lf 811075)) (node (lf 3162407) (lf 747687702123823140) (lf 3162407) (lf 3162407))) (node (node (lf 125905692598437) (lf 8486466138791496826924) (lf 125905692598437) (lf 125905692598437)) (node (lf 118210990497987) (lf 1022408384810631188) (lf 118210990497987) (lf 118210990497987)) (node (lf 893027) (lf 936826793187835918) (lf 893027) (lf 893027)) (node (lf 3490145) (lf 990896383974686776) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 120960775290940) (lf 1335429)) (node (lf 1035923583082487942) (lf 6862999539014284247086) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14027399367) (lf 124804636573718) (lf 14027399367) (lf 14027399367)) (node (lf 1859755) (lf 8560289127390813863950) (lf 1859755) (lf 1859755))) (node (node (lf 11476787339) (lf 1144009971924451374) (lf 11476787339) (lf 11476787339)) (node (lf 34637770711055) (lf 1116991671688085556) (lf 34637770711055) (lf 34637770711055)) (node (lf 981902380672499858) (lf 124809335046180) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023635) (lf 7010510428015306260502) (lf 2023635) (lf 2023635))) (node (node (lf 5838921751) (lf 119855827861582) (lf 5838921751) (lf 5838921751)) (node (lf 11363464596172608782356) (lf 9150548933142830039098) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 122610245001371) (lf 1022435875957178438) (lf 122610245001371) (lf 122610245001371)) (node (lf 17114587327) (lf 8191291202118238208026) (lf 17114587327) (lf 17114587327))) (node (node (lf 2214780943) (lf 1144050653720461432) (lf 2214780943) (lf 2214780943)) (node (lf 69823216705591) (lf 9150666050922397696102) (lf 69823216705591) (lf 69823216705591)) (node (lf 108203214782563847118798918) (lf 7674521152677973508110) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309881) (lf 8191327236412815376420) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1155205) (lf 3416479) (lf 8560262132181328658494) (lf 1155205)) (node (lf 15637749927) (lf 1144009971319881774) (lf 15637749927) (lf 15637749927)) (node (lf 1663115) (lf 1022408385213284378) (lf 1663115) (lf 1663115)) (node (lf 15906676909) (lf 8191093040436098662420) (lf 15906676909) (lf 15906676909))) (node (node (lf 3154255887) (lf 1116991672560844852) (lf 3154255887) (lf 3154255887)) (node (lf 131403384938639) (lf 9150620987438333214772) (lf 131403384938639) (lf 131403384938639)) (node (lf 103367511405016791359471638) (lf 124806381404208) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8121147479) (lf 855766396733718550) (lf 8121147479) (lf 8121147479))) (node (node (lf 5972959257) (lf 1080981567373705302) (lf 5972959257) (lf 5972959257)) (node (lf 31339772796951) (lf 9372062984415078187066) (lf 31339772796951) (lf 31339772796951)) (node (lf 778319) (lf 1044959922616074328) (lf 778319) (lf 778319)) (node (lf 3211529) (lf 828750296393383968) (lf 3211529) (lf 3211529))) (node (node (lf 10551960982613844508686) (lf 8412526040109193527340) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 12819243169) (lf 1022425976460066828) (lf 12819243169) (lf 12819243169)) (node (lf 66527500755017) (lf 6789122473134578204686) (lf 66527500755017) (lf 66527500755017)) (node (lf 3227975) (lf 990896382766727206) (lf 3227975) (lf 3227975)))) (node (node (node (lf 335879) (lf 94561624227847) (lf 999920077514719312) (lf 335879)) (node (lf 11611234443) (lf 9371909855430677545006) (lf 11611234443) (lf 11611234443)) (node (lf 15906611341) (lf 1130525562596212762) (lf 15906611341) (lf 15906611341)) (node (lf 17114718439) (lf 8191237155624174780436) (lf 17114718439) (lf 17114718439))) (node (node (lf 5436219409) (lf 126452763508790) (lf 5436219409) (lf 5436219409)) (node (lf 11879702701) (lf 131948912164918) (lf 11879702701) (lf 11879702701)) (node (lf 9076770979996205891734) (lf 124809335210040) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1693419988264484952) (lf 8191291199919214952470) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 3959644171) (lf 1117012563415990362) (lf 3959644171) (lf 3959644171)) (node (lf 11511308765289616048152) (lf 1144046255204073550) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 139652943790294) (lf 8191029985643268849676) (lf 139652943790294) (lf 139652943790294)) (node (lf 3162391) (lf 8191237162221244547104) (lf 3162391) (lf 3162391))) (node (node (lf 1351717) (lf 8412553061706957799468) (lf 1351717) (lf 1351717)) (node (lf 6778560579) (lf 1022421578547707918) (lf 6778560579) (lf 6778560579)) (node (lf 136904835915977) (lf 990883187016384526) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424599) (lf 8560145030894435418160) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1253521) (lf 1144008872278605868) (lf 1253521) (lf 1253521)) (node (lf 95119232770189) (lf 98961281433652) (lf 95119232770189) (lf 95119232770189)) (node (lf 7583965263) (lf 1022435873407041568) (lf 7583965263) (lf 7583965263)) (node (lf 16175145137) (lf 6493974572352735019030) (lf 16175145137) (lf 16175145137))) (node (node (lf 10403094675) (lf 1026922978548154426) (lf 10403094675) (lf 10403094675)) (node (lf 3691405331) (lf 1080990361923141686) (lf 3691405331) (lf 3691405331)) (node (lf 119311374549144) (lf 1022424880303865918) (lf 119311374549144) (lf 119311374549144)) (node (lf 2056379) (lf 7010510430214329516058) (lf 2056379) (lf 2056379))) (node (node (lf 10403094669) (lf 1080990363332509798) (lf 10403094669) (lf 10403094669)) (node (lf 11584834533905444192282) (lf 8486529214475047567450) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1859779) (lf 8191291194421656813580) (lf 1859779) (lf 1859779)) (node (lf 3457325) (lf 7010555471708161441828) (lf 3457325) (lf 3457325))) (node (node (lf 8412490009117514285188) (lf 8412697176895033917484) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1035937878814244998) (lf 1022421578950361108) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 909387) (lf 7674701296663068655630) (lf 909387) (lf 909387)) (node (lf 3424613) (lf 7969930289725995352120) (lf 3424613) (lf 3424613)))))) (node (node (node (node (node (lf 155655) (lf 3457383) (lf 8560289150480558047288) (lf 155655)) (node (lf 30239724199971) (lf 8486529189186280128556) (lf 30239724199971) (lf 30239724199971)) (node (lf 4899528773) (lf 1130517865612050452) (lf 4899528773) (lf 4899528773)) (node (lf 13355938164704931299370) (lf 8191237152325639897102) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 1646761) (lf 837765197128482862) (lf 1646761) (lf 1646761)) (node (lf 792728653582860428) (lf 1144013269854765108) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728595) (lf 1044959918857977888) (lf 1728595) (lf 1728595)) (node (lf 974899) (lf 7674566193072293806102) (lf 974899) (lf 974899))) (node (node (lf 14161207443) (lf 1080966172666970117) (lf 14161207443) (lf 14161207443)) (node (lf 12550824099) (lf 1144050653250650166) (lf 12550824099) (lf 12550824099)) (node (lf 1794139) (lf 1022439173955239998) (lf 1794139) (lf 1794139)) (node (lf 25502253116) (lf 855768595756974106) (lf 25502253116) (lf 25502253116))) (node (node (lf 14832377997) (lf 1144040757645852677) (lf 14832377997) (lf 14832377997)) (node (lf 1126004372998013082) (lf 9150621008329054142554) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 13134568226422340206628) (lf 7010429358823966933006) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3211569) (lf 7674674287159932289060) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1204363) (lf 3506547) (lf 7674728344649111994430) (lf 1204363)) (node (lf 3825541159) (lf 8855247898978539700270) (lf 3825541159) (lf 3825541159)) (node (lf 15638012101) (lf 1022431474689376278) (lf 15638012101) (lf 15638012101)) (node (lf 1941613) (lf 8191048004439824875540) (lf 1941613) (lf 1941613))) (node (node (lf 9887652990688889487364) (lf 837768490630152199) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105015240155307) (lf 9150548929844295155764) (lf 105015240155307) (lf 105015240155307)) (node (lf 186922882973764) (lf 1022418281623388198) (lf 186922882973764) (lf 186922882973764)) (node (lf 1859795) (lf 6789194535126662774806) (lf 1859795) (lf 1859795))) (node (node (lf 117657945956486) (lf 131950455947342) (lf 117657945956486) (lf 117657945956486)) (node (lf 101716973625493) (lf 9150566947541339553850) (lf 101716973625493) (lf 101716973625493)) (node (lf 9224371956382669815962) (lf 1022435876628267088) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2089201) (lf 738678303845810208) (lf 2089201) (lf 2089201))) (node (node (lf 6375858209) (lf 6862972516317008347180) (lf 6375858209) (lf 6375858209)) (node (lf 69823216672815) (lf 1022398488668962828) (lf 69823216672815) (lf 69823216672815)) (node (lf 9076870068535266394310) (lf 5903651735997144842254) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3506491) (lf 8191147093527231856678) (lf 3506491) (lf 3506491)))) (node (node (node (lf 122887) (lf 3359103) (lf 990906280519008326) (lf 122887)) (node (lf 15637815465) (lf 8855274920576303972398) (lf 15637815465) (lf 15637815465)) (node (lf 13624713357) (lf 1022421579353014298) (lf 13624713357) (lf 13624713357)) (node (lf 7584211023) (lf 7010591491709087449108) (lf 7584211023) (lf 7584211023))) (node (node (lf 95667109314694) (lf 1144013270459334708) (lf 95667109314694) (lf 95667109314694)) (node (lf 8781505959783715651726) (lf 102259816349750) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 135804653084887) (lf 124809335144496) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986798679) (lf 7674701301061115166742) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563877015) (lf 1144031962157006934) (lf 14563877015) (lf 14563877015)) (node (lf 34638307581975) (lf 1144031961552699470) (lf 34638307581975) (lf 34638307581975)) (node (lf 6376087631) (lf 1130531064717836382) (lf 6376087631) (lf 6376087631)) (node (lf 3195149) (lf 855771894291857440) (lf 3195149) (lf 3195149))) (node (node (lf 1319065) (lf 837764092583657516) (lf 1319065) (lf 1319065)) (node (lf 1515681) (lf 1130525561656688652) (lf 1515681) (lf 1515681)) (node (lf 66527500738633) (lf 7969714093854136991758) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457359) (lf 999920074696146982) (lf 3457359) (lf 3457359)))) (node (node (node (lf 598041) (lf 981879285692973100) (lf 8560289168072744091736) (lf 598041)) (node (lf 12550758539) (lf 9371927869829187059758) (lf 12550758539) (lf 12550758539)) (node (lf 1062970471896088716) (lf 1022413883174158368) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 13577312605488510992464) (lf 999920073488187412) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10805715085) (lf 131950455947318) (lf 10805715085) (lf 10805715085)) (node (lf 11879686313) (lf 1080981565829988406) (lf 11879686313) (lf 11879686313)) (node (lf 8120901719) (lf 138001460478012) (lf 8120901719) (lf 8120901719)) (node (lf 16712130777) (lf 8560289131788860375062) (lf 16712130777) (lf 16712130777))) (node (node (lf 12550627475) (lf 1035953267547095140) (lf 12550627475) (lf 12550627475)) (node (lf 136901614280857) (lf 9150566962934502342742) (lf 136901614280857) (lf 136901614280857)) (node (lf 193520355442768) (lf 8191075021639542636556) (lf 193520355442768) (lf 193520355442768)) (node (lf 3490079) (lf 8191291205416773091360) (lf 3490079) (lf 3490079))) (node (node (lf 88255274414891845003001860) (lf 981879282807193644) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15369576645) (lf 124809334865934) (lf 15369576645) (lf 15369576645)) (node (lf 9150666052579048063176) (lf 990888684574605326) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3473755) (lf 999920075367235632) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 286731) (lf 3359083) (lf 120959030247484) (lf 286731)) (node (lf 88859811120682653817520134) (lf 8855473077860397006892) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436416069) (lf 1044959918052671508) (lf 5436416069) (lf 5436416069)) (node (lf 1941707) (lf 7969930266636251168782) (lf 1941707) (lf 1941707))) (node (node (lf 1812045835) (lf 981880382318559239) (lf 1812045835) (lf 1812045835)) (node (lf 1062944631225090188) (lf 8412553066105004310580) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 679955) (lf 1022418281489170468) (lf 679955) (lf 679955)) (node (lf 2023669) (lf 8560009908611962896406) (lf 2023669) (lf 2023669))) (node (node (lf 1220629) (lf 1116994971095728186) (lf 1220629) (lf 1220629)) (node (lf 33538661834789) (lf 1035930175722340410) (lf 33538661834789) (lf 33538661834789)) (node (lf 1558295504352788506) (lf 1022431477776384068) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1720444884563509310) (lf 999883785980313626) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 120957017735308) (lf 1117024657909678192) (lf 120957017735308) (lf 120957017735308)) (node (lf 4094124085) (lf 9372063002007264231514) (lf 4094124085) (lf 4094124085)) (node (lf 9003074085041039229124) (lf 6124994650483552600078) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3424565) (lf 855774093315112996) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597587) (lf 3424633) (lf 8191246185913173721150) (lf 1597587)) (node (lf 7046766629) (lf 95662746550318) (lf 7046766629) (lf 7046766629)) (node (lf 1663051) (lf 124809334931478) (lf 1663051) (lf 1663051)) (node (lf 893029) (lf 7674566191972782178324) (lf 893029) (lf 893029))) (node (node (lf 11610988683) (lf 1026919680013271092) (lf 11610988683) (lf 11610988683)) (node (lf 131403519221927) (lf 9150566944242804670516) (lf 131403519221927) (lf 131403519221927)) (node (lf 1761367) (lf 1022425978204897318) (lf 1761367) (lf 1761367)) (node (lf 16712114405) (lf 8191147084731138834454) (lf 16712114405) (lf 16712114405))) (node (node (lf 2214797335) (lf 139646903238734) (lf 2214797335) (lf 2214797335)) (node (lf 828761849185206420) (lf 9150611983537613340730) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6376087631) (lf 1022439175163199568) (lf 6376087631) (lf 6376087631)) (node (lf 3227907) (lf 8191102054232423186464) (lf 3227907) (lf 3227907))) (node (node (lf 4228079631) (lf 9150368781461153497132) (lf 4228079631) (lf 4228079631)) (node (lf 17114325179) (lf 1022407284762116108) (lf 17114325179) (lf 17114325179)) (node (lf 9076870067985174806694) (lf 7010456380421731205134) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309885) (lf 990893084231794726) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1171591) (lf 3473791) (lf 8191327255104513048646) (lf 1171591)) (node (lf 3154485291) (lf 1035923578652573742) (lf 3154485291) (lf 3154485291)) (node (lf 14027366541) (lf 1022431474957811738) (lf 14027366541) (lf 14027366541)) (node (lf 7449927727) (lf 8191183112428646236180) (lf 7449927727) (lf 7449927727))) (node (node (lf 3288473615) (lf 9060335670) (lf 3288473615) (lf 3288473615)) (node (lf 62125695688749) (lf 1035930175722176566) (lf 62125695688749) (lf 62125695688749)) (node (lf 135804250415255) (lf 1022421581366280248) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130791) (lf 8560145016600784257046) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416458905) (lf 1080983764853276677) (lf 12416458905) (lf 12416458905)) (node (lf 1515577) (lf 1144034160575987790) (lf 1515577) (lf 1515577)) (node (lf 8523604047) (lf 7674485122781442850828) (lf 8523604047) (lf 8523604047)) (node (lf 3326221) (lf 999887084515196960) (lf 3326221) (lf 3326221))) (node (node (lf 11208532131) (lf 1026915279751790636) (lf 11208532131) (lf 11208532131)) (node (lf 13356277955) (lf 1022401787338113038) (lf 13356277955) (lf 13356277955)) (node (lf 108807751488355205487591464) (lf 738668408241160206) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3342673) (lf 855780690384879664) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1253511) (lf 1026915279751708679) (lf 1253511) (lf 1253511)) (node (lf 26941055082509) (lf 9371972905825460846638) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232238784527) (lf 1022421579755667488) (lf 52232238784527) (lf 52232238784527)) (node (lf 16175194321) (lf 693636810013884438) (lf 16175194321) (lf 16175194321))) (node (node (lf 14027202705) (lf 102263507501114) (lf 14027202705) (lf 14027202705)) (node (lf 16174686353) (lf 1080983764853276726) (lf 16174686353) (lf 16174686353)) (node (lf 991321) (lf 138002668585020) (lf 991321) (lf 991321)) (node (lf 16712016089) (lf 7010483408616565243930) (lf 16712016089) (lf 16712016089))) (node (node (lf 14698373275) (lf 1080989263955099748) (lf 14698373275) (lf 14698373275)) (node (lf 1531963) (lf 9150611998930776129622) (lf 1531963) (lf 1531963)) (node (lf 193519952724000) (lf 7010555458514021908492) (lf 193519952724000) (lf 193519952724000)) (node (lf 3227941) (lf 999920074293493792) (lf 3227941) (lf 3227941))) (node (node (lf 125905692565667) (lf 1144008871808450604) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630687948871) (lf 1130488178797658132) (lf 56630687948871) (lf 56630687948871)) (node (lf 9150666052579047833768) (lf 7305739393590442262542) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3375457) (lf 120958627577912) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408241) (lf 972891874627551292) (lf 77978150488493595035746308)) (node (lf 783718705347707014) (lf 9372026947921477763116) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7047094345) (lf 1022408384944848918) (lf 7047094345) (lf 7047094345)) (node (lf 1958091) (lf 8191327224318187470862) (lf 1958091) (lf 1958091))) (node (node (lf 11476770955) (lf 1080959577141149742) (lf 11476770955) (lf 11476770955)) (node (lf 34637904994343) (lf 963869282075787316) (lf 34637904994343) (lf 34637904994343)) (node (lf 14430134419) (lf 1022425978070679588) (lf 14430134419) (lf 14430134419)) (node (lf 2007219) (lf 8191093041535610290198) (lf 2007219) (lf 2007219))) (node (node (lf 12147957909) (lf 1144016568994218042) (lf 12147957909) (lf 12147957909)) (node (lf 33538930286613) (lf 8412679170193105797178) (lf 33538930286613) (lf 33538930286613)) (node (lf 122610379350171) (lf 1130525565414785092) (lf 122610379350171) (lf 122610379350171)) (node (lf 17114783935) (lf 8191210137324945391642) (lf 17114783935) (lf 17114783935))) (node (node (lf 2214813711) (lf 1144046255204073479) (lf 2214813711) (lf 2214813711)) (node (lf 1564735) (lf 9150666049822886068324) (lf 1564735) (lf 1564735)) (node (lf 9003074083391570215076) (lf 7010438366023221690382) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211577) (lf 8191210142822503530532) (lf 3211577) (lf 3211577)))) (node (node (node (lf 172037) (lf 3219847) (lf 8560226103384309628990) (lf 172037)) (node (lf 11342766245) (lf 1035923578652377134) (lf 11342766245) (lf 11342766245)) (node (lf 6107521091) (lf 1044959918186889238) (lf 6107521091) (lf 6107521091)) (node (lf 1974509) (lf 7231862348601457147924) (lf 1974509) (lf 1974509))) (node (node (lf 1187981) (lf 1035926877187244039) (lf 1187981) (lf 1187981)) (node (lf 96218744414351) (lf 9150611980239078457396) (lf 96218744414351) (lf 96218744414351)) (node (lf 52232641372183) (lf 1130525563401519142) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023543) (lf 7969822184643240591382) (lf 2023543) (lf 2023543))) (node (node (lf 3825410069) (lf 1026938371845161046) (lf 3825410069) (lf 3825410069)) (node (lf 1098977826827436180) (lf 9371981919621785370682) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8523604055) (lf 124809335472216) (lf 8523604055) (lf 8523604055)) (node (lf 3514795) (lf 7969786161343779700768) (lf 3514795) (lf 3514795))) (node (node (lf 6375530511) (lf 810742496161595436) (lf 6375530511) (lf 6375530511)) (node (lf 12819308721) (lf 124803965485068) (lf 12819308721) (lf 12819308721)) (node (lf 57731273498697) (lf 8191048001141289992206) (lf 57731273498697) (lf 57731273498697)) (node (lf 3293509) (lf 882796790993616934) (lf 3293509) (lf 3293509)))) (node (node (node (lf 57349) (lf 810742494416699399) (lf 990910679236673616) (lf 57349)) (node (lf 11745468587) (lf 8043744282121173909550) (lf 11745468587) (lf 11745468587)) (node (lf 15906611397) (lf 124809334964250) (lf 15906611397) (lf 15906611397)) (node (lf 16175194343) (lf 999880487445430292) (lf 16175194343) (lf 16175194343))) (node (node (lf 5435957261) (lf 125351036895237) (lf 5435957261) (lf 5435957261)) (node (lf 91882494582086001678942224) (lf 117653516173366) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9076798002144061571270) (lf 1022431476971077688) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781975) (lf 8191246163922941165590) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269787) (lf 1117012562409111557) (lf 1269787) (lf 1269787)) (node (lf 66524279136281) (lf 1080990361923141710) (lf 66524279136281) (lf 66524279136281)) (node (lf 139652943790294) (lf 5682272791614206427148) (lf 139652943790294) (lf 139652943790294)) (node (lf 3277077) (lf 990896382364074016) (lf 3277077) (lf 3277077))) (node (node (lf 12013854883) (lf 837764093925867564) (lf 12013854883) (lf 12013854883)) (node (lf 14161633475) (lf 1022413881966198798) (lf 14161633475) (lf 14161633475)) (node (lf 136905372803303) (lf 747675607495917582) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490133) (lf 7969849220534656024624) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1253509) (lf 1080958477495304236) (lf 1253509) (lf 1253509)) (node (lf 90673421238059478307651620) (lf 9372026949020989390894) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100949364644899552838074382) (lf 1130512368859136032) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175177905) (lf 990876590483390486) (lf 16175177905) (lf 16175177905))) (node (node (lf 1812111379) (lf 981886982274367546) (lf 1812111379) (lf 1812111379)) (node (lf 3959857203) (lf 1080989262411497526) (lf 3959857203) (lf 3959857203)) (node (lf 136903762043081) (lf 124809468690492) (lf 136903762043081) (lf 136903762043081)) (node (lf 9187586568371679461560) (lf 8560009910810986151962) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10805797013) (lf 1144039658134208519) (lf 10805797013) (lf 10805797013)) (node (lf 11584834534455804051482) (lf 9150666042126304673878) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 811043) (lf 999876089398919180) (lf 811043) (lf 811043)) (node (lf 3211559) (lf 8191102056431446442020) (lf 3211559) (lf 3211559))) (node (node (lf 125906229469349) (lf 8855401020266358947884) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023060679) (lf 1022413882368851988) (lf 127008023060679) (lf 127008023060679)) (node (lf 893003) (lf 972855590743670798) (lf 893003) (lf 893003)) (node (lf 3514795) (lf 8191210153817619808312) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138823) (lf 3359091) (lf 999917870841004092) (lf 1138823)) (node (lf 1035923583015338118) (lf 810743595673223214) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14564270279) (lf 137998776107030) (lf 14564270279) (lf 14564270279)) (node (lf 2056395) (lf 5903633724897170210836) (lf 2056395) (lf 2056395))) (node (node (lf 13624270987) (lf 98964972421172) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169894) (lf 1144013269854961716) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5973368901) (lf 1022439172210409508) (lf 5973368901) (lf 5973368901)) (node (lf 2023603) (lf 7674593214670058078230) (lf 2023603) (lf 2023603))) (node (node (lf 84023517546404981246148614) (lf 125353251864654) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11363464594523139899412) (lf 9371909862027747311674) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 9224371956933029675210) (lf 124809335324742) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140204310257855) (lf 8191327230915257237530) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 4228128791) (lf 1144050653250650119) (lf 4228128791) (lf 4228128791)) (node (lf 4228341807) (lf 9372026979807314968678) (lf 4228341807) (lf 4228341807)) (node (lf 108203214782563847118798886) (lf 7969669057857863204878) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359035) (lf 999920074561929252) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1220741) (lf 3441021) (lf 999920076306759742) (lf 1220741)) (node (lf 11879653541) (lf 837765193437495342) (lf 11879653541) (lf 11879653541)) (node (lf 14698504387) (lf 1022418280818081818) (lf 14698504387) (lf 14698504387)) (node (lf 1941677) (lf 747678906030800916) (lf 1941677) (lf 1941677))) (node (node (lf 5301985295) (lf 1116991672695062580) (lf 5301985295) (lf 5301985295)) (node (lf 131404458745999) (lf 9371981916323250487348) (lf 131404458745999) (lf 131404458745999)) (node (lf 122610110882003) (lf 1022421580829409328) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121147447) (lf 936831191234347030) (lf 8121147447) (lf 8121147447))) (node (node (lf 5973155865) (lf 1117010363385823237) (lf 5973155865) (lf 5973155865)) (node (lf 34638441930791) (lf 981902372551442510) (lf 34638441930791) (lf 34638441930791)) (node (lf 1040479) (lf 124809469722718) (lf 1040479) (lf 1040479)) (node (lf 3227913) (lf 7010591498306157215776) (lf 3227913) (lf 3227913))) (node (node (lf 10551960982613441822734) (lf 8486313016404165951532) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 1564849) (lf 1022431474018287628) (lf 1564849) (lf 1564849)) (node (lf 66527500754985) (lf 720654009731645454) (lf 66527500754985) (lf 66527500754985)) (node (lf 3293511) (lf 8191210143922015158310) (lf 3293511) (lf 3293511)))) (node (node (node (lf 598023) (lf 94567060127788) (lf 1044956073788506192) (lf 598023)) (node (lf 11745452195) (lf 8412697177994545545262) (lf 11745452195) (lf 11745452195)) (node (lf 1062970472298791108) (lf 1044959918455324698) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16040911023) (lf 7969930269934786052116) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956877) (lf 126452897726518) (lf 9731956877) (lf 9731956877)) (node (lf 132503030849709) (lf 136347495546934) (lf 132503030849709) (lf 132503030849709)) (node (lf 9076798002144061472918) (lf 1022439173552586808) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1693419988264484920) (lf 8191327228716233981974) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 6107127819) (lf 1144034160575987717) (lf 6107127819) (lf 6107127819)) (node (lf 12416622761) (lf 1144050653250650190) (lf 12416622761) (lf 12416622761)) (node (lf 6376071249) (lf 5903651734897633214476) (lf 6376071249) (lf 6376071249)) (node (lf 3326231) (lf 990900780410650656) (lf 3326231) (lf 3326231))) (node (node (lf 29140078338083) (lf 8486340038001930223660) (lf 29140078338083) (lf 29140078338083)) (node (lf 6778593349) (lf 1022424877082640398) (lf 6778593349) (lf 6778593349)) (node (lf 136904835915945) (lf 8191102044336818536462) (lf 136904835915945) (lf 136904835915945)) (node (lf 3490135) (lf 8191246178216592326704) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1384593) (lf 1144008872412823596) (lf 1384593) (lf 1384593)) (node (lf 97318390243469) (lf 981883680853508148) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396716465226540187664) (lf 124809335013408) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 132506789224625) (lf 6789122477532624715798) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12013707411) (lf 1026922976333217799) (lf 12013707411) (lf 12013707411)) (node (lf 3959840787) (lf 1117019159478976566) (lf 3959840787) (lf 3959840787)) (node (lf 136354006220952) (lf 1022431477373730878) (lf 136354006220952) (lf 136354006220952)) (node (lf 3113068) (lf 8191102050933888303130) (lf 3113068) (lf 3113068))) (node (node (lf 14832328853) (lf 1080990361923141639) (lf 14832328853) (lf 14832328853)) (node (lf 105015911276715) (lf 8855464095949909688410) (lf 105015911276715) (lf 105015911276715)) (node (lf 1859747) (lf 8191327223218675843084) (lf 1859747) (lf 1859747)) (node (lf 3522861) (lf 8191147092427720228900) (lf 3522861) (lf 3522861))) (node (node (lf 8412526037914533249156) (lf 8486484153190006341676) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466154191170060422) (lf 1130507970007253012) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909355) (lf 7969849201842958352398) (lf 909355) (lf 909355)) (node (lf 3457381) (lf 8191291218610912624696) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 286727) (lf 3506535) (lf 891817184522125372) (lf 286727)) (node (lf 56628540203047) (lf 8855464070661142249516) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436416071) (lf 1022435872601735188) (lf 5436416071) (lf 5436416071)) (node (lf 1958125) (lf 7674737325460087685134) (lf 1958125) (lf 1958125))) (node (node (lf 7379454317793767374980) (lf 95666437734446) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1062946280693907620) (lf 837768491972378676) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 712787) (lf 1130531060557086752) (lf 712787) (lf 712787)) (node (lf 811091) (lf 7969714098252183502870) (lf 811091) (lf 811091))) (node (node (lf 12013756563) (lf 1080966174076698682) (lf 12013756563) (lf 12013756563)) (node (lf 12550824083) (lf 963872580610670650) (lf 12550824083) (lf 12550824083)) (node (lf 1558297154224275530) (lf 1130525565012131902) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 2089087) (lf 936833390257602586) (lf 2089087) (lf 2089087))) (node (node (lf 14832279693) (lf 1144040758115811430) (lf 14832279693) (lf 14832279693)) (node (lf 1126002723126591642) (lf 9371981937213971415130) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 13134568224772871192612) (lf 8191020979543525720078) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3244337) (lf 990893084097576996) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335435) (lf 3252619) (lf 8191237178713918963774) (lf 1335435)) (node (lf 7046766631) (lf 9150395804158429397038) (lf 7046766631) (lf 7046766631)) (node (lf 14564335817) (lf 1130517865746268182) (lf 14564335817) (lf 14564335817)) (node (lf 7584194661) (lf 6051252713483388846100) (lf 7584194661) (lf 7584194661))) (node (node (lf 1206973497100812292) (lf 98964972617780) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 97318524510351) (lf 9371909858729212428340) (lf 97318524510351) (lf 97318524510351)) (node (lf 186922882973716) (lf 124805710315558) (lf 186922882973716) (lf 186922882973716)) (node (lf 1859763) (lf 7010555464011580047382) (lf 1859763) (lf 1859763))) (node (node (lf 117657878806662) (lf 136348368306254) (lf 117657878806662) (lf 117657878806662)) (node (lf 134702591025317) (lf 9371927876426256826426) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810651) (lf 1130522267685158992) (lf 1810651) (lf 1810651)) (node (lf 2040049) (lf 7010501426313609642016) (lf 2040049) (lf 2040049))) (node (node (lf 1812127759) (lf 7895990184446622285868) (lf 1812127759) (lf 1812127759)) (node (lf 8523341879) (lf 1022399588180606988) (lf 8523341879) (lf 8523341879)) (node (lf 9076870068535266394278) (lf 6125012664882062114830) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522875) (lf 8560081975002093977638) (lf 3522875) (lf 3522875)))) (node (node (node (lf 188423) (lf 3383707) (lf 8191291226307494019142) (lf 188423)) (node (lf 15637881001) (lf 9150422825756193669166) (lf 15637881001) (lf 15637881001)) (node (lf 14832722061) (lf 1022424877887946778) (lf 14832722061) (lf 14832722061)) (node (lf 7584210991) (lf 7674674278363839266836) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187857) (lf 102263507337270) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715618958) (lf 963872580610506806) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122610110881943) (lf 1130525564072607792) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986798647) (lf 7969849206241004863510) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805780629) (lf 1026940568519524357) (lf 10805780629) (lf 10805780629)) (node (lf 93694038668630720082395158) (lf 1026940568519524430) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8523604059) (lf 5534662810227242549260) (lf 8523604059) (lf 8523604059)) (node (lf 3244301) (lf 936836688792485920) (lf 3244301) (lf 3244301))) (node (node (lf 1319057) (lf 94563234922540) (lf 1319057) (lf 1319057)) (node (lf 1450145) (lf 1044959917515800588) (lf 1450145) (lf 1450145)) (node (lf 66527500738601) (lf 990879888481452046) (lf 66527500738601) (lf 66527500738601)) (node (lf 3490127) (lf 7010591507102250238000) (lf 3490127) (lf 3490127)))) (node (node (node (lf 598057) (lf 981879282806915079) (lf 1044957174105440350) (lf 598057)) (node (lf 6862972516324592599178) (lf 8486529190285791756334) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1062970472298741900) (lf 1022418281220735008) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 13577312605488510992432) (lf 5903651740395191353366) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11879456909) (lf 136348368306230) (lf 11879456909) (lf 11879456909)) (node (lf 11879686289) (lf 1117010363385823286) (lf 11879686289) (lf 11879686289)) (node (lf 5973401673) (lf 124807723647036) (lf 5973401673) (lf 5973401673)) (node (lf 16712130745) (lf 6493974574551758274586) (lf 16712130745) (lf 16712130745))) (node (node (lf 14698111123) (lf 1035953265466703879) (lf 14698111123) (lf 14698111123)) (node (lf 16711622825) (lf 9371927891819419615318) (lf 16711622825) (lf 16711622825)) (node (lf 193520355442720) (lf 7010501415318493364236) (lf 193520355442720) (lf 193520355442720)) (node (lf 3522851) (lf 990910676015448096) (lf 3522851) (lf 3522851))) (node (node (lf 99517145063587) (lf 1026915279751987244) (lf 99517145063587) (lf 99517145063587)) (node (lf 1026930679425286276) (lf 1130525561790906382) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9150666052579048063144) (lf 8191147080333092323342) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3490139) (lf 855785088431390776) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548875) (lf 3457387) (lf 999903577189630012) (lf 548875)) (node (lf 88859811120685952419553286) (lf 9150620983040286703660) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5973286981) (lf 1022401787874983958) (lf 5973286981) (lf 5973286981)) (node (lf 1941675) (lf 990906276760911886) (lf 1941675) (lf 1941675))) (node (node (lf 1812062219) (lf 981880385338818606) (lf 1812062219) (lf 1812062219)) (node (lf 1062946280693858444) (lf 8855274923874838855732) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107619411) (lf 124805576097828) (lf 6107619411) (lf 6107619411)) (node (lf 2056437) (lf 6789140491931134230550) (lf 2056437) (lf 2056437))) (node (node (lf 3556974613) (lf 1144016568389681157) (lf 3556974613) (lf 3556974613)) (node (lf 33538661834773) (lf 1080966172667134010) (lf 33538661834773) (lf 33538661834773)) (node (lf 12765570287405265141786) (lf 1022435875822960708) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 1720444884026638398) (lf 7674701303260138422298) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 120956615032972) (lf 1117024658043895920) (lf 120956615032972) (lf 120956615032972)) (node (lf 4094124077) (lf 8855473108646722584676) (lf 4094124077) (lf 4094124077)) (node (lf 9003074085041039229092) (lf 6493929531958414721038) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3424567) (lf 936838887815741476) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597603) (lf 3449251) (lf 7969930293024530235454) (lf 1597603)) (node (lf 3825606697) (lf 963865983540707374) (lf 3825606697) (lf 3825606697)) (node (lf 5302214723) (lf 138003474464790) (lf 5302214723) (lf 5302214723)) (node (lf 7315693613) (lf 7969714097152671875092) (lf 7315693613) (lf 7315693613))) (node (node (lf 1155211) (lf 1026919677798285319) (lf 1155211) (lf 1155211)) (node (lf 105015240155279) (lf 9371927873127721943092) (lf 105015240155279) (lf 105015240155279)) (node (lf 52232775721031) (lf 1022431475763118118) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712114357) (lf 828744798835245078) (lf 16712114357) (lf 16712114357))) (node (node (lf 3825410071) (lf 139646433083399) (lf 3825410071) (lf 3825410071)) (node (lf 1098979476296319140) (lf 9371972912422530613306) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8523604059) (lf 1130525566220091472) (lf 8523604059) (lf 8523604059)) (node (lf 3260675) (lf 792721499374354464) (lf 3260675) (lf 3260675))) (node (node (lf 6375563279) (lf 9371729710346070769708) (lf 6375563279) (lf 6375563279)) (node (lf 17114325167) (lf 1022408384273760268) (lf 17114325167) (lf 17114325167)) (node (lf 1908841) (lf 7674539167076483022862) (lf 1908841) (lf 1908841)) (node (lf 3350935) (lf 8191183122324250886182) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1237127) (lf 3506559) (lf 8560262136579375169606) (lf 1237127)) (node (lf 3959791659) (lf 1080959575597367342) (lf 3959791659) (lf 3959791659)) (node (lf 15906611409) (lf 1130517866014703642) (lf 15906611409) (lf 15906611409)) (node (lf 8523735119) (lf 855765297222090772) (lf 8523735119) (lf 8523735119))) (node (node (lf 5435957263) (lf 117656670355510) (lf 5435957263) (lf 5435957263)) (node (lf 62125695688745) (lf 1080966172666970166) (lf 62125695688745) (lf 62125695688745)) (node (lf 122609976631447) (lf 1130507972423172152) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712130775) (lf 8191237156723686408214) (lf 16712130775) (lf 16712130775))) (node (node (lf 14563942553) (lf 1080983766262743130) (lf 14563942553) (lf 14563942553)) (node (lf 31339772813353) (lf 1080989262411497550) (lf 31339772813353) (lf 31339772813353)) (node (lf 140202699612375) (lf 8190993956846249820172) (lf 140202699612375) (lf 140202699612375)) (node (lf 3178773) (lf 1044923081459990560) (lf 3178773) (lf 3178773))) (node (node (lf 11476967587) (lf 1080958476085542956) (lf 11476967587) (lf 11476967587)) (node (lf 14161584323) (lf 1022405085873045518) (lf 14161584323) (lf 14161584323)) (node (lf 108807751488355205353373736) (lf 7010501416418004992014) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3375445) (lf 972874282441343024) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1384583) (lf 1026915282100977708) (lf 1384583) (lf 1384583)) (node (lf 33538393350157) (lf 8855473078959908634670) (lf 33538393350157) (lf 33538393350157)) (node (lf 52232104501263) (lf 1022424878290599968) (lf 52232104501263) (lf 52232104501263)) (node (lf 16175194289) (lf 7010456384819777716246) (lf 16175194289) (lf 16175194289))) (node (node (lf 7674638256168252850316) (lf 102263641718842) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8855234388183685070992) (lf 1117012562409111606) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 729113) (lf 124809065988156) (lf 729113) (lf 729113)) (node (lf 16712016057) (lf 7674566195271317061658) (lf 16712016057) (lf 16712016057))) (node (node (lf 120409073868947) (lf 1117018060839911524) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638710399003) (lf 9371972927815693402198) (lf 34638710399003) (lf 34638710399003)) (node (lf 827491) (lf 8191147079233580695564) (lf 827491) (lf 827491)) (node (lf 3260709) (lf 1044956070567280672) (lf 3260709) (lf 3260709))) (node (node (lf 125906229436579) (lf 8043744281021662281772) (lf 125906229436579) (lf 125906229436579)) (node (lf 98530627489893313900199942) (lf 1022405086275698708) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9150666052578913616040) (lf 8191183109130111352846) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3408225) (lf 999900278654730296) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1138821) (lf 3441009) (lf 120960238354492) (lf 1138821)) (node (lf 8486285992611741450374) (lf 9372062976718496792620) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047159881) (lf 828744801452490774) (lf 7047159881) (lf 7047159881)) (node (lf 1958059) (lf 999920073085534222) (lf 1958059) (lf 1958059))) (node (node (lf 13624254603) (lf 1116988374025961518) (lf 13624254603) (lf 13624254603)) (node (lf 26941189316623) (lf 981883680853704756) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698569923) (lf 1022431475628900388) (lf 14698569923) (lf 14698569923)) (node (lf 2056439) (lf 6789149499130388987926) (lf 2056439) (lf 2056439))) (node (node (lf 810731505810817156) (lf 117656804573262) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339638464533) (lf 8486466146488078221370) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510733373595) (lf 1044959921273897028) (lf 121510733373595) (lf 121510733373595)) (node (lf 17114718431) (lf 8560145018799807512602) (lf 17114718431) (lf 17114718431))) (node (node (lf 4228128795) (lf 1144046255808168048) (lf 4228128795) (lf 4228128795)) (node (lf 34638576148527) (lf 9372026978707803340900) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892455) (lf 7231799294908138962958) (lf 1892455) (lf 1892455)) (node (lf 3227961) (lf 8560145024297365651492) (lf 3227961) (lf 3227961)))) (node (node (node (lf 303109) (lf 3375485) (lf 990910678028714046) (lf 303109)) (node (lf 11879653543) (lf 1080959575597170734) (lf 11879653543) (lf 11879653543)) (node (lf 1663171) (lf 1022405086678351898) (lf 1663171) (lf 1663171)) (node (lf 16175177901) (lf 7674584206371291693076) (lf 16175177901) (lf 16175177901))) (node (node (lf 1417357) (lf 1035926879402246196) (lf 1417357) (lf 1417357)) (node (lf 105015105904783) (lf 9371972909123995729972) (lf 105015105904783) (lf 105015105904783)) (node (lf 103367511432038939215151174) (lf 1044959919260631078) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523817079) (lf 990893083158052886) (lf 8523817079) (lf 8523817079))) (node (node (lf 5972893717) (lf 1035945571099918422) (lf 5972893717) (lf 5972893717)) (node (lf 1098979476296204436) (lf 9150666026733141884986) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 778327) (lf 1022439175700070488) (lf 778327) (lf 778327)) (node (lf 3383707) (lf 990888685782564896) (lf 3383707) (lf 3383707))) (node (node (lf 6375858199) (lf 7896017206044386557996) (lf 6375858199) (lf 6375858199)) (node (lf 12819308705) (lf 1022421578413490188) (lf 12819308705) (lf 12819308705)) (node (lf 57731273498665) (lf 8559982882616152113166) (lf 57731273498665) (lf 57731273498665)) (node (lf 3342661) (lf 999890383050080294) (lf 3342661) (lf 3342661)))) (node (node (node (lf 139271) (lf 94561624227845) (lf 8191327260602071187536) (lf 139271)) (node (lf 11611234467) (lf 8855401021365870575662) (lf 11611234467) (lf 11611234467)) (node (lf 14832672909) (lf 138003474497562) (lf 14832672909) (lf 14832672909)) (node (lf 17114734831) (lf 7674701299961603538964) (lf 17114734831) (lf 17114734831))) (node (node (lf 3288604689) (lf 125353251864630) (lf 3288604689) (lf 3288604689)) (node (lf 11216124826914795094032) (lf 119852807864374) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8191327264458147414166) (lf 1130517868027969592) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2039929) (lf 7969930271034297679894) (lf 2039929) (lf 2039929))) (node (node (lf 3959644179) (lf 1117012563281772634) (lf 3959644179) (lf 3959644179)) (node (lf 11511025036863824265240) (lf 1144040757645852750) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 17047478490) (lf 5903633720499123699724) (lf 17047478490) (lf 17047478490)) (node (lf 3293461) (lf 8191210140623480274976) (lf 3293461) (lf 3293461))) (node (node (lf 12013887651) (lf 7896044227642150830124) (lf 12013887651) (lf 12013887651)) (node (lf 8338874188302428700867) (lf 1022418280012775438) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 132506789404873) (lf 7010510423617259749390) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359063) (lf 990896383437815856) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1384581) (lf 1080958476085460999) (lf 1384581) (lf 1384581)) (node (lf 90673421238057828838834188) (lf 9372062977818008420398) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1712209) (lf 1022431475360464928) (lf 1712209) (lf 1712209)) (node (lf 132507057660081) (lf 8191048005539336503318) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3422724115) (lf 981886982408585274) (lf 3422724115) (lf 3422724115)) (node (lf 3557187619) (lf 1117018059967332406) (lf 3557187619) (lf 3557187619)) (node (lf 136903762043033) (lf 138003608223804) (lf 136903762043033) (lf 136903762043033)) (node (lf 2089211) (lf 8191093043734633545754) (lf 2089211) (lf 2089211))) (node (node (lf 10805797005) (lf 1144039658738401380) (lf 10805797005) (lf 10805797005)) (node (lf 11584834534455803985946) (lf 9372026971011221946454) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1876195) (lf 8191210129628363997196) (lf 1876195) (lf 1876195)) (node (lf 3227943) (lf 8560036937906308562980) (lf 3227943) (lf 3227943))) (node (node (lf 125906229502117) (lf 9150548925446248644652) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023044291) (lf 1022418280415428628) (lf 127008023044291) (lf 127008023044291)) (node (lf 892971) (lf 120955809005582) (lf 892971) (lf 892971)) (node (lf 3375461) (lf 8560145035292481929272) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1204359) (lf 3391859) (lf 1044953867785797692) (lf 1204359)) (node (lf 1384489) (lf 7896017207143898185774) (lf 1384489) (lf 1384489)) (node (lf 15638012103) (lf 1022421579084578838) (lf 15638012103) (lf 15638012103)) (node (lf 2056363) (lf 675621311992741908) (lf 2056363) (lf 2056363))) (node (node (lf 11476885643) (lf 98965106638900) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943850287122169870) (lf 8043744285419708792884) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5973368853) (lf 1130525563267301412) (lf 5973368853) (lf 5973368853)) (node (lf 2056419) (lf 990883187553255446) (lf 2056419) (lf 2056419))) (node (node (lf 83573018345606) (lf 125351037091847) (lf 83573018345606) (lf 83573018345606)) (node (lf 101716973740197) (lf 8412697184591615311930) (lf 101716973740197) (lf 101716973740197)) (node (lf 9224371956933029675162) (lf 1022439174492110918) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9408965512754617893054) (lf 999920073890840602) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6375612439) (lf 1144050653854679160) (lf 6375612439) (lf 6375612439)) (node (lf 69823216705583) (lf 9372063008604333998182) (lf 69823216705583) (lf 69823216705583)) (node (lf 108203214782563297027211302) (lf 990874390923231246) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3391803) (lf 6789194543922755797030) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1351813) (lf 3473789) (lf 8560289153779092930622) (lf 1351813)) (node (lf 12416524453) (lf 7896044228741662457902) (lf 12416524453) (lf 12416524453)) (node (lf 14698504331) (lf 1130504671874973722) (lf 14698504331) (lf 14698504331)) (node (lf 1957999) (lf 8191102047635353419796) (lf 1957999) (lf 1957999))) (node (node (lf 783705509597364358) (lf 1144013269854748677) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 7010555477762724118670) (lf 9150666023434607001652) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119311441748167) (lf 1022424879364341808) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800679) (lf 972859988790181910) (lf 8523800679) (lf 8523800679))) (node (node (lf 10268893333) (lf 1117010363385823239) (lf 10268893333) (lf 10268893333)) (node (lf 34638441930775) (lf 1026938369496236110) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232909938767) (lf 138003609256030) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260681) (lf 7674674284960909033504) (lf 3260681) (lf 3260681))) (node (node (lf 1318945) (lf 8855247897879028072492) (lf 1318945) (lf 1318945)) (node (lf 1564833) (lf 1022435872064864268) (lf 1564833) (lf 1564833)) (node (lf 66528037642341) (lf 7010483402019495477262) (lf 66528037642341) (lf 66528037642341)) (node (lf 3342663) (lf 8560145025396877279270) (lf 3342663) (lf 3342663)))) (node (node (node (lf 204817) (lf 837764097616855084) (lf 8560289163674697580624) (lf 204817)) (node (lf 12550791339) (lf 8486484154289517969454) (lf 12550791339) (lf 12550791339)) (node (lf 990906280788394124) (lf 1022407286104293408) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 17114718383) (lf 8191291198819703324692) (lf 17114718383) (lf 17114718383))) (node (node (lf 10805715087) (lf 131948911968261) (lf 10805715087) (lf 10805715087)) (node (lf 11879702697) (lf 139646433083446) (lf 11879702697) (lf 11879702697)) (node (lf 9076798001593970114710) (lf 1130525564609478712) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1693419988264353848) (lf 8560262110191096102934) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 6107389979) (lf 1144034161046044762) (lf 6107389979) (lf 6107389979)) (node (lf 12416622745) (lf 8412697199984778100822) (lf 12416622745) (lf 12416622745)) (node (lf 6376071201) (lf 8191048000041778364428) (lf 6376071201) (lf 6376071201)) (node (lf 3162395) (lf 8191246169420499304480) (lf 3162395) (lf 3162395))) (node (node (lf 55528894341157) (lf 8855274919476792344620) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953940559313576148996) (lf 1022425976594284558) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136905372803301) (lf 6789194530728616263694) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359067) (lf 7969930285327948841008) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1646737) (lf 810743599364210734) (lf 1646737) (lf 1646737)) (node (lf 130304007577765) (lf 1026919677798301748) (lf 130304007577765) (lf 130304007577765)) (node (lf 16174948553) (lf 138003474546720) (lf 16174948553) (lf 16174948553)) (node (lf 16174948529) (lf 720658407778156566) (lf 16174948529) (lf 16174948529))) (node (node (lf 14161191059) (lf 1026922978682372154) (lf 14161191059) (lf 14161191059)) (node (lf 12550840499) (lf 1144040757645852726) (lf 12550840499) (lf 12550840499)) (node (lf 1117012018962432152) (lf 1130517868430622782) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 25502253116) (lf 7010555466210603302938) (lf 25502253116) (lf 25502253116))) (node (node (lf 14832328845) (lf 1080990363466727526) (lf 14832328845) (lf 14832328845)) (node (lf 105015911211163) (lf 9150612001129799385178) (lf 105015911211163) (lf 105015911211163)) (node (lf 1876069) (lf 5534689832924518449166) (lf 1876069) (lf 1876069)) (node (lf 3408175) (lf 8560081973902582349860) (lf 3408175) (lf 3408175))) (node (node (lf 8412526040113556504708) (lf 8855419034664868462636) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575462789254) (lf 1022424877485293588) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 811083) (lf 990896381156114446) (lf 811083) (lf 811083)) (node (lf 3359079) (lf 8191327247407931654200) (lf 3359079) (lf 3359079)))))))
set_option maxRecDepth 524288 in
private def p32535 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x212483451738d7e19243845127860a449a8b8c6190d4a148a8b6c11b0695448e8a39122a25b45b426e816d225945b626e88bd117645b41c3912da25a2ab28b7c0af014545b68b68527155945b626e912da21e41e2882c0e1018141ae2128086a0d3137488243878df641a41c3906b060a0c1c896475f90661d7a39fc73f00d141a637d862104c609948344797904e1e5a3cdc7eb0f3545ae24784b8a2d3081c541480f8c861c22302c80f0c0944ae37d86a9060a0c1c8958524a2cf1cc441c47378e6e20dc37f51658df6097c1d58384a2c7193c54d516184be188a8afd14722a2448a1c0c6fb04be0ec432f83810d3a1c7a848c63d2121457612c9090a2a345443ef515b908e1f7a891c50b0a1217ec89151598df609940b88386a297193c38747f38fe60e548a547f38fe613741d683bd15861ca48ac89c104b218dc8485159950642248a647f38fe642044e0863109ba1bec1c283830c2e1a7438f8a831586455e8a69155908a454639b9149906e1bf23f9c4dd02aa05b455691470fe6452445e816922a218fc3878ac30cbe2a6c0628a2722a702f4700515189ba05540b68aad228e1fcc8a486fb117a2a0c8a68ac30e3e1b4c55290f5229f046c765514d8d861c328a3c84510921cdc39888370fc2451a3f9d14922951cd639a87f2a297452c51383a31505452e37d825f07021a7454183a71586197c38f50e780d2439c1ad5149872a055426e83ad15860eac51386510e1e211442487370e6220dc3f0816d155a451e28591458bea1bf28a1c0bd1c2d43d608081268a971bec1c244fd89c612e227cc4f9010613f226ec4dd154a152c54d44dd8a521bec8a18aad0922137430a816d0a49137687a8ac30da614a437d84dca287151454d44dd875a1c7a26bc4dd0d36135a8a0c6510d860e94385513f8dfa444489ec6bf0c921c2a89dc5710b3d44e68888702a26f08ec11a858ea26b15e42be8216901b181441b884710191f9e39a87e6a2671bec1c351258df64492898c5430dfa20dc39b87df108a428a855d0ab0a0d44be41d87e0a25b10fc895c43d006144a621d8437006142ae85587e087ab02841ea81090061440631e9100a24f0c1c018512582ca0e1a885d10b1095448e3418708a24315ec2be80308a931b042a48708a20b4414384511f8cce447641c883b1029446e31e90d8a23318e4311511783aa087288ac25f0589444e2bb863b21b144468788844a21f10c454d510d817a0a82885c82f1005442612682cd0539441e1f6859ea20b1b0c541510385d20a1a880c0b7051943fe17c8372852717dc3018669052611c287ec25105f20dea87dc145023d43e624384b6a1ef185c3039090a1eb153454d50f38fbe43c642388368f03206c3c04121818a030c012807b024143be10a865d043143b607c8116a1d7014410a865d218543a61ac806921cf1e6439fc8110e7d43961e683fa866f00fc11a81cd03f90cb61968695066d03fe248851e81fb03fc07e86aaa1c70bfc1c050e18d3a1aa426a44c5897a131435550df8af2168c31150dd839a07ec0fc86b10661436e0e681faa11f0e3c84750d98df6096431150d780a208e404350d5845e0d5a000c00d000208ac0f050d38a36188a868c2550c7a433e21c8622a19b20d43c250cb8836120a864c053083e021a863c1750669431621486ef0cf217b23b5c8350ed5430602890c0a18708d402881cd04311ee615487b8a183086400d80868f73014411b821a801f003c001800100d20fbc39c879f90661ee23b1c37b037a1e7c41d8762a17f1e743d287370e6a20dc3f3850b0bea1c120ddc39d017a06ea1b3c36706d2021a85ec6c3074e1c4285dc429010d42e685c8705106e1cdc3ce881d06e6180434550b98be617dc3458373104220bc3d050b780f613ea85ac6cf09ea1352859c8470f3942c617c86c306f6427c38550af971e1592856c8470fd942ae39888488bcf179c29250818df6420284bc56f0c5e425a854c2ff0669429e2718564a14b15dc2c650958df24252851c64f08621c243418506a1370d84198506d82be0dea5c7d0730fd92bee83e8b9b173a14f457d8b3120da1cdc41b897f12f61c0437e838f071a18943168a0d15722e3c05b83610d5e15dc0fb828d065e0cdc2ca825704b603f4837c3e3006141b61d0906c95f714f457d906f106e1cdc836c84520d941be837909b21461bec1c3825920e22832851c1550dfa17c42fa870f109205b43988b830fc2142a84dc2ff06fa2ae48418a0d0dfa189405b83bd0515420e3189082a0df41bc12f825914de2834328870f2113211439b883720e1420e1c886fea0df41bc42487310fc2420c8448b82a11f426c39b8837211e1e7c39890a190921c3c2f886fea13f212484ec83b0f3d426e3ce884506ea1a14386506da0da1c3a84cc2f506e52bee1d38afaa12f077c2c350958872148a849c2db212302dc145508f86ee17dc37f508d8df60e02845c4250bd9422637d816d0709421e3ef87e10e6e1cc441b8849210b1bf42f88708a1071bec83788450e6e20dc37e85f50c62142c5068155210309641c2507f82be0944284868906f541f636b8728a0f70be41bc50798912141a83bc3cd08321ab41f3507582be0dda839c847108941c631886fca0df2bec361870920db193c5aa506b8a461aa41c350698a46179e24b8499006117962f280850bcd) (ReplayFast.packedGroup 6 0x29601980a4814f00cc05340a9806602a208ec0470239082e024820a841b0124106420980920822107c049041d0fc602583f087df012c1f7459d8ae216723e8c83b0fa11fae41d87f88e73211c39c47d7908e1ffa3e5c8470fad1d864238760802b204400a476f90221dba3a4c8110e911e2640887888f7720443e5450f904e143a3d9c8270f651dde41387768ea7209c3a947b1904e1eea0e5c7b103951df63d8877c8fbb1fd43ee47d58fea1f523b2c7f50ec9181640d86048fc3206c40c47d3905e20b23c6c82f0f191f3641787d28f6f20bc3fd47af8f5e1eda3dfc7af10151eb63d787cc8f171ebc3df47798fd620223b9c7eb0f591dc63f5878a8ecf1fac3bc47438fd61dc2395c8330e551d0641987728d172094345473b90461a2a39cc81d0d15072e3b381ca80d31d0c034472f8e8201a2396c73b00d11c4639c8068802b1cbc00a450f8e5a00521bbc5470742057c1ba868906ee180c34285fd0e22212441d87e10a1d16162b785848b0f15bc2c351d180a647428e7c04d239d471e2bd91c6a1f7013c87d5105809a44128d2c5792349457631e915ca2fb014c8be518384aa460a88bc051222d43ae11a90eaa1df014487751378aee44da876c03d21d9439602990e4a1eb013c87a45498c9e152207fc6f901fd438e37d90e2a1b708d486d50c5848e431210ac0510429085e02882168433014410c421d80a208721fec05307f91006029840087f7014c1fd43f980a60fe21ffc05307fd1c7e37b871e8437014410d41fb807e07ea290c6f90a41147e37c851e87131bec1c445258df2149228ec6f90a39148e37c852283b315f40ec43d78af60f5a062c04d018916b62bc85ac8247013c0914127809e049a092c04f0249030e02680c2817f013405f40c1809a030208bc03d022d047e027811e8b1f15dc2c745938aee164a2d5c5790b5516a62bc85a88b4f15e42d345a58af216920fcc03f03f1080601f820083fb00fc0fe41ff807e07fa1f3c04107cd0e0e37d83828b2315dc2c845958aee16528e9c04d23a51636319858ca2e31be48b8513580a244d283bc04120ed47861c7815f217e41d2395c72b0029477e05f809b23bb027431151db80d204443a8873aa3b3186c13282630d56475e249849500614756324859ca3a7038c8e751d187a20fea8e7c09d0181473631781df04e9472e02984d6a39315f430d81fd051141068338f9d0b0241028e3c41d08460f5a8e2cf291c620c5c7a151c39c0240cc235902ca38315c432686c7238520e61cf91c08b3f167c41c51c3840e16728e0c651108946fe09a90e8a37b18b437f51b78af246da8ddc2e904b20a227b9cf811d220d047b9477b90361dea8dcc03d007e2fe46478317199542661289098a36f175436691a4a1e3080c165829c908b1bfc87888448f8b206c3e2479d8a821c2239bc7370f3946d625f86aaa36709441cb8372a3630ba414751ad807a00fc8d651af807a00fc85451ad86c20cb28d5c1df191d46a61108cb6a343468403451a780d2468405451a58caa169a3efc7df108e1fb42b2458d8aee1ab42ef858c8ffb206c3fe473d904e1cf4034518da31a01a28c7c069231e0782866c7fb105e20f2154c2a9042d1d6e419875a906b1be437b90cc903f20ec40f868a8ea320d43a850cd8aa246923a2c745219a0b628d2d19d1a41468e4e1838d13c546868cb873aa33b1bdc8ce919f8a5614b42978b44a33b1be437b919ba3362d9c2998b4ca33714d429c8b3c8f1f20bc3c74821905e208434551998c3a118a8cbc8350e8946561a090e8a32703ac043519187b212928c7c76b0e75463639e88270f911db6413876ca31725cc4bb8086a3130544043518785da0bac0435185849e0e3c1bb518385ba19641625181a28a41e28bfc3770f4e143a8bec49107a60fe28bdd1710a46188c24c849704b645e612b8030a2ef0c1c1829128a0db0be40af906d0a121e9e3d387b10fd145d61cd914ca15b42b43ef516d8d9245b23edc82f0fb51f1e3fa87c6a2d303b4043510f8f621e9a87fc2db0581201640d8804a0d30e6c87f480385f20e641b94385870a200c4e086370e51200e1c28ac320d22a444018837108e0e3c127910f07422116422879d0e16458e3428372a21f0e148b18ac28e6719843944385a21e2ab41c28a9b0e66153c5528529100642e641c883b0fde429a1c2c3851522443c55690b9071e18f44e050b9a1722a0a896c7ef0acd42e617c8399225a12142488aa50d9242e2896c60d0c1614940aa880306ea449e8598836a21f0e145488803106e211c3ef910f0a25200e31286fc8fe7123c29585068a27057c26ec5310a150e163078513155a2a6c21887f30e361374312838522a2142a1c2c60f0c1605541c24731a242188a2cfc83b0fdd144e896859f0a262a6c39986250c1a181c31a8abf2236270437e88390e62205433482cd144e1f0e0b691648e6711ec31a8abe8b3f41a456187f30a9e2a9454d86fb117a15e42bd86a7157610041f6871b0712145468e4513a25a41a456187f30a9e2a9454d84dd0df622f445d9127144e02f428986230cae196c55f8abb08f615c41f686c508e61f0c399880322d2167a289c7f3117a22ec289851b070d449e37d83b10cbe449a896d06915862a6c3228725157d449e311851b087e10f48938388a20f15c488350699536193c89687e10e62)) (q (ReplayFast.packedGroup 6 0x2ae412590e2969f03fc35e83a30522081c88b80bd124624948fe921109da20ac1a886db153216cc87182ff169e1ac48ec5117a22e098c132821d018a375a948c48923024a3e39c8836a51b2d648fe80bd23ca194c3bf87e710821bf42fb8631053e284c165915ca51702140408502a22f152c846920b222e375a423ca6f091215c43638846a5132c64276811b250f47f43ec916aa50b1af4908468b8d1612e2941c115010d491e32980bd0d7a1f943f187e722b61e043e988410fda0a8437e8207248d4a0608d86c909fb121c27e5225903614243009224a1371abc84d527f8c420a2a93dc2510912206a936c431017a194c238524da17e0dd2909c145024947ce1d18399148947a6128881aa287142c398c43116b105c60b8816f06fe1cc2849c3bd2119419e131908c9e3f07dc8804adb85fe0cc2567d2130e3d03fe56780ff0d2647a48fd8527159f2bb407f91e920ce2b6c29891fd0fde47a43918b0109da159c8498f1f02be065c56783ad2079424e298848923d2055428487e71082424c8a14adb95da419c34a868d15b5419e298924c95b714c48fe87ef09121c8c58084ed23de159c23b81bf15b6419c41b915b0a12057c56790e9875a0e0a833c48923021bf43f186310f9a273c25380b7021a062256dc48902aa05fc28487e30fce1f3442084a50dfa0f64312863108c2273c3108615051628de1de871e91c73b740cd8e1491bf050408f40ffa4f628dc8f488df11c647cc93f8b030e521b5c07f8ae50d82138c92c925320c207040e185650de21bb480190670466105487440ff89221b3c07f926d15b549fe8f491f30e462c04276906109f2124407f86d30a3a450c30a927d875e1c7a93dc527146d49e63a8872ca4ef07dc31d8594a4e301ec281525f875a498a51bca3715d9496e31c83e6946f14c48fe882b091228dc3918b0109da497c8f28ada946f14c48fe884916062b6c898914b0c620e841d489cf159e28dc924c2db22b9480621c924ea3d349c48f48729160614a492d9248a3d348048f4527582da49ba939c259211949c68f492010e521564581852909221b3c56d926d24df10e42938522a4db1be447288e102aa05b40b58167159e44841d086ab22960bc44249167213a1bf42fb837aa4c30bfc35552018a521c5c38d854f0e4610e45728b0109d21aec37c84f9090e149c69a903724c21bf441e88410fb61cd490052618c4a18c431189cf04aa096451b839d159d47a69308aed0a5247a4926cb03249a1ca28f4d26115da1c6c3918b0123d2154a935c415046646368c6847ca3d314a48fe87ef0d2a122427691ef23d211dc3f187e70f9a210425286fd0e020f64312862d0c622bd44e786b1016e2a04230838d0c424234567526982aa4592930d2610aad499e31686fca4c34984576526581360312931c25921c54986294848923fa1f643f7882b0e462c04276856724be47a42848ae503261aec25c525f8fc61f9c3e68841094a129c37e870107b21894316863115ea273c85285950b5e07dc3718315150149762449086a2872b6c51b920b2285496e3278adaa4b31b042719257a4a6159a926c6ad249a2bd292ac3ab2405493e31e80b708c5421e8fe90870a0e212492752538fde1fb48b39073210949468398507249f17ec384524d891247f431688490dfa20dc8ad85070a1217ec0aa815f0e1e2b3c1d49165146d492e2d783e90b49491e3169246a4931a543568af50c5a1bf441b90730e1e0e541d083a9159e480c51b524789da1b6c2b385650dbe07040e1847904661cbc3bc85c8a48b19742d2524383a207e2920c16d070d1f563ea8840a47f0f341fc523da3d62102345c7dd0d1548ee32d86d1083a10ac2d252398cb61b442d685a5047617ba91bc62d226148d608f8025018948ce11d8214a463210437e522f8db648b63eb8828a45718e48525229a2ce1f621f2c63907ca4292913c81f109148963f3868aa447026405f522181f2047a90fd16710554876080921b8286047a90cc1510a05485e12c9132a42b091c2f6512da3fa44b2909c6170a95484627691fd10561b7a907c2c5058e097410c520d8ee21cba905c09901894826397877105ad481e8798704a40b18c4382520384be4232900c4b9033a159a8ffc52708b947f68979167230143f608e875b0e21424e37e87010c4a18c487e9093139d47ee21c851ca3f3026488251f7813203028fac2e105be021a856d0ad0acd43f612a825f21fa273a8f9c53b15b547c607180c2a3df13b42b251ed832a15a28f5c7350ac947a62a78adb23ca2bb28f3c2450bd1479624491e38862141a8f0c2e705ca021a8efc4a523ab1f343f151c9a2b641e28ddc101023d46c6318913ea34f13b436d517b8e5e1dc416c510989ae135424a811ea1fb0e3c56750dd84a20dea858c577214a164434786b1047a188c13c81f8a14709142f6507f81c2030a836c24d0c09211e41087e30a1120ee39587109067139436d482f8066469a416c6f922f50a4e3298292904f0e7483f4825849e4782411c04d23bd20762bb91c890370e6483645e78df2179a40cc03f21b920462a190a290170e6c85848098ae247523ffc63723611fee31b91ba8553014415447f98c8e4422090c04f02411fd61cb90fc8b0715bc2c14111806a04422cdc5710b35078e01b81e283cb00dc0f241e1806e07821efc03907bd) (ReplayFast.packedGroup 6 0xd741e453298886114c31153278b120f9a39dc8050e751d2e3a0820a80cf041c355406580ca018c03381e10e861d5c3a593258222002c05253238996048a990c7430e954c7e3b6931d8e8e029298dc58b07cd4c6626883f8a62f1d043b453158cf2120a989d197014d4c4604880dd01814c3e385909f06e54c36145828d261708f40fe511fa23e1bf2984c331066a4c1e11f81faa54f14bc953506b808241aa80ac52f14a93d2680e90150ac23d22982c5f10e1533b667b855d19d94c0e2098d30a603346c65885991a75173e39787790b9d4bfe90f8700a5fb475c26c52fb8d3a1aa426c52f98fa6212a97bc1c903c14bd613e81faa5e7303418c8ca085f7010401d846085ef149c17d41dd85ee077418e52f1890e129a977c14102494bb606f80c2a5d7069c6df52e987120c1c09352e78e6a159a96cc4e325b213f2972d07113fd4b8e2718566a5c31d243aa52df8d6e1c3296ed1d921194b6e0808122a5b3159c96bc7cb0fd94b5634185fb0a0d4b4e38785f10df94b469669122a59f1adc90852cd8fd21f9c887884f258d4b2e21585eea593077c2c2514d874e4532963c3a10e1e1c342fe868506f54b0e1d492a0a57b0e3484c52a18ca21c3a94bc25505894a460af8378a51b18b43188a06a4930bfc8ec90e2904b10c4329847485f70bec41280ff251a2e2c36183a70e1a2134424878122ce2e2c1d386fd0c624a444ff924914c14a4637e85f70c6227fc8ae92a116914a3607f83ad07024a2653083a325121c7c3698b63248e453a944c38114c2185c2a5920b22a62d22908c6fd22221c328f4c03f007a0cb217dc0ff05f61e9e361925c85f703fc3d382fb1672057c244881b0a1217dc8a851178daa1aaa423c63906a71ac485242fb8f4e211c1b680ff17424b0c24484ed24220d4c1a8835505f64792423c7a7108e2b0407f91fd0efe2d6c8f287e71082420c37e8a150bee4af48ae49798bfe141a423c7a701fe0bfc3578361066204344cb899309124ab45bb811b0d92138c8b584a70fa31f443ec47a7904a03fc3d388470e4625e44be86d3222d25e68f48979253a2a3c1a8921092f34a7459b4847904a0e0407f8825075a1c8c423924712f14896244850892f30db496484f909124a5a423c825075a1c8c37b86d312fa1c7c30b865b01fe152c846815505e2211c1d1897925191e9e07f8723258e1e9c88bd2bb0912445c91292888f4f4b1c412872301fe1b4c3d3527d812200c23d3c7a712fb197c93e47a78f4e1c7c32d897c8f4f47a41ca83bd0f4e1bf441f883710821e04859915b0e6a4a8c59b8a45091213b490890790a12159c30185fb0bfe0654948833905411e9e312862d0c621e9c59589df016e07dc14751e98d061af453991e9166d4b1e412872301fe0db41d690e30c2e1c7c3699247258d4b265ba8a7302360e8c76552c789f2122494b9116a4f71b1c35e8b9a92fb49ec587897d23c949ee17c815f24f6211a4becb0f1212241459b897d14894b1636685ac96ab0eac5aa52bd85960b6c95e8a74a5871b0c35e8ba0a55f0bcc95752c18c9e42f295fc11b09ca12e295ec3a325354aee36486bd16e94ae609f811ea56f0bfc8994825904a155a95ac1f70b1d4ace1de915c9323442c8e04353974226444ca86bd23fa13b490887ef1056159436d856706a60d5406c841523194ac615081a706954abe2b886c710414ab637d86cf0d5e0d8417f91d9066205f489952ab85fe0e0a954c39916714a9e8a3870ca0db194c83652a584ca152a951c39905f2057c1bd86030a251e9e2fa85f707320be40af837b0f4e144a950c2cb25352d5612f90e2929b046c76348258e461c6c38b871301fe20945c484ed129a29845aa8b230d7a4a8c41e883710821f4c85987350dbe159c1a681bf07920b6c4ff929f849e0e3c4014b558d7a097c5aa90e30dfa2aac41e835112a31f4c36f494d8d7a25344a883a325422c8c12892a3107e20f442087810fa61cd436f86db0aca159c1a68355082a06fc1e4835303860b2c39e929b253d4a8e4a9894f0e021bf41c7838d0c4a18b44ff8aab16fa02dc35881f70b2a0a3414783e304ae096c1e1803106060cba950c3a30d7a25344a88b550dfa20fc41e88410f021f4c39a86df0db615942b3834d06a20d4c1aa8415037e2aac1e490e30596092c94d81c323194a7e3e4847ca53702f4329829e96ab254c4a7862d0c622df44ff8259222645dc846497d87462d52412c0ff12fa0e6493d882525361af494ec489244b057c17c9224a53729cc5099299816e18f4934c25505b60a2a4bec0ff12fa49a294bc6bd23fa484427687ef06a20d542b382fb0a124a1e0c981971d8d49a69348b37161e13b435e848923ca48441a8835505f549a69349286a52b17cc37e52698d7a1224276921106a20d5417d91e50a1249a452742fb8fc61f9c3e68841094e1c0437e85f30c6220841c982fb25271ea43a98110a50f263c4c68b5914e6479412f92030fce438c353917710822afc88d87010722284a4bec97d0aa5491e09390f502060e0a88bcb7502361b24271928692fb03fc1d186f712fa24244828b37161e47945aac7e7248e21045a7c5f70df925f607f83a305224a3435e897923fa484427687ef10560d3436d85670b5e06fc2d383c9046e085413181d5211925e607f86bd07462d3c4bc897d16aa48448f28351248e))) (q (q (ReplayFast.packedGroup 6 0xfea99ec23f05090b1e03f933c857f0b1c30b82be853f191c14f54878cbe196c52654858a42148c2488558a9070bfc84d525ba4b6118a22fc45f08c618e49d85077a24241dc1e686ab060a00c22c3c83f0ffa161aa40c0df23ed133e26792db0a4551fe248854f0a3951f61e38680a8f718a49ad40b18162096c051547984a2202aa3bce1520ae11ac8265475a32e5132a39c5b306b551c63928556a7a34f442e540678212019aa37c08b0192029aa36c6390b1d09ee13d862287df0f2c1f7420983920822a35c41d010d0fe601683f8a8d31c6c2ab54678dd21b949aa544f811a513aa32c4c50e8e029aa31c31706b5518601280c0a8bf038c060545d8eae1e6c1ad428f829e140a142c2850c1e0a3aa2dc42b0a050fe626583f88ebb04743ae83f0a8b3168410c54578b42107c1fd5455884a0f9aa29c41f07f1514621184faa89f0354053544d811a029a1f7c40707dd512e06f80c0a89303e409153cf84824322997c4270a011316025932e8653034c19443278d5e0bfc262431f864e0c7c3555325a32e4c92194c135045e09bc18a8359269e1e5400593ce8643091c2f54097822e0c8419486aa812b025404b8622a637109498d53ad846a4eb2a23c14525b5511601d80e5010d510e15382b30c45510607a8317022150fe20f85a123a10d5e397879b06ad50f63b3820c899f133c0828122a877040487d50b780fe42daa1cc22103920792a1bc483286b18d4232543381360a9c05f523f883248faa18c6f109f142ee07690baa85f0aac10b8027017d20062598c348fd716143f58800a85b2ef42b18bbea857340c2b18cfca85334ec2af8d42a83b0264890519598a2158c6264ccd8c3650723efc4890fbd307e6848bb7199a32a460f82330066034409c9194a84f3354a12c56319b1508ea028c8d19960c645fb542181962f82a0fc45128015076146930b0515506e3318c76a8332fbc09b8c7aa82f03540545415862a04d408854038aee15e45588ab50b722acaa00d4011a2e103469851a9a80646a4650541386324bdaa08c67b0bc9301e09d8133180d4fd606e93f4a81f00fc01d828ca81b1cfc36c879906b5502e0689409811a0292985c5770afa4c2aa03c14b0a054fb62bb85790db24fb29f5d3eb15755016a028bf906262fc2a02c315062e323a5f9cca7062a2fca675cceb0ac633baa01c22d044e3222a00c415082234328c7c1c9231d4ffe06880d917794ff639e872d0e8e4c963a89324a7f70c949e253f99a62158c69d53f7809201145e953f5812202fa16ac66305a94fce9f98cc9044632da9f9c231044e328a9f8cd2d18f632042ae8c769a5b4fc4692855f1a594fc62b185611a6d4fbe603856318052fee5fd84a319f54fb655d8ab527d716c455f53e995664f9e2d98ab8a78b15dc2be93c4a7cb160463753e381ae45ea9f0c6990d4a15e42bd83fb09b54f7e63e93dd9a52158c69a53db8c0614329ecc5770afa09040fe53d78a564f562478508a7a715dc2bd83e6903b01cc03e80e901da20729e8c7790e5d0b5614b82d4a79f465c05253cd868230429e0c03d27814f2601d93c8a79732342c08cd2a79318640208464a78f0864160520da41a0b4a9e2c23f03f94f0e68f8d37096630c29e0c0fb012644829dfc5770af2020c04085e8a77b10a433e93bb81da120a9dcc16b02ce00c29dbc6430d6e1c2a95ac6b125694ed6303860f05894ece19b93ad0c764292991c145264513fe0a284cb083a13fa9d8c3cd07cd4ebe11c8218a1db04fc87653ad839a07e27d0c29b1f414eae0fe83370482169a833c30520cd4ea62d692330b494e9e2ca824121494e9631c83e30b294e8e31e828c9aeb35d47c9826d1fa54e8631a847f07c211829cfc67f07910e1e0b68527070d2e3e27686b7171e159a9cec0df244519c633b86710c4544ae354912aa737188413182650bcd4e662448543210d4e5e361870aa72b13b489653938d82123c8435391a2721c229c7c1b31b794e360a08122a7171bf487991e28fbf1f7c8f153898dfa487c36d51ed88f610c432286290dfa20fc41b88410f8a456c39a847123da142a9c3c54f0e3d4e160a18124a7071f5c41b5381907e1f84332537f80f6047a895c525087e44aa9bec49109a91e76360879ca6f714641c353798b7e1b6a9bbc0d305a602948cb8784893f1e343e988210636127c36f53758daa16929b9c2410401481e90391e2a6e3057c284536f849e0dca9b6c5af0596199a9b5c1cd04294da60fb863b050d4d9e3f58814a6cb16fc2c15363a0e61c2a9b0c30302260cc29afc28f051607ac12d8030a6bb1a6c37a4f1f84b23c7a9adc38d0dfd2e3e5c78708a6b305b49abc49124dd4ad631d92b4a4931bec9245355820a040c35553538cba0b029a2d3450e214b16303861508c1119e2f492c50bdd116e233860d08bd111e22d84470c45004e00983dea6a30c141319132a69f04441ab934d8f361d5a9a5c59904154d2631d858ea68f050c11c836aa68b1d041048291017d4d0e307862108c51e2e35885948ebb1e2c3ae47718096011c76a47698cb61c7a16ac72f0ee20b523a5c74b0ed14d060408500a67f1044417533d80f6140299dc0e909054ce6293920087ff107c1ff53378c0e1854231533589da138c4fb5333810a01f424153318de617b288fc629223d4cbe205873ca65b18343108286a657) (ReplayFast.packedGroup 6 0x4b360af8547259a1422acbc54323c95656410912f12f1564e328870aa6c74d8c41b5099a97e4262ac8c6b72b1f151c92e558d8846140aac5c69309bd562626c84d709260feaac3c0b7031956160b692aaab0710e4293947eab031bdc32f90d0aaff127c41e557da2a254daabdc5d10d01549e21c852724de45c424b84992a4e188a17dc079008200ec039943705f555e617f956eaaef37fc764819b1ea955d616e957384aa4242880c2ff04b2436488081eb224942b629690ad2a6d4ea6a7693a8aae35444232556f8762480aab6c65b0b4955ae020803f0b2955a60a284deaacf1b4c26a556581be208a8c8c7cd0fa61b8c36f85af0d0646448525563893249baa8cc4872a31558621c8462aabf1af4569555d82da097c95b555b82da0632aacc4e52aaf20ccaaacd030949005608880150ea9554e1658680aaa343cc933554f8c321aaaaa6c6cf0d5e0bfc8ec92b6aa9718e423055498b020f7a9aec69326b9551e20a873c9a0716bc1ec90a497f72fec68155458d9a1692aa1c6950d3a1bd2aa0c6530c094d9636d849d26c954fe02880530b5954f63108288aa7752f455f4217810a085aa9cd535107a1c02a9bc54523c954562449514aa6b1af4179849eaa67081c3fc459d8c8216e435c859c83b309740ec5531a3ee0b129bec6d326f954be51092b514b954b607a81108f931f243d983deaa5718e42c855298d62164aa93c26104ba00c2a92c0b501dd166e35c859aaa4702dc9a1909090332064196552189221aaa3cec02f07c61e72419c6bb10654d9e9b293670cc9547e3d0850d0bfe20822f7c5a70bde16b2a8ec11909bd546e32d86d10b4d546627284a6aa2f03ec08b47e98fc61fa4410910f0c020deaa8ac4310a19544e7b88dcb036a3a32a88c60d0c420a3222fd3110319106622d841908bd538ea718172aa1f00fc01d8284aa1b00b40b950cf8c6a433aa85c6d52349542679c8ee7035639ea741c1eb05190c960bd8325050937066e081b51d05541e74381b51b8954166de8e7f036a3d32a80cdc71d1206d47b65497aa02525c7615501833e066c6fc54ffa9fe5402a81c1f1065954067a18e7d036a36eaa7fd4951d72068c6c854fd9dd23d0c0d58e7c9b03387471881b51b0153ee6b28d49036a355aa7cc1a31b1d3aae7f2819f1d5548b6103922ca7370ec4895c25f0a95163e9cd912b22651166358858e888b111422c8622a9ef4d9c33354f58c0e185422e54f38c8e199a837c6cd0b4d37de6fb8f4b03363b022c7c639214a41bc2c754f18d76139436f53d1882a4f42a77c14b022d53b602983f70061204e11c82168faf1f5c40954eba3ee0afaa74c1450245539e2dc8b92814302840498462a20b0b0488282c8a26f44dc10c50e1a1c243ec26f53a7a74e17b4852522d8d7219042dc859d245a1b72a72c45b08c6010489454e38052126aa70c489103d422e2c7908b0b2942ae9cd912b071141be0f7906e8f3b16549d381f88a831e742478541215517be20f85ee8693094417c820706920a743c8c7810f2143c632a868121e246929b6c65d05824db42d354df8b5e199aa6ed20b018a026c8994585a70a049409f83308a3f18b42c2443f887a4ee428f8521093210fc018443d892e10f428e54db887202dc31e8464a9b310e488d43d3805e0f4ca6054d785fe485a401c6ff224e200aa6ad09d06f5534e12385eea9a316cc8e0517f8a8e057c387870d0bfa17ec341917ea99f1bfc888914ca997420c88892c2a61b18f498647eb8c4e16c43f594ca8efb0e4412682cd210647343be8842a99b44e438552bda6b6449c95e54cb8b6247029b7c2f507164dbaa64c3510d7a1b7296ec6fb25b905c637d8170a72f18a49cb40978292025a903c52d240d4d3e09a934ea57f1b2495f51d98df64762a58c13d2961528e20b94a2864f1bec19351ed8a7647b29bdc51126f5206611a8818a983196ca605193809e464a99ec2432679510609a9440a8270884a09542f81c250ba9e4c60927914d2e113934aa663091c99842f78a520bdaa63c53d2299072e2ba81caa94b0904a5240b1887602c2a24c13f2891516611d9458a5ef088497b53a1886e4e8240ec60910394d963139364999b1824666531988364c6297ac23d25e94a36314928ca583153496048098d7e2022154c23705514dae11a936aa8670384a1953b188324ec2a62c42327a51da63688768a4ef1ac493b54c388364742875c1cd21d5439620c90e4a1b700fc86d54c18da24ea2a4ac19b033e37ba9cbd155272d45e61819494a24b44a48bb9124905b02dc2bb8439105a1194311816702d60f8c8bc526d8a8a49b2a5fd10f10861c02a5ec6b103ee44049d2825b04ae00c41818113066952ee21c85270a4152e6174915ca61f17c42fb930e88eb0a843018474a313090c8c454b7847a07e2a5ac2450bdd52cea3683e6a9631b641ac54af8daa16aaa56c04702621cf21a9c1f906a607ea0f1c2270b0207240f154ab8d5a163aa54c26105764772a53c0e323ed52962c581fca94708cc09e873ca94318dc340549f81c2488a91cd2390bc952760fd802f2635526e36784dea933038c05f50bb848a42ea04fc0a1013e188aa4bc1a31b2552561808030a92718d431151938282464a930c6fb24c1436690b90d9292305a40b29120a91f0384411548d89da1b7c34184a4a917447433454898836)) (q (ReplayFast.packedGroup 6 0xd445c38aaf0caa1b54a8585a507ea57dc50190db2bea0cb41ca8115230e0f22afbd299016e4dac3ff55f394164a6453655cb8d7a1fa2300c51d2b422e2c31486fd106e42cc35e82f926ca2e044b1895f253e180450194bd155d568635e958789121fa2abdc7af0eb204423f4c3990fd146ce17c91b2aaab55548d3534389ae106cac45191a19a1bf2868c2dd2941340e12b8214971f11ec334488184de4dda3a5c6f90af21974868451d8a3a149c3a548698caa55ea3a5c6bd0736147498288810e960e34b1e93430bee18942f8862d0e16202c425815510d2568435884ed1a061b6c08685af214a115c0c481bf0a7a2e3a434d60b13f5147635e886908720e6c17c851c90d32204b1e839b0d7a561c31c95cb0d6255ac98293430bee17c4405870b02aa212caf9886909da464468186db069a04342d793612c3e063aaf9c8810d7a58f49a185f10bee59129a1c39b2685572e3a5838d2c7a5686b0589b8ab0f2204b1e95870bee17c4316880b02be27eaac3c6bd073658f44409343ac8e45541cd870b0c9e279228ed363090a57cc28e85f72b4122061cd86bd2bee4c1444092b50b5e469a440c8810a4e4d0aa6dd2530ac94c16415882922ce41cc982534385f20e6c35e93632c861d2c1c69299016e4d0cb0694791096213c3c787d30e6a58fc55582e90ffe13b4243909126d61b6c30b85af2c4e528410384770696064c2b65343a53a2882440d3432bee590c3a5838d0e0e1af436b80b7110207dc3ff8728910310e405b888104a251e4af981550932063cac38147022d2206a6d804125321be431d8a251102572a9a1d5f72c861d2c1c6960b0c7602dc9a186b103ee55ac3ff964d92a652f29a1c0b725321af45558a2109da0ba4b069091152e213c9a185390e6a592e23b8564ac8b057c40555f78d7a0e6cafb862d2c8958e68b386fcabef582cb2195f70d7a149c94c8b7d14ba13b4174960d2122212c42786170fa61cd436d85af294211dcb1c55f7ac161af427682f907364d8c24280b72c96484492985670bee17c40df95f6ac9714a429c95d7168d5926293853d24a6159423b9200ac8f14bc90856458a7a4842b21c39b2c05590608d89b6ac7f057ca3c563d871e1d2ab1dc61508c958e62b28539168d58de29c8564a2ff14e48a5509f84aa0a1a1bbc377213e45fab1ac2550cb20b74160474b8d7a41a20f2c1c90e960792b13ca9f2a162aa2987c53908f61592834c2f907364c3c37f90692c4d58ce03e807b06d5540e0ba9503010d58c607d94ee8b5319542d4473b8ae21cec8e054798ca251e2aead1d722525754018562f815e10ec231562b8c7244a4b158030ac5b16ac1f484baac570f8c22e56298922575a1b8d1672b8a0dc43804825817a2092b13d30f299957c62449362a0d320dc2fe90b320d14df6af8937cac4b043419656238a3605c288bc579222d4dd632e9374ac43195436a85d10b4958560b6951f8872149ca4253db803e58523f4c2f902be1fa4a8f93daac3f02bc22c561d8206049aaf6c73706e554d61c795a2a6c757b42f985f926c61bf29b3c615058518061a8838d26b6200c41e86012a694d9631486fd251e20fc41e87fd0fa64d9287bc5bf26cd20b687b882c8a4310e4293871b0a41558e09390f52ac5529612b94a485f718d417d55878a4e561ab0dc2f92be956deadb8836ac2f181cb0b56198c521bf2b0bd33708ca1084241561580da045ab09c5290e3d538603d82ee8a1b44bc244850d0bfe5382b08c47f07c21172947c56f251e499a0b7c30702de0e0ab07c16d07061aa493a560d874a564aaabc4e52aad4da616d9368ac171adc94e560984aa569a88bc491222d57ce1cd82f90a3a148c29481552be61c32af0d5e1276d581e0a2945a92f320f441b882122b625e2b02d311294e118ab01c643272d5806066917aabff05549ab55fda1860b02afdc659219d4da612a9368abf3153caeb53dba7b60deaafbc18d02aa202a9b2c5bf26c957d6127838f2b72449c1b955f3a13e0deaaf8d43b09bd4a762a3929cabdf081c2ce55ed903e2084424883d26091fa61cc82f902be1fa2af5c64f0e1157a635b880eab2b212caca8848aab3121caac4d038fa61f342558d030db5555e39c87cf1052555aaf3c3a90e1557961d0936eabc720843f18506a3ab129c8ea8506abc316fc2b786b7109a212c3fe87d326ca20823fbd0b30fed577e9c3861528fd57760d18df0a30b0e3c8c292048fcb55043f2507582be41d43d2910f0fce210caee554188625502aeec7050bea1372aedc5552071576630b828aabaf149c8fd5305a60a1bf2aead4ed2ba70f8c1eb55d18c9e153438455cf84664d3aad3c2db05164c4494b518385d218dc8c182552b4d57360aa926eab9720b417490f6ab9316cc96455c78c9244ea41cc38f049e18c441c55c5a25e459c8a284dcab8714a492555c1887251fa925c6bb09ca121c3ed87d3096e492c41955bf873a4262aded23f2b77149ca6d55b9871e481284cc38d213156de8ad9536ab6b43cc91255b381ea4d3aa17c237285d56c61ce92bcab5f08dc17755ada51a1bf2ad5c6910aee436c19755a9a6220b0aad3d3110515569636986aaab47093c4015185a24e46129e4c57b0afa45c49e493b8ab4314a4908559f8922153c292559d807e00f419a559b8cbe4e1e3699386ab333cc4753819b1bc5) (q (ReplayFast.packedGroup 6 0x297427686b10d26536c424884f22ce1cd483889ab2bae4ce4294964aa9b714f48b9464996421924a6d563da2221c02917c6b9245e2022324c4ed24ae1ae4358963d0c9258a438492530aca212c42484770fa6459c8d386fd0b5e18945aa8b332c871964b1fc2e30d0158f65aa89dcac531ac429c8b551616147456c54db8d62536aad0c83720e614f44074b218d622c8453394db95e605845aa8900a707131c27c4b2189da495c3588b20a4af1ae431485b927112c865908b55166b1c94599cb2b02c22bd2590c72514d11676314859d27061bf258bc0df017d2c361d083a715a12b3658a816115c1277657c8161165d240658b8b350a7a24044818b332b42210439a8569162e2cd429e890112062ccc3938b0c920713b435b925692032c5c59a8903120207040e18acd08ee536c33086350e4e2ccc35b958f164210e4293933908ba27741ec9071107a20dc3e687d320e652348d395d124d5536e5868acd962e2cd429e94db2b4220dc839914d1599536e58b8b350a7a2ccc598c4ed0d6e536a58bc7250e462cc4599862909da1bf442087352c7a159429485310a6e2c84b148b16ac7b1c945865627883a0ff2b0fc3af2b354b8e29b92e2ac231b3c37a523185d24242891d14722461c3c3f385f1246158360128122abf725f49fa55f7820257ce04c8172ab9714d4ae4c6c1101d2c36598847b1619571e23d86290aca167c37e55ab8d6e1c22ad0c6fd0c521c9c598430983ae0c22ab6c70f2ab347f442455578872567aaa4c23703a60a8c10a518f8442463aa9cc125023e1b3c9aa55358846010402680e1231154be1838388a9631224252540b8b722a5a9c9c48f0a7e478a9a2c5af2663147c8669266a5ff4684a05437787420dda0f2c22103c94b2621b9610a57f18bcae452b18d4e56aa8a9c4112a911e7631c879ca19f1be48675117846652c284fc52f272521a63198868a0ef1be488b4d338d7e571a5afc62f25912a862159330952b01249a249ef80a641da3acc35d0eb1250e16d909e8be712244bc87050be617d4af149398da255b23acc24106590bee38d8edc82c324e40b0848712860bec35e82f90eb21c9455184ed0c521bf441f883d106e21043c0878f0fa642cc39a91a70b5e16e4550865b0da2169c10189ef0ed225f41ca92b1143d27be294856508f62a5249cc1610d0e0d441c695388eb3250c39289390a4e250c392893909da1b5c17d84f902c212143ac493982c2121c24482fb0d7a0be45b1862926ca1bf45af883d0fa6469c2d792b52a6a27ba423c1d304391d66aeb871b073240da0b0c6bd09da24e42f986fd107a1f6c17c928f0f9a129c25292bf0d7a17cc37e883d0fa61b6c36f835508220f64086883722b615cc2ff92ff12860bec36b84f91a66211c1ef87af0a4e1d6454f811102c21372423c5af069a0cb442385af0ae22da432d86d122a6169a49cc4ed25fe1af417c894305f6207c3ec92bf104220f437e862920e24a3c3928b6b127624e44fa94bd1545487e294897ca2a74dac1d783991a012ace2dc85b3156541f60af8a9e9287147417d894322a612142ac95d6928741f431a82fb0d7a1b5c17c84ed128613e4ad0921f0a4e54ba90fd2ff0a3a555c2f985ff0dfa20f441b87cd0fa6456caac87f3243d555e28e86bd05f2555c35895cb155d568627689432b42149caf955a18a3a1af417c928f2b422e02af9c6d705f613e435e82f92a5f34cc40f87d9257f14dc95f49438a3a0bec27682f90d7a250c4a2928f25fe2dbc55394bd20f627e225dc04b008e12eaa6ac39906f5487e3588aaea2a712242438b66a24f487c93346018b7e2a5a17dc6012b060bea335c53b22a50bee27682fb0cd6449c28e82f925fe270c900c3992be9449e276912720fa18cc30082e9105b543c37c85271059449e28e92ff118919ae33582faa0f718c4a9a466ba0fa180424886f9087249bc0aa816b02ce449c83d86330d6255ac2bb851d0d7a0be443e839908b216bc33591a70c4620ac12594d4a24f0ba40fb93a085f713b483e860109221474293843905f64254aeb815502d6059c29492012a5e41ee127838f2b72449c83d552f8df20be4505887d0732499c890883721660dec3fa824b2bf626ba900c52704d2480423b85650fde42748b387f524ce57ca938c5d10b21487e2d9921ea21b01fc9384aa98fc22a5e322847b0cc927f632086648f8f0e5c51446018c021c944fe47838cb6169cab6820307d20a8423987c70f0527f630095a10da61af417c84ed25fe443431493650dfa20fc41e88370f021e3c3e990b3234e16bc2dc8a9713fa196c2d3820315520e5c958c2510c8e4ac43fa4aa9aa5e54d44d449fd85f2297c5bd8aa9072e4ad4afa89fc952f18a437e88410e6a1b4c4be85290aca11ec5a38a97256a54d44f2510d89da4bfc30095a10da61af417c8aab2bee29841cb82512bea27fcb068b7d24ce582c41f883d17061e043e9865b234e16bc2d38b490406194c886560d929e593290fd21f234d582e933938329a157de17c83992bea4a644ff53a1816e0a12300c4ed0a3a1804ad0896312be0be497f8aaf0c6a0e64afa8a0305d202dca5e90910ffe57dc30b862103e2071c0e2808708fe4e84340945508c14bfe35e8351071a4bfc36f55f789da147430095a112c6257c35e82f91702499c41e87d3234e1b7c2d785b3069a) (ReplayFast.packedGroup 6 0x5543b18b748fcb12242a2881a8f7f1f94a9b47b388f642e437e468b85f2046c364868a8ec7046c3b1432b8d5e0cac5c68ba123da2d72195c6af0656594459d432b8d5e0cac1c78a1700262e84313899f13360c7c5c6815f16410f7eada86fc863f02dc34986910d1e1a34add926f063e4ce2195c6af133e266c34986910d1e1a343d98a77073a094483a8b8d0f7e285cadd926f267202dc18fc32b08420c7c1af83de8f7f1abc83d8b048f671abc582907b2532285a385c5b113f919262b79541107e499a2f7c0132b6e499a009c0130d5e1ac457b80130d621abc3248b7f0bde2cb4ac380130d621abc3618b990e4a2d448f68b948c931abc00986b10bde2cb4349864917321c2c53595cd28f11c2e35880130d5e17bc59682f90c922e641cd95f525322822324c6b100261abc346864914d6197c4be83af270e14a43928b6d16a22e5423d811b0d92429c96b84fc8c931abc00986b10bde2cb434986490dfa18a43928b948c9320dc85995cd0fe917be00986b10d5e17bcb288b7e8bdf004c35886af16aa29ac34a868d0bde498c87183831412185c0aa90712b8a20dc424915b22824894b098b988bdf0eb45cc86c32b1d16f63619068886b1a4c9374355a2b642cc413432b8a4e02dc99c95bb08420d540c8832b022a0f7e8f0828486ab07140e39502853b1964867401380261adc14e86292b421bf214ec3df00261adcac784ed0d620d54838829d14ba59244d5429d80260d5437e85f10c4a0a7435883df086a1954b1486b709da1c249298565109611dc3e991a70b5e58fa1aac5bd06a9172611984ed0aca10548744355906e41cc1ef83548b7b004c35b84ed107a1f4c36f91a704661f3446c88410e6a20dc839829d0d62165cb1489030e12159409c864f01b210542e487bf123e01a221aca6916aa2cca1efc0130d6e563c276829d0d621a3432883df260a1c2c8d3884d1092213c2d7878122ce1cd437e90710bee1894314853d0aca11dc8788a0726722df21efc3a900250d5600986b70d620f7c1ca835514865614ac78a5c87bf1adc385864f14950d561d080138d620a741aa801307be10d42de81610c9217bc56c4649ac9a16f22f7c4350d620a741aa80130a9e14a432d868d0bde1fc49258acc8bdf13b42b2847b166916f629484ed0cb61a3458f854f162a492c3f8883d0aca41c423b933913b510d61ef80130d621a4caeb964e87bf13b41ef853122590f7e1aa80130d6210d4276830b0a6220dc8ad83de886b1bf43148b3480270d5421a88370dfa18a4aa98435106e1fb43e7836d09da0a741aa830b0912129c2de85290ace15940998012886b10d42948355053a16f61d68768886b456c2de43df891247f48c092250a0e1fbc41e84350aca1f3425284a7081a03d4099957b07bd16f6276829d06aa196c35886950d1a0eb41c1872524c60554ad69225107a2104aa9924b0e6a159423d8b47270e2cfa1aac6b113ba25dc4b985bd106e456c1aa8387170116f637e90710c52282ca5c8b9686e34dac0f885ee86ab54dc5a942fd89da20f441b87cd0fa642cc1bd86890d0a0bf425391a72b9e1b7a14ec7b30c921ac4349835506e20a745c98b290d6e19441cf870b1092213c8b387352b722814aeb93390a5211dc8f7429d86aa1ecc32486b111aa1984276829d13ba193435c95e709da1ae4185884d1096213c40287cd0fa61cd48d386df0b7a16ec47e88d92cb123f602580491a6523e629495d6853b193435c8161040e277447c88fd245e0e948a093050b7a16ec89f884d0dbe17dc3188781053923563d986af0e510dc61b883558c921ac4b2a96570d6e194446a8b7b128e252457583a52282081c426884b10921e0440287d322ce57bc8e085bd0b7613b437e90710dbe17dc14ec3550542580414e51b182ea0f2246ac7b30d5e1ca4b2a86b12ca613b433086492cae194435b86b1061646c41ca870b260a44fc426884b109e469c36f85f70c621e043e687350b7a16ec46a820706aa0a8414e8045019a45ec46cc035007212aa46ac8d911aa596629e90e8a3630a44358869524c60e0c833821d2cb227341d491b0acb30e941038fbb0a2a14f47de56578f661ac4b2a9651170159561b687b30c921ac41859591172659545cb859d040e2be2b2ac66109da14c49ca91fd0382070c3f791ef0f92004ab29c96912ca0e1c5bd56518d2649d2590c6fd0a6256d21b8c6b12c9e1ecc3588b210d6219243d9837113ba0e7cb28437189122e4c59486b70ca20e7c9b183710e15594635c95f1227a0dc61b8884896432cbc58f86b71641593e58f964d82c22baa874c5670aca04e406c83568f671ac43d990e906da2cd2874c7b302c213b4358925715e51ece27687b321d2495c9738900a1d313b435890e925cf1ac434683ad21c61c9493186172b5a1c7c420852925cd1ece27686b10f66593492b90e92aa71ac4392955316f959364808b7b2c8f0eb4ac25645875a438c30b871ea1d31c9459547b38a6213b4185869523fa1fbc8f780d90382004c41b87c922b6495c912890102aa43a2009c4890e0241c48c083930fc61ea43e687530f66129c2528111081a004a3e4c489107a20dc3e6915b094a478c83c840d08fa10d43e45553ab0a1c6c34a869302da44cc3108524a9b716bc23b9552964349742a18b0a8c931ac4590864914ce29b435886b92b1e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a041e182ed046e0b8c174881914ca03dc5b383f52505122e21984dd0d6110ce009816f0b7e0c7c21a8b8b0bde2d6a0e5c435002605bc2df831f03962e2c933883722b654dc5ad41cb82de23e435e8635037e10d4009862d0b8e16cc2e285af063e15bc348868f0d1a13744b0895d170e13b40b08655234a1bf45938203107e20f44218b550f021f343e98a6526d61b7c1a68139065a04345a684a70956194c344848b091a16045668a0320da093421684330396188c39595490e220f24065839505412b36174932d223513760b786bd002618b42d985af063e1a54348868d09da12240b086fd107a20dc3e687d322b6129c36f9537021a0d345ab8b130caa469426e881891f310d418f8af10d63004c316831f0dfa20dc8ad953715bd1376a6b84dd223510d634995d7002618b40b785b3063e1ac437e88410e6a20f43e987cd09da23e42df8b9d0c6a26144c484390b8e171418585290aca11dc06c84350a2a11741ec948d094a12ac09c848d23b523e60b780130c5a1a4c27686fd10821cd447c85668d630c7c0b780130b7e1a342d786b10b4a19543498acc8d6305bc00985bf063e1a4c3588acda4ea29ae59c816116051ac635893b1087218d48ff8477002618b40b7869309da1bf4420873511f21592534c53b169903de009862d02de03dc2d78a69106503de148848702de1aec272801306161a34933928f107a1f343ed87d32a3220cca78810d01ee171c1a6832d269e0cec9b5962c94d358e44154a5d89da499c41e87cd11b2210439a87d3107e1ff431691a70b06147c37186830d7a0f7411584a721d200149a749ab8e4a03fa4b9c5390a6a2c1a4a4cad70a3a2c2218fc53d063d223613b80d304e9206e8ad92508d5f295c5aa8b188b93193c3288a3c863f1abc18f816f09da1adc009830b0d2a18b4933958f2422494c41e839507521f343e99585240623648d386df111a17223dfd03d0342385a357c6af00250c7e009831f0d5f4534424916724cd0c7e18f884922ce252218fc16f0d6e1c34ae883a1158905be40d8013063e05bc8de883722b618b43578973299e29740b789ab00261efc8de4a5daaba097c95b8155244a2bba4d5c31f0a7a004c18f816f237a20dc859907310770e8441d416f82de206e009862d063e1bf441b907310361abc4d5853d22ea4b0c51c49fd8a7a4b0a4d5c0130c5a1bf43dfc83720e61efa0b7c0130c5a1bf441b9073103605bc3dfc31f0a7a45343df416f871e004c31686fd106e41cc0b7831f0d5e14f48a689d082df55d40b7481b802618b418f86fd106e41cc357897316aa206a4b9c53d063d206e961914d1471200e888870e863f1abc40d894916ba200c50b883722b654dc5c6899f13360c7a4a4d2670025200e009862d10061bf24a3c4e325e1247e0bf845c900720dc8ad881b0d5e200c5c6953716b9200e349927510361abc009862d16760e3c1278803160923f61c7906891ab0e7c38744dd82aa10b426e483b8e1e1c342fe9162904f0944aa0481b8e4a05ba3f2d29f15dd0d2e243834a8f632134961434b89c612921a3d13b06960fa4a8e420585b60a120b7c16f068e1abc1028b4a82df05bc29485c38d26575a102c2050a9a05be00985c30c4e1bf410285c30c861abc41b90730e121b0c3608ae7040a170c321883720e61c24361870f0f620e548b986af0d2a1a341d087bf22b22d540b7908d20ce2bf4473861727511efe3578ad08f6308142e186430026189c37e883720e60d1c10286af0e121b0c57747778742423a2e1c0130d5e18b410286fd106e41cc5ac864f0e121b0c58045c1a2622d62217c6c325390d1e2448347259a08121a3c0130c5a0814357913116222d549338a51106e41cc8a08adc8657190c38742d1849a0a7e166829e84a7167c9714205840a004c19586af0d2a1a34494892724ce20dc8ad90b304a60b4458890e30706185c0aa871f0a5248941c38b4a85a3004c3579267106e456c1688b4b091214c49b842d18d5e249c494831f15ba41ec4f542538d260eb41d78b1114a22b743fa92a302aa49bc5a5420b890e138c3454205802618b4357820b040a55f45c44205840a1abc1059651166d082e10280130c5a0cac35786930416094c29d87b32bf22c6a129c62d2afa2c92105c32b040a094c10583ad24c61914009862d0d5e47b423d965114021bf4166948a859f12249c542538d5e0814009862d065614ec8f687b316aa2c94b0f8b1a84171abc52386af002618b434a868d075a423430b871f0bde14a43d98a63270e2962102c0130c5a55f4102832b0d5e1a4410580ff14e62e24ac0907b1425082e102832b0c8a004c316856f0d5e0c2c346853b08f61ecc37e883f107a20dc42087e10f1e42cc39a8669152e15a42e185b10b82070c0e0820b15de28e4573854f12f9082e3e2839905f241ec16987870f2e1ec43bb835b04160dec3028195085e0fc4239420b85f20e64301825308e2082c0cd8346840b0944009862d0ade1efc34986af0656004c31687e5073a206c32980bd04a215bc4ac895515de14ec23d86fd107e20dc42087810fc21814859873525360a8454b8433085e1fd42b482cf05a208142e08157038220ea40dc8f90872206c3d9852728fe2b9a40dd5cd0fea443c42186fc8fcb09441ce80bd06561abc34980ff05f21f945c484390a4e575c937947f0a52) (ReplayFast.packedGroup 6 0x80c539865f075e4e1c580839916ea13e427184871a021a2a101c1bb02aa142c5c4852116020e5c17c865304a206ec0aa850b17120d1c5ba92bb08021c4c38b80bd02362afc94f8a1308ea2e6c32482032b7a16b2324d16d0f220a8223ac2070c9110065ba8b0105221da45cd83ed040e40b47de8401005e08721a3d59f0c2a4e1a0ddc50b17121cc45398251037614a42a78b7516b20e7423a41bb8e961cc4335834716ea2d643b18b9b07da1d2c39881ba8ec72d641a38b750a661cc453982510ed20e5423ac0bd16020be43b143478e6229cc5ac86530e96142c5c486d316020be41cb87f50f461e84402878f068e1da440383e9037729cc58087f50f4a1d943d187c50f020e5c5ac920b0a7602f423a81bb077206f41a09494900f1b4c248937c868f142c5c48491173649ec10383468cd72d64539920b073a19aa3a5c74b0e6229cc2858b890a9e1c6c5ac839d017a36b48f880c31e1e037c1638eed0ac63c42398c50b171225343988a130e96153c1c78b7509f2138c784474b8a162e245ac853b0872142c5c4959f16ea13e42718f1c8e632534398850b17122d6429d8c592b011cc62858b8916b2153c5ba871b0a521804101874b0c931b141f68649100e1f74398494d8a162e2458f854f0e3613e45ba84e316ea2c0487a839912992c7e5808b590a76142c5c48b1f2c3e2dd258fc4ad0236138c87a84f91db91d2e3a58b9a957f1e843ed84fc8e63138c87c45c7aaae2dd22e0d1751601142e285852d16b1142e5b88abf0b82284c5998b1f071a2cdc12c83ad0a960554398850b0fce21044c683ad04b2152c846810702d2263c83380310d521a5437e92670c4a2e542e383e3016e44941eb846108364e9a58fcb1f166e09641d6854b02aa1cc45c0850a963f0bd40af924d073a2ca22e0cb71157e18c42e09083106e42cc8ad8391163e2cdc12785ee963f2e7453983af210620dc8ad916507021c4c58f4b9da10620fc1c88631049a2d649038b838d0e55025b8cb71142618c45c18b3705fe2ccc1d68383166b05541ef4b3397422cd4aac8b3297072dc45098b8307322c025c1c38f049e1c0441b915b21660dcc34491e316b12dc65b8815529ae057c59b45c18b822e825b8cb7122a2450a5b8c98f131a18b45b84b81a1e61c025bdc24305dd2dc6a5e8b9496a315345ac4b47817e488c9524b3f832a380259ac3a716012cce8a58b58965b08f41774b29a53229ca58fc1550cbe1c7c294816d22862e2258ad13d22162022576c41b07f919263628648959b1be4aa7852494c312244104a5d815e1192406c56f0c5a20348de43798e6e0de24d5c5790aee17aa059c0b3050923e631486fe8c03095430048d9848207ea358c30504c60e22357ce1f0336360a341cdf11e8a066c75d46579bd2066c75746498c96441a300c65f21fd171e1d690670c76096432d91132b4e0f44a6045c3a566419a25dc093006112e6316913e891b1be4a9041cb89da138c5bc416f802600fc01e833281ef1584817401382de03dc009830b0a6e072a19dcdc503663a1a17ec7530a1e016408841cb890e1aec272862d24ce4a3c41f883d10821ff43e687db0fa61cd435888d9097612e441994f10b8e0cec87440f782de004c933883d0fa613b417e86bd0db616bc9bc8161107e1f143c084350396170c07b868d091a153cb2287251202196c49c85a707460fa41018475161d1236246816f0026499c41e87d309da0bf435e86db0b5e4de40b084350396170c14880f70d2a1a34300872516462e0c1d180bd2c8a0eb449c84c329ba37f2300c72516910bf6009816f24ce20fc3f0862d01ee0bf43248725158a180407f4649891a004c0b7926710821cd427681cb01ee1924294854f0aca2b5c23d89aa8c9303dc3469644891b004c0b79267106e456c41e830b2a6e123217ec01302de499c41e862d0b860c2c12882fd0c921236298868285fb170c1ce801302de499c0e585c301ee0c2c17e8155091a555c56b448d861605bc00992670b8618b412888410e6a20fc3f0878109da03dc30080ff0c6a195c29d929b14ba536c2b244758ca602f429d8474839712340b781cb11f21abc57241cb81ee0eb42e1829101ee05bc009868d2c8a438c833871709da072c21a85af0b7e2dc497385a7037e552499582148d5f058458c45c391f203dc0b785c30d5e05843928ae48d5f170c47c80f70e4a1aba2e1ca6101ee153c2e14a6191f205bc5308acd15da28c40b08a4095db004c933883722b654dc516816f02c228f2566c01302de499c41b915b107a03dc185868d159a54dc90f8682959b03dc0b78acd0e4a2bb2566c1610e4a2c8a530c0f72af2004c933883722b612345309537149d23e6009816f0b7e072a40cc22905a61e1c3b6873d0f77001c0f0472b8092463a17ec25105f91ac61ee85c50b051a0e27684890f9a12941ee84a724ce4e548fe883702661fbc8ad91ef244a036407a81110eaa1eec23e85bf14b917be0af92910d1214222b6c63d2ae1137607490ca891b1c9407b448b82c20e3c4e944358d72449a219c32d07eb073c133431f8c5a0b3a07bc01302de03dc0e5c4ed0c5a1bf441f883d0ffa1f343e9851f234e1b8c0ed8683069a589425340f7802618b40b785b30b5e0c7c34a868d086a072c21986350916258c4af8b870caa46942d284ed0dfa210439a856d08ee)) (q (ReplayFast.packedGroup 6 0x1fac59c872722d926766538ca30c361a9c8998b95133a2ebc1379126933b329c1238ca50d4e15dc2be8691133a05ec19881ff138609ac6444b958d4e186c8998247194a1824134940f05162674353861b2266091c34890d902f62b6a4cec17b17e526662e285791316261c4ee89009313306c1a08ca692e3186c35390928b8b17141b685790afa0a4410e820712e117162e285790aee2e4c31692bd157a15e42bb8b93048e1a9c348832f130b076c9984975848e186c35386090d22329c143832f228517162d782f90522091c34c86190c361a9c2bb86090af21a442e286f512ea3e441038b93130e18b495e8abd06624d840a594c5224257d450880ad2122118421391e092eb0db42bc857d043a25c61d98ca88b8b15e42be8291043a091c2bb8b95197a32946548233077a0efc6518c63194e035c09c85c512e226645cc899d0b6a487a4b8c5b30b7625c44ba921e8b8b2e542bb8579130a26245c98b9f0b8a487e1c7917a997b0a442bc8161243d091e8c783b924f6492c1238397197a32a2123c2470c220f0c30d918f07720b042bb8579245e29c453692838e4e16cc53b524b848e1a9c30d83b9211a15dc2bc8b2f120216cc924c5b116761c9c59c4cbda4f61a9c30d83b9211a18441e1918f058215e4925925119c60ee42bc86110786186c8c782c10d4e4234925927b24a232f414b8bdb040e4924304838f14224fd4145527b848e15dc2bc8af915fe16cc2d88b050e4e2c0a928c3972491492e12386110786186c8c783b9058215dc2bc922f14e229b439385b3243d492648082071491091e353861b0772423430883c3231e0b041238cb719f233246848295149228ec1b7834518ba487461a522f8aee15e45388a750b6229b290fcb9f160a081c53b51b7a36e34628d2d1a518e5481e9038417082a3492903d3031a75470620584091a7546de6988599195d469663185991909161e316858724cd468e20884171a1d464664994391955463e2bc857d275d46062bc857b07f545d61378273191545c62c08c9909462fc2881cbbf09462e927c8c8eb1316081c44d4cc38b0232625d0cf5d19092afe5d08cc293bb186c3538f908f8f1f1c54945eb950a0e3456942478dde15e42be8247043216bc308861b0d4e15dc2f285eb157e10ac1e183c50772423416091711e12122c88181db266227745cc448b942e122c4f151718aee15e4784838f15a62cbc524890122db582c59d47f796be1fdc9b751638aee15f45c4515198ca09ac6345143a286468a881c61b0c12440a8a1c391071e2a4a86cc6110c321a9c3048a93118a43644e1513f9132226ca48513b986a064c62e512d975631941368c5ea24f21f443d9490a2170a2c0fd5107981e2f340cd8c36a1ff317c633831318d143c621589aaa1d308dc89a50b98c12186c14390b919914386115822f191542e634886a7065e33846508cf9062609ac4e150ad8d321a4433c86f4a0eb15e42bd84cb07f941b664485811955414628a85569737149c5cd502d872246aa7c8d49122653d769f28c5e9e1333ac6344e1f8d4e05bc30d85770c1215f4348832f26c2236489080ad051532562bb8579192937a618b934e9b071a9c348833094bb18643048a5c973715f42bd8b9a9a670c5c64c4d018c8e19045384c95956e16c455e4bf5a322160a5d0cbf5094632fa5cec18508b92e562bc8b9497374ee48b84b95972a16fc2d88b9e972b15dc2bc94e717312e2611e81fa97033214a0d8c6496eb326c2c08d1096e31864304842108c52d666378bb9188e034409992fe96a30a2c5a0d361015a448259bcc951a4616046854b3382025072594c315062e3e4258fd10d1603109c2414abf885226aa539c0132b3a4922509c4270a05263e3149130929b13b485648ff8c76174ca5548f789da1b7a2bfd05b1c2e11ac82845418afe01b4029804f00e2150447b88f30922137c367850291e701b403884fa8f931b4c248878e8a83150429688ee8a8323bc2bf805309c210c43e4856508f6242c3f989150c9e150489888f30c5a23fcb108901100f1afcac747f380da01c439085028f9310c4029804f0fde1fb4897907323c61fcc408848511e6245436984de8aff23bc29484e1100e25342bf806d00a60144038898f106e210483987350ace159406c847b1216177c2d484fb12021f248b988f70a9e24524c7c6fd0c521c9c485494d80da01c44a68502931b193cad5494d91fe253402891b712021c843168529122a45548b9494d91fe14a4029805112161c8c48a894d12021b3437685aa929b18b48b985b115522132403c06d00e2140a3d1c65b0da254fa3d0c19b1eba11ac7b1479188d6367a345cf710b323d7a2eac5d52a89171e01f93ce87f310741fc932288031a2c2e384008f1f013c02984de8ec7249449180308e970bcc1a8849e880314f4294899713261002398c69d21c11a2e2e38b390a9a2c3a2e3c5c7075a171c324816d068d19ae2ae8f508c9314ec29b8b408b8f14ec58745c181f24ae2290c05328d5142e06f9633079111d61d383a9147106ee0dd8b370a162e244c7898d08ea0bdc920447583762cdc2858b89131e2634200c16d0b1d080e11793e28377080c41b907303762e842e081bb16a22e82101c98f131a499c38095b9172a0e34a9d8a12837706ec0aa850b1712080c2e3853316b1080e2858b8916b2) (q (ReplayFast.packedGroup 6 0x2ccc61047b7876a1dac8c78cab19261edc5cccbb9172b339c139941296a3343406a80d917721edc6374a7188062d421dad18f076926761e08c6e876b32ac1da8c21025629c40248035133a01fc063872d16a2038c0758b9496a315dc2bc8bd51a1926761da8c210c22186c1e1899d17ba2d4467d82c10352488c623499d83662d4467d43b5973233ec4ce83b5197d26765cc8cfb133a035c607499d9956088c5cc8cfb009200d461a899d18361cb24cec99d0dde345a61acb9919f632ac02480350aee15e460d872d080626741908d16983704cc607c3b718dd2f5620994011a1e1bcc1904b9999562e646558785078632fc1118bd51a1a036c16b8bf38aee15e433086631a2e1bbc2f24bd599560f0c65f8223009200d42bc90c51a2e26745f9872d01ae2f525f9c13317ab0f146374b99852a0f0c65f4a718446089c65f8a711a2d2d465a883b7172b2f740cd8c6e96a30edc637819323ee311a5a0c049044e1cb2538c5770af21bbca08499d8806468c2058989a0ea342a4c2c6a70d220cc4985497181e6476a40bc6d70fd715dc2bc94108f6f18643048b9c8c9b04cc088451f8196035c5ea434f8b6616c40dd42479312064c0ca8bca82df0d3c28f881702de0e5430d860907320e8c52487b7048e0b6c1434247869e0e540b788170a3e0e8c1cc8a490f6e15e44808a930aee25c412389e30fd6077c1a892490c9925c61cc8b2e902f0d3c1ca861b0d4e42323dbc6110c3615e4861930b058105be40b85790afa08741a7851f0f6e0cf419f8c15009e25c4538816f194d25c628f83a3069d1ede4b881db0c360d3c1ca90e30af215f440b821d048e147c65292510f6e26748b147b7902e15dc2bc861b069e0e54871851f0afa08741238ca524a229b453889850f6e4a0c91749858af2205c2be821d048e32947c88e1e92e3091c3538691065d205e1a78395048e184430d86a70af21a4440b82c121860cba475c26d26ed205e1a78395048e0b6c40b47eb93c615dc59782470afa07fc3f58a92902f184430d86a70d224ac4197916305811ede670833d196d19366468ca1067a1714644451f91d625c4569851f16060ba44e99163071e261228fc8eb12e215e457f8b41147619342bb8af90c5a0b2c12386a70d2216c43338817102a1edc8b3851f237a076c19785ea968323ac12386a70d220b6c4e9916312e20cbc2f589858aee2be412386a70d220cbc5cc48eb8af22bfc2bb8af9130a2c0c3938b050b6623ac5a049858af22bfc2bb8af90b6226145a0cb9519920d3c1ca86110c360b0465b8295147526162bc88eba1862d421a7c579069e2bfc2bb8af916821c9c58185b1130a0d3c5a0872711d223ac37693bf172a0ef41e390bb173f50ac6364b418aee0d3c2bc8b05168250445cacb9516a315dc57c82470c361a9c304869116a12e668d58a84972b23ac1238e1f27b12d062bc834f15fe15dc57c85b3130b26145a04b51850e0cbc4e9902d15092af62bc857d046e08624cccabd18cd262660881a7179d25d601e857d0af6026407d8030917f02349bb489b82be14c492647b985f2093caf645c58af215f42dac23b04310d3e2e289751136338c1238ccb13120d3c2da91b913b916d612385b51996262446089dc8b6b1a9c66585790d220cbc19890c316a10d3e12386a70d2216d460d834f0b820cc21a7c3bd19760d3c06680d317b24c445da434f848e332c1a785b518360ef465d822f0aee2adc3168a930f721e1cad182d28f73091c66583bd197608bc2e08bf9026a1e5c0b0835a8b6b0d3c1238ccb0d4e15dc2bc857d0d22011c1a0812f194e086410e82b90f72430c10f823b17b232ec1978cf9019a22fc55b8c950b6a48221a7c247199626242bc857d069e26646538219043a0ae43dc90c301022f6465d8c8f2846488460d81a718824f045da826d01164dda4ccc24719960c2c2bb857d0682306c4cc811f010204fc0fe940493330c2c1238ccb0aee15e42be857b01f250149ec81fd19f202142cc83fb19d1262602780511311226e44d85c50c22186c3048579173233345ca82db13320a1a5cac61b0d4e28a41c68b9514912e6630d86a7228649545cad13f22652d061238d09077a42e244dc9750b8a091c3538691065e226c0b7c57d0aee1a4412386a7065e2d040fd808511b2458c5cc85790d22091c353832f21860cc40b786110c3615ec4ee93611492448416182c1013217041fd8b951736064c1df91a49737305461a859918452e6634882470d4e0cbc5a091630af2430c198816f0c22186c1b68b9901f6448404c82c3076646c25ccc2470d4e1a4419885c1048e15e434886a7065e430c5ca8b4102be091c353816f071e2e6c5014b418d22091c353832f03b6186c304899d16820a2a5cacc3b181e0d0461e4b93a68a1a025a0c6a702de1a445a0499d8aee15e416582db05d229b453a922f0c5a34044ce489b8af2430c308861b0aee15f4037804d113607ec16d82c2957b4f34631499da9ee147a4bac5790b8a29c412386a70d2225d4665899d157a0cc49588b518b82262255ec579142215dc5c9857d03fe46ac55e499d8af2184430d860905b60a1c1458999a18656a24bac5790d4e495448089871316091c30d86090d220e3c1c68a11157a0b6c5a847eb83be32322e2c5c50af215f4148821d0aee26641038ca9077a2674597897503b6) (ReplayFast.packedGroup 6 0x19f633e91e688fb00342038aed18fa2d6423b94c5190a31ec067804508ae2eac019808b014e1d1c3a694a30f5a319c23e83c317012d662bb857b28a92bb6576800c96a334d42598c2c95db11dc20380cf15da0ede353898902f2186c8998527030653142bb857d0af64f4ca2a808516a207ec1db8beb174a2fe45f8827313ca057c4ea4b518c361a9c3488ccd21220f0419843b7806a01142bb857d03f60edc6208bb519de33e4647808f014e04dc11691a0876f1a4435383350c3644cc4da9423063230e40d683b719212bb630c861b0d4e15dc2be869102ee06140c0913319e2302492793090aee15f40ff8c9b063226d6543838f136929c613592f6933b19842f449898c3218242314975898e154a40ec57921c912c63168bf4895f4f0c40e84af0962308a40ecd1b096a30aa25dc14125b50b560278101097500360068bff0b820b5240bc6990d4a0ff6027805309b50b5661083fd001a2ffc16a87978c3218240c0846487fb00345ff818305ab0b5463743b5809a49f216bc427280d0b560068bff0326066c62380e917b90b4e07c912081e319e42f240e9809a25d2032c5790af62bb2006c00d01d2334c086822f045632fc4c28c92801b00340748cd3026a019461080f3076a04445a880f3008e34340748cd3026a00d42bc857b0e9e1d543ad873f080650042038d0b07fa12b408e83410b8a32aa032c00d1a1a03a46698135006a013c03282d70eaa1e5c1698bdd008a1cb43b582d519260c5ca208111188e03c400881e1097629c45dc44bb8afa15ec01d84ba85ab0034686879700ca03a41698bdd021a1a9c348833101d204344c28cbf008a334c09a80350aee15f419b93d903fe32ac68b826905a90b4e16b8755009e03a46698135102e324c01f8b33188e03d41698110902f0b5c3aa8817197e0034686879700ca013c0748cd3026a00d418b94410222311c002801116661cb401d876b177209b40f04817809e03a46698135021a261464983172882044462380f1166601d408f479781b6036465f83c718dd0b5e0068b5105ad1e2611b864d855644d216bc00d1a1a01940748cd3026a00d434c86110c121a4439f804b009201146858cab17ba0b5c042841d083e44d46878d170dea0aac36c8cbf0d02198c0dd42d7806a0034686806501d2334c09a873f0096460468540658806104c20389891a1d0036074864d001a311c07a80e919a6019409a80350af60ed408887550f121e5c6378817197e035c0cc8193032a344c6108bdd263247c407180c11a160a44012804b05ae047c87d873f0cc24efc8e0481781d204344c2800d188e03d46698135076a04443ab879b0eaa1dbc032857906b6205c55e8d17232219fc2df93e68f2f0f1c3cb47b784da1e1a3cbccbf0f6e324c0068c4701ea03a46698135076a04443ab879b0eaa1dbc0328797103a09ac673481d8aee15e44dd89bd25ee207465585c51a2d1e5e3db8796903b03a4669813528e51ede0068c4701ea03a46698135076a04443ab879b021a15dc4c28337197e32ac86a833d077e33ea3c3c08d01a602921dac0e905a6334a006c00d18de186430483b502f211921dac00d02ee31ba006c00d01962672006c0e919a6019400682d3862a339a032c5770af2087c119822f1a2e32fc33e84290bd100363db8cfb076a1d1c3c382d3077a03a408686a70d220ccc6498cd3026a32fc3cb800d177205fc688400d806a09b4052932510aa0034032872c8f2f186c304828685a703a408685770afa261465f879703fe0cdc134881d19560b4c148829724462f723cbc0e90c9b04346c143b581d2334c09a87970ea60d6c08884ed01e6343ca1d8c2081d3193407483b518de0ee467d87b7834226721dac7b7197e03a432683b5232e05dc6738bb904de034c052808b133b529c5ee47b781d20ed43a885770afa1edc5dc803b01264bd46498ce7063205dc6378133022203c40799121009e30823dbc3b5232e26743db8bdd01160294134916314e2324a3dbc99d0f6e0ed45ea8c93078231bc099932514e309cc673499d81a226723dbc30b278a2d620a6c2af244503a60a68c6f076a465c62380e917721edc1e08cbe8f6f034c3db9408829b311c099814c81d3311c5388b95197e03a40a6cce701ea0ed43a8811106160c649e28c9281d3053432680e900760ed43b581370256343c610842721ae464c655823f1926339c1359412972b193401d80f5076a1d441218b95022204dc0958d0f1842109c8c94b958afa15dc97a8b5999260c646734a7198de311c988819517b9193601a918f195601245a8864d197e088c5ca8c6f02662e64148829717ba4fd45ce8b95231e32ac3268cbf04460124538803517721edc5ac4b9d8c9a32fc8c78cab006a01245a88223172a31bc0998b99052e2f74148920a973334345f98a7124112e563268cbf076a2d448cb86190c122e545ce8bb8972b02a43dbc5770afa09a41369307192519361da876b231e32ac5a891970f6e2f743268bb9011602941349163172a324a326c57d0aee4bd464983b50ea2339c18c86190c1211740bf8185188e31bc07a864c8f6f0ed45a88751009a2f5464987b718de04cc5cc803b012244840788ce7063204425ccd18f19560ed43b58b5117aa2e646494bd5809a090c1da91970aee15f401f93c503f64bd4185826917724c94a04812b188e)))) (q (q (ReplayFast.packedGroup 6 0x19f62bc857b2911147e15780be81f310a433e40f1952a4c4428f40b9843e08c4116881c801b15dc2bc80f080170034a62800d16b2002c07c80b91a76089c8c78cb08e9b15dc2be93f325ea46a205cc0f90f5a089c006874d089202e45258563195d292e8c7800a903b186c2bb86090afa442c64547ad801a1d3422493f901710536070814c81f300342bb93b100160d343d68b4101f22efc05c800d0e9a112469280d9240e2e549e9881d18a2064ca268c2b0e8e1cf42e08c06903b00343a68449240e03e43d68bbf00160d345a08b950172349406c85770afa02140be8c070e5a465c054826903f632641398cea81f3002c006874d089202e42b180f901ae0f0c66040f98172002c006874d0892481c40e8b95157604ec07c80350e5a465c006874d0892207405c85631a5a04ec02086990d4a115c5de8a4b28de14545f0804d16662e7626d855281f302e42b1800b001a1d342249207103a2e5409d834d08ae03e45a08bbd173351d43964b41806a00dc0198b4117492e568c78800957700342bc90e5017200343a684491a62036409d92071a46012c3d68bc700661cb48cb93d300fe029ca37808901822fa23d6c00d08ae1d32005c00d0e9a002c05c844908ae50b207ccc0302fa3132005c0b90f5a00343a68449240e15dc9fc8abb27de03e466c800b2762346a005c23301720344019800d009613143a380330e5a1d442bb857d27a60214053882f001609a408881fb1a6503e605c800d0e9a11249fc80d100661a6434886f50f5a010435285790ac6335436c82331496207468c84c50e8e138c5ca93d317c201c40428b3301f2136c8db8b72903b20740064a4b817200343a6844901a215e48ca8a4b011a00cca324abb8172034401987ad001a1d342248577276205f48ca808d014e1d1c55d84c51a36158c68c4abb957608cca124b518aee15e45a889aa96e308c4114822f19424fec6704b51a15a17a25a0cbad27f62eca55dc233045a33549fd8c9685a7013c16949898442328a3a6c00d0e9a262254ac0d701a22ec2511c13b025a30aa4ddc193175126269ee80b89003012c0248cac8f6f2d4468e47ad82761db609c8cd889630364a1040f98af215f410c40e99a76200469140b9801a03a405c80f909611936a3884828963184430d85790afa4f4c0428b7127ea0f1c1df93c688fb08bc9a740f981d2003422494c508fa1a6430885770c1215f4348818503064f4c04283c7078a360c34086f503fa508c1db8cc9178e338467c8ca104de03e460643b78af2500c1db834f0b7e2ae205cc47d01d202e400684b117ca53142248be317922fa434c86110d4e182434883c7078a2f64198868117ae1bd418a93ec89631d344c4447d96b20032074c0b9001a15dc2bd8bcf28aa03a207cc61b0d4e15dc304869103b60c5c1998289096226ea074c74d190a11f462f822d006e013402085790afa31dc20a87ad298a31ec5118c650c9a036c074876d295a304407c9121012244b49d78c6325ee0c2c87640e981d230dc3a38c7d08ae1edc5d54a238f5a531463d8c77190a013402086990af215f42bd86910f12318c51180d51756024401880f918220f0c63386f50db20d0457e90e52349288e23e8c5f0f12318c0e480e10f5a531463d80e9190a31dc20a822d006e0134020857d0af6288c5d58091006203e46088131152a0d141a08c6d0772319a511cc63009230dc6428c77082a317c1168037011a288c989872c9447531463d813d0786319a3d6cc8518ee10545f78a23175603543d68abb026a04dc633953518f52aee23e8c5f0f12318c0e48049190a08b401b80410e5a465c55d944d186d2aee3c48c6301c2013404c8b3318222a541a2814d18d91eb663b8a23175603545f78c85082a11f462f822d006e013402086110c3618245c08681225a0a2443b87ad16663044095882e8f5b21dc5d58bef186e50243a3873d026e1eb2511c45718f91eb6a628c7a8c9b319c64286990d22138436c86f50c9911f6642847d18ce08cc3a68c77082a1a642bb857d0d22531463d86f5027a1b6432692f522c62eac13493b101aa31cc025882e8c9b18443048b810d0206ea23ecc850e9a31dc2bb857d047e4f149fd81fb06162fbca628c7b026e11f422b803504d2105430d860917560a2c06a932516821934631447d8c32493a1dbc57927d6500a05cc00d076e11f400693d3084215e4872857b0aee51543d68085298a02e44c486990c22182434883c50dea51f4308861b0aee15e42be83c7077e360c16281fd2846500c1a78ab91576288c23d8b0b8c8e189c87b49e9844609bc14b93768f5b34c42358d228b6f0d049a7447d8af24394639846b0f590ede006857908fa0edc8728c72876f00343a6800d16b226245cc86190d4a186c35385770af220746918c01076e06140bb80b70a463124674913312ea16dc480838f13d125d64f3838f161516de01a8415019e01142d885b7231a04ac09b8c231a3606bc4ba8d1e876f20746918b99082a033c1db4b998af2292e8728d1888fb003423e8a4b0f5926260c081831311292e5ac874d07d2184405c861b0af20efc67e8a4b157a46dc65782c905362932525ccfd1a6202e4308861b0aee18242bc868119820b1414c8a4b149a16c45274b959a52115ca378bbc95db06b41dd8bb68cfb15dc2bc867c8f5b31dc3a6c42127a5) (ReplayFast.packedGroup 6 0x8140f0828110da1adc8b2816d1233563c4324205807600fc48c820510bd2466140886d0a3a078442c48778c8618a49c8486d90da078443c486d850221b447386c320d2243443b87c312ad21de47382810d864e64493486d87220e3c45d8b551219207616290ef057d1ef602390fc8f6b077c99847b38a7226323b8c5b912c91d9e1378f7c8bdf144c30185ee8e0b06bc0d38e8a8bd337240d58d8a8b473c8c18c8f3a85fb3bb49758e8085030a0439182fc878318a42f442fd85fa23041e0895f00e600ec02080790a4e10e42d143c1878218c41c88705106e456ca9b892c8783078443d42fda35a0a0617e83c105011d7609c8e488b4750dc22d43c185fa0f0448688e7124e1c940dd807500e601e423d850309060ebc1cc85a28bd314cc3d945a3807a0104812902f0946395a1e0c72505fa0f04483816111c10f0617e83c1107a58622d0c48308b50f0627687d30b4216bc2df85a30dbe1f4c28f865f075e17a43ae88db0782233a3aec03f008205841a888fb2a52228a2f4c4ed0da625f429495c71196058447645a38b5e00fc02086bd2a56235a2d0c4ed234e1ad435e897d119614a4ae3451f8d7216e48d3450d8c7255aa1e0c7690da2570a17ec3c105f9112e316863110d50f0603a807916aa0e04294916502da055492a87250d2a140c94c807700ea0dac22583df1156255c43283c109da0e447f5444b807e0104312859525190f0646888ab06a2255a17ed16502da257c0aa899b16aa23a4460835105e61af4286882b11ed0a06474899b02c2244213fc52f0a72246210bc8a70a8622aa0f0c2db2a1d01562a3854d1235001e02480450ee23a846d0800700aa09fc6ad82810c6a18e486d82171d2a3b9417e8ead04da21dc43681e10b023b6c2258ece85fb0384ad742818c7a001a13fc055008a4fd46d042178476107c2d085e880ab3b0c0248ea1008a36841558ead00aa001c0248ea104d209ac74a863921b501560228da100923a841558ead0522000c02d93772622356a003c0451b4201247508771186630c4003807f01c2038c76d8055056a0ae415d8ecb0c4650fc8e88ee50d021da40f080ff074e265202ac0451b42001c0718edb01ba356c0708ead00fa01247508771042a086c9b581d30b46168474a82891dca1a0413681e110ed002604e80c4800f01146d080491d421dc4619827f042d001602a8009000e0014001805706320bf498e41e183c2198c7564217817e00a4013809b013a437c10b83fa84ff01146d080491d4230cc61894a9018107860248ea1008a36846188c330ee20f0433080491d4201146d082ab046e038417781e107863ae20f0c2811ab601146d082690006015c02d931f00923a843b88007186630c41e0826904fe3b0c74a831303c10f06155942f0b46523a1dac663082a4822154c351250900460788011055230440c28c2c8553004415480f10302061c63e42a9802203c4154817702fe31f2154c01101e21a94353810b00c60aa435286a7021600440c283b5034e31521dac18500c62f92154c247186d017e63d805f17dd018e01d857d0af60ed202fc4a300150046078800b07b2147c0698767002231941548183157d00463da87670b96019428f80c901e2031c00583d90aee15e407c881d00222af41e08c11179e31ec6428c63234a31cc1a284b318da2da41578f5d24464fec0c44011903a147c06480f100221e241e08bce802320743da80f90ece172c03280f100be018c030800b123e0f0463d8c63234a31cc1e584b307e21d743de80112879247e40e80f10782304240ec7b501f21d9c2e5806501e22af440e83c70d321a4437a8c670af231ec64291a50db22bf240ecabd078e26622e5c6990d4a172c26d47b58f6a147a3b3c51f0ece1ed606a80f118ee034c1e38cc08ecf031c213876709061c9c14747ad80160f642c0906d27960d046094767884e147c06980f1018e319433f84828e87002c1ec869f8c32182423045cb88364f822dbc41d07f5147e5d3851f018e06ac0da8ba923ee2e8a28fc51f174e172c5d1869f177a036c5d88789175e2e9407980f1175601841e089851766508c2db469f9786172c5d1804d0a3e031c308869f0c12529c06080c3002e1d0c21384830e4a549c2ab4743a206002a2e5cbc101e22eac0668bb102f22bb45d4451f81e22eac0c182a980160f64106c6190c121192078c0d1019608349ff8ba301e22e9ca5389ba81e3034410680f127fe03e45e380cb17461e245d7867d1776166428f804d16660aa228fc00b0aee15e401f89650b022eb2258c4b117510aa6068820d1752083406880f101962e8c9ff82a90963065c5db42a9855e47c2106c0f101b2031c10684b101220aa4626851f032e33f2154c00b07b21864304891e841b15f407880cb0af24c4410682a917b6172c16a81971799172e5ed819d179508360659311041a19f45ef800b01e203e45f4857d0aee4bd45e8858117a616641e18be317d21a642bb85790d221bd45eb86d91721083606593110cfa2f7c00580f101f22fa42be857725ea2f442c0803b018e15e4213820d17962af45e9859912d246245eb834115e50836213800b01964c4433e8bdf079603c407c8be90afa15dc97a8bd10b0200ec063804f028a46240438bd7046e2f4c2cc820d0f6a454a106c1c900c601843b387430ef20834a1c83510b95)) (q (ReplayFast.packedGroup 6 0x1c8c00b81e1007600fc020864510fe225c314847b10f61bf42d7883f0e961f844b786690efa0b2c39c887890ff217c314887f0b5e00640f0801b00ee1d2c3b88887842a546a43fc86d10f71bf4554883e90db006442f8723002e248c49386290dfa20f43e9886d2992232a436c5af0b7e1d2c48e4865807600fc1e1828490bf0064102807300f2264c496848308f6081431481e11132191c01d803f0082586441f87e10cd20b2c166887b0e7318f439c48458c42118239dc6292b6112860d081b31cf50d263638348802f006445c81e110fe08144608073002e01e405f8483114e11ec05e853b23da128470888ab0a9e22a2250c019078222e21c5c33f1f7d0066393803b007e1ffc0f080750032006c03b8845117621e41c8821506d6239c179838b12de077c08f8f728717078444b803d007e0104319838b0b2226042d786c7040e1cec7da84a11c79211610288450e4a2302422c725007600fc3ff8205108a21ea429c39d2bd92116102839103c2226403a8073003600fc03b8079042a23a41b583511f023ea40ef820723160e2c4c347718ee220e62df85b312f51fee2d788b28b2700fc020956b0b261894a6f474b807e0104a954739aa7a1182102c739040a1fec41c874b118d1fee102873903c222143dc8882840b1ce40f08041040a2214441885305f21b0c1cd95f12b76222a102c739040a18a401f80410e96231c42c839f257a18f444e878b002656748d688d705e25784473474b840a0e94b014739840a1754314864303c20a043fd8739110621fc3618391074e533239cc2050baa0a043fd82cd0c8600fc020874b0e7218e42c885af223d1d2e10285d505021fec32183910e9622723fdc2050c86078442988590e970e949cb4739840a481441b9073228222743be88d68bab00ec01f825927450c6e32a85d4842f0e3c4224205840a085c393831a871718cc1c5431b91ce1adc4659399115a234210bc8e1040b07840208217040a224c18d81bb0a3a450448388490502459c45c90832b7621d218dc1e1040a224c8a0884922ce499c436420583c21b0c1028727112e147444281e1112e01d401d803f008201dc3fd885305020dac43f908307220d4441e831b12a10e2e01f804124e108163938217071645044249167109e1cd401d8041040a22ec21c863508c213b445384772c6d081683882048717450442491670d8601048418727071656ec43c438b90961f4c13fc35111ed085e0f0803b007e09fc1c58727042e222c45589572282147442488f522ce1fec8418864842f1b0c0f09399110e1b0c92e83a52be20bcc10b438b84fe1b0c0f08893129e22e41d282f32be10a0600991ae84ff46b410286310e96004c36181e1007a00fcace90a905e2221447a83a52be10816009803d007600fc102851d2152217c3ff8906840b00ec01f81bb0ffe21e20f0c205235a0e2c140827f03c224640f0827f05021b0c42c427f87160a0431888db04fe1b0c46882810d86420c41b915b2b2e232a13fc63111b60e44467828104fe228c2b784e503be420c41e88370f1a1ce4470427f8c62236c14086430c620e449c8838b04fd236e1c58281115644c4453480f901e4444b0c48cf8e4e08122d0c60f08c10e2e039803b008201e41c586610a4e168224fc643074e4e5a1c5c8ad0f86078424f8281117221d4483838b05ea18c412783a12bd922ce356859291470814393886d92d61ab4286483ba16641cc29e883a901338c472f85631cc11ee636188fc8e731b0c179873909420c723a5c39b071e1ee2272d083219a425a24fd1ad040b0814140886d0e96127c46395b9106e41cc3d988ca893f1d2c24f8205050221b435b825f16aa2274841883f0ffa4afc5af88db0b7e15e432e88e1219e13923a5c49f0ade0814140886d0d6e14743a588b3114645940b68808916721b4140851d093e1adc0098b552b3a0bc44599365120d22ce43682810a3a23b4140886d093e147491b88f5115b00ec02084390a4e50d2404c8ab2732229a3a5d08307220d44179957e893f0814140886d0d6e01d40208077101220f43e9891f06d6127c46b88ad06a20e4418d86de893f247c404883721660814140886d093e1474af2889c89cb23449cc88ca893f247c404883720e60a04436803f008213942c985910d2a18cc24f895f1139127e404883d0fa60a0443686b70e961b7c1a8849e8e9708141c8807700ea247c1b58809107a0a0443686b700820c6c24fd255118d0c6e3c6835105e6127c18d84a319a11396404883d0fa60a0443686b70b5e1b6c2728809107a1f4c43682810d6e16bc36d84e10dba20dc839883f0fc21d2c102863100ea006c4598351118e236c467825f0756174436a88e10c8657a49b6852928b24422459c80910da0a0448f883720e61d2c44e88b30ba2257e45c83a7276d247e436803f00822d544af88d702c223ea404d07104091d2e102863122aa08143188281007e010489e874b21061bfc1c78809123e257e31c878a923f0a041029083074e2272404c8ad16aa23ea3a5c28110da44f41ca807300ee01d403c85972182081435b883d101216e43a5896b11ae196417181610582097c47d4809850221b435b95d110111d2e2b8803f008216bc2dc85910b2618cc00988e111720e443a54809907a1f4c41f8805050221b489e86b70dba202419e88ca840b) (q (ReplayFast.packedGroup 6 0x1b0c437958f070e27ea4cdc99314162734393849f140d266618081fa932f29843f149938e4628244c989db02c227324c9c99713f60eb43918a090e4a4a3450395ad107e1f844cc89f10a9e1da44c949998e4628243928a070a6e13a4ae389e6932f1c9450391ed13cd264e4f3940b1409261e06280c3004e01f410a459f8ad2167c38149819caa0c5c7c9497b86a21af436f4311872e4af2187c9b9071e2a2a186c30f061a0c4472a430f9c760c3c7c947c7884a0f9e1e783e6874b1f1c1cd83a5143525be12a8d0292d703d46f4474b81e6505237fc38d0e9517ee06c86df0db61bfc93545f98bf617e4af148e182da23824b2c5770d5a1aaa387c52f12a21c3438787e725a9257e31d94aa876b08c41da4957829651424a8c84f108214bc96944a7894e1b7c086834d0661253e2769554925b0b34a79492781da4ef41f28482924702dca88924e923f10dc1eb491d8dca23f248cc6390df6188c88d82650f3a00c2488c033006e00e401a8e391aa2115c71a490d8c5244e4ae5490781ce0bba47ec0fd29dd23ee01c803509da12aa47ac50b23ed23b68b3961891d3088c1a082d3862a4d3a00bc01705a5239e00b89dc8a43005c29048e1802e42aa46dc0172ba9235e00b93a891a3005cb15458f802e163a467c0172c45232e00b954c9193005c88048c7802e53b222cc01708b110fe00b843e9183005c89248bb802e52f245cc01722f122ce00b89ee915b005c9204387802e0e1a455c017277122a600b90ba914f005c9af48a3802e4dea44ec01725f9226600b92dc912f005c9564893802e475a448c01723e905c600b81709117005c8ec4887802e47821eac01707a9221600b91769107005c8c3487f802e44a243dc0172241179e00b85e690f3005c8644031802e00c2043c017010d17f637b95a48bef17dc2fe88030df921d600b842722d1142e070850a841714dc105486da2e2002a435c2ff14e51cc635487308e5700dc395486588522d42431c53524b1218600990c690bf03d4a0a485d85fe00ea002c2730009082611082088c030ebc30048598c6a4b22429c01315b520e60099260905b004c9b0433580260cd2198c01306611ace00986b2800f011c00347c98a9e1f223c1c6d10f05203631c882c8f231854b0b4585802616123b8c01725ea024c0bf962a8e97459c84e82f526b617dc1b94739a2e6453446e450d8daa54fa0f0c58d132d01563a589310ee21d2c029880d126211ec4cb831b131614ec02a8051009a14343c8855903c21ce47048ddb0dda166470c480d8e9624c4036804d00e2267c28184ed0ee21e440f08e128f23014c026804f0f223b4a3d0c1a103663a123c5c68d0d26136a3b8c04d009e3b6470781e180a607843d0474b8e9601543b888ef074210e4a42933902aa461443147718a721d2c02a87710ab214323b8c4910f0e42540aa93390ee11e1e1d383a111910786029804d009e1e1c23581e11da51e1e029804d009e3b640f0c1b3077e07823b8c539229621248b3877120e221823b8c539229621248b3864f211e21745a7880a8e97015421c816d29091ce6029804f09221cde36784da8dff04ec09c86de8dc712cca3b458380a6013c248949a80ab155c02a85828dc33b542358eda8ccf06840ce8da080ab0154026804f1c2e3b840cd81b31eda0efc81e45d59c22066c76d459380a601347b28dc908d63d7a2c1c55712c624c4296850d80a601342bf44d3ac324444ae5449d82024dfc911433380260cca225c143023e0494269935486cf1194231842101c6120a1a4c26f0f0d0cbe00b83668503474c06180c10906026c32c949284eb00cc5cc420580fe01f42f641e1a05637fc235903080f30344a26407785320a5c7dd40759bca376c14a8dfe80e718dc14582850c2e076c5c940418c5609341668274807b005c351917722c100ee009832e803713b42718b1a80330a1414581cf03f9005e00b801300320bc4ace4019807618b40f0801b0032220c12888530032006c01e838f10ca216200cc01902c2006a01fc6070c2e0a3200cc01b007a006401d862d03c2225c4738251072e57b41c7886510f1006e00d92670075006e14088c70032243435e81e1110a0814488803d069a01dc00d8215007618b42b7883f107a1ff440287d310425344480951b0b5e160c24e86e0807b47a400b403b850200ec00b88fb0026143201dc017040a078403a8073007a00ec00d803f008201dc03c85d5089649dc8c5950f042a235c19687ff05960e5c1a6836129a625aca8d864706922592225c5d5002e00fc020844b0b261e2c435838f0dfe235a2c9c0170026164c286886a8b27112c00b91ad071e17540f0801b00ee085437188150b26199c37fc7372365199e46b863311c1164e00b8013040a01d4039807700f2198432382cd0cce164c2d7918b12de546c3b846e3a2ce1bfa2eac0170026078428688908897005c01f80410c4a1e2c22542818502005a00cd1ad002f217c00b801903c201cc01d804100f21c8c241886d0e72224c0dd86530e9617544b5863908c213b42168439129e14b4244907923fa1f8c3f3882b0f9a210437184a7062a1c022eac041007600640f08893002e4cc40ef88750baa18f44838461071a0944216880c8e97006442f87390e4606ec0f0801b00ee16bc3a5896b110e20e239cc86d00e601e400c885f0906) (ReplayFast.packedGroup 6 0x20b408f40698d5a4292007c06901ca003c2b08081180a05f40cc8c4e801f0394034800f1a5e302c06c85631a7234fc20e814b02fa1a3c0c3940718b613ec5e286ed0de2132c6a28cdf00f2001c09c8bd10e8d0396034800f023a039469785631a721bc427f83b91866067468340e58abe158469386f109fe039208ec069023a337c2b08cd6823b04748ce811d00d234bc2b18d391a7e04343518331029a484c619414d99ee0c54099861f0c161d2c0ce819b03261d5c6838be718b61e6c0a6817f198e0a2c5e2826f2c82435208ec0690266003c37b86fb095a0ed469785631a72132c61980f319ee50543a7875b033a066c08e8d0717ce0d041d982b919690fbe0c98c5a876b157c2b08d27099603960cf8c26811b2a545394069811a01a464140818ac234aa007c00f00d314f45ee400f80d20394309808d0dee1a5c6418d2f1a42036402584071a7e02041e18cdf02720ed42d28d450466187436b868f098a1c442e687470f3e11ec1de8d07001e06740cb84ad186643d462d400f880e0fbc0078d15014e115c5e2468f806a00cc605818717891736203804b0e5e46343bc846b0b9a2f9c2cc942f1969187635086970a0655a427c43b58cf61bb439440819a5e331c0408cdf0de24862040cd21080e012c06c86a10d2e08bc09c808109be051428186d70dda35141da8c0b02fa061c62d827517890ed609c822f01b21bdc37d8035237e0ed41d182910766341a040c13901b208bc690840700961bdc34b861309f213ec36b86ed0e4e02040a585a51a8a302c3318035237e482457d82070522086c65a406981ca184c04686f70c161bec211842b00d21a0439484f50de220d48ce804b190634bc68a8d4519be331c06c803902720ed4148832987660f22034c0e50856108c042808d0dee1a841e18069216a1ca41de82e905c61d4c3d7868f0c164294351861d0df631e463a8c71190e31ac2348c7f12ea16042308c61030e0ca23d7c561034a33fa3a9c61d0c16320c683846103424fd45f34069811a03941e1868f0c1610ac21190a50806021430e86a3106a46740258c831a5e34546a280d900720f2c69f8cdf027208cc03487af08c2454c0c380b7193e0ca6198820081cb0234350869709aa46746418d2f0ac634e2046c0e50df21bdc50280e517ca25ac1948d391a7e05e40c1818518b6302c5e28ced01ea035404680a70e8e1d4ca0a83c519bd25ae4b5861d0c1611724b5c61d0c1606142304329829e5142072c0e5077e33dc6798ce502f206c462140e581ca0ca40bc860b0df21bec08080a102e503961948bf30d421a5c3c78be50dee1a8c30f86fb17fe0f1c5fa83bf078a0cc407287290dae25ac2ae8beb18a630fc5f684cb062a312c848846913692fae36b8c0117d606c45fe4c018362333a5f5c31510be04d43ab879b06b6087c0e3808692d7331c66f8c5b18160c54117885f026a5172072c6a317fe1a8434b878f17e60f1c5fa83c506620efc37b861f0c26182c37d87270d0230040729445043e090414391431806337c62d8c0b1a0e327c5f5896a98071be437d852f0a72300a600c6a306621bdc30f860b0df60a2c8a1853d1801300e4a48b4a98032f146638cdf18b6302c683826f062a04d43b94bff8b820ca25fac6f70d2e184c305868f17ea1a0439483c509ea1bd25fac6a10d2e10ac20f84d486530f1c6008bf5030a060c350869709b2137c5f986f70d46187c30586fb05160efc1e2833117fe450c394853d0dae341c6198bc5198e337c605833f065130065eb8177185e34fc0d58c5697ff1074393850297eb33cc0bc8cf7183a06ac6214bf38d421a5c0a0814f09b12fae19f833d186632d40a08aba97cb34bc29e8d2f17bb1be437b8a698a6229a25ebc60b23312f565ea8bd70462088c7d84bd797aa3e7c1138fca97ab0894119822f1f4d2f4e18a83191f052f461199546979708aca314bc9846e08523b9d52d06de1d5c3b983929783354c18a8d70977b35f46b285631af51cc6183873097773d4c6fe819b1d8d2ee636a84da975339bc776819b1b592e9e5d381ad032e06a46c54ba785fa06540c98d948e0b17a43828193033236822f4cba70e0a17a25d3cda51cce06d47794ba5836a3cb2343c3d711711816318824d0862194c3438605107e41c2343c68727152e8e84487b296f7039c5bd4b9990fe446a01ec6a700792e4e91290f32409085e1278216932326448a04b91839e07e209bc137027604f47144b69806a4ff25afc42926291c160ca870496b30204a704b3380560094133481f87da207c3ec90f8873f0e7c5994b5183aa08625a7c135027238725a0c2f505f22a124eec2f513b92cce4ed89e295db03840434adb8fda159a55dc0510476021a554d0af06552a7e0e881fe952b14bc29a8a9e94e72abc2958aa68ecf35d43b3826b04e635ba3b3c7671ad129861398a4b8b0221ba50dc07f010a0bba4d1c3a7075228621cfc39f1345282e1d1839d07522b4a504ca49074e28aa503c53b0a6e2d12502d19f233527ee73b819b1b6927c6042808109f527be813903f0b023e524f3cad305e62a4a4eec2f313890ade15b91d30c45276e1d489a4939b0ea450d49a393a60e5c4d7439f873e0e6c4d145bd871a16f24ddc53d0655266e7c68fe7062e393a4c9c3a10a7a057c891486f9326282c4e6899b141214744ed89931416)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14c429d8b489a671afc913917286c70d8c0434d318912477ca9b49518ace1cd44a84d2f8c5a21ba0f2c58103c934ae89d8c849a4f473ca214d03856641fa629c62922bd30fea808d271dc2066c70b4c038c52522c47c49fb835e36fa3cfcc031a550fc63cf83f08e0b198499945e98e0a17a44fd819f187d1f7e29687de987b0b344f14bcb80160f6499d820c963f198458f4ba7892242524b5cba7187a25ac6818d070cc6314a5a0cf1b032e40ca503d4972a091d76099875c8153034c054470582aa1c124f3c135179524b629e8a06904b2d044f345458a8a2092315c62b125920663148a96886f10dcae941f38bc607ca1b8c1f706e11e0e32987828c9b038c3264037806e206213ac0d104e917be29885ee91af1b5446b48b38df622ca464c63d1191230631088c09903341462c8197190134b67648f13035640f2695cde31b1e06a46d447bf8f7e54040d2819f1d911286acc84a11b1e06746dc4d2987520e845044d27833e068c6cf47bf8f7e3db2534c53d14d1173662584ff0b9934563308d149a3f074c0e782489a331bb4a2d4d178d1a562a68ac0e3160130862db84de983b308460e4d139daa3b942cc8ea09a230cfc19e8e9e9a1f1bb49654d0d827204b475c4d0b8c0e183c1604d079ee23ce43318f649a073b9c77a86631ddd036668180d901ae3f82681cf3901b63d92680c0d90196384267fcfd32046198c80c4cfd9ca6392c1898e3892bf1ba439441f383e6257a67dc6270c5621ba67bc999040133ce6ae8d5703563592631c0e3244511be237904498af10ac85146a38d46544a15bc2b7104525ae62b8c62906b20d44b594f91d5911be2378e0e987b30f4a844ced884e116a24dc51929c50f4e1e9849a99d30f3c24d4ce7a8920bf2672c18529e9091e123910699c718f41454cdf86c200ea667cccf1ce236bc0d98f0e999f337c6678d9a99bf06b40d38ec4984f0e3c48040e781ce309a66bc07100da1402667c1a91bf501de2ee808680eb01dc03a8ccf1fad334e0ce81a11b2523a607988e8842b4d4410a4cd19d1206cc6e34c5b9e6206a477346a38d46316a422c60f108910ee22d80290876496a343d3c90a361a1a34fccb1030e1a7a292d1cf0a4932c6304861908b926664cc8330910b32c47a745a1870622142d0854a933326641964ccf85363e8a623c6a70d4a311a665c8b90661331e39184f898c73a347b881ab1de92b8e60f8c6c8d0f05ac28c86870d5512d62bc8c8118ce31cc6088c63234a12d41a08ae28ea7011c3a94ba798ae2e9c61e4cc188460f3ca594c3d987a067c0c98f0098472c042304c1d983a308c7bc822d1f9532fe0a8836a997b02149a04afd95fa2bcc2dc8af68c7718ec9d34aed847a2bb203bc07700e932ee09c90e6996b08dc5a8428d8c12186c1464cb19e5e198c7a3460d8c1a49fa657c6072bb132b63b4865f2bf932ae12a92648987130c49c4215a7360852654cebd1be606cc8044ab3804e026c9e349bd871e26f2261c4c30ed10a0e7578fe7068a3ea213dc28304f52ac63308ab30b7e2ac2653c38d13c1328e0d181951e35168e2d18e271c520c4c7154c879946321c72883171f1d328e6438315062638da64fc38d0722275264ac5612041324e0d281a31bf53246314938111f1321e7c28e4706323fa263fc04b009201146ec4c79833a066c6fd475380961d4a63acc75032e064c7534c759dfe06747344c718a9e05ca637c6072c75283e2df8a0e8437087c10d8bd4983b308c60e4c6b8cc215e42f28b8098c300a4a864afd8b6216fc57e4c5b9c36067c6d14c5798ae064c0cc8ee498af39e40cf8f2098a706ac7424ba78cc62e9a627cba1225a21ba5d8c00b050a2ec465d8cc914c2322a625cdcb1d1a06cc7ac4c4998923fc476283411f7131266248eb3067a3a72624c33f068a3eaa5d4c33f068a3eb217ecba905f9311e085887a988706a47754ba7974e064c0cc8eda9827011c6094c3f834636223d0cd9b0f423b125d3cf1b033e39c217ec2fd174e36940d98e66987b39a40cc8eac9877064c0ce819f1e2930e675c81991cd530be3698769185d30d66cd86631b4530be87284de984f09142f64c23846208a41178c211f1530766108c1c813f027c0184c21843e4ecc5ea4c1d845608cc7bf4c1b84d621ba609c049008a3632607c051046e021a605cc0b1d1e0c6475745a38b460c5418b8f2498170c5418b8e90980b37ac0ce8d909807300477f81b31cd130060d681a71d4d2ffe2b085631fc52ff6307825d04aa0d4a5fac23309891d7609b875c97e739cc0ce8f1097db009c015817286af08941ab4aed809a2bb25d4cba7175206840ce8d8897d7071c2414be5873228ea5eec1f106ba0cb25e2c1c716012d3e00983630de929ce5398bc5169d25d64ba8dc2978b03540678d48969f358c0648dc294e7034406c80cb1a9925d63d08f5092d7066c0cf8de68c17013406e8086829b182c0a68d7e906b36e473d81b51e711ebe0978b4e858709848ee82c28bdb17b43d18086880f101c827477996a2430c19a475ba0ba158c83140a984da02a23a9c0451b311cbe1368a4a8d47068c0cd8ee48d1f068c0cd8e228c3b066c6ad461386c21ca2305c19b034238822e6c19d1b4513fe0cd81a11d99132e13780a4898b105ca0643b5a8ce048a0a6c19d1b0904768cb80030149039626881268103) (ReplayFast.packedGroup 6 0x101a4edcc6f13b637647a04b91997a32fa56dc285294a0a2a53ecb912232080214cc29915b50cfe7468b2685070cfc1418ebb06823eca12ad3b504a9292e61e8a48929314e42978948867f0a0c19f833d1d3122765d48d111d6d136e35484da8f8f408c7c990130ece292a14cc29505311d767d98fcd052e37c2346cf491bc23aba2eec4d700a62272264c5dd0f8d0a26346869309b1095612a875d051107a63ce803103d251b2237c4c9236911a6234846e88db29f4556446988d211b47044ed381c6432a763d28b197d1cae189872a9d8b157479a4e45918e08723aed29721d60afa09bc75d026e3912637c13b18dd10be5618a91155a10bc5414e879d0e2c4a75cc9b3138205844d84e5ba0163f9c36c90109c8b3d0409a81391c5d38ce03b906e9bab00d401c8e5a8bb713dc27a808680ef176c03b4bd397a638cc1898e4485330a646ea4e95848207e2533c5b90b7e299a6f0c55f0aba3d1a56dcfa11bc12a2e9f481ba8c5f10845f540198c7a006213bc1df0c5e09da16ec65904aa0b7474a481b90362b6a53eca8b02c229f275ac4e912f53ace2dc9619223a2062757d0190ac63d324cbc99723c93ab62b286db08ee16bcb214ea7859a300a74fc48f0a5625e274ec7d30bf50f9635685e107c93a5631e8e2705152e1e5328b87040e2bc23ebc5b90fad3a263608e889d23197401e4e8f8cba5512744c6c31d113a365c6816115e134ce2b88d328bbb178c8354213842617748374e898d6e2b9a743cb5d02c22b7a742c6b72b2523fe0fb88fe8faf57bc3eb862a9ceb16e4a64406987b201a2739c63d04f611824c8c5af132139c637883c89cd3443c42188f8930326047f74e679fea3b2c1a08fbc9cc30a6414d8fa49cbf084415f4e199dd606ac73f4b4f969e38647ab4c599c3a3bb40db8e66986331640c98c309caf41f454449e989da2d0a3bcc2390ef20daa045c08b13d1395601a927910bd126e084849a9ca73c1c80481a91d79374611f81f89b67020c6e84d5d9aba37fc76481a71e2535766ae8db30352367a728cc37035a2f3a727c4ed09c62a92725d12b168d0d5e18a833d06ad2fce5f98ef11ea606a47434dfd90a631846654db19b62392c76381a71bf9392e0d481ad1b39391e7238e3703523682724c22f26ed33de1208cf69c271a4434c86f49713034c1178744839f073c5c44dc59c263d4c7098ef1035a37126d8cdb11e2206cc7394e47835a38da3a2c26f0e8a0d2271ed2e110bd11f607a847c9c73217c9708348969f38645a74e379c023c540d38eca9c6b40e476e81a91e3937962128aba8677379419d4e2b9c2a065478e447d862a11f2713c451001e111a59fce27032e2cfa713cf15034236d270cce191c4d38a6171949e9c4f30ec73b81a51cdd388665794a09c3f183c30b86809c3b06ac0d88e809c33065c0c98eca97e74a1c5f94e139c263c440ca8dfc9c27065c0d08db09a9f1a3c6c341238246353c69eca050aaa34f26a7d3c9024518766b2861d1a9d383e7008ecb03363d5a6fdcec31e1a064c7a64de983e24e82668cd5319a255da6edcf1d1ed2064c76e4dd180f6120a637c131027a39f24edc139025a3ad2091c12313b651240c5412393b606349888122969f3bcc0d48e8a8247276c09185e894d719fc9dd49db824643d46c894a7187d1d6684d87590d3a2d3a3dfc26b0eb7374474a819b1e51048e091855088cf1084232440b94d606ea194c329081510f64e9839913c5048e09189da88174aa407f4329874e03fa0f7c3a113be0e4454741d98816410a0ebc75b1edd048e09185592975048e0b5945f02460f0c09181d70ab2575c39493bd26b9048e0b381d7024606442ac843d087e575c39481d90292184c08b41d98d524ccc9ae842916be45f403d8117007607340f7931b18de119a091cddb03ae02d40bd85592bae1ca434986a92136048c99d933316be0f941004123abae1ca434d869302ce0764041842902461bd41dc87be83b322b4aeb86a90e5210fc197935d03b2558c0a941d9957607641944de5833a06846ce4ddba122095c2ac843e97cb3da40ce8edc94132f9450443a593460e945424bf5827a2fd26ecc12f1d0d372e27684e314b1363e7b78e1903363b8a0ebc8ad13b6075c6c741e783ce00ea6c7c4392909075e23f84390df205ac2ac892d087a369c21f95d70cf2363c6b1836503ae1a4c1fa94b3286a05ec19a91431b9627341dc903c9b970ecc9cf4d2f8c6234ba04ac623012a0fd24edc5591b2127361d089cd0722276a6e3d0372062158c7aa436584ba0a721b1c36506c5370eaa1803a9b5f430c0e782bf04cd369e80d8f4b0abe40826d1d01b1e96158c80b4d919b4636442af856120a9368e7b38f6d0aba3d8a240c48108fe021a6cdc1cf047a0d4a6ccc2570061364682d856320c1363e21c86370df210fc05b82571add361627194769af737240d98e8a9ac719b46b14d758ac240f2077c48101dd35c66b882950532369a6b8cdad052e3bea6b7c4630cda188a6b4c00b07b202dc106428181c60a026b1c6730c4535760d681b31ce9027e5f68c610202027a6abc631049e0de26a9cd53033a066c6ff4d539d9206846cf4d519db606748194d4d81ae03446b74d49846208bc8024d4582965632676c42319d9348e0058411080a348a69fc527279134ee24491d49a73013c02682fc9693)) (q (ReplayFast.packedGroup 6 0x18e03185cb00f201ac16a85cb10ca1a9c076803b0aee15f497a874281db172c43280630dda01e4028822500a6348c00580390086013c0088c190e5a1d449ed808d80a6014402786a70aee15e44c283332846227c45888b70f5a2e6c6708cf90e96303203cc0630b9603b40a48063011a052c43285cb0d4e061c03c803b047a21d43a14225844a08cc1138ca4844b33841128cb680f3023403190ed0b96061c0be807901db03b416ac67f160101e62e58865157a305498580630dda46a460c80111796333430d86a722661b5c005803907b215dca008d2b0e7a1cfc3a3879900f21c9c39183bd183e05bc0f78c5b074e0d6203ccbb500f23102046c08d18fa21942e5898528461eec046818b00c61bb400583d9041a0b5455e91a9182a1c8c37983bd01da193416f922319a1023643285cb130a018c37687bb08a203b421394230d4e0ccc36b800b11ce062439183bd011a13dc607889124460e948dd93f715c61044684408d8b96219403186ed0f7611444c28bcb0d4e0ccca1187230a4e03b42bc857b2c4e27c40468555081e3274326822d1a851eee00583d91962002c1ec86190c12118443285cb130a508c353833300c61c8c1de816f0a4e02bc0bf81450f7613d444889a3262231b45ed819518891eee0b78a950aa23202057c0af02fe311a2e5c6a70b9621943dd83310076002c1ec85770afa35a452e811303f601bc43d47bb8b9615dc2be87bb1ad207fa3ddc0630dda172c3dd464d81e21b5c00580390af215ec69f85db0aaa589c66e8d231975172e031800b07b2186c35386090afa172c228828b10ca1bb4326803b06a61c9c999464d80c61bb430d86090b96114414584270aee15f40ff8bcb115e05f487685270e4619340b748af8e4e172c228886500c615f430d8609051615dc0ff94230a4e11dc27083c90e460e540b786f30aca2aa43f791fd15551bce29e816e81532f1c6068ca1196e02a413793212825172e00583d90d4e172c379869f06611bce2e5874300c61bcc45780b719dd22be00583d90d4e1a7c19a45cb8e8615dc2be85cb016e07fa2e5c8650f0e508c00583d910ca1a4403186ed183a182430886810dae15e429383c90e460e540b784b90b962aac4038ab88b97002c1ec940118ee00e45c08cbb0b9512e62bb8579115e12e445a48658de2018a3ddc61b0c120a1c00583d90aee33c46628d4119362dd460d478984d609bc5d645cb99aa32e43318ce080cb04cc09c8bf680c7018c70985cb00c63a6469280648b973a349ef406580ca018c74c406580ca052600583d9196101960318e130c361a9c0a491330f76219421482410076149c87687230b9605bc032864d182231ec61b90ff18e612cc72b464d848e14f43268c30881f103c3c488008f7705243c3c00b07b21a7a3b7cc250ac630aa0a4cc4f02910446206800b007203c49f79195139a03d408887550ea21dbc3c3822b284d1e1e3dd872c8293018c70986a706624f6402f8063029109d60cb919482931b5c00593ef232a27342518cd928824d344f340638f0e0524646827500c60632265cc5f17424544437406384ea1e1c265811300c6170412344cb8f0e2f849ed90ed0e46172c091427589961e1c5f0818727f60a34377857707862ec4397861b0d4e44cc8c783b90e4605bc2e08a230b963054032840504e9132e3c38be1030e4fec14686ef0aee0f0c5d8872f16e22edc2bc857d0616044c9d785c11446002c01c857d0af6172c60a8065080a1cb412391970ed60134018808909962eb45388bae97f7013c6444bf998fa31540c98c2c97970a3400585771d5d273664c8563192d1e1e4e6819117c231944e682d50b962f2c00583d907721c8c0b781230f0e2fea5e5c16d11ce34f4038872117951cbe0058577176a323c3978cf8939b0f0c63286ef02fe184430d86a70c120a2c6778335231e0ee4391908d058205bc5fc89cd18cd31960c58be1189f11440c44bb781e231940698baa84eb46a400583d90c22186c2bb8c4f058227345db827518892f8600583d919622f84692c00b07b21864304817f08c12f861e18be0989b5024a0b8c4c97c750b45d54be18c22186c353860906c2463c1dc8723278a44cc160816f050e3c244e68b9e979f2f3c5f0856317c533be00583d90c1215f411f835298ef03c463b80db18c932361b0951699130134123410b8216018c1234405880a002a633c00b07b22fea5fcc00b19de128c5fc4bdf9cf643841148c8c9447288c644476d98ce1db463d440f809601145ef440d801610342078d24980f301ca0c4eaf98be31a45d58a6119093a667098e8da15a4ccc4324c67827a04ec6334e7ba1c232e2644cc7b0262304260ac049008e305213dc2290446322204ac27b012939ae27c81229c13166449b403784da00da6f0c07100de26aa60ccc1918ce04bc6084c19825a04e460c4dd9a6a6026ca254d1ba3e603fa688c233044a08ac7bb403380662fd24f4c4e313d132f637c90d298eb25d43318c4a83fb32bc142860d222607f2004c0090c45316e62d81a9033a3ba262dce7d032e39aa621cc7518b639ea61ec0eb21952ea65d48c3d188639fa32bc6571e7513fe70184ff1eb131be2718ae686d7020c042836a987b06740cb8e6c97533d1475d81931e0916fe38d83c8880b10142078d1a86b30d642df8acb07422be2203c4150826) (q (ReplayFast.packedGroup 6 0x382202fc00502910036002800b1a6a128c6044005800a003402f806300e20a3a02fc005102e00340318de100a60144037861b0aee18242bc857d030a0f1c14581fb17621cbc3c48873266a4c02006c00500c601b40388503000a003402f872500cb01ac038848280bf001402f881700ca14542a8406597f60012006c00b07b21a7c304861100c600146f0800d0d02013c51180531a4600440288043001600e469281890e9a1cfc3aa83c301190036002805f00c60134027861b0d4e1ca4006871b211a01941e1810b02fa091a032c04f00c601342bb8c6b0ede066c5e7405f80c637840298051009e1a6435285770af21e3c66b84af128224d449b85b328524692006c81700c63784029804f0aee15e449d896d12fe0d3c074400580be1a6403280630c2200343c38004801b19fc0064065800a060c032800500be018c005803907b21a64352861b0aee18242be857b176e0a2c3a182d7015201e49fd835303fe436c3b6821f0616044c01880890cfa348c26a88010e5a51240579197014e12d42af8bbe80f3186c304828b0aee132c5d882d50e5e1e2403c886e8153019405440af801600e46a18cdd098a34da03cc00b2852157c6614065830e001603283c700090196002805f0d321a9430d86a70aee18243488065051602bc1998bb1066a1cbc3c4807902f22b341e294230a6226e2057c0a900cb0614002c06500be001405c86990c2206240578985146e0a3403187291c5203b43798078817303e43a1406580be00142bb857d25ea05fc03280af28461a9c34886a50d322b34473833500c60b8c1de8725074a10bc0b789491a0902be1e1800480cb15dc2be92f504f61a9c19a80630786508c1db8d43190a066462e400d946e1ca2002c00b0072186c2bb8609001a01941458bb70666132c5d8872f0f1221bc0028411017204ec2c08661175a2fc416c81330f0a04749f140058f12002c6508c0d178e4bcc114800502660f745b44065801a186c112800d015e1844304817f0222508c30d8609050e1a9c198806300160f64a0f83b7199233e4650806504d62152112d091066502be00686110c1202bc088c4510d0102be02f869900c618441dc871f0e510036031800d0e86018c006805f00c602bcb0393f080bf017c1e3805f022203e433e8d23081e018c202836f05ae061c0be876d077a10348b1826905b643a413a8225002220bc1908baa881b0444202836f0d4e00ec03182d70cfa1a64352852721da2e721b7c40500be044407c867d1a46103c0318d83130a19fc1de9423076e32146848065294e06845f442758c32186c2df411180be0f1c00583d900be239c202869f021709ec0858d250311042e6c183bd00c605fc08893830d4a1a9c085406599f232146708ca1181a3174078806504563952088c9852846002c1ec857702223c245cf836f04ea2e8454644058786017a13dc0630fd504468ca8c3680bf017c0c181108277018c2bb857910de0d3c5078a0c8223017c031800b07b2044416b869e8223017c0c38bb70c36182414588e700c6002c01c85770afa15ec13d87870cfa101409d876d0222198420681ff03f6436c1858113043e2004018872d0112465c0538bbf178e2fd45d9440d8c361824145800b00720f642bb8bb117be1cbc3c4886f22f6012c59b413b80be061c473817d04f61e1c33e8405176e186c304828b001600e42bb93fb172a132c5d88b710e5e1e24206866105b245ec3c2813b232e31441a48bbe881b19f45ca840502fa061c03187290e361714190c82f096109ee03185770af2179433c861b0c12061c145857d0aee236403185790bca16bc0be86a704f61db401d8bdf081a01241e48725072a05bc58a84b9120221c43fb896684f7018c2bc85770c12186c0c3828b0afa23640be8321083e2e5413d840d0b8b1704511427b8afa15dc46c85c504f510362068bb7001600e439691971e122f8c8ba8c4c8b7f005c8f880a28997186c304828700160f642bb84ca80bf017c2e585be8c9b04d472a45cb830a053c0318a130e850cce35385770afa0ccc0ff45bf8c9a182430885cb0d0211442df81888c9b018c02f811102a2284c3a1805f00c64e0c05745cb80be018c215928b1355017e29488e700be061430d8609051606fc35385770af215f41e2833103fe508c0548bb10e5e1d0c23b85690fde1fb48b390730b961c940b79173137a24022e5c5772b5902a6304806300160f6430c800d08c1017e03180a90222017c2dfc51528e1017e304861100be018c0548111189e1a02088c5bf0e5102a602f80630c22186c35385770c1215e42be811102fe1454692828b294e33bc19a8bb10e5e0ee4a3882c5102602a41db886d072221ba088c18908a2017c30d86a702220cd48488cee8223018c30881890772186c057934705824fd4326405f980e018c00583d90d4e003469285cb06624f64a11805f022233ac4e6826b157d172e03185770772003460386a70afa1d44185833511b209a478485cb0e962e7a3a8c0630af215dc1b583208c9b19345cf474b8ee609d461b464d9ca2065c0d08bcc8b974fbc5f7427b84f62624645433399de0cc2076cc6917b2068c67a40638666018c07680eb084e0d6639384828667018c07680eb06662d7c7094333878a018a16ac07919e903b60a48063030a1d0a03cc00b0aee350c5e18a611939) (ReplayFast.packedGroup 6 0x3f0419c8ff88b07160c28144cb8306132a02ac52700a91dde498877700da013402780710f0a13ec48b88630a6a138c471478580da014c03885f90a060c6c2c18921100e246a3bbc931124a1ca43bb84d30a5e245c2c1891a8eef203c36188cc88d7014402685991bba11ac7e1477380a601348298e1b08d6417a3b7c93b0f92254a3b6c053009e01b4038850309ae013429c94770eab13b427189408ea3138c49d438b8b7201440278207245a0e2c751474da47a1c0a3a5c645171d1d1629691e28aff124437c86cf12c911a6234857e8e8737040d1819f1b2d1cfea7e8c39033e064c781443390a610ca397c5611d891cae50c8a8315022c2c53f47118aa2210237fc4ed18dd0dce00988b904e90d8e31e825704f1079e01388b906c6079a127c24f071e39a41b9454d8d923a7a238c54d0c9e02f423846f399ce062a355c537214d0e162e0818e844702f4329929b04460a821aac38f1361006699c95bb084202dc99993bb101a006201ec8bd007a27041aa83bb152100f601e81bb0d562ab43928ac30c6244c454d403d8cc21ca41aa8a91070a22f4379865f007a55ba379ca270d562ab4298860515350dde1d58e9124050d563558aad02be0d54561854725a10d561bb838f13821aac55683850e4a06ec29886290de6289c1aa91488de7197c1d7960886ef1aac556837715861b843558aad11f220dc8ad90b30bdd1b8639281ba8d5722f41c38a910d5606ec39485272b821b8455246ab8e4a2b0c1d0853d0a4e0e1445e86f309222e9c3558a9b02aa55848bf91850cfe21244e0880d22ce499c55a46f3958622f45528863037e39aa370c3c115351aae05b927524de270454881550eed1a9e7ad8e0503363b3a352c1b103563aea34fc97518f21e8208ec11d01d91a6676681a71c0504f681a903b1f7e3f6c7fb8f972022036c09e826b0e5513367988de3032a3bfa112c4890d860bcc112428d851a133490946918a9e331a343c2ff19bd19f62d784e12c2119c6429817525550c0e1818330828305048dd45c389da32ea21bc6e11b4110162b18ffe81a315842af8ffa819303440648dc88777170c8ae80b70c7a19c412c930d11820eeca5c82e702d200c41f18461080a1a4c8658436880b0f8c31e892708c10eee8ae867105b652e405b8259261a101484083bb0312045c6d992c507c600c483f80b08ce30c1c0b292168c4716d49d786f48c371974872461983362e92308c4212b75144e17c853102be0d5486e88370f4a1bf43f385f50a250a3614690fa8c1304544cc45fd9e56374c0cd8e96861f0c3c1c8838d13b117e602791ca886310c469d447188e21f143d845cb818e030a2e2c6cf069d08962fc82248b7f20aca6445858a7a15f61d0857b871a20ec37f8837214115e6297881a8013499400441eb83d612322bbc6b725be4be48d345518fce1cd43ee93d70ace064c8b544d5a75a2602258c3010961096e12d8d98899705f42f444c5815248d407444b9871e122a1f7cc3307de320a25ad46129d108e611c94ea81db282c50440a9969e03b405441cf8752073a258c1eb007511be2378a76895f191c753448d8d9e224c16c446f9492058451d4005800a32f2225c00514f900260028008888f0014ab242dd800a0b72222c00508dd10be0028e72882300147134365800a0d9214ec0050539103e0028d62812b001404a409f800a027a206c0051add0ade00282b6880b00145cc43b5800a0ed2161c00505850fc600288fc8797001448e43b7800a24621d2c00508950dbe0028444850300141404353800a17f21a7c00509190cd6002953886670014867432b800a5362193c00529510c86002948e85b3001441c42d7800a0c9a16ac0052885019e0028066812f001404b428f800a19c2146c00526a90a2e0028446850f0014994427b800a208a07ec00501f909e6002862284eb0014355422384464f8a123d1110655089e1d19532844b565485e421f824e0494012807b0181085e32c90d084270684758420d9bd6375c1a08d94839f0e9c518416f823643d474541498c86200c47c413b9a9e3602070d07f000a038469341338266541c0d1819f1b3904ce4718f68825b1a8c41a8c750cc6324c6a8411d8e0e34a2088c2312419042e70c8199033e39b2054cb4f0152316461d8e6e81f3001414582db291d03c68bf8adc81db069462c40e981d203b40d881a503723692076c0e9167e3bcc0d68dc881d303a407689fb1dd903b60cc81a31b5903a659f8f568173055472340afac3a1612054c1991c39023617c94d4811314dc94040798d263302031c65d0425017e13c81ce80231be4343400d9566483a005c631042d00160088005029e018c509805e800b0034002801100160f643cb401781a61d12008c00500c6002c1ec85770af215f400b806f00a2014c6f08011234a32144b48f5d1ad207ea008c01700c601e400884ad19ad00460318de100a6348c027801100a2010c002800b007230b46598d1d1a8204b411383cb0b320fc43884017800a31f4078801700c6002c1ec84f9221a4a2c2568089010e109c6584089801600140448d41082200e42bc857d0252052c0a881451812336c61680f304661ef41a082191965022603190f0802f002c1ec8005041a34d42518c092782297400b8bf880f3205c0318de100a6014402780050af235046598d1d0f6e)))) (q (q (ReplayFast.packedGroup 6 0x167a2d9c1010061034e6a68f3901a635922d4c5630aba341a209c413082e412213dc6170c1e038c13d43b5828a0ed22d0c65111a90dce27c8d90803b00741b941e7803a079a00cc01d00310dde00e8376877700741dd425b803a096a246c01d091907ae00e81ea8b3300747354593803a38ca0f4c01d03d1132600e84c880ef007403b458f803a176a2c1c01d1bf9048e00e812289030074240409f803a027a2b5c01d29c9150e00e8cca802300740084541803a168229fc01d11c10ede00e83b68a3f007443a4513803a1dc2286c01d1019142600e88da8a03007446844db803a163a25bc01d119d123e00e88ca870f00741c34459803a232221fc01d08b110d600e843e882300744604405803a22ea1fec01d11710fb600e88ac87ab00744554397803a22a21c5c01d114d0d6600e88a2865f007444c432b803a225a18dc01d11250b3e00e889082e300740b841fb803a222a0f0c01d110d05be00e83d4827b007444140f7803a21fa068c01d0bcd00c600e8030810f00740434071803a0cba037c01d10d501b620882871b2101ae5ff8fde80d32ffc7f0405581a210147fe405380a640e42b1903280a7157c07b4051a06235d47aa404f9e721cbc799404d88f6167a021c6130791008e0d98e768043067c6df401f8c4e1c2a00ec06b003a01c41ac802300421c1c00f85588047007c3aa806d003a4cbc010804d009e14f40998edd1c2a0efc0d99038803f014c027801f09ae01b40388583003a01ac0388483004214f401187ef0fda44bc8399173008619542864043929620444904023803a008429e8053009e007c26b84e12c95007e01087070aae008c270801f037e14a4010801d08ee4d5c0aa816d0a8215ac3f787ed213a41cc963402380421c1c00f8053009e1e2c1c58023037e14a400e84770e72213c39a8568804741dc2ab401f803a01ac03884830a52008c01087070aae05b428a801d0cc20084035804d009e33441ca8b5f0e4e01bc00f8849109e459c39a9267009a013c6688df700a20ef41dc8bd500421c1c00e8477008615a42b281c10386363c20b83b3253207ec02a86d910a2173a02ac04f02de3ada011c0210e0e4d5c2ab402180d2015400e847700da01ac0298051009e01c4010899f16be24c424185a91316284c26b84ed0fbe04f4011406980d200863938020827b149c4b1406980aa0074035807100d2262c241806f80a6014433c85a880d301544cf8529003a11dc034866d0cf210d427689770aca1fbc8b391fd20e21c044b1887d06564ad448a838d118901a602a872880cb0e5c28940558e4a0082011c053128a23cc1f684e320950086032801c803f45cc8a58920803b01a400e848f003e078438d87230042256c49486290a520b3a010c7a31306014c026804f0a9e24a44a0847b07da40a476881b31c0d007e0dd872300a90076034848f0dae1ca438987a30a5201b4038813d0aa612b400e850307fa121400f897f0ede239435c82f70fd2242a00fd619107a1f4c276851f2b8e248200ec13d00da01c436b85030aa612b4035806f0dae1ca4389871b0a52014400f801d009a0e2c1fe848500420c6cb0c815518e220dc901927322b60bbc2848075111d008600f801d0042008c026804f0ec61dbc6a9894c827b01b403886d70e521c6c026804f0a9e140409e831b0ea236c218dc04d009e34e418d847b199d04f603686d700e21ca42a785012672149c38d960f00d601bc2f687a300a2013409e82bf078e01340278dc703ae368c0fd85b90ea20cea0fdcc2710e504f603686d700e21ca42a785012672149c38d960f00d601bc2f687170f46014c028801d00420bbc13380050c7207ec25b83c5063605dc0ba845b13320f6426d847b080e25fc4b68d1b0b6604f226dc051009e321c624872a896f0144026807503ae299c44a448f80d21c9402a446b8a4e155a21bc55726b215621c5c053009e1a7426d41e180d2015602a855682df014c028804d009e17f40cd85991bd901a60f087a3009a0144027806912420c6c2f4816f11de05b448d8531119a0e0444482071bba1864750416f809e013402985e90f4624840368051003e0074038836d02e61f2448b8537119a046c0b78d131db6158c09986ed0a010c6e3d1892100da01ac028804d00de01c41df83c70e461c9415f89290bda2494466838b111101a60f080690f46014c026853b0636382c708847b0e4a1dbc1f6897e86370134029804f086e066c0d98593077e470a034c52d03c2014c026831b28ee01a423d87de80d31fcc03680710a063464167831f1a621894034896c8637078418d8053009e138426b846b12761c843aa446b80a6013c27084d703c21e8c49b8eb30e46250218dc04d00a6013c21b84ad063611ec66386e3208d0c6e24784ad0f464e4c3f187db063625fc1f686c50ea212da18dc053009a1fcc6c241e18eee11ac0f0853f095a01b4029804d00e21dca0f0c46b0eee01b4038831b128a14b42fc84e10a060c7c69895c712ee0f640f0431b88d61ddc2a18053131e24ec3b6831b27321afc49b454388d61ddc2a1806d00a6014403885f90a06346436794af0f1e121484386c30d7e23723c2c3a122fd11ae3bb806d00a6013403884690a4e258c3b6853908d624cc3b9c4fb1b0911ae036805300a217e43678d190de21e3ca578773090a252c699846b11a6) (ReplayFast.packedGroup 6 0x3d0c121808681ab4c44064cd65019203540698c830c7a038215dc6cd0b5503566b282bb01aa3d942208f6c8577359406a8f650192034c0638c8305760f7499982ee8577359406480d319060b546b280d51eca113c7b640cf819e0aec9de80d28577172c06742b585760ad22e5c4511ed90ad615a8286868b3ca47a183131e990ace1a2833d1d16050c7a142a385460a1a122c245019202dc6b24245848a4c44069424585b6172a067c0cf01b217941598f6501aa359464182a705c601b41228c831a1e18e40704673819e03642f282b31eca03546b28c83054e0a2c7b645e59eca03546b293f5019f34047b280cf1b91156e2b185610cc64192034c0691e71145e43780a7140503ee0cf8d54812f03ec04b44499e2e3c3c3318efe87173acc51a42b79ae23be414d8da8847f0adc11f8af8856f0adc3928af4856f112415b84e12b8e2b6215bc23f15f21c8c57b8661056e28cc1d7851712fa1da43698af30bca2b842dc85370715145e11f851715f10ade11f8af9056e145e56c91ed15d6153c1e08ae0856f0adc224c53b15b10ade11f8af90e462bdc276829115b211ec05e905723e2385211fc23f15962b6415b8aeb2262263c69794b915e90ade11f8acb0e0e585211fc99307422bac56c917f0c9e2124005916710de4ce494c847714664514238417188ee20242b0855d1c5d05465a08f64825704ac3dd40d185fe456400986fb070644cc9a884db0c42034438e82748067173c33986790cfe19b45aa8725047e054417f830b0df6048c3de885300764e7c15b944926d6304c0b8855b140a112422880d3006505c63de939f0e4a054411f81230ce619b43e484db0a2e05c23e4c725047e15623dec35f06ba120225bc35f06ba021a13dc175007108fe39282ff047e44cc87187bd02a21bec5aa91bb0cda19e433983b9081e00ec9b5950b2986135c25b8556847f19fc11f83bf0f7a120412f823f06fe09ec1ae88530b824d64a3485e8847f1ef424092ab05fe4cac0ba8861047e0cc23e3ce611bba0a546f347bd86be0454429452b8a5614d480a415185fe1ef484d82ff0f7a0cc40a88a128f7b052c3938a128f77011c01a89708f6f53ac89547b5907a212c84247b38f9e1f34839883d210906c63308db282b305640db81b9036236223d8c269275911a60dc81b71b3d0fee1fd84688f5b40f40da8dfe83fb419c0fe47a59ae23bfa11cc07d04711e8e5948f8706323fb23d0cee11f8a0d04801479982da136a347c6cd218519d67328315200500e60be812280671a8c09994ff17ea00cc01c874280671a8c09980330c3919ae12c8ce28bcf179c545451f828217040c8413b9b021a3c6bf819f0275146e31a846088bb19ac0a5813d05d60bb41718727078e0ef4392867509f2052c28f852108ba18843cc85570a36547a3ccc051023a1cc4846445d8846052c28f845c8cd7052c0c3813d08460bac28f83c70e4a18d40be84610872155c2e085e880a7014c7a9866b1ead14ae532852b14b51e5e94983928f1f352c6ac819b1ac11e2e09a92088aa3210429586bb09d215422f7c38f0a62057c85f85ef0fce2104adc4789a17e20dc8ad85ee8f0f3a7442545ada8924b6c0c445a78b5a514c2d340d18a2203423bbcfbd1fb20a5c7004773832a3c32169c0f305a51d4605b87508827109499344098812104a13dc61f04f5116622c83ba8ee30a143e3435780920d5a008c01300211dbe6ec82be83d310fc0f443b781ee0eda1e5c6e907951db60b480308ec705b42ab47558ab217a21aac35507220e344e2435586aa29e23a8c63d01ee119c927470b82821c2a3a3ca29072226ba39cc3a707322a4a397c3990746184a2c5c89d0b151cae4d18a848e430ea41d18b048e170e0c18388de8d4b2f4c4cd43038b820c0c46f435386a63b0c78681a9201d0d4e3528f05036e39b2092c1b70372364a081c11f024a125408183528adb02dc14289230ada10840f04697855641fa301c6970d4213622c5cfbb113a3b241a08ff28aeb10ac55d4573812210ea287c41b0501079e2c786cf1a2e137c1f8849303ce0c6a283c1e3262e4d2a272c0f72a95005601a85750ae60052120c2410b1652721eed433051d0f6e8dd818884ef396471281a91c4507768078ebb036a37c20d5c5c103020bf20aece3702b305640d781ab1b2905666d681b51cdd043e9ae82d8814f12242828a690e161c8454e892f1256057c0ae81590c5a2c4c1dd89ed0722420c0ef87b509ca20fc41e883707ba0f6c3bd878d22b6141c3018277239a223405382310e8e1cf4287810f03b91c862828a69063d1c2e2828a692aa24892112c54704491b8e13281690a951b66298853b1611189e2008b228c27184c3138a4509da28f4362c53b2b8d189e31387251491189e30986b70c4e563c52046278c4e21248b3926720e2290c4d2867185d21432313c6130f6628f2309ca470c4e29143098a49093e28aa313c727148d184e51e8613148254dc3f388410e42586452246138e422914ac18a3f078228f2129c2532c3117f66d98d908ae3121c2b886c5103d0e2e274906484af095c74140ad80520094056838a8bf3004c95a81f72116091414245ed8b8206222f3cab10079178e330801880ab01547a08f3f0aba3d0a2edc0fd022d0ade07182b680170e8400541f58bc607d4a5545cf878a0efc338459f8a76)) (q (ReplayFast.packedGroup 6 0x3eec17b8fbc889f18c436987d716422952224c69d2add11162ab82be888716bc21f4441a6d24ad44c88612887f064c37a443bac362bc21fdcaaf071a0e4459383bb14050e16358912b0a960e0c30b8265060e235a07ec183030203f41c243dd8da625f497640fd8b82071c37686e9028e13d405086cf0306060426f845b17ae10ec9d883cb01fa10fa1c2cd4508b506d67ec8f151fea2e246bb4147828e06040c18ced09f500860da802086f7097c932434592f6088a19ec3f7177100e64ab8038866f333c3cf8663066e0cf46db81a918690cf60d981ad1cf10cde3cf8ccf0cc61a6422443278e861a9a085c10b1bf50b5637c955b012d064e1b082d481f733cc0c9819901f5064e6ad81931abd0bbe183803085ab1be41b486eb066a0f141dc86e70a4e176c0c8931119a1076620a841703b10b166d185150d190b0e589853316390afe07493110bda02a215ed3111a0632ba15dcc5715420f2215bc53b0a7a2b7a14dc17b0bd10a4e0a7857484bb5864914808884ab138c08d825c8447095401e84ed0526088c54742938d8a2a1a12ac03d09da058412a8a810d8a29ea12ac03d0447088c3928254844700f414988a5114229e435b87070e7213b4a63853d2c06484492985f7260a213459889030aee2a3c31286310f0210540e087871d5a088c3094293807a1adc1d0958f08da14f49088b310c6211dc99c8eb884ab2a4c0b08a8483f71e8c67e4097831a064424d809683cf07ec0f38725139d07ee0fd89c513a616144d8801307420a4c12a89cb138e1e1442588490f9a1f4c84e916724ce586443789cf0c6617dca8f815502d6059c1bd843f0d121a142ef894f13a10a4e4e98539138d07ee0fd89c904aa4d644e5425584aa273c4e9852f24ba1adc14d425593a6263c4e341fb93a607ec84f89ca83f709544e789d30a6a1b0442b885b09c6218c0fd87b324a61ed42b2834b0fb60f6427e819d0e1a48443c38d2f0b1a274212ac4d313a5084629b86bb09d21c44b0c41fb8a92213c39a884922ce212c3e685350dfa429c1a5862508ee0f6421c91fe83cf271c29d95c709da1c8c4e8415dac3220fc3f087c50c5214b423d938b05262e0a070c0e102ba35b41358d6682bb09cc1378f7a81c33e347e6826d1ae502c60c181750a45028624884bd0982079c10880a101622fb41df8723023a0572058c6a90d261b3c0fd83bf2119028618d821103ce130425f84bd0926124435484850d2613d427b83c70d9e138468c8727077e0cbc058821d0b4a2fac30386170c2a45bc0bc80a081631c9c058817702f22fac21d40b185761c8c1df872700e206fc5348beb01c2060c84d80b105a9084697681e789ea13dc04381e726220f1c12a83bf1cbd079e3549255098212fc25e84910d4213d41e38211056e09540138bed03cd084627a84f7078e021c15e8027042203041df82be857b124427b84bd0d9e25f453484f5078e55cc35481832136495426084950d42121403881bf09c20c6c12a80f7058a0a0419382c308c20af432c84c905ab0b541418cff01fd0b56187835522861b0c2bc42c5878e18e422a81ff0ece21bc28b8d19077e1dc44f783a706a9079e0f3818e856f13d427b80df010e130434986a90d42111425e849509220adc18d81e70422063c06f95f3075653aa15bc2810875095618d84bd077e0adc0bb817904a90ade13082c50c2a45ba12ac4f71a321a4c35486a1088a3a3c248869b077e495415b8255057e4ed45f690c3226e1d9c03c904110dd0ade4be8a6880d705a490b40698bf647ba027c04f00d2157c03542b5814e2ada159c5370a622d92158c1552a3d0ab63039104854b577c1b942a3856e1e9214dc72713a10a6627694b0851f033473e8dbb03663cf2143c425247109f65a18b0702c22b5212ecc290415091628f838484272c1450b907b1675083e06f94810a4908267558f3683cb10a4075808683c70a643ae41c988be1bca0d7c7c70eed03861fd80750b1628b2011c0b902ba008c6da40d58cbe4452067c1a1032e36a2066cc050336084a064c0c91b563c0c0d18ee8819303246dd81991bdd03260ca81af1e85031e86185d70ba212dc19b406180c219ca048c82d087d018612281e500c23cb40648c83012237240668f39046e241c15682a28123018479680c9018e320c04882b5017d018606a8dc9019a3ce433f81e31906033c06480d51b92033479c806104123ca40e48f71018e083c7ab829b01c2106c2108a1b1ebe3d6c1348506847b1e541ad420f81aa372406683bd1e71078e06a8dc9019a3ce40f1829b077a3d5a104c27d047a110c483828f0cee11346cd41e380c203546e480cd1e72032406381e503c609f459641e383ca018406a8dc9019a3ce406480cf1ee23ca410487750ed60acc7ad858103c650e41348b7b0689079606a8dc9019a19fc79c406181aa37240668f3905c60a947a1825d052203546e480cd1e72018406381e505623d5c19e820f0e821e4c1438b011ed10a1e06791171ee1079606a8dc9019a3ce464180c9054a097414880cf05663d6c0f2823d17fa0a1a0f2c0cf1ee23ca41a281e48567113406442a581aa372406683c31e71097606780c70d16097432c90ca84bb03546e480cd1e72165c067868b29860324641841b1ee2031c226828708a63d6c12e82a521623d5c97a8f290b0208fc070c33d0566) (q (ReplayFast.packedGroup 6 0x34441ab872d1eea00046b54051800a149c337867f0e4a18d41de83c701220254028809e812b0b8c0028527078e0ef4392811d0122527c2ab8a691c1d0246293844480a3155c007400585d60ba433d86350cfe58bc1e182e305da02fc1e380051b221174048819103160ef402887252876047483381650a262f240fd858b0e55001639285570c6a19fcb1787250e4e0f1c2cc866f07860ba417186f926ae0fb421c9561000a02540bd843303f6088a048c09113310aae99a838f00350a7e0d295dc852f0ad45574151853e054212dc25b140d09ce2d186570d5e0c5c605819b1b99096ea7f8315027508de1f6816d05ee136a0eac3152b6500d618a84eb006a170a0cbc9c3136226e436192a6814b13c429886fd2712210420a91ea80031dac8cb831304e600040524151994e00f20a1c23702021a740ea8bc916a20394922407d9d360a5c6ca405d96462c3c18f8b2a80b70f147fa40598ed21b4cac4404b84b6338a024c3a7074626ba01bd20b057d005e761900f033a3d32001c049130e001c10f800700920ae400b800311be0162001c0070b82012415c8291002e012c27086972622000c016802b004a040408280c1289601f4071821902a21b54027856300aa003c6b280371c9200743d840178096138402486972622001c02d921d0286486c9c28987005a00ac01282b9275e0304a2586d501c644240a89457009e158c2d48d651de6005c346404b80ba012434b9311000e000c02d804b130e0a440cb83f91fc635f415588eb1f350aae003804b00b6000c02493110d2e01744c38291032e0fe47f18d7d275a09a49bb41979fba35e49bb826904da4eb47cc405d80921a5c98880070096004c4c3829100ba3484146904c80bb001c001805b07f23f8c6be88812039016615583c88093012400380c5018600949bf4049809601247e0931100b20174a258029013602741e38d0b05824d4c30d948908c101760248f2d00b23ef402e8049262235ac148800300b647e47d2937704de3eda02ec1971df9016602482af1f4a4c446b5800700b23bf48fb807b23750166148805b117e09bc0248fb680af1b242f9403780ae016402e8d651e72471401b8f28840334bc37e418f953a1814557414fa10621ba0a3c53d0a622e2a05cc14f09f615bc1e38427083a108c2158403198e0efc0a383c5031e0804148921326221d4c49685591baa0cdc667879f04ee02e406d8d490f163c0a100c18f030a0efc9fa92131ab907be1298ae8831f0f141df84f9037e13841e38147198e10ac21384230e4e07bc293818e83df02142a98a0507ca15044229091133208043b3877103de145a2b7c17702f233b211ed325047915264eb838d136d0d661ac8ea08a7314a43cc8a04880f0c14203452d94ae29bc2b88a4e83df14f418785670a5a1fbc47681ee8a5f163c65f452d8a5e254203cd0e500f2137a292c62126cd148e78f83ba8a3f0e3c6ab450799ca4b1227ec1c5038e021a27bc64b0b3513d63d68ec8899b27842bd803c87ab0f5493744c9ab6e1c0225fc537229d091e1239618897b108c611449b831211440c54485a28614741aa44758722329a236d60d0181114e987867d152d113653191ed14a10d6614b8da085673c9c749819b1b9d0a7e1c8803c844311d43908a768263081cb2295850aa50346110813116f2034458d800b02622de43278b42844304c45bc80d11636113401e85bd15cd04c60988a5908a61b840688b1b073a094439d803d089a0e3c14f84850efd04c60688b1b253227dc83d8ae681a304c45aa844d14b218c457383a304422d941f6816d09b60d64068852905b22de435a9210844308845bc8e892b1d08860988531089a18c41d68b35255504c624d846d16f21c9401e839115ce06ec66383ad127e24f4923813114b245943e1815516ca0acc5c94131a10620fc3f087810ef60e44314824d0746191c16687f90efa0104315829f2a66402c75d8669044202ec09893d088db2b9c236849b877627da236c03d210620dc83994c6809b06ec314804c889b27dc23681bb0c521bf441f849b097a11345b6856f25324e848ae8a5903b62c6c2c383d92b762d944138b42889b49dc0fb844d050912f625e840516d912f605b9091274221140ed83d90b0d126e0dd86290dfa20fc3f082cb0e962d0a236c9f708da27dc174840516da02dc039446d893611b45b6449b8cf24ad2236c03324ce20dc839957509361c9423682b289372c6c52c85a10e4a2de2242d1670e0111b6242846d106d1216b0c926720e206ec5b6867113ed11b65bc9073298e2b9a204d21d2a5e486a0fed263267a07f2203c6a9060e247c01841d9880e07642049058819f13340678ee7099a033c0d68db888bf3d1473f8713036e3d32103c45f040e138c10385370d3a55bc36987130e2a40e41c192471dba06740d98f69273a385222fc6d3198d114e52c80bd1685113e1bd920b0711112603e82df2a61081e36886cb0da61a741d692730e4a11240f389f713e627d4103956f134d081e103859c88931b2c1d686d10da61a742248ae716e64954846838314b2211c0b6820707460acc3898fbc889318c41d686d10da61a74224838302aa05b45908b6088931c943698449089e28bc5728647059a16e488f444f8e4a11241d686d10da61a748468383108e05540b6844f14ae2d8c1d182070a62) (ReplayFast.packedGroup 6 0x286c4838695060e039c0f4413182ca05fc01883bb082218e41f18b59296e11841cb8590825b01f41d686e320ce0f1c080818b02ca0a441e181910e462f2400a83bb16b2286c08f850301ce546c9dd81d70a02162c57e410180fa0f1c1d68101057e05f4b1885fd2a2d040603e85c1075a0a441e38717019e545c22c8b58819f1bec2a582fd0c1e0c8203ec12d075a081c0e3807d0e3e00140bb81790f2101f61d6812d0522071c5a3870b20ce0054080807d042a48cc0428483066d01f600a80cf059a04b408083ad0522071c5a3870b22ba079c1e282a3074608340d3807c82030eb414881c7168e419c0bc810102da00642a9412d875a04b409882070e3e185c20483c8826304b437d83c9074a1a5490e8382825b04c417e80cf040e1c8c0b4816d02ca419c1e4812d0e2e0a4400a855300de235c1b59633043a4854241869f0cc6312c27f819d03420a546c6412d813e1da4391801507920dacb199215090604b2098c7230522081c5a3850b00de04c209fcfc71d4a06cc6ef41298dd20a32067c3ad019d03ae0ca81991bcd033e07581290942033c09ed21d079104a607582910252482c6214129889e030c34a807b020503ae14880eb01be2d1a075c0eb0e161e7a075c16902ca05e40bb9067006203ac09483d1083104a683382912982040610e807481d705e40bb816502d2419c01881010c5e03ac241841b123d040683386a902de0f3c846860f08c900e60ba803881ff0db424240d5848608e2010c1b700410336249833c818b0ec406a409f840e591204ac139040501ae31a840c802314540084019a0ce53041c283f7003101562a3914713f900660b2876c802b025403580550032027c06680af16ee056c0ab830b132a0db4581840b0416046c062825506c2305c086801501721eba066c06b00aa006404f815f2bfe2e2a04fc09500d6006402a8b0320f6285404f9267080a2e5a04fc05500d6006483d8a15106e42cc3fa929914e90256035805500322b041b6832900d6015400c95bf14ea0bd4afa9299142901ae00c853d074216144c985f701fe1b0c17c915726c617c4243880b02aa01ac5559357154501ae07f80190a7a0e842fb91570be2202c0aa86c305f24d8c243907b132601ac20289ff26ae27d2035c62d16d64d5c5be401981fe006402a87288033015400c8095028e027c5c5806b00aa0eec50a86312afa2d6a035c055028e027c5c5836116aa520c343810d26d601ac50a8631018a2ddc59a848e818b02243e8894680d7170417f921700d605f40f585550f41027e36183a722ae563c318862d13fe148c5be4095846e006202ed63d298d006602a8b39065214f4361958f24222c8c318862d13be2cac00c844111fe2bea02ac09502020314ac1812900aa13b437b8b23272a47f40df87ef0aca11dc587805d099255f42188d310c7218c408683d913be49dc05b8a8f03124b1442280f919c60c5404f83bd07860332094c0550a62189c080c16101fd0316324805501fe13b435e81611212241458c808902361f643ed87cb25b2459c3f888290382070c38090710aca53c4419897b17a21ea41c9405589da1b5c1b6805501fe031427c810105ee0fb42a94101840e0eb44be87692c8a40e41d1852d05e62892062c20706da015407f810112fa0eb40378237018a4a22080c3ad040e01bc276854f018a2aac4bd882b0776459c97240c585522a64abe83bb0c6226fa00ed1f70132007428540958e4606ea048c0c5130e00a42d3405588022d22028c6d30e3e197c15f920b007f00fc14f8df90342403a01fcf451b7a06e47a64025857e009404986d32bf61c8c38f86150c2e1da437b805105764a2c8868b01007e419c871908d0a5e1a5408383c907e2144c0489349028a015201fc72300a244345808095054a0afc01286d3007e024c3b4817318c204046104095857e05fc01240558d46096c2f34051857e009401f956709ba05fc6c8403f8126125409e40258e461b4c38f865f057e32bc1e182e7244600fc02a86a924e604a404a8791004a05f408f83311b66014204ac7230da60afc3b49343012a05f46c841298da61c7c32f8caf0786015435492730e460afc17392230c2a181c58084c1012a05f423140958662025202ac7690da61c7c657803f00520b9c30a860700aa16dc26f8145097a078202ac6d30e3e1da4094403f807e1c8c3b480550dee0afc369871f195e0b9c3598067027a04a6ab390cb21ca4b1201fc0550dee0afc369871f0e4632bc173803f0c2a2c043598067027a09d40e88091028a04a209ec6a9092249cc0b941298da61c7c61792c480ab1da415f86d30e3e197c3918caf07860b9c911803f0c2a181c2fc81ed0636015415d8091028a052c61790a50d2a49cc04ac25b0445024618d82e505ce078429091c70b66137a02ac31b05ce0f0c39186d3057e1da426c95670202432c872803107e6078431d813f0d2a49cc028c68d00aa088c18a880902e239742af8e2c800b081c567400185c60bb40618051000a00040be83bd078e0bf2028c5c1000300142938725077a0f1c22280510df619bc31a83bd20ce104413c8265000a0ba417583c310a6112c48882e317920bb45a385270cf619fc39283c702fe0594539851b00620f841f183cd027a31fc094855714d200040a28e0f04b6268c14b400180a61a3402a880903b2))))) (q (q (q (ReplayFast.packedGroup 6 0xf2406a881c836b11d41a8835483475124265419f89da159a0b8c62908f6167a026c04d003e058456b801f022313b4362401f800a007c59291ed1621007e00f804d8a6205c200fcb4b009a14ec23d895912aa18a41c6838f007a280415196192b8e20fc42084eb09de1f8439a8a970ad216bc0e192b502222dfc1ce8251017a007c3c18b84809b14ec23d86450c521c0c0268c030e9a20fc41b81c103861f848598a97082e067c3f28a00833f25644aa8269022246cc577417182be18a41ef416f82e205bc0434185a9f618740cf81a31a8d02762a7871305a9026e04e949901360852010c02105c504ce5f2903881bf04cc1558a0681b71adcaaf40a1878a02a202dc0591a5a02a40c181850a4e0d4c50283c71e2a09dc17b8fd91c72016a02ccd2d015201640da8183078e008c1a980df1c96163c05080fd0e46056c107827301b614c429e83fb164e10ec5ee8a02836b02a469683c5078e008c0c280df1c960d4c1ee8733036a14f429d8e8680b334b4054860309ae4bec02c80230306061406f850f061a0d4c1e28331078e07141ee8733036a14f48a183050b8e066202ccd2d0152060c14992fb0512171426b80a90a6214f41a983c52c220cc420f805907f50a4e69680a9030a060c26b86031e2a403c72c8d770046143c81983c5289e38f47fa40fd8d9e028426f40db9fb202a41e28ff5045e3c54011800301be40cc07e80db04ee193423e84151cce0a4c81f430d8712183c30b825f088d0c1610b80c285ef356c0d48d7685df01140018db4851b1a5414642ed893e27e20dccfd50cc640ea010c1b900410bae19d8bba804300846ca81a31d01008e0ac802285d30eac905428f8dca0a3c13a42e5940a1554171c2b51c1d0b760a0952f11bd027604e949885b312cc06842598776096495990e2859316bc0ec42af87720aba160c9a3150a0e8c51442bb825e34347a142b99ce20b1a154c92d0ab20aa415ac6671af50aa62ac892d1c1d0a6e37e883d0f9a12aa09cc68319a60aa209ac5c1053504be09c812f026a3a2c2e08e30855f37bc18a8d8683bb13d42348e1703663b82092c1dd024a3b0c0d98df885534e3c73f41b9804206940dc8d8a850310a414042a582c2079a151c6290e9623b440a429f82d2039a14ed6190faa251a14bc67d1031040e34482f10d0a129a021c661008500163308004804b198408140158cc20092000c00100290a568c18014809b19840264217842e0052063c0c7002900ce0198014851f19844af42878cc230f213cc2dd002909ce3308ed284ab19845f542499d5a0052121ce21002908e670f8014846f0d9400a40ef81de005210ec29d002908562078014841b120400a406b80d60052105c6611789081e3308b00840b19845ac42038cc2286a0fec66106cd01ce039801483f7198410241ed8cc20dc20f5d231002907a6434801483b3542c00a41d7ac6a00520e8c8590029073eaba801483770ccc00a41b78cc248520d3c66123cd06663ff80148327174400a41718bb200520b7c5d70029056e393801482af19e400a414d8cda00520a5c6590029051e32a8014828718dc00a41318c6a0052096c6330029045e3928014819f11fc00a40c58d02005204fc725000901be02481e680bf01bc02bc387018a1c9c02f80150e46015c0aa817902ea027c0fd870b26d6162c51d8c531461015e1c380c5038e0f1c39380150e461b8c83390810706152c385869505e21a74183861700ae01f446b86ed0b1e211c12481e9153d03161c383c90e4e017c00a87230dc6419c0679273070652dc5ac815502ca045c04f81fb026233ec08b811f0189033e1e4872700be005439186e30df61a54178869d01ce0eec5ac833500ae419ca5b86e30df601f41e5879d19f603142a58617019d03160aa949f013e1a94062874704e503168af81ce813f28a46298a2080df1c9c02f80150e461b8c83386fb0dce1bc4375819307860da41e2833500de0bc403e8123013e42040bf81fc813f015c00a407d8aae1772037c1930dd61bc4373906724e60e0c1978dd104f6155402b830d00f9010e002804280af14ac037809f14761d1c02b8a5a813f563c26986c3145d01be53284d314a9017e29e80050a76294a00cc307060a231c3984005818a0eb402f8207002a00141c3855300de005402f80c5000a1c8c1d68553089a0064314809f143a29342dc86fd22ce16fc516409f9d6647b452f4005875a1c8c103809f0e3e14fc3b4800502aa04b43b4844d2c3220f441b87d322b6050c759951514bd050e50e8e75290d04b6516838b147103161d686e316aa1c8c08080c48207162414340c5aade0eb4183869520ce44ac12f8b550702197c39180c50592051c08180e50286020c0964147aade197c12f83ad0592031465a86e301ce44ac0b683070d2a419c5aa83810e46154c06688c7098648ec096c3b72471040628580c081cf0c14177407d943e0f0450e405f80fa0f0c39183ad0522081c073801305b20bfcb23925f00de438c01d882d07a6286c674860f274e017a073c3ad00fa419c1488bc907860f1c391810101ce04b40b2949f07762d6450d94b7023e52d4a8d81470bce0a3c2d18273062a05320a3c5cd09fd04b61d6807d05220f1c84083830a962d641838617023e033a073c12d020201f41d686e320ce0f1c3918291026242041c1818916b2) (ReplayFast.packedGroup 6 0xeac02140638cc60b2c23b85a90ab63daa030ce892bd50096ac1811708f6009424c80610a22146423b84390e36331c39189e903921c6c46f83c71b62512c976931103fa009c2b98d0b08b61064042842512720862012c061022e11dc21c852724de018c0bb846308b60f1c23d923f290205d425d8cc7000a0f1438d8723276a009449c821b13d206e4397806f0cc604fc7e78ea905a63902037d01f20023b7c1698e6280c749bc87a80610e361c4c9378527022e001437c8cd123f24c4404b83c880c3575c23b869b2976149c030837302ee4cdc1df871e80c3331c29394bb092e1a6c349843f00c205dc6c840618872118c209845a805301840be805500860eac0f3802900c6281c6318c952031018e02183ab077201840be81e7200605b40aa8019013e065c1898f9d26d61e82014c04307720ef402a8f391e863a2c7a6834100523cb418993ad1e5101860b6809f00c214f42988a0280c3010c1dc81e702da027c01a8ec31fde0d0403084d51f6d01860f389c30f4e26e202fc0430772214a014c5c100aa010c1d58057005205b40aa83bd0cd6006404f81970b82015402183ab00ae00a4137920b030900a602183bd0cd60eac02a809f06da136c07d826f072600a43d587490691015e9fa8134806b015402183ab00ae4fd401a8e311b0e0654712817f1cc900d6021805707564fd402a83bd006a3ce40758f0102fe3f9201ac0430772015c02f83ab27ea015400c809f0df60db4031812f045e01bc9a884db0bd200d40308dc91de6011442f80f5011e0754326874f0eae1e5c3af879b04e2058c1ad86bd014900d611780d700f20bbc014803504d638ac77b8129251607e203cc0d7045e217c07a81d50eae1e5c3cd827106b61af496788c3155e0294326406f808601541dc805707564fd402f8063025e006404f836d02aa05b40378079032e09ac3ad936b00fa066c4748ddc80fb0d647508a210e8e286419c83432be101e67458dc911d203cc30c8797275a1efa037c05702fe010c02a83b907564fd4031943b1eda08bc06b9061006a011470b4063819205fc801405f80860eac9fa8055055e018c18a805f0191018e02a8e31032a389402fc17f0ce9015e02183b900aa0ef41d5818900ae127402f82af1782018c7218e4d01160c4c71f936b1c75018e18a83191f923e24045936b1f5d017e021805503120eac0b681550032027c014805f1442448c3a3405f831205b404f8631031e006495092cf109200f48b3961902b5015e02a818902da055402183bd0772006404f80570c3a20d412d826f032d015e02a818905d2010a02ac3bf00870154021816d013e0f142ab809f0dc601540b6906702ca020c021817902ea017c367814100fa520c0e383c701fa018c722939d00ae29a40d7405f8032027c2a985392079010e04180550032027c02f80430dc605b483383c904b21b9c90e86ef0de201bc03e85530a723d5c8078fd91f2a3b2c81c903f01ae08a420b827b1cb20c6409540438086056a02fc08300aa027c000906700be2d548719263293e099403c848d2b0a0b9202fc05f20ce015400c809f04b252dc0b6855714d2008401f8f571c023e5490e85c1287601140658ff51cb240e411580348107027c04187330001020e02a809f01aa03841e4921d01062d5490540e180aa23d406a8055013e0f2490e808281ab035402a90670dc605940bc81c5006203840e8850281c3419c37180550b9e071c0b6825902ee050400c809f01ca4e74a759255275a1a74070807d125a4cd4aed40e580aa05e40b68141013e155c0ee40d5813e1cca02fd1f900ab015438591650dc62c5c011809f086d01562a5862107060c1c35486e301ce459415f805500be06249fa82fd01ca115c1eb405f8a9617041bd82fc80ab06340c593f5035500a64dc89c300aa268200cc05f00320e5406a92ab07060c1c01480010792056cb19921b168e0bf2014c39500be035484092ab07060c1c00c809f005101be6e894b7079100a61ca806f05820e445d4811f243600a206ac0192416017c00c839501aa46ec90e83c904b2081400040d5813e0e5402f80838ec6008202fc019072a027c38585cf0dc60b0458b805f04b205b403783910aae049202fc019072a1b8c58b870b20ce027c1c1854b00460c1c30b805f108e235c2ac405f813e00642e782c1072a420403783910dc62c5c3858159078a0f1c0df828303c6017c51d8903044101e690e91bb005308141e440198f86006404f85568033006403c9165072a0f1c8fc8020803301e416f82db16aa495492183070d521a7434a839520ce45941e1800104be027c37d80d5051a46ec04187330dea00a4398945902d20064459899d055a1652014d16504be035492a84d1053e00a48b291bb01060b7c16d8b5524aa490c34a800104be1bec9d28407034e19741bb836f08aa091206ad0f525d101e610a925505e20e54833916516aa097c04f816d01aa056c03183c904b210246e886f125f614e4091817f0ece079c1d382ed14061534b0c4063a0ce459412f825122ba2d540e387b7275a4594833825f05ba056c92a869d0d2a018c11d86230172082c22480790a0d03561ca916504be027c06a82770e66052c2244277a0ce459412f8251a902207206ad06722ca2d5412f80d4842b027c3e1855681ab0f2406a963323ed083e8fc83c881ab)) (q (ReplayFast.packedGroup 6 0x1bec1c3855713ca015405e80290076537498880c30d2a1a740c4807b0bb500ee02a8df90bd2170401a402982aa06f408c8028805b00141d3858513b227541d98022805700141dd83b32c32009600280b7000207ac0cc926526d606bc2358074803b00140f3801d07520eec56483b3158a008ea8f8527017a482c6ff401f8b0a089400e83a90ca255b200ec1e70776184a00bc005000e048a008c0050ab100361b081f7256a07cc19685e1022a021c0f080b2800b045c011800d002200141d7871b002e17046d3868d08a206c41ed4017940e482c0854005803a1c5c00b8723004600340088005270e04e400f85270de5007e16281b125b50016294800d0022001400f804d11f220dc8ad809f09da48940aa8dc4803b005c0068011007d005e016801701ba47da00bc02d0e46001437b920b23ee529c32f807b004a57dc63095f30212005c369801c802f1c8c00f8023001a00442a980170e3e00ac0d2845e804b003400880252b3640247a385ad033a3af2016c00d00224c442f68ba8805713b480540238e46443466386d3001a004458f802312fa01441de80c3140e05148dd8d19110a33fc2b08ca31be5008e391910d198e003400884c70e362ea48fb8138801b008c38d80110e460f1401181c5000a00340158cc70aa600940168287010a10e429384cf00ce006c01d8ebb200e396c16c403b87321bfa016cdf3201232a40d692db1e0d0036006802b8e46008c2a7801f0a5206fc002804d272a027a006c1c7004647dc00883c7038a11b42a980251ca61c14139800c80470efc011876902824bbc1a3802c80470044092948106a5004601583bf0021005629b853b04f9004600a8011013a02bc015803b004605e40ee403b878e4bb4a259481075e25f4130869d014232b401d402b802a027439180af198e0044002802b06be024403c93110312482ca5391f923ee0ebc027807f0ed206dc3bc80630c020aac04c40918056027400a80af0e46331c0088005012217a406f83c30649024604880150226027439180af0022001406083af12fa0afc34d95f302fa47ea015c09d002a02bc39180110056024405280c1075e083c15f40c1a0fe030c90591f103f625aa052c1a3187d024600a809d015e1c8c6638011000a196c368876912fa0ef402b809101be07b4142402b802a027439180af198e00440028331065a1a744be802b0cb602440f680de8057005404e801106621aa439195d700550276ac18723000a0054026801f0db20272008c015000a14a40088723003e013404ec09d013f0444584409dac3220f43e987cd23da2b14276810309121af44bc402b800a013400d802b003d00b6391801f09da001400f804d0057495c48040118e3600542a78723015e1a4401280050056071c1e3802d055602643828255050e00342108db10e260042006c6f725da030432f82811272003204cd02f013e0292016d3390c220952015c54f002a02bc3918691004a001401583c9005a0aac17382db01861a7c3088a6a805b0bac8fc8bf2805700542a78723015e1a44002802b05560bac5f993110a2a0272015c0150a9e02bc37b80b7005632ac15e863d01f100ae17e83c30a2a0c940c840158056178c00a8005005a11ec391804d2c32007c5838551161101b629b85310a762cf200ac02b016e00ac31e80050c5200b423b847b0e4602641de83c7002a14a403683d908c210b437e804d106e4724584406d8c5201b43ea86fc813300b4391847b08ee18a401586f7195e0a14306842f0dfa0f6441e87cd00db007c002804d05322c22016c723003e001436b961910821cd402686d923dd00ae0158005005a560c187402d800a47b464f89b480570014049872302a213a404c806d271a00b4015810504220f54187406d800a024c391815109d2026408c86bb0a6e558c187916b00da1f640aa912f27a9026600280990e46054204cc0050126331c29b809906aa046c17d40998132001404981bf04a502666638bf305d6026436b810080db001466386f700da0afc38b81c90dae03241558bf3289206249fa828b054e4e141e440c985563712036ccc7000a1bdc38d83af07721c641aa80c90bd2049ca248b3300da0622064c6d702421cfc1a88222815305441a28354812715241c8838f1511019e8058ebf036637d2003ccc701921554003400f8042511c0744007819202e46638a052426001c6418c3307de066c5f394a7001d001e05c80a9077203246638a0524260aec1de80cb0e6602e4a7f8835045e281c2f486d70dca1ba437680670d460354003809302f605cc2c182590069001e50388350bd2001c0698185032209bc01c933f064d0356a7f8835045e281c2f4817f02fa034c0c2825b027609bc11e40cb81961ccc3768d1512d5032e905809900de05cc0848107051e1cca054d213017202a401091f723f20ae2064c0b9198e1be427c80c901960ed43aa40cb819242dc27c80b9198e12d437685591a2a02a41de896a819342dc0b580c1288e42dc27c80b9198e1bb449685590552081c35183bd106a341c33185d4818b057c3c48700814b3b5c87a92ef043e3c647b081951c19027e0ce81a903663d8478c94811c19025e3148b20811f07fc74a812d0189022e0988462810b1c140f2408392e60b0a03bc07d00ee08ec8618b5119bd01f637a868f1b8501e61dc802080df) (q (ReplayFast.packedGroup 6 0x79c1c78f0b201a06a4760405982ca0d84009909b0d520164b08875910f21cda02cc16521360bc41b0832d03b601bc006802909c2163c0fa805926621b142d880f280b321bc11f920100a101360b283610792071c0e28013009a016419682350b1e01da02cc16506c20f240e281c7009a004c314810d0302060c02c83d91bca5844270829a80b305941b0801308b6082c12a84292c2101360b283610026001c03b404b82ca0d8441683fd0062073466f403f813203acad880f0807300a4075400d82ca0194006803f005200e4293812b00960134052831f01f5012e0b280390a4e037494c8361105a00a419580ed0202012c18190fb023e06c4029404b8a4e4a6402c81792416012a01cc03902e101963148029077601941349299003a14ec09380eb062203c2032c0290776041404885e30166019494c80d6811314a400e403fa53212b4003862902ca022437e883f0fc220f400680f708ee00fc086829c81ef1f340b28361096220b405b863d01ee11841ec834a807f05941b0862900520cb484d81db2a8616bc99886650c8e00fa044d299095a18a401486fd107a1f6c00383bb01da04042718089022e402a014c1650a7a091c0148185875206120c5c3b90085061600c83a10c2505ee08083c882730244082929f0119011e9888138808b011c02281bc82e727ac1c78b10809702dc6308021077a012a089c0b70c7a095c0b88115022615b42b581f102ca08320b8c63d016e2f740c881c5038e0f1c04395230c1a119a01cc361096220b43a8800d0c7a02dc07b846507ce004c08a856d03c20c8c0f89091010e187c0e38275031a1b3c01c40db9bd20832002c00501b5020e002808280b7001402d4169800a0b920b2c0050e65058e00281ee82bb00142374159800a14e20a7c005087500e6002803881ff001407f414b800a12e20a4c00504250516002892c8283001419f40a7800a029a08ec005023903b600280ec827f0014743413b800a166209ac005149504be0028b86825b00140e54123800a048a095c00514d1049e00282b6824300141cf411b800a122a08cc0052285045e00285ea822300144b04109800a2572083c00513c504160028a848207001457f4101800a0eca07ec005163903ee0028b4481f3001455340f5800a2b7a079c00516ad03c60028a5281d7001458940e9800a2d72073c005167503960028b8c81c300142aa40dd800a155a06bc0051451034e0028ae88197001456940c9800a2c9a061c00512250306002890e8167001455740a9800a2992052c00516cd027e0028af0813b00145a64099800a2a72048c0051525023600289c2810b001450b407f800a26ba03dc00513d901d60028a0280cf00144fc4063800a2842028c005165d01360028b6e809300145a9403f800a29b2016c1cf0a7a01bc014802d161a00ec01f884880774534078402d805201bc29e802d1092453496f83a1007500b6014806f039e14f48b38049229a00b490281e68093213c39a884910961f4c29e8131007e1adc2768248807f00a4037909d225e00fc4f581e713c20124a9b8a0080930014a8f821d02aa092c046403fa2ce41c2016d14d03ce0e3c01d402b800a4142014c15b00524a6429e8247074e079a014c6430c5214f40378269001600a4b0c824709a620fc42083a70fc21cd41aa806f00260d845628453158d00a6321800b0a7a01bc01489010d7e21da014c0291092459c90240298c86002c29e806f229a57244dd9205107e1f143f086430a7a00aa011c023005201bc2c2853d210620dc83983910c62533c016803b958a2634568402d80de161429e9083106e41cc8b98901107e1f843e283910c62533c0ad890d0292190c015cac5158e05c423d8819034211cc2d783e926e900a6002806f004600a458985ef05ea147c1588b4c8053001401180290bde41ec17a851f02aa547c5784029800a14ec011908310821cd40378391005605c42b3815b005100ae002806f0046420c41e87d300561b140ad8b3b12f62b4a015c00500de008c841883f0c62210439a87fd072213842b1802b212e2cbc276957d0d562cec5938b1d02b61b3c356864508863242015c02b000a0f640379083107a1e341c884ed09462cec18e815b03b6077c3228c910ff62cba015c005061601bc412402989da2cea011d29900de008c29d830b003d008e00289d50b0a27b200fc01d00de001400e929913ba007c4f19143087a226c501951f02aa52fc1ba401f803a4a640f3801f0b0a4b0436183a7109621243e9916727322764b0c80052a3e059c2939299043a08dc18484350ab21c04100857f099a13b4054401f800a01bc00f929913d9007e2c2929913a90076002801d003e008c01483bb13d900a6002801d003e008c1dd838703ce280c2ab8049000a05741dd81e705e602f4015926d0a8a11dc1f4802d106e15343b089f900521cc4a6e803a805b001400083bb03ce0bcc933814f252a07a450886c7132d00ae8fe87c080470014076802321322c4a011c005076603b405e80230aae380490580c325da01ec2624023800a008a00fc005003a26bc51d82f3003e03b430983b3071a226c532900f0ab200ac887884328f646f4000850d14d900aeaff8374803f00141dd89ae803b161400f801d0c260eec1c389a8803b00142c2801f003a45344249167109e1d941d3802b005a) (ReplayFast.packedGroup 6 0x212c42787d30e6a1b6c20a85648027001c004815b002605b41118007001205b400c802d02010066003800902d605b420184910df2056c00081310a4e10e40899605003207141e280b1060605dc2818543065a01ac0668dae8033001c00083c9096e02d40774013a6ae0026003815b004a0964009800900ea01bc054824d01ca027c35e801920e220fc41e87810fa604ac04e801d0ca602f49b582a1025e0b248d34009804a004c2988009003b001c006825900aa01bc00080dd003a1d9c9fa8057006a40847a68df902fe1dca004c0070262009402183b904b2015403786fb00024dac013814703b200240ab81932a4a4dcc67b811502dd009e009802500860ee412c805500de009c06e802910a60bfc95b85c102fa537461f40298a620074838883d106e456ca9b848901ea03cc9578098803b00740464027800e0094021825900aa01bc000861704c60df41bf80dd29ba17a42e0805f0936023a012c0070026056c0139299020205040ae85310049009e0098027013e032483d8074804f001c0ad8531004e052c0624027800e056c07380c10186041c00286310dfa20f441b88410fa6456c39a80070a6254dc27680692729004e003815b004e01bc00983a1074e2c34ac88ac88027001c013853d02b600ac0098aef0d6e13b4967930524a618941244013800e14f4015802700de056c361805d22ae4c143d98631253200bc0094027800e14f40ad81850056009c42588490f9a1f4c8b3870124ce41c40988029005e28045bf8259080a2c942be8222805f001c361853d0056000428e8903166215dc47b88fb04fe0e4c0e181c108ee10542d782330f5208e439e81eb10cd00a6003815b15de08fc0f38b31080a11dc0144027830a531c013402ba3fa21243874029800e00040f580b704862b6c4224027800e056c3878aef1d0a28c200bc1870661004e5928a010f722bba006c18b10b9001e00984892c3220dc8ad8745004e00a407880130912586441b915b0e8a001c01485050056191c00b80130912586441b915b0e8a20f43e6883f0fc2001c314802902ca1ab4006866907ca48ac1ec834b09521294270855d07be41e40aa85ff005e1ad4367882101f20bcc069402f821a059437a83c500e202d40c4400d801a00a402440178b5e004c2449619106e456c3a2883f0fc200a400680170c5601ea00bc0130912586441b915b0e8a009c01480f0800f001c0098165004e005c080848f02aa025a00bc017000e004c0b28361004e00340148043079203b41028203010200e404b8cdf02aa2bb417e4017802605942988361004e003401483c700aa0c0c0768101012e47f40af877f020e04d43098c0105a1001e0098505004e00a405780e1009a17bc00381bf00aa058c0768101097e03f2003c1650026141403680e1015e0d844168027000e010c0184007800e05941b080af13b6005c36b83bd0202035417f94dc8027009c014804101da00bc0098027005203b400686290616046447c883f106e1f84859804b26de04d43a5803e8097009c006802900fe1cec0834013804e00a40768165001a012c046804d00260162025c0290096024483d81048097009c01480ed02ca004c02580cb04ba03f402cc0390b89012e0098027005203b40b2804b0b8a0bc4afa404b871e009c080802901da001c8058029049e138c17c80d2805f0034014802f019101060b280270052010c1de804b008201641c380a9013e02cc166825d1fa20cac052405980820594006802900ea0234026832b07d90106013800d00520c2c020807502da022426d4041870e012c47c883f0fc21e043bd8043077a015400c8165004e00a436b80a90212044404f82cd00820b44113877d0c5612bc797822d017607049e8404b8052012c1c3809f04ba0292026c00d0052079c12e80668097010c1dc81650d9e012c1c38027001a00a40b280a900ea191c1668391223e02cc2d7810e8097010c1de80550df60594013800d005204a41c380a900ea0b341c880b306560b5c1044049859a01ea015c09d014e0122013c029004e01bc006811911f220dc85980230271009e0b2836100de003401583c705be009c00380af00b2426c4cc81532a861784167403181c205a4af982be804f004c0b2836100560b8416f858f2c2216bc165806f001a00a488f863f0c82009c01885d30c12164a018c90100c641ec081402785c20b7c013801302ca0d842c7961100ee086408a804a805701bc00680292c3220fc3f0802b0062013407a807b20f603aa018c02702ca0d84009800d000e00c403e810d0b6a08ec025c5d3133100be014814f00e9009e0178027009500ae0379619107e1f84014802b009a03acb0c883f0fc200ac026800d005203d483d807a8073586441f87e1009a003401482f10072093c03d404d82ca0d8400982970d8900ae037804d001a00ac02cc10d00630034014829d00ce03f483d80d2805705941b080af000e20b4196909b0eb21aa41809543077e266412085d30bc204dc0a9808700b21494015803107fe0f5a015c16506c2005c05786d701560984051802b028a035202cc08701c6182c272404d82ca0d84009806f001a00a41e4804d06060194196909b0d3a0c0402c80070dea1d6446c85e109f90166014800d00de05941b083c9009a0c0c0328d0b038e07143b7805880cb060c0ba858b0196)))) (q (q (ReplayFast.packedGroup 5 0x85c06389428017001c004815b0029000e003800902b6000400183c925de02e40058353002a0aac71a400b800e000400183c900124bbca408125000e00240ad80b925de00541558e15207206cc76e4003801250c40018009078a001600280e323ee0afa002d3850041000e00383c50012014c3468001009e0014001812127ea0e3c1378083177900161e28009028a4e1415a4003800e0a441e280090d1a014c00c800b06be0d740ad80030806182c0a285ad0266139c27880d08007001c004815b000605cc0688533000a039c4f0908900c100161c781e707360212001c00700020f140278003071e0a92001c007078a0d340048001000a020c06c8003003a20ac3e991670f6a41c4083401d800e002436f86dd29e213cc11888f12411002e003815b02a203fc0054019800e00240ad830b08ea024c08c83551d6a1aec29a87d30f69002e5438091174626ca004c009070e001c005815b0446008c00380190016002424886f902b6000400e814d02ae026c111926f2bae033c0dd816b0a52047408083f504ce007c01280070002009c25082b304d609b4023878e804f001c000813c804b0f1468f84fc803b001c00580090922056c000926f0a4e10e4045811d020205dc1e48ec71b8d0066003826900160024248815b2bae14a400f8222801700240058013800e056c2938112801700249ab80070262002429384392c0a006429e816d02aa004c000802d030a040400e884b1092213c3e687d322ce1d94022800b0d6e240c47d88f71fae41c404a400b800e06140ad900d1bfe05cc05e864f135a002c309401d800e14f40ad92df00750066003815b00121244098838724de149c21c95d70226581429481490032210439a84ed003a001c294815b033e406c0df93831bed0076003801910821cd441e87d302b60524000814b000a23dc0cf8249069a06fc0bd4019800e056c38090710235004e003800902b6004c00c84f1070e00942dd801d1062201409f83eb09ed00960098009004a0e1c480801902c2040a012c00700121244937816702d6051c0dd8025032614240e981d8804b001c00486d5004e004c00c84f10922575c2948025028e06ec125926f02aa0e1c0ad86b31a5e0d3c178814b06f1009e00381470872149c37c815b0002044c28680b706c64eac0cc4025800e0e1c00080eb08f215943f7916720e2499c083850d00a1007635c85bb0db50066003815b002600241c380e701d214ec23c852709d615943f791670e0241c41c68085022600f2009c009070e001c00c801302b616140118b11030a184c8bf847908e221242fa963880331adc27880130a7a161401185c90e12) (ReplayFast.packedGroup 3 0x4ec29380e102b2096427c901d006a43b40be8dda800b001c004815b0009000e00480110005001609685850035000e00380090002010c001800507924bbc007811d00b605e4a4081dc801f001c14a4005800e00140218003028600240ad83c5270a01e40508b912c66488c00c8122800b001c0048001001e004c00283c88027001c0078043000600040e280da801f001c0218003001202bc0a18001015a056c00781132742004c20281eb016e09e40f8806d12de01cc08e801d1cce08fa007c0070012056c00080b9058e003c1e48015017d0076003814300120f1403c80a1024600dc00cc17f24d10056003814303ae)) (q (ReplayFast.packedGroup 2 0xefc0ad80090276000412c800d05fe00cc02f801702fa4d4495b823911b209042724005800e000c1df815b001204ec293806d001e001c0ad822300060efc004813b0a4e13e41dc800501c2040480e8fff253206d2007c0070012056c037825902b2003c0968e4f266a532c6e5400f800e000c1df815b0012) (q (ReplayFast.packedGroup 1 0x1c00183bf02b6002409d8527000e000c004815b077e00041dc8005105a13e4057810101c24a6406f95f31bb60aac0854001800e000c1dc8005105a) (ReplayFast.packedGroup 0 0x10016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32535 : (runProg 6 (evenMask 217) (s32535,get4 s32535 0) p32535).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4531 := (m.poolC true [38, 49] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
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
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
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
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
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
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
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
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h42 h48 h62 h64 h78 h91 h94 h96 h102 h103 h106 h112 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u62 (R u48 (R u42 Z2360 42) 48) 62)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u57 (R u42 Z2952 42) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s32535 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3786,Z7725,(R u1 Z4 1)⟩,⟨Z916,Z5169,Z916,Z916⟩,⟨(R Z1817 u103 103),Z6142,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2732 53),Z7006,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z171 68),Z4192,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1118,(R Z5323 u91 91),Z1118,Z1118⟩,⟨(R u102 Z2072 102),Z6338,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2908,Z7193,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z424 65),Z4401,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1270 121),(R Z5503 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2293 u112 112),Z6581,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),Z7340,(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u78 Z689 78),Z4698,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1495 u94 94),Z5827,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2576,Z6886,Z2576,Z2576⟩,⟨Z3540,(R Z7512 u94 94),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3837,(R (R Z7763 u46 46) u94 94),(R u65 Z26 65)⟩,⟨(R u4 Z973 4),Z5200,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1857 68),Z6202,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2751 117),Z7044,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4257,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1155,Z5385,Z1155,Z1155⟩,⟨(R u42 Z2145 42),Z6394,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u121 Z2940 121),Z7224,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4536 u103 103),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1317,Z5561,Z1317,Z1317⟩,⟨Z2345,Z6644,Z2345,Z2345⟩,⟨(R u128 Z3295 128),Z7395,(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩,⟨⟨(R u15 Z713 15),Z5057,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u15 Z1569 15),Z5870,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2649,Z6914,Z2649,Z2649⟩,⟨Z3593,(R Z7568 u94 94),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3878,(R Z7812 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1012 68),Z5227,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u102 Z1952 102),(R Z6254 u94 94),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u53 Z2807 53),Z7113,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4310,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1177,Z5414,Z1177,Z1177⟩,⟨Z2219,Z6470,Z2219,Z2219⟩,⟨(R u57 Z3011 57),(R (R Z7253 u46 46) u94 94),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4612,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1349,(R Z5721 u103 103),Z1349,Z1349⟩,⟨Z2413,(R Z6694 u46 46),Z2413,Z2413⟩,⟨Z3357,Z7439,Z3357,Z3357⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z5085,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u96 Z1649 96),(R Z6014 u46 46),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2678,Z6938,Z2678,Z2678⟩,⟨Z3682,Z7615,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4136,(R Z7843 u46 46),(R u4 Z153 4)⟩,⟨(R u117 Z1065 117),Z5288,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u102 Z1973 102),Z6296,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2859,Z7164,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z366 68),(R Z4354 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 Z1216 96),(R Z5475 u91 91),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2242,Z6526,Z2242,Z2242⟩,⟨(R Z3076 u58 58),(R Z7287 u46 46),(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩,⟨⟨Z618,Z4647,Z618,Z618⟩,⟨(R u96 Z1433 96),Z5791,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u48 Z2463 48),Z6784,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3460,Z7474,Z3460,Z3460⟩⟩,⟨⟨Z885,Z5112,Z885,Z885⟩,⟨(R u102 Z1739 102),Z6078,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2706,(R Z6972 u94 94),Z2706,Z2706⟩,⟨Z3735,Z7675,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3799,(R Z7735 u94 94),(R u1 Z11 1)⟩,⟨Z938,Z5180,Z938,Z938⟩,⟨(R u4 Z1827 4),(R Z6154 u46 46),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2738 117),(R Z7018 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z175,(R Z4212 u103 103),Z175,Z175⟩,⟨Z1125,Z5331,Z1125,Z1125⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6350,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u57 Z2928 57),(R Z7198 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4407,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1282 u91 91),(R Z5534 u103 103),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6594,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7357 u94 94),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4707,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1499,Z5832,Z1499,Z1499⟩,⟨Z2598,Z6901,Z2598,Z2598⟩,⟨Z3548,Z7519,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3858,Z7776,(R u65 Z30 65)⟩,⟨(R u4 Z982 4),Z5207,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1863 68),Z6213,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u62 (R u53 Z2755 53) 62),Z7071,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z4278,(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨Z1160,Z5392,Z1160,Z1160⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),Z6414,(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,⟨(R u121 Z2944 121),Z7233,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z546,(R Z4544 u103 103),Z546,Z546⟩,⟨Z1330,Z5572,Z1330,Z1330⟩,⟨Z2401,(R Z6658 u46 46),Z2401,Z2401⟩,⟨(R u128 (R (R Z3311 u112 112) u126 126) 128),Z7408,(R u128 (R (R Z3311 u112 112) u126 126) 128),(R u128 (R (R Z3311 u112 112) u126 126) 128)⟩⟩,⟨⟨(R u15 Z717 15),Z5065,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u15 Z1573 15),Z5966,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2662,Z6920,Z2662,Z2662⟩,⟨Z3601,(R Z7578 u94 94),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3882,Z7821,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1018,Z5234,Z1018,Z1018⟩,⟨(R u102 Z1961 102),Z6266,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u53 Z2817 53),Z7123,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4316 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1181,(R Z5423 u91 91),Z1181,Z1181⟩,⟨Z2223,Z6486,Z2223,Z2223⟩,⟨(R u57 Z3015 57),(R Z7261 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4627,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1363,(R Z5728 u103 103),Z1363,Z1363⟩,⟨Z2418,Z6716,Z2418,Z2418⟩,⟨Z3376,(R Z7448 u94 94),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z814 1),(R Z5093 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z6030,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2689,Z6943,Z2689,Z2689⟩,⟨Z3691,Z7640,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4160,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1076,Z5299,Z1076,Z1076⟩,⟨Z1982,(R Z6310 u94 94),Z1982,Z1982⟩,⟨(R Z2883 u64 64),Z7176,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4366 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1223 96),(R Z5480 u91 91),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u48 Z2248 48),(R Z6542 u94 94),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u128 Z3090 128),Z7296,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R u78 Z633 78),Z4676,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u96 Z1439 96),Z5802,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),Z6803,(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,⟨Z3488,Z7480,Z3488,Z3488⟩⟩,⟨⟨Z894,(R Z5143 u103 103),Z894,Z894⟩,⟨Z1765,Z6094,Z1765,Z1765⟩,⟨Z2715,(R Z6982 u94 94),Z2715,Z2715⟩,⟨Z3741,(R Z7691 u94 94),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R Z7739 u94 94),(R u1 Z15 1)⟩,⟨Z944,Z5186,Z944,Z944⟩,⟨(R u4 Z1834 4),Z6174,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2742 117),Z7024,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z202 65),Z4230,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1129,Z5337,Z1129,Z1129⟩,⟨(R u121 Z2121 121),Z6366,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2932 121),(R Z7205 u94 94),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z461 u14 14),Z4418,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1296,(R Z5539 u103 103),Z1296,Z1296⟩,⟨Z2322,(R Z6614 u46 46),Z2322,Z2322⟩,⟨(R Z3237 u61 61),Z7365,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4717,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u62 Z1518 62),Z5854,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2609,Z6906,Z2609,Z2609⟩,⟨Z3577,(R (R Z7527 u46 46) u94 94),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3862,(R Z7783 u46 46),(R u65 Z34 65)⟩,⟨(R u4 Z989 4),(R Z5214 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1885 53),Z6222,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u62 (R u53 Z2762 53) 62),Z7079,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u102 Z264 102),Z4292,(R u102 Z264 102),(R u102 Z264 102)⟩,⟨Z1164,Z5403,Z1164,Z1164⟩,⟨Z2196,Z6430,Z2196,Z2196⟩,⟨(R u121 Z2981 121),Z7239,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4552 u103 103),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1337 u94 94),Z5577,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u48 (R u15 Z2405 15) 48),Z6666,(R u48 (R u15 Z2405 15) 48),(R u48 (R u15 Z2405 15) 48)⟩,⟨Z3331,Z7425,Z3331,Z3331⟩⟩,⟨⟨(R u15 Z721 15),(R Z5073 u91 91),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1594,Z5982,Z1594,Z1594⟩,⟨Z2667,Z6927,Z2667,Z2667⟩,⟨Z3620,Z7586,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3962,(R Z7827 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1038 53),(R Z5265 u103 103),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u102 Z1965 102),Z6274,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u53 Z2821 53),(R Z7131 u94 94),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4338 u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1192,(R Z5428 u91 91),Z1192,Z1192⟩,⟨Z2233,Z6501,Z2233,Z2233⟩,⟨(R u121 Z3036 121),Z7272,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4635,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1398,(R Z5740 u103 103),Z1398,Z1398⟩,⟨(R (R Z2448 u103 103) u112 112),Z6734,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3413,Z7455,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z845 65),(R Z5099 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1698 65),Z6046,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2693,Z6956,Z2693,Z2693⟩,⟨Z3708,(R (R Z7648 u46 46) u94 94),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4171,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1091,Z5306,Z1091,Z1091⟩,⟨Z2001,Z6320,Z2001,Z2001⟩,⟨Z2895,Z7182,Z2895,Z2895⟩⟩,⟨⟨Z387,Z4385,Z387,Z387⟩,⟨Z1235,(R Z5487 u91 91),Z1235,Z1235⟩,⟨(R u48 Z2259 48),(R (R Z6554 u46 46) u94 94),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u128 Z3097 128),Z7302,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨Z645,Z4689,Z645,Z645⟩,⟨Z1453,Z5807,Z1453,Z1453⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6836,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3495,Z7486,Z3495,Z3495⟩⟩,⟨⟨Z901,Z5159,Z901,Z901⟩,⟨Z1789,Z6114,Z1789,Z1789⟩,⟨(R u53 Z2721 53),(R Z6992 u94 94),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3760,Z7699,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R Z7756 u94 94),(R u65 Z21 65)⟩,⟨(R Z967 u91 91),(R Z5193 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1848 68),Z6190,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2747 117),(R Z7032 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4250,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1137,(R Z5369 u103 103),Z1137,Z1137⟩,⟨(R u121 Z2128 121),Z6382,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2936 121),(R Z7217 u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z493,(R Z4522 u103 103),Z493,Z493⟩,⟨Z1305,Z5555,Z1305,Z1305⟩,⟨Z2334,Z6630,Z2334,Z2334⟩,⟨(R u128 Z3246 128),Z7383,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u15 Z709 15),Z4725,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u15 Z1565 15),Z5861,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2623,Z6910,Z2623,Z2623⟩,⟨Z3585,Z7549,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3874,Z7788,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1004 68),(R Z5219 u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z6238,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u117 (R u102 Z2785 102) 117),(R Z7091 u46 46),(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨Z281,Z4298,Z281,Z281⟩,⟨Z1172,Z5408,Z1172,Z1172⟩,⟨Z2212,Z6450,Z2212,Z2212⟩,⟨(R u57 Z3001 57),Z7245,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4606,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1343,Z5583,Z1343,Z1343⟩,⟨(R u48 Z2409 48),Z6680,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3351,Z7431,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z725 15),Z5080,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5998,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2671,Z6934,Z2671,Z2671⟩,⟨Z3642,Z7599,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4130 u91 91),Z7835,(R u4 Z145 4)⟩,⟨(R u117 Z1058 117),Z5282,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u102 Z1969 102),Z6282,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u117 Z2836 117),Z7142,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4347 u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1208 u32 32),(R (R Z5458 u91 91) u103 103),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2238,Z6514,Z2238,Z2238⟩,⟨Z3072,(R Z7279 u46 46),Z3072,Z3072⟩⟩,⟨⟨(R u15 Z612 15),Z4639,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R Z1419 u32 32),(R Z5747 u103 103),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),Z6755,(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,⟨Z3420,Z7459,Z3420,Z3420⟩⟩,⟨⟨Z859,Z5107,Z859,Z859⟩,⟨Z1712,(R Z6062 u94 94),Z1712,Z1712⟩,⟨Z2699,Z6964,Z2699,Z2699⟩,⟨Z3718,Z7657,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4178,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1103,(R Z5313 u91 91),Z1103,Z1103⟩,⟨(R u48 Z2035 48),Z6328,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u128 Z2902 128),Z7186,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4397,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),(R Z5498 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z6562 u94 94),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7320,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z682 78),Z4693,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R Z1472 u61 61),Z5815,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6866,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3505,Z7501,Z3505,Z3505⟩⟩,⟨⟨Z911,Z5164,Z911,Z911⟩,⟨(R Z1813 u103 103),(R Z6130 u94 94),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2726 53),(R Z6998 u94 94),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3776,Z7715,Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3787,(R Z7727 u46 46),(R u1 Z8 1)⟩,⟨Z917,Z5171,Z917,Z917⟩,⟨Z1818,Z6146,Z1818,Z1818⟩,⟨(R u53 Z2735 53),Z7007,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4194 u91 91),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1121,(R Z5324 u91 91),Z1121,Z1121⟩,⟨(R (R Z2081 u103 103) u112 112),Z6340,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u57 Z2921 57),Z7194,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4403,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1271 121),(R Z5505 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2294 u106 106) u112 112),Z6582,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z7350,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u78 Z691 78),Z4700,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R Z1496 u94 94),Z5828,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2581 u58 58),(R Z6891 u94 94),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3542,Z7513,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3839,(R Z7766 u94 94),(R u65 Z27 65)⟩,⟨(R u4 Z976 4),Z5203,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1859 68),Z6206,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2752 117),Z7050,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z225,Z4258,Z225,Z225⟩,⟨Z1156,Z5386,Z1156,Z1156⟩,⟨(R u42 Z2151 42),Z6402,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u121 Z2941 121),Z7225,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4538 u103 103),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1322,Z5562,Z1322,Z1322⟩,⟨Z2346,Z6646,Z2346,Z2346⟩,⟨(R u128 (R u96 Z3297 96) 128),Z7400,(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩,⟨⟨(R u15 Z714 15),(R Z5058 u91 91),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u15 Z1570 15),Z5954,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2658,Z6915,Z2658,Z2658⟩,⟨Z3594,(R Z7574 u46 46),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z88,Z3879,Z7818,Z88⟩,⟨(R u68 Z1013 68),Z5229,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u102 Z1954 102),(R Z6256 u94 94),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u53 Z2808 53),Z7115,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z4311,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨Z1178,Z5416,Z1178,Z1178⟩,⟨Z2220,Z6474,Z2220,Z2220⟩,⟨(R u57 Z3012 57),(R Z7254 u94 94),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4618,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1350,(R Z5722 u103 103),Z1350,Z1350⟩,⟨Z2415,Z6702,Z2415,Z2415⟩,⟨Z3359,Z7441,Z3359,Z3359⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z5087,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z6018,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2679,Z6940,Z2679,Z2679⟩,⟨Z3683,Z7620,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4148 u103 103),(R Z7844 u46 46),(R u4 Z154 4)⟩,⟨(R u117 Z1067 117),Z5289,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u102 Z1974 102),Z6298,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨Z2878,Z7165,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z367 68),(R Z4355 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1217 96),(R Z5476 u91 91),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u48 (R u42 Z2243 42) 48),(R Z6534 u94 94),(R u48 (R u42 Z2243 42) 48),(R u48 (R u42 Z2243 42) 48)⟩,⟨(R (R Z3078 u58 58) u64 64),(R Z7288 u46 46),(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨(R Z624 u14 14),Z4648,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1435,Z5792,Z1435,Z1435⟩,⟨(R u48 Z2472 48),Z6787,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3462,(R Z7475 u46 46),Z3462,Z3462⟩⟩,⟨⟨Z887,Z5114,Z887,Z887⟩,⟨(R u102 Z1744 102),Z6082,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2707,Z6973,Z2707,Z2707⟩,⟨Z3737,Z7679,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3800,(R Z7736 u94 94),(R u1 Z12 1)⟩,⟨Z940,Z5182,Z940,Z940⟩,⟨(R u4 Z1828 4),Z6160,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2739 117),Z7019,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z176 1),Z4222,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1126 u94 94),Z5332,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 (R u42 Z2091 42) 57),Z6354,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),Z7199,(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨Z436,Z4408,Z436,Z436⟩,⟨Z1288,(R Z5536 u103 103),Z1288,Z1288⟩,⟨(R (R Z2319 u46 46) u61 61),Z6602,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7358 u46 46) u94 94),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4708,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1505,Z5834,Z1505,Z1505⟩,⟨Z2602,Z6902,Z2602,Z2602⟩,⟨Z3550,Z7520,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3859,(R Z7778 u46 46),(R u65 Z31 65)⟩,⟨(R u4 Z984 4),(R Z5208 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1864 68),Z6214,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2757 53),(R Z7072 u94 94),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u78 Z256 78),Z4282,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1161,Z5393,Z1161,Z1161⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),Z6418,(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩,⟨(R u121 Z2945 121),(R Z7234 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4549 u103 103),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1334,Z5573,Z1334,Z1334⟩,⟨(R u48 Z2402 48),(R Z6660 u46 46),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3317,Z7412,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z718 15),Z5067,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u96 Z1581 96),Z5970,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2663,Z6921,Z2663,Z2663⟩,⟨Z3602,Z7582,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3883,(R Z7823 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1023,(R Z5262 u103 103),Z1023,Z1023⟩,⟨(R u102 Z1962 102),Z6268,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u53 Z2818 53),(R Z7124 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4326 u91 91) u103 103),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1182,(R Z5425 u91 91),Z1182,Z1182⟩,⟨Z2224,(R Z6494 u94 94),Z2224,Z2224⟩,⟨(R u121 Z3026 121),Z7262,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4632,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1367,(R Z5729 u103 103),Z1367,Z1367⟩,⟨(R u15 Z2419 15),Z6722,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3378,(R (R Z7449 u46 46) u94 94),Z3378,Z3378⟩⟩,⟨⟨Z833,(R Z5094 u91 91),Z833,Z833⟩,⟨(R u1 Z1663 1),Z6034,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2690,Z6944,Z2690,Z2690⟩,⟨Z3692,Z7641,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4166,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1087,Z5300,Z1087,Z1087⟩,⟨Z1984,(R Z6312 u94 94),Z1984,Z1984⟩,⟨(R u128 Z2890 128),Z7177,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4368 u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 Z1226 96),(R Z5482 u91 91),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u48 (R u42 Z2253 42) 48),(R Z6546 u94 94),(R u48 (R u42 Z2253 42) 48),(R u48 (R u42 Z2253 42) 48)⟩,⟨(R u128 Z3091 128),(R Z7297 u94 94),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R u78 Z634 78),Z4678,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1444 u91 91),Z5803,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R (R u48 Z2479 48) u64 64),Z6815,(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,⟨Z3489,Z7481,Z3489,Z3489⟩⟩,⟨⟨Z895,(R Z5145 u103 103),Z895,Z895⟩,⟨Z1771,Z6106,Z1771,Z1771⟩,⟨Z2716,Z6983,Z2716,Z2716⟩,⟨Z3756,(R Z7692 u94 94),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3826,(R Z7745 u94 94),(R u1 Z16 1)⟩,⟨Z950,Z5187,Z950,Z950⟩,⟨(R u4 Z1836 4),Z6178,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2743 117),(R Z7027 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z206 65),Z4238,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1132,Z5339,Z1132,Z1132⟩,⟨(R u121 Z2123 121),Z6370,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2933 121),Z7206,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z472 78),Z4419,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1299,(R Z5541 u103 103),Z1299,Z1299⟩,⟨Z2323,Z6618,Z2323,Z2323⟩,⟨(R u128 Z3243 128),(R Z7366 u46 46),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u15 Z706 15),Z4718,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5856,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2610,(R Z6907 u94 94),Z2610,Z2610⟩,⟨Z3581,(R Z7528 u94 94),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3866,Z7784,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z990 4),(R Z5216 u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1887 53),Z6224,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2780 117),Z7086,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u78 Z268 78),Z4294,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1165,Z5404,Z1165,Z1165⟩,⟨Z2198,(R Z6434 u46 46),Z2198,Z2198⟩,⟨(R (R Z2998 u106 106) u126 126),Z7242,(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨(R u4 Z557 4),Z4592,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1338,Z5578,Z1338,Z1338⟩,⟨(R u48 Z2406 48),(R Z6673 u46 46),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3333,Z7428,Z3333,Z3333⟩⟩,⟨⟨(R u15 Z722 15),Z5074,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R (R Z1605 u79 79) u91 91),Z5986,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2668,(R Z6928 u46 46),Z2668,Z2668⟩,⟨Z3635,(R Z7588 u94 94),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4122,Z7830,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1041 53),(R Z5267 u103 103),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u102 Z1966 102),Z6276,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u53 Z2822 53),(R (R Z7133 u46 46) u94 94),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4340 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1203 u32 32),(R Z5430 u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2234,Z6502,Z2234,Z2234⟩,⟨(R u121 Z3037 121),(R Z7274 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z595,Z4636,Z595,Z595⟩,⟨Z1403,(R Z5742 u103 103),Z1403,Z1403⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),Z6745,(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,⟨Z3415,Z7456,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z849 65),(R Z5101 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1700 65),Z6050,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2694,Z6960,Z2694,Z2694⟩,⟨Z3710,(R Z7649 u94 94),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4172,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1093,Z5307,Z1093,Z1093⟩,⟨Z2002,Z6322,Z2002,Z2002⟩,⟨(R u128 Z2899 128),Z7183,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4388,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),(R Z5494 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u48 Z2261 48),(R (R Z6556 u46 46) u94 94),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3098,Z7304,Z3098,Z3098⟩⟩,⟨⟨(R Z651 u79 79),Z4690,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1469 u61 61),Z5808,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6839 u94 94),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3498,(R Z7491 u94 94),Z3498,Z3498⟩⟩,⟨⟨Z903,Z5160,Z903,Z903⟩,⟨Z1793,Z6118,Z1793,Z1793⟩,⟨(R u53 Z2722 53),(R Z6995 u94 94),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3762,(R Z7701 u46 46),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R (R Z7759 u46 46) u94 94),(R u65 Z22 65)⟩,⟨(R Z968 u91 91),Z5194,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1851 68),(R Z6194 u94 94),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2748 117),Z7034,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4252,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1146,(R Z5370 u103 103),Z1146,Z1146⟩,⟨(R Z2131 u106 106),(R Z6386 u46 46),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2937 121),Z7218,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4524 u103 103),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1311 u58 58),Z5556,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2336,Z6634,Z2336,Z2336⟩,⟨(R u128 Z3247 128),Z7385,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u15 Z710 15),Z4726,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1566,Z5863,Z1566,Z1566⟩,⟨Z2634,Z6911,Z2634,Z2634⟩,⟨Z3586,Z7558,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3875,Z7789,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1006 68),(R Z5221 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 (R u102 Z1907 102) 117),Z6242,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u117 Z2786 117),Z7092,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u15 Z289 15),Z4302,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1174,Z5409,Z1174,Z1174⟩,⟨Z2213,(R Z6454 u94 94),Z2213,Z2213⟩,⟨(R u57 Z3002 57),(R Z7248 u94 94),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4608,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1344,Z5585,Z1344,Z1344⟩,⟨(R u48 (R u15 Z2410 15) 48),Z6682,(R u48 (R u15 Z2410 15) 48),(R u48 (R u15 Z2410 15) 48)⟩,⟨Z3352,(R Z7434 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z729 15),Z5082,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u96 Z1640 96),Z6002,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2674,Z6935,Z2674,Z2674⟩,⟨Z3645,(R Z7601 u46 46),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4131 u91 91),(R Z7837 u46 46),(R u4 Z146 4)⟩,⟨(R u117 Z1059 117),Z5284,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u102 Z1970 102),Z6284,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u117 Z2843 117),Z7149,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4350 u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1210 96),(R (R Z5460 u91 91) u103 103),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2239,(R Z6518 u46 46),Z2239,Z2239⟩,⟨(R (R Z3073 u58 58) u64 64),Z7280,(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R u15 Z613 15),Z4640,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R Z1420 u32 32),(R Z5749 u103 103),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2453 u79 79) u103 103),Z6761,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3422,Z7465,Z3422,Z3422⟩⟩,⟨⟨Z864,Z5109,Z864,Z864⟩,⟨(R u42 Z1720 42),Z6066,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2700,(R Z6967 u46 46),Z2700,Z2700⟩,⟨Z3719,Z7658,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4186,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1108,(R (R Z5316 u91 91) u103 103),Z1108,Z1108⟩,⟨(R u48 Z2038 48),Z6330,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u128 Z2903 128),Z7190,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4398,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1251 57),(R Z5499 u91 91),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2290 u106 106) u112 112),Z6570,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7323,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4694,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1473 u61 61),Z5823,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6871,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3531,Z7503,Z3531,Z3531⟩⟩,⟨⟨Z913,Z5166,Z913,Z913⟩,⟨(R Z1814 u103 103),Z6134,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2728 53),Z7003,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3778,Z7718,Z3778,Z3778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3789,Z7730,(R u1 Z9 1)⟩,⟨Z928,Z5178,Z928,Z928⟩,⟨(R u4 Z1822 4),Z6148,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R u53 Z2736 53) u61 61),Z7013,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u68 Z173 68),Z4198,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1123 u94 94),(R Z5326 u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2083,Z6342,Z2083,Z2083⟩,⟨(R u57 Z2922 57),Z7196,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4405,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),(R Z5507 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2295,Z6590,Z2295,Z2295⟩,⟨(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R Z7353 u94 94),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩⟩,⟨⟨(R u78 Z693 78),Z4705,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R Z1497 u94 94),Z5829,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2582 u58 58),Z6892,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3546,Z7516,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3840,Z7770,(R u65 Z28 65)⟩,⟨(R u4 Z978 4),Z5204,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1860 68),Z6210,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2753,Z7065,Z2753,Z2753⟩⟩,⟨⟨(R Z249 u14 14),Z4259,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1157,Z5387,Z1157,Z1157⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),Z6406,(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,⟨(R u121 Z2942 121),Z7227,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4540 u103 103),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1328,Z5563,Z1328,Z1328⟩,⟨Z2347,Z6654,Z2347,Z2347⟩,⟨(R u128 (R u96 Z3299 96) 128),(R Z7401 u94 94),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R u15 Z715 15),Z5059,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1571,Z5958,Z1571,Z1571⟩,⟨Z2660,Z6917,Z2660,Z2660⟩,⟨Z3595,Z7575,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3880,(R Z7819 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1015 68),Z5231,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u102 Z1957 102),Z6258,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u53 Z2809 53),Z7119,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z4312,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨Z1179,(R (R Z5420 u91 91) u103 103),Z1179,Z1179⟩,⟨Z2221,(R Z6478 u46 46),Z2221,Z2221⟩,⟨(R u57 Z3013 57),Z7259,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4620,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1358,(R Z5724 u103 103),Z1358,Z1358⟩,⟨(R u15 Z2416 15),Z6704,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3373,(R Z7444 u94 94),Z3373,Z3373⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z5088 u91 91),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z6020,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2680,Z6941,Z2680,Z2680⟩,⟨Z3684,(R Z7627 u46 46),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4158,Z7846,(R u4 Z156 4)⟩,⟨(R u117 Z1069 117),Z5291,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u102 Z1975 102),Z6302,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2880 u64 64),(R Z7167 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4356 u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1219 96),(R Z5477 u91 91),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u42 Z2245 42),(R Z6536 u94 94),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u128 Z3084 128),Z7290,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R u78 Z631 78),Z4674,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1436,Z5793,Z1436,Z1436⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),Z6790,(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,⟨Z3465,Z7476,Z3465,Z3465⟩⟩,⟨⟨Z888,(R Z5140 u103 103),Z888,Z888⟩,⟨(R u102 Z1750 102),(R Z6086 u46 46),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2713,(R Z6978 u46 46),Z2713,Z2713⟩,⟨Z3738,(R Z7682 u46 46),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3801,(R (R Z7737 u46 46) u94 94),(R u1 Z13 1)⟩,⟨Z941,Z5183,Z941,Z941⟩,⟨(R u4 Z1831 4),Z6162,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2740 117),Z7022,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z180 1),Z4223,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1127 u94 94),Z5334,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 (R u42 Z2093 42) 57),Z6358,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u121 Z2930 121),Z7200,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z440,Z4410,Z440,Z440⟩,⟨Z1293,(R Z5537 u103 103),Z1293,Z1293⟩,⟨(R (R Z2320 u46 46) u61 61),Z6606,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7359 u94 94),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4710,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u62 Z1507 62),Z5836,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2607,Z6904,Z2607,Z2607⟩,⟨Z3566,(R Z7522 u94 94),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3860,Z7779,(R u65 Z32 65)⟩,⟨(R u4 Z986 4),(R (R Z5211 u91 91) u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1871,(R Z6218 u46 46),Z1871,Z1871⟩,⟨(R u62 (R u53 Z2758 53) 62),Z7076,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u78 Z262 78),Z4290,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1162,Z5394,Z1162,Z1162⟩,⟨Z2189,Z6422,Z2189,Z2189⟩,⟨(R u121 Z2974 121),Z7235,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4550 u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1335 u94 94),Z5574,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u48 Z2403 48),Z6662,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3321,Z7420,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z719 15),Z5070,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u96 Z1583 96),Z5974,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2665,Z6923,Z2665,Z2665⟩,⟨Z3603,(R Z7584 u46 46),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3884,Z7824,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1027 53),(R Z5263 u103 103),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u102 Z1963 102),Z6270,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u53 Z2819 53),Z7125,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4328 u91 91) u103 103),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1186,(R Z5426 u91 91),Z1186,Z1186⟩,⟨Z2225,Z6498,Z2225,Z2225⟩,⟨(R u121 Z3027 121),Z7263,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4633,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1394,(R Z5731 u103 103),Z1394,Z1394⟩,⟨(R u15 Z2421 15),Z6725,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3380,(R Z7450 u94 94),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z840 65),(R Z5096 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),Z6038,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2691,(R Z6949 u94 94),Z2691,Z2691⟩,⟨Z3696,(R Z7643 u94 94),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4167,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1088,Z5302,Z1088,Z1088⟩,⟨Z1986,Z6314,Z1986,Z1986⟩,⟨(R u128 Z2893 128),(R Z7178 u94 94),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4378 u103 103),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 Z1228 96),(R Z5484 u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u48 (R u42 Z2254 42) 48),(R Z6548 u94 94),(R u48 (R u42 Z2254 42) 48),(R u48 (R u42 Z2254 42) 48)⟩,⟨(R u128 Z3095 128),Z7298,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R u78 Z635 78),Z4680,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1447,Z5804,Z1447,Z1447⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),Z6820,(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,⟨Z3491,(R Z7483 u46 46),Z3491,Z3491⟩⟩,⟨⟨Z897,(R Z5147 u103 103),Z897,Z897⟩,⟨Z1782,Z6108,Z1782,Z1782⟩,⟨Z2717,Z6985,Z2717,Z2717⟩,⟨Z3758,(R (R Z7693 u46 46) u94 94),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3827,(R Z7754 u94 94),(R u1 Z18 1)⟩,⟨(R Z964 u91 91),Z5189,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1837 4),Z6182,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2744 117),Z7028,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z207 65),Z4240,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1134,(R Z5364 u103 103),Z1134,Z1134⟩,⟨(R u121 Z2125 121),Z6374,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2934 121),Z7212,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z478 78),Z4420,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1300,Z5553,Z1300,Z1300⟩,⟨Z2325,Z6620,Z2325,Z2325⟩,⟨(R u128 Z3244 128),Z7367,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u15 Z707 15),Z4719,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1553,Z5857,Z1553,Z1553⟩,⟨Z2611,Z6908,Z2611,Z2611⟩,⟨Z3582,Z7536,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3868,Z7785,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z999 68),(R Z5217 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1888 53),Z6226,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 (R u102 Z2782 102) 117),Z7087,(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),Z4295,(R u102 (R u78 Z269 78) 102),(R u102 (R u78 Z269 78) 102)⟩,⟨Z1167,Z5405,Z1167,Z1167⟩,⟨Z2207,Z6440,Z2207,Z2207⟩,⟨Z2999,Z7243,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z560 4),Z4600,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1339 u94 94),Z5580,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u48 Z2407 48),(R Z6674 u46 46),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3337,Z7429,Z3337,Z3337⟩⟩,⟨⟨(R u15 Z723 15),(R Z5077 u103 103),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u96 Z1637 96),(R Z5990 u94 94),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2669,Z6929,Z2669,Z2669⟩,⟨Z3639,(R Z7589 u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z4127,(R Z7833 u46 46),(R u4 Z143 4)⟩,⟨(R u117 Z1053 117),Z5277,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u102 Z1967 102),(R Z6278 u46 46),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u117 Z2833 117),(R Z7134 u94 94),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4345 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1205,(R (R Z5455 u91 91) u103 103),Z1205,Z1205⟩,⟨Z2236,Z6510,Z2236,Z2236⟩,⟨(R u121 Z3039 121),Z7275,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z599,Z4637,Z599,Z599⟩,⟨Z1404,(R Z5743 u103 103),Z1404,Z1404⟩,⟨(R (R Z2450 u79 79) u112 112),Z6748,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3417,(R Z7457 u46 46),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z851 65),(R Z5104 u103 103),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1703 65),Z6054,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2697,(R Z6961 u94 94),Z2697,Z2697⟩,⟨Z3713,Z7655,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4174,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1098,Z5309,Z1098,Z1098⟩,⟨Z2003,Z6324,Z2003,Z2003⟩,⟨(R u128 Z2900 128),(R Z7184 u46 46),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4390,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),(R Z5495 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2276,(R Z6558 u94 94),Z2276,Z2276⟩,⟨Z3102,Z7305,Z3102,Z3102⟩⟩,⟨⟨(R u78 Z679 78),Z4691,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1470 u61 61),Z5811,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6845 u94 94),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3500,Z7498,Z3500,Z3500⟩⟩,⟨⟨Z905,Z5161,Z905,Z905⟩,⟨Z1799,Z6122,Z1799,Z1799⟩,⟨(R u53 Z2724 53),(R Z6996 u94 94),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3763,Z7702,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3833,(R Z7760 u94 94),(R u65 Z24 65)⟩,⟨(R Z969 u91 91),(R Z5197 u103 103),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1853 68),(R Z6196 u94 94),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2749 117),Z7038,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4254 u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1151,(R Z5372 u103 103),Z1151,Z1151⟩,⟨(R u42 Z2138 42),Z6390,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u121 Z2938 121),Z7221,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z517,(R Z4530 u103 103),Z517,Z517⟩,⟨(R Z1313 u58 58),Z5558,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2342,(R Z6638 u46 46),Z2342,Z2342⟩,⟨Z3256,Z7389,Z3256,Z3256⟩⟩,⟨⟨(R u15 Z711 15),Z4727,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u15 Z1567 15),Z5865,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2635,Z6912,Z2635,Z2635⟩,⟨Z3589,(R Z7561 u46 46),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3876,(R Z7791 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1008 68),(R Z5224 u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1914 117),Z6250,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 (R u102 Z2789 102) 117),(R Z7097 u94 94),(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R u15 Z301 15),Z4304,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1175,Z5411,Z1175,Z1175⟩,⟨Z2216,Z6458,Z2216,Z2216⟩,⟨(R u57 Z3003 57),(R Z7251 u94 94),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4609,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1346,(R Z5717 u103 103),Z1346,Z1346⟩,⟨(R u48 (R u15 Z2411 15) 48),(R Z6690 u46 46),(R u48 (R u15 Z2411 15) 48),(R u48 (R u15 Z2411 15) 48)⟩,⟨Z3353,Z7435,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z731 15),Z5083,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z6006,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2675,(R Z6936 u94 94),Z2675,Z2675⟩,⟨Z3649,Z7602,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4132 u91 91),(R Z7838 u46 46),(R u4 Z147 4)⟩,⟨(R u117 Z1062 117),Z5286,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u102 Z1971 102),Z6286,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u117 Z2845 117),Z7158,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4352 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1212,(R (R Z5461 u91 91) u103 103),Z1212,Z1212⟩,⟨Z2240,Z6522,Z2240,Z2240⟩,⟨(R (R Z3074 u58 58) u64 64),Z7284,(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨(R u15 Z614 15),Z4645,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u96 Z1431 96),(R Z5751 u103 103),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u48 Z2459 48),Z6764,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3430,(R Z7470 u46 46),Z3430,Z3430⟩⟩,⟨⟨Z869,Z5110,Z869,Z869⟩,⟨(R u42 Z1726 42),Z6070,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2701,Z6968,Z2701,Z2701⟩,⟨Z3722,Z7670,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4188,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1114,(R Z5319 u91 91),Z1114,Z1114⟩,⟨(R Z2053 u38 38),(R Z6334 u46 46),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2904,Z7191,Z2904,Z2904⟩⟩,⟨⟨(R u65 Z421 65),Z4399,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1254 57),(R Z5500 u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2291 u106 106) u112 112),Z6578,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),Z7329,(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u78 Z685 78),Z4695,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1484,Z5824,Z1484,Z1484⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6875,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3534,Z7509,Z3534,Z3534⟩⟩,⟨⟨Z914,Z5167,Z914,Z914⟩,⟨Z1815,Z6136,Z1815,Z1815⟩,⟨(R u53 Z2729 53),Z7004,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3780,Z7720,Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3791,(R Z7734 u94 94),(R u1 Z10 1)⟩,⟨Z935,Z5179,Z935,Z935⟩,⟨(R u4 Z1825 4),Z6150,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2737 117),Z7016,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4210 u103 103),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1124 u94 94),(R Z5329 u103 103),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6344,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u57 Z2926 57),Z7197,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4406,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),(R Z5533 u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6592,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3211,(R Z7356 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z696 78),Z4706,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R Z1498 u94 94),Z5831,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2585 u58 58),Z6898,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3547,(R Z7518 u46 46),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3854,Z7773,(R u65 Z29 65)⟩,⟨(R u4 Z980 4),Z5205,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1862 68),Z6212,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2754 53),Z7068,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R Z4270 u103 103),(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨Z1158,Z5389,Z1158,Z1158⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),(R Z6410 u94 94),(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,⟨(R u121 Z2943 121),Z7229,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4542 u103 103),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1329,Z5565,Z1329,Z1329⟩,⟨(R u102 (R u78 Z2383 78) 102),Z6656,(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩,⟨(R u128 (R u96 Z3308 96) 128),Z7402,(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩,⟨⟨(R u15 Z716 15),Z5064,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u15 Z1572 15),Z5962,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2661,Z6919,Z2661,Z2661⟩,⟨Z3596,Z7576,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3881,Z7820,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1016 68),Z5232,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u102 Z1959 102),Z6262,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u53 Z2810 53),Z7122,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z334,(R Z4314 u91 91),Z334,Z334⟩,⟨Z1180,(R Z5422 u91 91),Z1180,Z1180⟩,⟨Z2222,Z6484,Z2222,Z2222⟩,⟨(R u57 Z3014 57),Z7260,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4625,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1362,(R Z5726 u103 103),Z1362,Z1362⟩,⟨(R u15 Z2417 15),Z6714,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3375,(R Z7447 u94 94),Z3375,Z3375⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R Z5091 u91 91) u103 103),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z6022,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2681,(R Z6942 u46 46),Z2681,Z2681⟩,⟨Z3686,Z7634,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4159,(R Z7849 u46 46),(R u4 Z157 4)⟩,⟨Z1070,Z5298,Z1070,Z1070⟩,⟨(R u102 Z1976 102),Z6306,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R Z2881 u64 64),Z7173,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4358 u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1222 96),(R Z5478 u91 91),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u48 Z2247 48),(R Z6538 u94 94),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u128 Z3085 128),Z7295,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R u78 Z632 78),Z4675,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u96 Z1438 96),Z5795,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),Z6797,(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,⟨Z3486,(R Z7479 u46 46),Z3486,Z3486⟩⟩,⟨⟨Z892,(R Z5142 u103 103),Z892,Z892⟩,⟨(R Z1762 u106 106),Z6092,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2714,Z6979,Z2714,Z2714⟩,⟨Z3739,(R Z7688 u94 94),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3806,(R Z7738 u94 94),(R u1 Z14 1)⟩,⟨Z942,Z5184,Z942,Z942⟩,⟨(R u4 Z1833 4),Z6170,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2741 117),(R Z7023 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z186 1),Z4224,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1128 u94 94),Z5336,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2095 57),(R Z6362 u94 94),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2931 121),Z7204,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u42 Z456 42),Z4417,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1294,(R Z5538 u103 103),Z1294,Z1294⟩,⟨(R Z2321 u61 61),Z6610,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7364,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4712,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u62 Z1509 62),Z5853,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2608,Z6905,Z2608,Z2608⟩,⟨Z3575,(R Z7525 u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3861,Z7782,(R u65 Z33 65)⟩,⟨(R u4 Z987 4),(R Z5213 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1883 53),(R Z6220 u46 46),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2760 53),Z7077,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u102 (R u78 Z263 78) 102),Z4291,(R u102 (R u78 Z263 78) 102),(R u102 (R u78 Z263 78) 102)⟩,⟨Z1163,Z5396,Z1163,Z1163⟩,⟨Z2194,Z6426,Z2194,Z2194⟩,⟨(R u121 Z2976 121),(R Z7238 u94 94),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4551 u103 103),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1336 u94 94),Z5576,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u48 Z2404 48),Z6664,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3323,(R Z7424 u94 94),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z720 15),Z5072,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u96 Z1588 96),Z5978,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2666,Z6926,Z2666,Z2666⟩,⟨Z3613,Z7585,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3885,Z7825,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1032 53),(R Z5264 u103 103),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u102 Z1964 102),Z6272,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u53 Z2820 53),(R Z7128 u94 94),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4334 u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1189,(R Z5427 u91 91),Z1189,Z1189⟩,⟨Z2228,Z6500,Z2228,Z2228⟩,⟨(R u121 Z3028 121),Z7269,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4634,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1396,(R Z5739 u103 103),Z1396,Z1396⟩,⟨Z2439,Z6728,Z2439,Z2439⟩,⟨Z3412,(R Z7451 u94 94),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z843 65),(R Z5098 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1694 65),Z6042,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2692,Z6950,Z2692,Z2692⟩,⟨Z3707,(R Z7647 u94 94),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4168,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1090,Z5303,Z1090,Z1090⟩,⟨Z1995,Z6318,Z1995,Z1995⟩,⟨(R u128 Z2894 128),Z7179,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z384,(R Z4380 u103 103),Z384,Z384⟩,⟨Z1231,(R Z5485 u91 91),Z1231,Z1231⟩,⟨(R u48 (R u42 Z2255 42) 48),(R Z6550 u94 94),(R u48 (R u42 Z2255 42) 48),(R u48 (R u42 Z2255 42) 48)⟩,⟨(R u128 Z3096 128),Z7301,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨Z644,Z4682,Z644,Z644⟩,⟨Z1450,Z5806,Z1450,Z1450⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6826,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3493,(R Z7484 u46 46),Z3493,Z3493⟩⟩,⟨⟨Z899,Z5157,Z899,Z899⟩,⟨Z1787,Z6110,Z1787,Z1787⟩,⟨Z2718,Z6989,Z2718,Z2718⟩,⟨Z3759,(R Z7694 u94 94),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3828,(R (R Z7755 u46 46) u94 94),(R u65 Z20 65)⟩,⟨Z966,Z5191,Z966,Z966⟩,⟨(R u4 Z1838 4),Z6189,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2745 117),(R Z7031 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4242,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1135,(R Z5365 u103 103),Z1135,Z1135⟩,⟨(R u121 Z2126 121),Z6378,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2935 121),Z7216,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4520 u103 103),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1302,Z5554,Z1302,Z1302⟩,⟨Z2330,Z6622,Z2330,Z2330⟩,⟨(R u128 Z3245 128),Z7368,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u15 Z708 15),Z4720,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1564,Z5859,Z1564,Z1564⟩,⟨Z2613,Z6909,Z2613,Z2613⟩,⟨Z3583,Z7537,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3873,(R Z7787 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1002 68),(R Z5218 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z6234,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u117 Z2783 117),Z7089,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u102 (R u78 Z274 78) 102),Z4296,(R u102 (R u78 Z274 78) 102),(R u102 (R u78 Z274 78) 102)⟩,⟨Z1169,Z5407,Z1169,Z1169⟩,⟨Z2210,Z6442,Z2210,Z2210⟩,⟨(R u57 Z3000 57),(R Z7244 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4604,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1340 u94 94),Z5581,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u48 (R u15 Z2408 15) 48),Z6678,(R u48 (R u15 Z2408 15) 48),(R u48 (R u15 Z2408 15) 48)⟩,⟨Z3341,(R Z7430 u46 46),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z724 15),Z5079,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u96 Z1638 96),Z5994,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2670,Z6930,Z2670,Z2670⟩,⟨Z3641,(R Z7594 u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4129 u91 91),Z7834,(R u4 Z144 4)⟩,⟨(R u117 Z1056 117),Z5281,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u102 Z1968 102),(R Z6280 u46 46),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u117 Z2834 117),Z7139,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4346 u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1207 u32 32),(R (R Z5456 u91 91) u103 103),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2237,Z6512,Z2237,Z2237⟩,⟨Z3052,Z7278,Z3052,Z3052⟩⟩,⟨⟨(R u15 Z611 15),Z4638,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R Z1415 u32 32),(R Z5746 u103 103),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),Z6749,(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,⟨Z3418,Z7458,Z3418,Z3418⟩⟩,⟨⟨(R u65 Z854 65),Z5106,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1706,Z6058,Z1706,Z1706⟩,⟨Z2698,Z6962,Z2698,Z2698⟩,⟨Z3716,(R Z7656 u46 46),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4175,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1101,Z5311,Z1101,Z1101⟩,⟨Z2030,Z6326,Z2030,Z2030⟩,⟨Z2901,Z7185,Z2901,Z2901⟩⟩,⟨⟨(R u1 Z395 1),Z4392,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u57 Z1244 57),(R Z5496 u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2278,(R Z6560 u94 94),Z2278,Z2278⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7317,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4692,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1471 u61 61),Z5813,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6853,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3501,Z7499,Z3501,Z3501⟩⟩,⟨⟨Z908,Z5162,Z908,Z908⟩,⟨Z1805,Z6126,Z1805,Z1805⟩,⟨(R u53 Z2725 53),(R (R Z6997 u46 46) u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3775,Z7703,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3835,(R Z7761 u94 94),(R u65 Z25 65)⟩,⟨Z970,Z5199,Z970,Z970⟩,⟨(R u68 Z1854 68),Z6198,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2750 117),(R Z7043 u94 94),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4256 u91 91),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1153,Z5382,Z1153,Z1153⟩,⟨(R u42 Z2140 42),Z6392,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u121 Z2939 121),(R Z7223 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4531 u103 103),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1316,Z5560,Z1316,Z1316⟩,⟨Z2344,Z6642,Z2344,Z2344⟩,⟨Z3263,(R Z7392 u46 46),Z3263,Z3263⟩⟩,⟨⟨(R u15 Z712 15),Z4728,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1568,Z5867,Z1568,Z1568⟩,⟨Z2639,(R Z6913 u46 46),Z2639,Z2639⟩,⟨Z3591,Z7567,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3877,Z7794,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1010 68),Z5226,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1917 117),Z6252,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2806,Z7104,Z2806,Z2806⟩⟩,⟨⟨(R Z328 u79 79),Z4309,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1176,Z5412,Z1176,Z1176⟩,⟨Z2217,Z6462,Z2217,Z2217⟩,⟨(R u57 Z3010 57),(R Z7252 u94 94),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4611,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1347,(R Z5719 u103 103),Z1347,Z1347⟩,⟨Z2412,(R Z6692 u46 46),Z2412,Z2412⟩,⟨Z3355,Z7438,Z3355,Z3355⟩⟩,⟨⟨Z758,Z5084,Z758,Z758⟩,⟨(R u128 (R u96 Z1642 96) 128),Z6010,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2677,Z6937,Z2677,Z2677⟩,⟨Z3651,Z7603,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4134,Z7840,(R u4 Z152 4)⟩,⟨(R u117 Z1064 117),Z5287,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u102 Z1972 102),Z6294,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u117 Z2847 117),Z7160,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4353 u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1213 96),(R (R Z5463 u91 91) u103 103),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2241,Z6524,Z2241,Z2241⟩,⟨(R (R Z3075 u58 58) u64 64),Z7285,(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R u15 Z615 15),Z4646,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u96 Z1432 96),Z5790,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u48 Z2461 48),Z6776,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3441,Z7471,Z3441,Z3441⟩⟩,⟨⟨Z882,Z5111,Z882,Z882⟩,⟨(R Z1735 u38 38),Z6074,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2703,Z6971,Z2703,Z2703⟩,⟨Z3733,Z7673,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4190,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1115,(R Z5321 u91 91),Z1115,Z1115⟩,⟨(R u102 Z2068 102),(R Z6336 u46 46),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u128 Z2905 128),(R Z7192 u94 94),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4400,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1268 121),(R Z5502 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2292 u106 106),Z6580,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z7334,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u78 Z687 78),Z4696,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1487,Z5825,Z1487,Z1487⟩,⟨Z2560,Z6884,Z2560,Z2560⟩,⟨Z3538,Z7510,Z3538,Z3538⟩⟩,⟨⟨Z915,Z5168,Z915,Z915⟩,⟨(R Z1816 u103 103),Z6138,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2731 53),(R Z7005 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3784,Z7724,Z3784,Z3784⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32535 ok32535)
