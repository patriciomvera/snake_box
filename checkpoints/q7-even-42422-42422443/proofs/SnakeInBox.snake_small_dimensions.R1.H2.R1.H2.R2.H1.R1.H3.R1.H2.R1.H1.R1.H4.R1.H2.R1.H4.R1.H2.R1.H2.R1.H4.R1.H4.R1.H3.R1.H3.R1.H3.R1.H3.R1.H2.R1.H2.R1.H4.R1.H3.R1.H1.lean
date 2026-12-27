import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s33988 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 3539301) (lf 286727) (lf 286727)) (node (lf 3288670245) (lf 123157382692916) (lf 3288670245) (lf 3288670245)) (node (lf 1062970472298815684) (lf 8117315066942334484492) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 109412288176133264657432618) (lf 6789122479731647971354) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11476770955) (lf 98959536537605) (lf 11476770955) (lf 11476770955)) (node (lf 132503030833297) (lf 126457528238156) (lf 132503030833297) (lf 132503030833297)) (node (lf 102762974726248130400518164) (lf 7969687072256372719630) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 111830139851395718072385586) (lf 7674674284960909033504) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 810731505810817156) (lf 123151745449989) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11511308765289750265880) (lf 972858891627593748) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332555767885) (lf 5903651739295679725588) (lf 53332555767885) (lf 53332555767885)) (node (lf 1024123) (lf 7010591507102250238000) (lf 1024123) (lf 1024123))) (node (node (lf 4228128791) (lf 8486421102795223040044) (lf 4228128791) (lf 4228128791)) (node (lf 55530505183301) (lf 1044959922884509788) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876069) (lf 8560280123490093989908) (lf 1876069) (lf 1876069)) (lf 3244337))) (node (node (node (lf 1335435) (lf 3539315) (lf 1335435) (lf 1335435)) (node (lf 8560118009301034123428) (lf 12214501430) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 130856783577286) (lf 8191210129628363997196) (lf 130856783577286) (lf 130856783577286)) (node (lf 8389501005) (lf 7674638252865355120666) (lf 8389501005) (lf 8389501005))) (node (node (lf 7527046280383705464964) (lf 1008905279020367877) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550824099) (lf 8855464093750886432854) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881943) (lf 7010501416418004992014) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121131061) (lf 7969885240535582031904) (lf 8121131061) (lf 8121131061))) (node (node (lf 963870385950048390) (lf 1080989262411497479) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9150418326558640242840) (lf 1022407285701640218) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 6510338135) (lf 7231844334202947633172) (lf 6510338135) (lf 6510338135)) (node (lf 3293443) (lf 8191291214212866113584) (lf 3293443) (lf 3293443))) (node (node (lf 1318945) (lf 138550008840236) (lf 1318945) (lf 1318945)) (node (lf 15503794375) (lf 6124985642184786214924) (lf 15503794375) (lf 15503794375)) (node (lf 9003056068993060733092) (lf 6789122477532624715798) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3227961))) (node (node (node (lf 319495) (lf 3244417) (lf 319495) (lf 319495)) (node (lf 11068532859376786292748) (lf 1008908577555513402) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 15101206729) (lf 6124985643284297842702) (lf 15101206729) (lf 15101206729)) (node (lf 7449927727) (lf 8117459189826991996954) (lf 7449927727) (lf 7449927727))) (node (node (lf 5436219409) (lf 12214255621) (lf 5436219409) (lf 5436219409)) (node (lf 134702322458773) (lf 138553766936676) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106603593) (lf 7305739393590442262542) (lf 48934106603593) (lf 48934106603593)) (node (lf 8121147479) (lf 8560036937906308562980) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805780629) (lf 16644087928) (lf 10805780629) (lf 10805780629)) (node (lf 1532077) (lf 1022418281489170468) (lf 1532077) (lf 1532077)) (node (lf 6510321753) (lf 8117315071340380995604) (lf 6510321753) (lf 6510321753)) (node (lf 3162383) (lf 7969876249829001691198) (lf 3162383) (lf 3162383))) (node (node (lf 1351717) (lf 125351037141038) (lf 1351717) (lf 1351717)) (node (lf 7047159881) (lf 7674521151578461880332) (lf 7047159881) (lf 7047159881)) (node (lf 62129454243941) (lf 8191102048734865047574) (lf 62129454243941) (lf 62129454243941)) (lf 3227975))) (node (node (node (lf 1646727) (lf 94563637493765) (lf 1646727) (lf 1646727)) (node (lf 26941189316623) (lf 136351925076026) (lf 26941189316623) (lf 26941189316623)) (node (lf 1761491) (lf 7010438366023221690382) (lf 1761491) (lf 1761491)) (node (lf 132507057660081) (lf 8191093047033168429088) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10403094675) (lf 1135009369000722437) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841239) (lf 1022399588314824718) (lf 105015642841239) (lf 105015642841239)) (node (lf 1117015867454570696) (lf 8191345238716696985614) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8120901689) (lf 7010555472807673069606) (lf 8120901689) (lf 8120901689))) (node (node (lf 1812111373) (lf 8264952087519248678956) (lf 1812111373) (lf 1812111373)) (node (lf 12819243169) (lf 1044959919931719728) (lf 12819243169) (lf 12819243169)) (node (lf 123709890961569) (lf 7969849205141493235732) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227941) (lf 8560289157077627813956) (lf 3227941) (lf 3227941))) (node (node (lf 8412526040113757855876) (lf 8412553066105004310580) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 51132727140365) (lf 6051252709085342334988) (lf 51132727140365) (lf 51132727140365)) (node (lf 136904835899593) (lf 8560145016600784257046) (lf 136904835899593) (lf 136904835899593)) (lf 3424599)))) (node (node (node (node (lf 286739) (lf 3539303) (lf 286739) (lf 286739)) (node (lf 7046832169) (lf 131953475846196) (lf 7046832169) (lf 7046832169)) (node (lf 1062970472097415308) (lf 8117360102938608271372) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1958115) (lf 7674566195271317061658) (lf 1958115) (lf 1958115))) (node (node (lf 765696608578928779) (lf 8926167086) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 1466419) (lf 14362001492) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 6051252710184853962766) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007219) (lf 8560118000500578123808) (lf 2007219) (lf 2007219))) (node (node (lf 98966248267908) (lf 138546787287045) (lf 98966248267908) (lf 98966248267908)) (node (lf 12416639145) (lf 1022401787874983958) (lf 12416639145) (lf 12416639145)) (node (lf 6510321741) (lf 7010456383720266088468) (lf 6510321741) (lf 6510321741)) (node (lf 16980549853) (lf 7969849220534656024624) (lf 16980549853) (lf 16980549853))) (node (node (lf 6375858209) (lf 963864884029325356) (lf 6375858209) (lf 6375858209)) (node (lf 125907840311491) (lf 5682236762817187397644) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598382910851810972958756) (lf 6493947550754970746902) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3375413))) (node (node (node (lf 1597603) (lf 3506553) (lf 1597603) (lf 1597603)) (node (lf 3959808043) (lf 8855464076158700388406) (lf 3959808043) (lf 3959808043)) (node (lf 130856783495310) (lf 8117504218126684389388) (lf 130856783495310) (lf 130856783495310)) (node (lf 16980517101) (lf 8560081968405024210970) (lf 16980517101) (lf 16980517101))) (node (node (lf 9961448974183116652550) (lf 1116991671687872517) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 31339638579237) (lf 131955757547606) (lf 31339638579237) (lf 31339638579237)) (node (lf 122609976631447) (lf 7010510423617259749390) (lf 122609976631447) (lf 122609976631447)) (node (lf 7852564565) (lf 7969930276531855818784) (lf 7852564565) (lf 7852564565))) (node (node (lf 3825410071) (lf 15301640197) (lf 3825410071) (lf 3825410071)) (node (lf 11585104751532957843482) (lf 1044959918455324698) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1827031) (lf 8117288049742616723476) (lf 1827031) (lf 1827031)) (node (lf 3547567) (lf 8560289146082511536176) (lf 3547567) (lf 3547567))) (node (node (lf 15100813465) (lf 12080021550) (lf 15100813465) (lf 15100813465)) (node (lf 15503909063) (lf 7231790286609372577804) (lf 15503909063) (lf 15503909063)) (node (lf 108203214782563847118798918) (lf 7674566193072293806102) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359035))) (node (node (node (lf 1368199) (lf 94566925844524) (lf 1368199) (lf 1368199)) (node (lf 11611234469) (lf 12482936890) (lf 11611234469) (lf 11611234469)) (node (lf 16174948497) (lf 7231790287708884205582) (lf 16174948497) (lf 16174948497)) (node (lf 1974385) (lf 8117540254620284813338) (lf 1974385) (lf 1974385))) (node (node (lf 14026940559) (lf 918836587491065914) (lf 14026940559) (lf 14026940559)) (node (lf 34638441930775) (lf 136355548954736) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332287332425) (lf 7969849201842958352398) (lf 53332287332425) (lf 53332287332425)) (node (lf 7986667575) (lf 8117396144929766834212) (lf 7986667575) (lf 7986667575))) (node (node (lf 14563942553) (lf 16912523388) (lf 14563942553) (lf 14563942553)) (node (lf 2072749) (lf 1022435873675477028) (lf 2072749) (lf 2072749)) (node (lf 6510288977) (lf 7969786154746709934100) (lf 6510288977) (lf 6510288977)) (node (lf 3162391) (lf 8117504245614475083838) (lf 3162391) (lf 3162391))) (node (node (lf 55528894341157) (lf 15301640238) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638012103) (lf 5903651734897633214476) (lf 15638012103) (lf 15638012103)) (node (lf 62129454227497) (lf 8191147084731138834454) (lf 62129454227497) (lf 62129454227497)) (lf 3457357))) (node (node (node (lf 1646725) (lf 1026915279751708677) (lf 1646725) (lf 1646725)) (node (lf 91277957943850287122169870) (lf 1080976068271833164) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1728659) (lf 7969669057857863204878) (lf 1728659) (lf 1728659)) (node (lf 8892402629997261095088) (lf 8117315077937450762272) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12013723795) (lf 112155823800325) (lf 12013723795) (lf 12013723795)) (node (lf 135802505322647) (lf 1044959917650018318) (lf 135802505322647) (lf 135802505322647)) (node (lf 9150593986187843141784) (lf 5903633724897170210836) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 136905775456441) (lf 8560081975002093977638) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6241394709) (lf 6863008545114027376684) (lf 6241394709) (lf 6241394709)) (node (lf 12416589985) (lf 1022438074040942648) (lf 12416589985) (lf 12416589985)) (node (lf 8302034753247350751392) (lf 8117450179329202356244) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3211559) (lf 8117540284307098763344) (lf 3211559) (lf 3211559))) (node (node (lf 88859811120682653817520134) (lf 8265060178308352278580) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100344827939109294114947084) (lf 7010483400919983849484) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150666052579048063176) (lf 8191246163922941165590) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3227993)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 12416524455) (lf 8264979114614571089974) (lf 12416524455) (lf 12416524455)) (node (lf 14027382927) (lf 7969822179145682452492) (lf 14027382927) (lf 14027382927)) (node (lf 1941613) (lf 8560009910810986151962) (lf 1941613) (lf 1941613))) (node (node (lf 5167521805) (lf 1089582) (lf 5167521805) (lf 5167521805)) (node (lf 3959873587) (lf 1080989262411497556) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151174) (lf 7010483402019495477262) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1859795) (lf 7969849211738563002400) (lf 1859795) (lf 1859795))) (node (node (lf 100615582834835) (lf 14362001413) (lf 100615582834835) (lf 100615582834835)) (node (lf 136901614297241) (lf 1022413882503069718) (lf 136901614297241) (lf 136901614297241)) (node (lf 8389369941) (lf 8117261028144852451348) (lf 8389369941) (lf 8389369941)) (node (lf 8389599329) (lf 7305793455477668479024) (lf 8389599329) (lf 8389599329))) (node (node (lf 4228079631) (lf 9150548925446248644652) (lf 4228079631) (lf 4228079631)) (node (lf 1026930679425286276) (lf 7010402336126691033100) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 130307766132901) (lf 7305604289999667413014) (lf 130307766132901) (lf 130307766132901)) (lf 3506485))) (node (node (node (lf 303109) (lf 3391869) (lf 303109) (lf 303109)) (node (lf 12550758563) (lf 136351656640566) (lf 12550758563) (lf 12550758563)) (node (lf 12396644407632368042000) (lf 8191327223218675843084) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 15906676941) (lf 7231979445490303877146) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214731791) (lf 12080021511) (lf 2214731791) (lf 2214731791)) (node (lf 93091568007182266614972436) (lf 125359358771296) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9076798002144061571270) (lf 7010555459613533536270) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712114405) (lf 8117540257918819696672) (lf 16712114405) (lf 16712114405))) (node (node (lf 5972893717) (lf 15436128358) (lf 5972893717) (lf 5972893717)) (node (lf 12819325099) (lf 1022418281220735008) (lf 12819325099) (lf 12819325099)) (node (lf 53332690051105) (lf 7231862348601457147924) (lf 53332690051105) (lf 53332690051105)) (node (lf 3227913) (lf 8191210153817619808312) (lf 3227913) (lf 3227913))) (node (node (lf 2617548835) (lf 12214255662) (lf 2617548835) (lf 2617548835)) (node (lf 5436416071) (lf 8117234002149041668108) (lf 5436416071) (lf 5436416071)) (node (lf 131407277777063) (lf 8560009908611962896406) (lf 131407277777063) (lf 131407277777063)) (lf 3506491))) (node (node (node (lf 598033) (lf 810742499986800684) (lf 598033) (lf 598033)) (node (lf 11879686285) (lf 8412724206189379584058) (lf 11879686285) (lf 11879686285)) (node (lf 132505178579089) (lf 8117234003248553295886) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129454063665) (lf 8560289133987883630618) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879587985) (lf 1026922978548154426) (lf 11879587985) (lf 11879587985)) (node (lf 93696104730989123407855638) (lf 1022401787203895308) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103972048137830297449857048) (lf 8560172033800502018062) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16577781975) (lf 8117423166527531106340) (lf 16577781975) (lf 16577781975))) (node (node (lf 483355) (lf 918828887084220460) (lf 483355) (lf 483355)) (node (lf 4228341815) (lf 1022421580158320678) (lf 4228341815) (lf 4228341815)) (node (lf 106389051217826615441096736) (lf 7010591491709087449108) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3473693) (lf 8191327250706466537534) (lf 3473693) (lf 3473693))) (node (node (lf 88255274414894044227608580) (lf 16912449582) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14564335817) (lf 6789095450437302304780) (lf 14564335817) (lf 14564335817)) (node (lf 136905372803303) (lf 7969822184643240591382) (lf 136905372803303) (lf 136905372803303)) (lf 3342673))) (node (node (node (lf 1384601) (lf 1035922481355735084) (lf 1384601) (lf 1384601)) (node (lf 62125695672361) (lf 9150548943038434689100) (lf 62125695672361) (lf 62125695672361)) (node (lf 51133264076821) (lf 5903651735997144842254) (lf 51133264076821) (lf 51133264076821)) (node (lf 958563) (lf 7231916398394055458848) (lf 958563) (lf 958563))) (node (node (lf 7748434236364146507923) (lf 1026932871938015239) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 1022407285298987028) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832787611) (lf 7010438369321756573716) (lf 14832787611) (lf 14832787611)) (node (lf 136905641107641) (lf 8560118003799113007142) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1279072873855795212) (lf 100067101294636) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 13356277955) (lf 1044959920871243838) (lf 13356277955) (lf 13356277955)) (node (lf 1013430876934635680) (lf 7969930269934786052116) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3440941) (lf 8560289163674697580624) (lf 3440941) (lf 3440941))) (node (node (lf 8486322021408760414342) (lf 1008905279020630068) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130306155323589) (lf 7969714092754625363980) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150666052579047833768) (lf 8117540252421261557782) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3318163)))) (node (node (node (node (lf 1204359) (lf 3391859) (lf 1204359) (lf 1204359)) (node (lf 15637749925) (lf 8855355989767643299894) (lf 15637749925) (lf 15637749925)) (node (lf 16040845511) (lf 7305766414088694906892) (lf 16040845511) (lf 16040845511)) (node (lf 7584194605) (lf 7010510430214329516058) (lf 7584194605) (lf 7584194605))) (node (node (lf 112711552835723) (lf 837768490630152197) (lf 112711552835723) (lf 112711552835723)) (node (lf 12148170899) (lf 16643981396) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748167) (lf 8117288046444081840142) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007157) (lf 7305793446681575456800) (lf 2007157) (lf 2007157))) (node (node (lf 819738705199775878) (lf 1135030259721961477) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 136901614280873) (lf 1022435872735952918) (lf 136901614280873) (lf 136901614280873)) (node (lf 16980353229) (lf 6125039689778361270292) (lf 16980353229) (lf 16980353229)) (node (lf 211114554949728) (lf 8191246178216592326704) (lf 211114554949728) (lf 211114554949728))) (node (node (lf 6375530511) (lf 125355869110316) (lf 6375530511) (lf 6375530511)) (node (lf 12027664485213765386246) (lf 8559928838321111941132) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 134705543946405) (lf 8191048005539336503318) (lf 134705543946405) (lf 134705543946405)) (lf 3473719))) (node (node (node (lf 1351813) (lf 3506557) (lf 1351813) (lf 1351813)) (node (lf 24741897609229) (lf 8412634134196832010298) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027432137) (lf 5534689832924518449166) (lf 14027432137) (lf 14027432137)) (node (lf 9298240007367613317292) (lf 8117423161029972967450) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 3288473613) (lf 100064618512438) (lf 3288473613) (lf 3288473613)) (node (lf 12148170901) (lf 138553498501216) (lf 12148170901) (lf 12148170901)) (node (lf 9076798002144061472918) (lf 8117360104038119899150) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443547829) (lf 8560280130087163756576) (lf 16443547829) (lf 16443547829))) (node (node (lf 10268893333) (lf 16107217008) (lf 10268893333) (lf 10268893333)) (node (lf 105015911276699) (lf 1022438072430329888) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510338129) (lf 8560027921910960783380) (lf 6510338129) (lf 6510338129)) (node (lf 3178765) (lf 8191327247407931654200) (lf 3178765) (lf 3178765))) (node (node (lf 11476983971) (lf 1026932871938015278) (lf 11476983971) (lf 11476983971)) (node (lf 5973286981) (lf 5903633720499123699724) (lf 5973286981) (lf 5973286981)) (node (lf 9076870068535266394278) (lf 8191093041535610290198) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3195205))) (node (node (node (lf 1106053) (lf 837764097616855084) (lf 1106053) (lf 1106053)) (node (lf 130303739076749) (lf 9150611983537613340730) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 5903633721598635327502) (lf 1728595) (lf 1728595)) (node (lf 132507192074417) (lf 7010501426313609642016) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1204243) (lf 1080966174076698682) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 972854491970469900) (lf 101717107859607) (lf 101717107859607)) (node (lf 136903762043081) (lf 8117504219226196017166) (lf 136903762043081) (lf 136903762043081)) (node (lf 8121147481) (lf 8117504231320823922724) (lf 8121147481) (lf 8121147481))) (node (node (lf 102264984453258) (lf 6715425585324827770924) (lf 102264984453258) (lf 102264984453258)) (node (lf 12819316918) (lf 1022418282294476848) (lf 12819316918) (lf 12819316918)) (node (lf 123710025179345) (lf 8560117993903508357140) (lf 123710025179345) (lf 123710025179345)) (node (lf 3490079) (lf 8117540277710028996676) (lf 3490079) (lf 3490079))) (node (node (lf 6641602578041397330052) (lf 100067638165556) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 51132458688581) (lf 7969687071156861091852) (lf 51132458688581) (lf 51132458688581)) (node (lf 136904835915945) (lf 7674701301061115166742) (lf 136904835915945) (lf 136904835915945)) (lf 3490133))) (node (node (node (lf 1006739467) (lf 1116987274514333740) (lf 1006739467) (lf 1006739467)) (node (lf 11879686313) (lf 8855464088253328293964) (lf 11879686313) (lf 11879686313)) (node (lf 102762089264516544363790356) (lf 7010456380421731205134) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 974931) (lf 8117360113933724549152) (lf 974931) (lf 974931))) (node (node (lf 5704458261) (lf 13690830853) (lf 5704458261) (lf 5704458261)) (node (lf 66524279136309) (lf 1022421578950361108) (lf 66524279136309) (lf 66524279136309)) (node (lf 14899970202) (lf 7969669061156398088212) (lf 14899970202) (lf 14899970202)) (node (lf 1121531563521802424) (lf 8117423167627042734118) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 2214813711) (lf 9150422824656682041388) (lf 2214813711) (lf 2214813711)) (node (lf 1613893) (lf 1044959921408114758) (lf 1613893) (lf 1613893)) (node (lf 1876195) (lf 8117540251321749930004) (lf 1876195) (lf 1876195)) (lf 3408175)) (node (node (lf 2751782949) (lf 12080283700) (lf 2751782949) (lf 2751782949)) (node (lf 130306155323533) (lf 7010501415318493364236) (lf 130306155323533) (lf 130306155323533)) (node (lf 892971) (lf 8560289131788860375062) (lf 892971) (lf 892971)) (lf 3391845))))) (node (node (node (node (node (lf 155659) (lf 3359079) (lf 155659) (lf 155659)) (node (lf 3825541157) (lf 8855464075059188760628) (lf 3825541157) (lf 3825541157)) (node (lf 990906280989720716) (lf 7010555458514021908492) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1958125) (lf 7010483408616565243930) (lf 1958125) (lf 1958125))) (node (node (lf 10403045515) (lf 98965106622510) (lf 10403045515) (lf 10403045515)) (node (lf 16174686377) (lf 131955086458956) (lf 16174686377) (lf 16174686377)) (node (lf 1761367) (lf 8117261024846317568014) (lf 1761367) (lf 1761367)) (node (lf 2023669) (lf 7969822190140798730272) (lf 2023669) (lf 2023669))) (node (node (lf 83572884127876) (lf 125351037140997) (lf 83572884127876) (lf 83572884127876)) (node (lf 11511308765289616048152) (lf 990873288526495764) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 68725987057749) (lf 6125012668180596998164) (lf 68725987057749) (lf 68725987057749)) (node (lf 1007675) (lf 8117396151526836600880) (lf 1007675) (lf 1007675))) (node (node (lf 6375612439) (lf 8855355984270085161004) (lf 6375612439) (lf 6375612439)) (node (lf 55531042086981) (lf 1044959923018727518) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139018789) (lf 8560289130689348747284) (lf 57731139018789) (lf 57731139018789)) (lf 3260721))) (node (node (node (lf 1597579) (lf 3252619) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 8265105215404137693238) (lf 1400875) (lf 1400875)) (node (lf 122059750949006) (lf 8560145011103226118156) (lf 122059750949006) (lf 122059750949006)) (node (lf 8389500973) (lf 7969786158045244817434) (lf 8389500973) (lf 8389500973))) (node (node (lf 918828891447050372) (lf 1026919677798285317) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12550824083) (lf 125358687682646) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415303) (lf 7305649321597894688782) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389566565) (lf 8117459193125526880288) (lf 8389566565) (lf 8389566565))) (node (node (lf 1253401) (lf 1117018059967332357) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 1022408385213284378) (lf 1531963) (lf 1531963)) (node (lf 15101321431) (lf 7305631310497920057364) (lf 15101321431) (lf 15101321431)) (node (lf 3416479) (lf 8560262124484747264048) (lf 3416479) (lf 3416479))) (node (node (lf 270361) (lf 819754091852234798) (lf 270361) (lf 270361)) (node (lf 14430036163) (lf 6493920523659648335884) (lf 14430036163) (lf 14430036163)) (node (lf 9003074083391570215076) (lf 7010483406417541988374) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3277113))) (node (node (node (lf 581639) (lf 3277185) (lf 581639) (lf 581639)) (node (lf 11068532857727317475340) (lf 1026922976333430842) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16174948553) (lf 6493920524759159963662) (lf 16174948553) (lf 16174948553)) (node (lf 16175194343) (lf 8117504225823265783834) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956877) (lf 12214902838) (lf 9731956877) (lf 9731956877)) (node (lf 9002839869819446395028) (lf 131956831289446) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526426882133) (lf 8117396132835138928654) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147447) (lf 6789194542823244169252) (lf 8121147447) (lf 8121147447))) (node (node (lf 12416393365) (lf 16643981319) (lf 12416393365) (lf 12416393365)) (node (lf 2072763) (lf 1022421580024102948) (lf 2072763) (lf 2072763)) (node (lf 6510321745) (lf 6789194534027151147028) (lf 6510321745) (lf 6510321745)) (node (lf 3211535) (lf 8117450202418946539582) (lf 3211535) (lf 3211535))) (node (node (lf 55528357404707) (lf 688174) (lf 55528357404707) (lf 55528357404707)) (node (lf 13490512069) (lf 7969669056758351577100) (lf 13490512069) (lf 13490512069)) (node (lf 66527500755045) (lf 7010555464011580047382) (lf 66527500755045) (lf 66527500755045)) (lf 3342663))) (node (node (node (lf 1187973) (lf 94563637493767) (lf 1187973) (lf 1187973)) (node (lf 34637904994319) (lf 138550948364346) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430134467) (lf 7231799294908138962958) (lf 14430134467) (lf 14430134467)) (node (lf 132506789224625) (lf 6494001599448057430048) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12013707411) (lf 12482723845) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 1022401787338113038) (lf 100617327796375) (lf 100617327796375)) (node (lf 1008925627905540248) (lf 8560280120191559106574) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 66527500640313) (lf 7969786164642314584102) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6241345557) (lf 8855247897879028072492) (lf 6241345557) (lf 6241345557)) (node (lf 1515697) (lf 1022421581366280248) (lf 1515697) (lf 1515697)) (node (lf 123709890896033) (lf 8117423157731438084116) (lf 123709890896033) (lf 123709890896033)) (node (lf 3260709) (lf 8117540278809540624454) (lf 3260709) (lf 3260709))) (node (node (lf 1368103) (lf 8855274923874838855732) (lf 1368103) (lf 1368103)) (node (lf 51132458639373) (lf 6125039685380314759180) (lf 51132458639373) (lf 51132458639373)) (node (lf 136904835899561) (lf 7969876227838769135638) (lf 136904835899561) (lf 136904835899561)) (lf 3490135)))) (node (node (node (node (lf 548899) (lf 3309929) (lf 548899) (lf 548899)) (node (lf 7046897705) (lf 136351522422836) (lf 7046897705) (lf 7046897705)) (node (lf 8707854109071898083468) (lf 8191147079233580695564) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958059) (lf 7969714100451206758426) (lf 1958059) (lf 1958059))) (node (node (lf 1155085) (lf 125353251864622) (lf 1155085) (lf 1155085)) (node (lf 3691421747) (lf 1080987063388209236) (lf 3691421747) (lf 3691421747)) (node (lf 47834326425623) (lf 6125039686479826386958) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023651) (lf 7231979448788838760480) (lf 2023651) (lf 2023651))) (node (node (lf 1237015) (lf 688133) (lf 1237015) (lf 1237015)) (node (lf 12416639129) (lf 1022405086409916438) (lf 12416639129) (lf 12416639129)) (node (lf 8389402717) (lf 7305604288900155785236) (lf 8389402717) (lf 8389402717)) (node (lf 16980484317) (lf 8117423173124600873008) (lf 16980484317) (lf 16980484317))) (node (node (lf 1812127759) (lf 1008900880974118956) (lf 1812127759) (lf 1812127759)) (node (lf 125907840344261) (lf 5903597691702104670220) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678076771388835266596) (lf 6789095455934860443670) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391797))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234467) (lf 125356540198966) (lf 11611234467) (lf 11611234467)) (node (lf 1712209) (lf 8191291194421656813580) (lf 1712209) (lf 1712209)) (node (lf 16175177933) (lf 7010591495007622332442) (lf 16175177933) (lf 16175177933))) (node (node (lf 79174434898054) (lf 1135006070465789957) (lf 79174434898054) (lf 79174434898054)) (node (lf 31339638464533) (lf 136353804124246) (lf 31339638464533) (lf 31339638464533)) (node (lf 118211661586583) (lf 7305658328797149446158) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852564533) (lf 8117504229121800667168) (lf 7852564533) (lf 7852564533))) (node (node (lf 5972893719) (lf 15301910628) (lf 5972893719) (lf 5972893719)) (node (lf 11585104749883086422042) (lf 1022407286104293408) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1843297) (lf 8191075026037589147668) (lf 1843297) (lf 1843297)) (node (lf 3383707) (lf 7231979461982978293816) (lf 3383707) (lf 3383707))) (node (node (lf 15100813457) (lf 100061195714606) (lf 15100813457) (lf 15100813457)) (node (lf 8486466154191170060422) (lf 7305577262904345001996) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214782563847118798886) (lf 7969714098252183502870) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391803))) (node (node (node (lf 1630343) (lf 94567060062252) (lf 1630343) (lf 1630343)) (node (lf 11611234445) (lf 8265105217603160948794) (lf 11611234445) (lf 11611234445)) (node (lf 123709085556937) (lf 7305577264003856629774) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584194609) (lf 8191327230915257237530) (lf 7584194609) (lf 7584194609))) (node (node (lf 10805715085) (lf 102260219002885) (lf 10805715085) (lf 10805715085)) (node (lf 31339772698647) (lf 138554572243056) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526963769429) (lf 8117423154432903200782) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130791) (lf 7231979450987862016036) (lf 16712130791) (lf 16712130791))) (node (node (lf 14564139161) (lf 16912449543) (lf 14564139161) (lf 14564139161)) (node (lf 138550948823212) (lf 1044959919126413348) (lf 138550948823212) (lf 138550948823212)) (node (lf 53332287299617) (lf 8117360107336654782484) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277079) (lf 8191291221909447508030) (lf 3277079) (lf 3277079))) (node (node (lf 88253503491431971867082756) (lf 15435874350) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14027399365) (lf 6051225687487578062860) (lf 14027399365) (lf 14027399365)) (node (lf 108807751488355205353373736) (lf 8560081966206000955414) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3490125))) (node (node (node (lf 1253521) (lf 1026915281966759980) (lf 1253521) (lf 1253521)) (node (lf 91277957943849737030778894) (lf 1117004865827668044) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 48933972369477) (lf 8117243010447808053262) (lf 48933972369477) (lf 48933972369477)) (node (lf 1085498367919390896) (lf 8191102054232423186464) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14161207443) (lf 112159112200268) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 675621314609987604) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1117015867454455960) (lf 6124994653782087483412) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 136905775325369) (lf 7010591501604692099110) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6241394701) (lf 7527091331768779194412) (lf 6241394701) (lf 6241394701)) (node (lf 104465954111648) (lf 1044959920468590648) (lf 104465954111648) (lf 104465954111648)) (node (lf 1013431976714764448) (lf 8191237155624174780436) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3260711) (lf 8191327260602071187536) (lf 3260711) (lf 3260711))) (node (node (lf 127005875298467) (lf 8855355988668131672116) (lf 127005875298467) (lf 127005875298467)) (node (lf 100344827939107644646129676) (lf 7231844329804901122060) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9150666052579048063144) (lf 8117504223624242528278) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3277145)))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 1335429) (lf 1335429)) (node (lf 15637749927) (lf 8412553067204515938358) (lf 15637749927) (lf 15637749927)) (node (lf 16040845521) (lf 8117396131735627300876) (lf 16040845521) (lf 16040845521)) (node (lf 7584194661) (lf 7010501423015074758682) (lf 7584194661) (lf 7584194661))) (node (node (lf 5167751181) (lf 1105966) (lf 5167751181) (lf 5167751181)) (node (lf 12282405043) (lf 15301640276) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151126) (lf 7231844330904412749838) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1859763) (lf 8117423164328507850784) (lf 1859763) (lf 1859763))) (node (node (lf 118207768879251) (lf 14362386518) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416622761) (lf 1022418280549646358) (lf 12416622761) (lf 12416622761)) (node (lf 8389369933) (lf 8191048004439824875540) (lf 8389369933) (lf 8389369933)) (node (lf 8389533793) (lf 8117450194722365145136) (lf 8389533793) (lf 8389533793))) (node (node (lf 6375563279) (lf 117659287601196) (lf 6375563279) (lf 6375563279)) (node (lf 1026932878448541828) (lf 7674485122781442850828) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 134705812644037) (lf 7674539171474529533974) (lf 134705812644037) (lf 134705812644037)) (lf 3522869))) (node (node (node (lf 565253) (lf 3416479) (lf 565253) (lf 565253)) (node (lf 12550758539) (lf 138550679928886) (lf 12550758539) (lf 12550758539)) (node (lf 12396716465226405969936) (lf 8191345237617185357836) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 15906676909) (lf 7305766421785276301338) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288473615) (lf 12080701492) (lf 3288473615) (lf 3288473615)) (node (lf 11363716796102272647188) (lf 126458870415456) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 8191327264458147414166) (lf 7231916388498450808846) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712114357) (lf 8191327234213792120864) (lf 16712114357) (lf 16712114357))) (node (node (lf 3825475609) (lf 15436144742) (lf 3825475609) (lf 3825475609)) (node (lf 12819325083) (lf 1022421579755667488) (lf 12819325083) (lf 12819325083)) (node (lf 53332690018385) (lf 7969732111551181389844) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260681) (lf 8560145035292481929272) (lf 3260681) (lf 3260681))) (node (node (lf 11208532131) (lf 1026922976333217838) (lf 11208532131) (lf 11208532131)) (node (lf 5973286983) (lf 8191020978444014092300) (lf 5973286983) (lf 5973286983)) (node (lf 135805324288199) (lf 6125057705276382412822) (lf 135805324288199) (lf 135805324288199)) (lf 3522875))) (node (node (node (lf 598041) (lf 819749699107340332) (lf 598041) (lf 598041)) (node (lf 15906250925) (lf 9298167921729048674362) (lf 15906250925) (lf 15906250925)) (node (lf 132506252353737) (lf 8191020979543525720078) (lf 132506252353737) (lf 132506252353737)) (node (lf 7583965233) (lf 6125057710773940551712) (lf 7583965233) (lf 7583965233))) (node (node (lf 14027071633) (lf 1026922976333217799) (lf 14027071633) (lf 14027071633)) (node (lf 93696104730988573316399126) (lf 1022405085738827788) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709622509769) (lf 7969885230639977381902) (lf 123709622509769) (lf 123709622509769)) (node (lf 16577781943) (lf 8191210142822503530532) (lf 16577781943) (lf 16577781943))) (node (node (lf 3959644171) (lf 94563637510188) (lf 3959644171) (lf 3959644171)) (node (lf 4228341807) (lf 1022424878693253158) (lf 4228341807) (lf 4228341807)) (node (lf 123710025212121) (lf 7969822183543728963604) (lf 123710025212121) (lf 123710025212121)) (node (lf 3490077) (lf 8191345265104976052286) (lf 3490077) (lf 3490077))) (node (node (lf 125905424130211) (lf 6863008549512073887796) (lf 125905424130211) (lf 125905424130211)) (node (lf 15638077641) (lf 7010456379322219577356) (lf 15638077641) (lf 15638077641)) (node (lf 132506789404873) (lf 8117396137233185439766) (lf 132506789404873) (lf 132506789404873)) (lf 3375445))) (node (node (node (lf 1646745) (lf 1080958477495304236) (lf 1646745) (lf 1646745)) (node (lf 11215841098488869093392) (lf 117661435084876) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48933972254741) (lf 6125012664882062114830) (lf 48933972254741) (lf 48933972254741)) (node (lf 958547) (lf 7305703374689027883040) (lf 958547) (lf 958547))) (node (node (lf 1220629) (lf 1080976068271767557) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 1022408384810631188) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14967005339) (lf 7231799298206673846292) (lf 14967005339) (lf 14967005339)) (node (lf 136904835801273) (lf 7231979452087373643814) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1279072873453092876) (lf 7527109346167288709164) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 14161584323) (lf 1022431477776384068) (lf 14161584323) (lf 14161584323)) (node (lf 1859683) (lf 8117504222524730900500) (lf 1859683) (lf 1859683)) (node (lf 3457325) (lf 8191345279398627213400) (lf 3457325) (lf 3457325))) (node (node (lf 1035927981128999046) (lf 1026919677798547508) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 114912724033677) (lf 8117288045344570212364) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052578913616040) (lf 8191327228716233981974) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3490145)))) (node (node (node (node (lf 1335431) (lf 3424627) (lf 1335431) (lf 1335431)) (node (lf 12416589993) (lf 9298077847537477845046) (lf 12416589993) (lf 12416589993)) (node (lf 14966907023) (lf 7674701295563557027852) (lf 14966907023) (lf 14966907023)) (node (lf 8389501029) (lf 8117315074638915878938) (lf 8389501029) (lf 8389501029))) (node (node (lf 112711552868493) (lf 918833285130780677) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550856883) (lf 16912449620) (lf 12550856883) (lf 12550856883)) (node (lf 119311441748119) (lf 8191075022739054264334) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389599349) (lf 7674728328156437577760) (lf 8389599349) (lf 8389599349))) (node (node (lf 963853893275631750) (lf 15033475168) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 136901614280857) (lf 1022439171270885398) (lf 136901614280857) (lf 136901614280857)) (node (lf 139103322218701) (lf 6493974571253223391252) (lf 139103322218701) (lf 139103322218701)) (node (lf 1729450434685173856) (lf 8560181059691454447664) (lf 1729450434685173856) (lf 1729450434685173856))) (node (node (lf 6375858199) (lf 126455380754476) (lf 6375858199) (lf 6375858199)) (node (lf 98531217821732469624815622) (lf 5682263784414951669772) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074085041039229124) (lf 8559982887014198624278) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3522871))) (node (node (node (lf 1613957) (lf 3539325) (lf 1613957) (lf 1613957)) (node (lf 26941055082509) (lf 8855355991966666555450) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206733) (lf 5682263785514463297550) (lf 15101206733) (lf 15101206733)) (node (lf 1957999) (lf 8191210137324945391642) (lf 1957999) (lf 1957999))) (node (node (lf 5435957261) (lf 1008906381149601846) (lf 5435957261) (lf 5435957261)) (node (lf 12416622741) (lf 126459138850916) (lf 12416622741) (lf 12416622741)) (node (lf 9076798001593970114710) (lf 8191147080333092323342) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135043461982748852) (lf 8560289137286418513952) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 10805780631) (lf 16107044871) (lf 10805780631) (lf 10805780631)) (node (lf 105015911211163) (lf 1044959918857977888) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332689952801) (lf 6494001592850987663380) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195149) (lf 8191345261806441168952) (lf 3195149) (lf 3195149))) (node (node (lf 12013854883) (lf 1080976068271767598) (lf 12013854883) (lf 12013854883)) (node (lf 7047028805) (lf 6124994649384040972300) (lf 7047028805) (lf 7047028805)) (node (lf 9076843046387410583718) (lf 7010510428015306260502) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3342661))) (node (node (node (lf 1187975) (lf 918828887084204037) (lf 1187975) (lf 1187975)) (node (lf 15906218125) (lf 125356808634426) (lf 15906218125) (lf 15906218125)) (node (lf 5839167571) (lf 6124994650483552600078) (lf 5839167571) (lf 5839167571)) (node (lf 132507191877809) (lf 7674584212968361459744) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1543675923) (lf 1116994970222804997) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669479) (lf 1022435872064864268) (lf 135802102669479) (lf 135802102669479)) (node (lf 136903762043033) (lf 8191291195521168441358) (lf 136903762043033) (lf 136903762043033)) (node (lf 8121147449) (lf 8117540260117842952228) (lf 8121147449) (lf 8121147449))) (node (node (lf 2214813717) (lf 6862999537914772619308) (lf 2214813717) (lf 2214813717)) (node (lf 1564857) (lf 1022424879364341808) (lf 1564857) (lf 1564857)) (node (lf 123710025179297) (lf 7231979442191768993812) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522847) (lf 8191327254005001420868) (lf 3522847) (lf 3522847))) (node (node (lf 8412490009117514285188) (lf 7527109350565335220276) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 42336231399437) (lf 8117261023746805940236) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803301) (lf 7969849206241004863510) (lf 136905372803301) (lf 136905372803301)) (lf 3539285))) (node (node (node (lf 1812045835) (lf 1135001672419213317) (lf 1812045835) (lf 1812045835)) (node (lf 132503030833321) (lf 9150611993433217990732) (lf 132503030833321) (lf 132503030833321)) (node (lf 102762974726248130400632852) (lf 7231817309306648477710) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 811091) (lf 8191147090228696973344) (lf 811091) (lf 811091))) (node (node (lf 5704687637) (lf 13691297868) (lf 5704687637) (lf 5704687637)) (node (lf 11511025036863824265240) (lf 1022431474555158548) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14765670554) (lf 8117243013746342936596) (lf 14765670554) (lf 14765670554)) (node (lf 9187586568371679461560) (lf 8191210143922015158310) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 4228128795) (lf 102266124582956) (lf 4228128795) (lf 4228128795)) (node (lf 42336097181763) (lf 1022435876628267088) (lf 42336097181763) (lf 42336097181763)) (node (lf 1892579) (lf 8191327227616722354196) (lf 1892579) (lf 1892579)) (lf 3457327)) (node (node (lf 3288670247) (lf 9150548929844295155764) (lf 3288670247) (lf 3288670247)) (node (lf 121509793800333) (lf 8117306059743079727116) (lf 121509793800333) (lf 121509793800333)) (node (lf 811083) (lf 6051252716781923729434) (lf 811083) (lf 811083)) (lf 3424613))))) (node (node (node (node (node (lf 286731) (lf 3408231) (lf 286731) (lf 286731)) (node (lf 7046766629) (lf 125356405981236) (lf 7046766629) (lf 7046766629)) (node (lf 1062963875027648652) (lf 7231916387398939181068) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1941731) (lf 7231844337501482516506) (lf 1941731) (lf 1941731))) (node (node (lf 11476787339) (lf 102258474074117) (lf 11476787339) (lf 11476787339)) (node (lf 16174686353) (lf 136353133035596) (lf 16174686353) (lf 16174686353)) (node (lf 52232775721031) (lf 8191048001141289992206) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007267) (lf 8117396142730743578656) (lf 2007267) (lf 2007267))) (node (node (lf 810731505810817156) (lf 126452763508820) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416639157) (lf 1022438071625023508) (lf 12416639157) (lf 12416639157)) (node (lf 6510321749) (lf 6493947549655459119124) (lf 6510321749) (lf 6510321749)) (node (lf 2072701) (lf 8560118009296671146032) (lf 2072701) (lf 2072701))) (node (node (lf 4228128783) (lf 9150503889449974857772) (lf 4228128783) (lf 4228128783)) (node (lf 97926090784102505085681668) (lf 5460875833932270125068) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076773038304280644) (lf 5903651740395191353366) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3309873))) (node (node (node (lf 1335443) (lf 3424633) (lf 1335443) (lf 1335443)) (node (lf 3154485291) (lf 117659958689846) (lf 3154485291) (lf 3154485291)) (node (lf 130855843971214) (lf 8117450174931155845132) (lf 130855843971214) (lf 130855843971214)) (node (lf 7315497005) (lf 8117360110635189665818) (lf 7315497005) (lf 7315497005))) (node (node (lf 918828891648401540) (lf 1035926879402246196) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 6863008549520194945170) (lf 8855473100950141190230) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311441649815) (lf 8117306060842591354894) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566549) (lf 8191246169420499304480) (lf 8389566549) (lf 8389566549))) (node (node (lf 1677910037) (lf 1117018059967332359) (lf 1677910037) (lf 1677910037)) (node (lf 11585104751532957909034) (lf 1022413882771505178) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1843423) (lf 7674566191972782178324) (lf 1843423) (lf 1843423)) (node (lf 3449251) (lf 8191345257408394657840) (lf 3449251) (lf 3449251))) (node (node (lf 270353) (lf 837768490630152238) (lf 270353) (lf 270353)) (node (lf 15503777987) (lf 6789068428839538032652) (lf 15503777987) (lf 15503777987)) (node (lf 1892455) (lf 7231844335302459260950) (lf 1892455) (lf 1892455)) (lf 3309881))) (node (node (node (lf 1171591) (lf 3342721) (lf 1171591) (lf 1171591)) (node (lf 11879686315) (lf 1080966172667183162) (lf 11879686315) (lf 11879686315)) (node (lf 16175079633) (lf 6789068429939049660430) (lf 16175079633) (lf 16175079633)) (node (lf 1974511) (lf 8191291202118238208026) (lf 1974511) (lf 1974511))) (node (node (lf 10805715087) (lf 12214919222) (lf 10805715087) (lf 10805715087)) (node (lf 1499191) (lf 136354877866086) (lf 1499191) (lf 1499191)) (node (lf 53332287348809) (lf 8191183109130111352846) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986798679) (lf 8117360116132747804708) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563877013) (lf 16644104312) (lf 14563877013) (lf 14563877013)) (node (lf 1482925) (lf 1022424878559035428) (lf 1482925) (lf 1482925)) (node (lf 53332555735073) (lf 7010555462912068419604) (lf 53332555735073) (lf 53332555735073)) (node (lf 3244303) (lf 8191246185913173721150) (lf 3244303) (lf 3244303))) (node (node (lf 55528894275619) (lf 14362001454) (lf 55528894275619) (lf 55528894275619)) (node (lf 14027399367) (lf 8117243009348296425484) (lf 14027399367) (lf 14027399367)) (node (lf 66528037642343) (lf 7674638250666331865110) (lf 66528037642343) (lf 66528037642343)) (lf 3375437))) (node (node (node (lf 1253509) (lf 94567060373548) (lf 1253509) (lf 1253509)) (node (lf 34637770711055) (lf 963882476215369804) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430134419) (lf 7305586271203111387150) (lf 14430134419) (lf 14430134419)) (node (lf 1085498367919587536) (lf 6789149504627947126816) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14161191059) (lf 12483338298) (lf 14161191059) (lf 14161191059)) (node (lf 105015642742935) (lf 1022405085873045518) (lf 105015642742935) (lf 105015642742935)) (node (lf 1117015867454570648) (lf 8560289127390813863950) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 113643491687329514818043960) (lf 8117360117232259432486) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6241345549) (lf 9150395803058917769260) (lf 6241345549) (lf 6241345549)) (node (lf 1515681) (lf 1022431476971077688) (lf 1515681) (lf 1515681)) (node (lf 123709622460577) (lf 8191210134026410508308) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309861) (lf 8560262136579375169606) (lf 3309861) (lf 3309861))) (node (node (lf 56628540203047) (lf 102266661453876) (lf 56628540203047) (lf 56628540203047)) (node (lf 100344827939109294114947140) (lf 6493974566855176880140) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136905372803273) (lf 8191237156723686408214) (lf 136905372803273) (lf 136905372803273)) (lf 3539287)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391851) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 138550545711156) (lf 11342766245) (lf 11342766245)) (node (lf 14966988999) (lf 8560081960708442816524) (lf 14966988999) (lf 14966988999)) (node (lf 1859755) (lf 8117288053041151606810) (lf 1859755) (lf 1859755))) (node (node (lf 5167489035) (lf 138546786975749) (lf 5167489035) (lf 5167489035)) (node (lf 3959857203) (lf 1135030259721961556) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 6493974567954688507918) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023635) (lf 7305766425083811184672) (lf 2023635) (lf 2023635))) (node (node (lf 5838921751) (lf 1089620) (lf 5838921751) (lf 5838921751)) (node (lf 16711622839) (lf 1022407285433204758) (lf 16711622839) (lf 16711622839)) (node (lf 68725718556749) (lf 7674539170375017906196) (lf 68725718556749) (lf 68725718556749)) (node (lf 139104597410012) (lf 8191210149419573297200) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 4228079639) (lf 1116987273641623596) (lf 4228079639) (lf 4228079639)) (node (lf 918844288368394372) (lf 6124958620587021942796) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 134706081112293) (lf 7010456384819777716246) (lf 134706081112293) (lf 134706081112293)) (lf 3424565))) (node (node (node (lf 106501) (lf 3219847) (lf 106501) (lf 106501)) (node (lf 12550774955) (lf 126456051843126) (lf 12550774955) (lf 12550774955)) (node (lf 62128917192781) (lf 8560226075896518934540) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177901) (lf 8117396139432208695322) (lf 16175177901) (lf 16175177901))) (node (node (lf 1187857) (lf 12080021509) (lf 1187857) (lf 1187857)) (node (lf 11363716797751741530148) (lf 138552827412566) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 122609976533143) (lf 8117315068041846112270) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852433461) (lf 8191291205416773091360) (lf 7852433461) (lf 7852433461))) (node (node (lf 2214797333) (lf 15301927012) (lf 2214797333) (lf 2214797333)) (node (lf 94905178124557991190806554) (lf 1022408385615937568) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332690051153) (lf 8560009907512451268628) (lf 53332690051153) (lf 53332690051153)) (node (lf 3178761) (lf 7674701319752812838968) (lf 3178761) (lf 3178761))) (node (node (lf 123156108083344) (lf 1008906378532012078) (lf 123156108083344) (lf 123156108083344)) (node (lf 1646665) (lf 7674512144379207122956) (lf 1646665) (lf 1646665)) (node (lf 108203214782563297027211302) (lf 8117288050842128351254) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3440955))) (node (node (node (lf 598023) (lf 810742494416699397) (lf 598023) (lf 598023)) (node (lf 11879686309) (lf 9150548933142830039098) (lf 11879686309) (lf 11879686309)) (node (lf 132506252353741) (lf 7674512145478718750734) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584161873) (lf 8191345245313766752282) (lf 7584161873) (lf 7584161873))) (node (node (lf 11879456909) (lf 1008908577555300357) (lf 11879456909) (lf 11879456909)) (node (lf 34638307581975) (lf 138555109113976) (lf 34638307581975) (lf 34638307581975)) (node (lf 103971162662587912732344344) (lf 8191210130727875624974) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16712130775) (lf 7674701308757696561188) (lf 16712130775) (lf 16712130775))) (node (node (lf 7969822190145161576596) (lf 16912539772) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1564735) (lf 1022413883576811558) (lf 1564735) (lf 1564735)) (node (lf 6510288929) (lf 8191147083631627206676) (lf 6510288929) (lf 6510288929)) (node (lf 3375389) (lf 8560226103384309628990) (lf 3375389) (lf 3375389))) (node (node (lf 88255274378863047984037892) (lf 16107044910) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564270277) (lf 6125012663782550487052) (lf 14564270277) (lf 14564270277)) (node (lf 132506789404901) (lf 7010591492808599076886) (lf 132506789404901) (lf 132506789404901)) (lf 3244369))) (node (node (node (lf 1384593) (lf 1026915279751708679) (lf 1384593) (lf 1384593)) (node (lf 1450033) (lf 13690896460) (lf 1450033) (lf 1450033)) (node (lf 46734814781461) (lf 8191029986742780477454) (lf 46734814781461) (lf 46734814781461)) (node (lf 1085498367650955440) (lf 6789194540624220913696) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12013756563) (lf 1008918473160097797) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 1022401787740766228) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967087315) (lf 6493929535256949604372) (lf 14967087315) (lf 14967087315)) (node (lf 136905641238745) (lf 7674674288259443916838) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 6241296397) (lf 8264961094718503436332) (lf 6241296397) (lf 6241296397)) (node (lf 1597507) (lf 1022431477373730878) (lf 1597507) (lf 1597507)) (node (lf 1013431976714698912) (lf 8560172037099036901396) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3375405) (lf 8560262142076933308496) (lf 3375405) (lf 3375405))) (node (node (lf 819747502366670982) (lf 112162266251316) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 100344827939109294114897932) (lf 7305631306099873546252) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8855486620552901755048) (lf 8191291199919214952470) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3293529)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (node (lf 11879653541) (lf 102266795671606) (lf 11879653541) (lf 11879653541)) (node (lf 14966988943) (lf 8191183108030599725068) (lf 14966988943) (lf 14966988943)) (node (lf 8389533805) (lf 8117306067439661121562) (lf 8389533805) (lf 8389533805))) (node (node (lf 81000834017446539126980612) (lf 819754091852234757) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550840499) (lf 15435874388) (lf 12550840499) (lf 12550840499)) (node (lf 103367511405016791359471638) (lf 7674566188674247294990) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1728691) (lf 8191210140623480274976) (lf 1728691) (lf 1728691))) (node (node (lf 118209782161559) (lf 14362402902) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416622745) (lf 1022421579084578838) (lf 12416622745) (lf 12416622745)) (node (lf 15101305037) (lf 8559982885914686996500) (lf 15101305037) (lf 15101305037)) (node (lf 8121098337) (lf 8191237171017337569328) (lf 8121098337) (lf 8121098337))) (node (node (lf 6375858203) (lf 8855446056262632734764) (lf 6375858203) (lf 6375858203)) (node (lf 1026932878649892996) (lf 8117206980551277395980) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 134705812644005) (lf 7969687076654419230742) (lf 134705812644005) (lf 134705812644005)) (lf 3408183))) (node (node (node (lf 1155205) (lf 3441021) (lf 1155205) (lf 1155205)) (node (lf 837764100167843978) (lf 918836584202731578) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12396716473473078755344) (lf 8560280119092047478796) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16980484301) (lf 7674701303260138422298) (lf 16980484301) (lf 16980484301))) (node (node (lf 5435957263) (lf 837769595174993974) (lf 5435957263) (lf 5435957263)) (node (lf 12416622771) (lf 131956428636256) (lf 12416622771) (lf 12416622771)) (node (lf 9076798002144061571222) (lf 7305703364793423233038) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980549861) (lf 8560262115688654241824) (lf 16980549861) (lf 16980549861))) (node (node (lf 5972959257) (lf 1135039055815114757) (lf 5972959257) (lf 5972959257)) (node (lf 12550824091) (lf 1022431475360464928) (lf 12550824091) (lf 12550824091)) (node (lf 6510338137) (lf 8117306064141126238228) (lf 6510338137) (lf 6510338137)) (node (lf 3293449) (lf 8117504242315940200504) (lf 3293449) (lf 3293449))) (node (node (lf 11476967587) (lf 12482723886) (lf 11476967587) (lf 11476967587)) (node (lf 7047028807) (lf 8559955859918876213260) (lf 7047028807) (lf 7047028807)) (node (lf 128108608413863) (lf 7010501420816051503126) (lf 128108608413863) (lf 128108608413863)) (lf 3350935))) (node (node (node (lf 598057) (lf 819749699241558060) (lf 598057) (lf 598057)) (node (lf 11611185293) (lf 123157785346106) (lf 11611185293) (lf 11611185293)) (node (lf 132506252353681) (lf 8559955861018387841038) (lf 132506252353681) (lf 132506252353681)) (node (lf 111225344864161882050265136) (lf 6493992592248802672672) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14027202705) (lf 1035930177802911802) (lf 14027202705) (lf 14027202705)) (node (lf 101717107957927) (lf 1022407284762116108) (lf 101717107957927) (lf 101717107957927)) (node (lf 136904298930391) (lf 8117459183229922230286) (lf 136904298930391) (lf 136904298930391)) (node (lf 16577650871) (lf 8560145024297365651492) (lf 16577650871) (lf 16577650871))) (node (node (lf 12550627475) (lf 1116987273641312300) (lf 12550627475) (lf 12550627475)) (node (lf 4228309039) (lf 1022435873809694758) (lf 4228309039) (lf 4228309039)) (node (lf 123710025212113) (lf 8117396136133673811988) (lf 123710025212113) (lf 123710025212113)) (node (lf 3522845) (lf 7674737355146901635140) (lf 3522845) (lf 3522845))) (node (node (lf 125905692565667) (lf 819754093865517108) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638143177) (lf 7305604284502109274124) (lf 15638143177) (lf 15638143177)) (node (lf 132506789404841) (lf 8191183113528157863958) (lf 132506789404841) (lf 132506789404841)) (lf 3424597))) (node (node (node (lf 1646761) (lf 1080958476085460999) (lf 1646761) (lf 1646761)) (node (lf 11216124826914795094032) (lf 9298167931624653324364) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 51132995510293) (lf 6493947546356924235790) (lf 51132995510293) (lf 51132995510293)) (node (lf 958515) (lf 7674638256163890004000) (lf 958515) (lf 958515))) (node (node (lf 3556941843) (lf 1080976068271767559) (lf 3556941843) (lf 3556941843)) (node (lf 9076653868811560468630) (lf 1022413882368851988) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14899970258) (lf 7305586274501646270484) (lf 14899970258) (lf 14899970258)) (node (lf 1121531563521933528) (lf 7674701309857208188966) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1279072873855746060) (lf 8264979109117012951084) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 14161600707) (lf 1044959921273897028) (lf 14161600707) (lf 14161600707)) (node (lf 827491) (lf 8191291198819703324692) (lf 827491) (lf 827491)) (node (lf 3506477) (lf 8560289168072744091736) (lf 3506477) (lf 3506477))) (node (node (lf 1035927981061849222) (lf 1080962874132299828) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306960662733) (lf 8191075021639542636556) (lf 130306960662733) (lf 130306960662733)) (node (lf 893027) (lf 8191345243114743496726) (lf 893027) (lf 893027)) (lf 3514795)))) (node (node (node (node (lf 1597575) (lf 3473779) (lf 1597575) (lf 1597575)) (node (lf 15637815465) (lf 112162400469046) (lf 15637815465) (lf 15637815465)) (node (lf 16040648847) (lf 7969849200743446724620) (lf 16040648847) (lf 16040648847)) (node (lf 7315693645) (lf 8560036932408750424090) (lf 7315693645) (lf 7315693645))) (node (node (lf 774698310208405636) (lf 918833289090400308) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12282388643) (lf 8855446079352376918102) (lf 12282388643) (lf 12282388643)) (node (lf 122610110881991) (lf 8560009904213916385294) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121131109) (lf 8117450185926272122912) (lf 8121131109) (lf 8121131109))) (node (node (lf 7896026202252887867526) (lf 15033491552) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16711622825) (lf 1044959918186889238) (lf 16711622825) (lf 16711622825)) (node (lf 138553499295948) (lf 6789122476433113088020) (lf 138553499295948) (lf 138553499295948)) (node (lf 3162371) (lf 7969930285327948841008) (lf 3162371) (lf 3162371))) (node (node (lf 6375858191) (lf 131952938975276) (lf 6375858191) (lf 6375858191)) (node (lf 12027736550504384708614) (lf 5903624713299868942348) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9003074085041039229092) (lf 6125039690877872898070) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3178809))) (node (node (node (lf 122887) (lf 3383707) (lf 122887) (lf 122887)) (node (lf 11068532859376786292772) (lf 9150503897146556252218) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16174948557) (lf 5903624714399380570126) (lf 16174948557) (lf 16174948557)) (node (lf 7584211047) (lf 8560145018799807512602) (lf 7584211047) (lf 7584211047))) (node (node (lf 3288604689) (lf 1026920779524898870) (lf 3288604689) (lf 3288604689)) (node (lf 16443187381) (lf 131956697071716) (lf 16443187381) (lf 16443187381)) (node (lf 1777753) (lf 8560081961807954444302) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 6789149506826970382372) (lf 2023543) (lf 2023543))) (node (node (lf 12416393367) (lf 16107233392) (lf 12416393367) (lf 12416393367)) (node (lf 855786745484361882) (lf 1022408385884373028) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510338081) (lf 6789149498030877360148) (lf 6510338081) (lf 6510338081)) (node (lf 3244301) (lf 8560289150480558047288) (lf 3244301) (lf 3244301))) (node (node (lf 12013887651) (lf 13690830894) (lf 12013887651) (lf 12013887651)) (node (lf 5973352521) (lf 6789077436038792790028) (lf 5973352521) (lf 5973352521)) (node (lf 9076870067985174806694) (lf 7674593214670058078230) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3162439))) (node (node (node (lf 1253511) (lf 918828887084204039) (lf 1253511) (lf 1253511)) (node (lf 8707655931444491223180) (lf 126456320278586) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5704933443) (lf 6493929531958414721038) (lf 5704933443) (lf 5704933443)) (node (lf 132507057856721) (lf 7969732118148251156512) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1812111379) (lf 1116994971095728186) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669463) (lf 1022438071088152588) (lf 135802102669463) (lf 135802102669463)) (node (lf 136904298930377) (lf 8560226076996030562318) (lf 136904298930377) (lf 136904298930377)) (node (lf 8121032793) (lf 8560289139485441769508) (lf 8121032793) (lf 8121032793))) (node (node (lf 2214813709) (lf 7527082324569524437036) (lf 2214813709) (lf 2214813709)) (node (lf 1564849) (lf 1022435874480783408) (lf 1564849) (lf 1564849)) (node (lf 123710025113761) (lf 7305766418486741418004) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178789) (lf 8560262135479863541828) (lf 3178789) (lf 3178789))) (node (node (lf 8412526037914533249156) (lf 837768492375031860) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 51132727140421) (lf 8191048000041778364428) (lf 51132727140421) (lf 51132727140421)) (node (lf 132506789388489) (lf 8117423158830949711894) (lf 132506789388489) (lf 132506789388489)) (lf 3359063))) (node (node (node (lf 9597722763) (lf 11543085061) (lf 9597722763) (lf 9597722763)) (node (lf 11879686289) (lf 125358016593996) (lf 11879686289) (lf 11879686289)) (node (lf 102762974708232082422267924) (lf 7305604285601620901902) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 811059) (lf 8560081971703559094304) (lf 811059) (lf 811059))) (node (node (lf 83418980840614172431630340) (lf 13691314252) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11511308765289750364184) (lf 972858890016981012) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 14899888282) (lf 8191029990041315360788) (lf 14899888282) (lf 14899888282)) (node (lf 1121531562716496056) (lf 8560145025396877279270) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 6375612443) (lf 918828887621337132) (lf 6375612443) (lf 6375612443)) (node (lf 55530236715075) (lf 1044959922079203408) (lf 55530236715075) (lf 55530236715075)) (node (lf 1859779) (lf 8560262109091584475156) (lf 1859779) (lf 1859779)) (lf 3522863)) (node (node (lf 3825541159) (lf 117659824472116) (lf 3825541159) (lf 3825541159)) (node (lf 130305886822541) (lf 6494001588452941152268) (lf 130305886822541) (lf 130305886822541)) (node (lf 811051) (lf 6125039693076896153626) (lf 811051) (lf 811051)) (lf 3457381))))) (node (node (node (node (node (lf 548875) (lf 3457383) (lf 548875) (lf 548875)) (node (lf 3825606697) (lf 126455917625396) (lf 3825606697) (lf 3825606697)) (node (lf 1062970472298815628) (lf 7674638245168773726220) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1941675) (lf 7305631313796454940698) (lf 1941675) (lf 1941675))) (node (node (lf 11476885643) (lf 102263507337262) (lf 11476885643) (lf 11476885643)) (node (lf 1080961228892078224) (lf 138552156323916) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 52232775720983) (lf 8559982882616152113166) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007251) (lf 8191183119025716002848) (lf 2007251) (lf 2007251))) (node (node (lf 98966046916740) (lf 131948912214021) (lf 98966046916740) (lf 98966046916740)) (node (lf 136901614297269) (lf 1044959918052671508) (lf 136901614297269) (lf 136901614297269)) (node (lf 68725987057741) (lf 6789095454835348815892) (lf 68725987057741) (lf 68725987057741)) (node (lf 14020088513050675347548) (lf 7674701315354766327856) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 6375612431) (lf 112161729380396) (lf 6375612431) (lf 6375612431)) (node (lf 97926681079912863791333380) (lf 5534662810227242549260) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076773038304280612) (lf 6125012669280108625942) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3326257))) (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (node (lf 3959791659) (lf 123157516910646) (lf 3959791659) (lf 3959791659)) (node (lf 130856783577230) (lf 8117459182130410602508) (lf 130856783577230) (lf 130856783577230)) (node (lf 16175177957) (lf 8191147086930162090010) (lf 16175177957) (lf 16175177957))) (node (node (lf 1171471) (lf 1080962874132037637) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 126458199326806) (lf 1482805) (lf 1482805)) (node (lf 135804250415255) (lf 8191093037137563779086) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389566517) (lf 8560181050895361425440) (lf 8389566517) (lf 8389566517))) (node (node (lf 2214797335) (lf 1135032458745249797) (lf 2214797335) (lf 2214797335)) (node (lf 11585104751532957909018) (lf 1022418280818081818) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101321431) (lf 7969714097152671875092) (lf 15101321431) (lf 15101321431)) (node (lf 3514795) (lf 8560280138883256778800) (lf 3514795) (lf 3514795))) (node (node (lf 794657) (lf 918833285130780718) (lf 794657) (lf 794657)) (node (lf 127008023044291) (lf 7010429357724455305228) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273252903) (lf 7305631311597431685142) (lf 57731273252903) (lf 57731273252903)) (lf 3326265))) (node (node (node (lf 1237127) (lf 94561087356933) (lf 1237127) (lf 1237127)) (node (lf 97318390292621) (lf 1116994970223018042) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101206673) (lf 7010429358823966933006) (lf 15101206673) (lf 15101206673)) (node (lf 1958119) (lf 8560226083593100328986) (lf 1958119) (lf 1958119))) (node (node (lf 11879456911) (lf 918836583665713157) (lf 11879456911) (lf 11879456911)) (node (lf 34638441930791) (lf 138553901154406) (lf 34638441930791) (lf 34638441930791)) (node (lf 66526963769431) (lf 7674701296663068655630) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986798647) (lf 7010591500505180471332) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416458905) (lf 16912449541) (lf 12416458905) (lf 12416458905)) (node (lf 2072757) (lf 1022431475628900388) (lf 2072757) (lf 2072757)) (node (lf 6510321697) (lf 7674638249566820237332) (lf 6510321697) (lf 6510321697)) (node (lf 3195157) (lf 7969930293024530235454) (lf 3195157) (lf 3195157))) (node (node (lf 55528894308389) (lf 15033172014) (lf 55528894308389) (lf 55528894308389)) (node (lf 14564270279) (lf 8191029985643268849676) (lf 14564270279) (lf 14564270279)) (node (lf 66528037642341) (lf 8117360108436166410262) (lf 66528037642341) (lf 66528037642341)) (lf 3440973))) (node (node (node (lf 1384581) (lf 1008900880973791237) (lf 1384581) (lf 1384581)) (node (lf 91277957943850287122169894) (lf 1008918473160163404) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1728707) (lf 7674521152677973508110) (lf 1728707) (lf 1728707)) (node (lf 1085498367919587504) (lf 7010510433512864399392) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10403111059) (lf 12483354682) (lf 10403111059) (lf 10403111059)) (node (lf 135802505322663) (lf 1022407284896333838) (lf 135802505322663) (lf 135802505322663)) (node (lf 1117012018962432152) (lf 5682272796012252938260) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 136905775456473) (lf 8191147093527231856678) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 2214764557) (lf 98967589650476) (lf 2214764557) (lf 2214764557)) (node (lf 1450145) (lf 1022435875017654328) (lf 1450145) (lf 1450145)) (node (lf 1013431976714764496) (lf 8560145015501272629268) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3162407) (lf 8560289158177139441734) (lf 3162407) (lf 3162407))) (node (node (lf 88858040197222780681601030) (lf 918833285667848244) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100344237589254090412032012) (lf 6789122472035066576908) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136905372803241) (lf 8117459187627968741398) (lf 136905372803241) (lf 136905372803241)) (lf 3178841)))) (node (node (node (node (lf 1138821) (lf 3457387) (lf 1138821) (lf 1138821)) (node (lf 11879653543) (lf 7527109351664846848054) (lf 11879653543) (lf 11879653543)) (node (lf 16040730823) (lf 7010591487311040937996) (lf 16040730823) (lf 16040730823)) (node (lf 130857723248810) (lf 8191075029336124031002) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 3020038157) (lf 376837) (lf 3020038157) (lf 3020038157)) (node (lf 3557187603) (lf 15033172052) (lf 3557187603) (lf 3557187603)) (node (lf 65427317907479) (lf 6789122473134578204686) (lf 65427317907479) (lf 65427317907479)) (node (lf 2023603) (lf 7674701306558673305632) (lf 2023603) (lf 2023603))) (node (node (lf 84023517546404981246148614) (lf 1106004) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 136901614297257) (lf 1022408384944848918) (lf 136901614297257) (lf 136901614297257)) (node (lf 6241820749) (lf 7969687075554907602964) (lf 6241820749) (lf 6241820749)) (node (lf 8389599345) (lf 8560145030894435418160) (lf 8389599345) (lf 8389599345))) (node (node (lf 6375563287) (lf 11543412780) (lf 6375563287) (lf 6375563287)) (node (lf 8412634141899923931268) (lf 6493893502061884063756) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307766132933) (lf 7231817313704694988822) (lf 130307766132933) (lf 130307766132933)) (lf 3473717))) (node (node (node (lf 172037) (lf 3375485) (lf 172037) (lf 172037)) (node (lf 11611234443) (lf 131953610063926) (lf 11611234443) (lf 11611234443)) (node (lf 12396716473473078755400) (lf 8117540246923703418892) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16980484325) (lf 8191183115727181119514) (lf 16980484325) (lf 16980484325))) (node (node (lf 1140973581) (lf 12080685108) (lf 1140973581) (lf 1140973581)) (node (lf 11363716797751741530132) (lf 9298185957018279116896) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 135804653068439) (lf 8191102044336818536462) (lf 135804653068439) (lf 135804653068439)) (node (lf 16980582645) (lf 8560226086891635212320) (lf 16980582645) (lf 16980582645))) (node (node (lf 3825410069) (lf 15435874309) (lf 3825410069) (lf 3825410069)) (node (lf 12819325107) (lf 1022413883174158368) (lf 12819325107) (lf 12819325107)) (node (lf 6510338141) (lf 7010501419716539875348) (lf 6510338141) (lf 6510338141)) (node (lf 3211529) (lf 8117423177522647384120) (lf 3211529) (lf 3211529))) (node (node (lf 1335331) (lf 1135007169977434158) (lf 1335331) (lf 1335331)) (node (lf 4899528773) (lf 7969660049559096819724) (lf 4899528773) (lf 4899528773)) (node (lf 131407277777095) (lf 8191075027137100775446) (lf 131407277777095) (lf 131407277777095)) (lf 3473723))) (node (node (node (lf 598021) (lf 810742494416699399) (lf 598021) (lf 598021)) (node (lf 97318390243469) (lf 117660227125306) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085556881) (lf 7969660050658608447502) (lf 123709085556881) (lf 123709085556881)) (node (lf 7584161841) (lf 8560280126788628873242) (lf 7584161841) (lf 7584161841))) (node (node (lf 14026940557) (lf 1026922976333217797) (lf 14026940557) (lf 14026940557)) (node (lf 93696104730989123407855654) (lf 1022398488668962828) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103972048137830297584074776) (lf 7305793436785970806798) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16712130743) (lf 7969849213937586257956) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269787) (lf 837764092583591980) (lf 1269787) (lf 1269787)) (node (lf 34638576148527) (lf 1022418281623388198) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510223393) (lf 8560081965106489327636) (lf 6510223393) (lf 6510223393)) (node (lf 3440925) (lf 8117540274411494113342) (lf 3440925) (lf 3440925))) (node (node (lf 88255274414891845003001860) (lf 16643981358) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638012101) (lf 6493947545257412608012) (lf 15638012101) (lf 15638012101)) (node (lf 136904835916005) (lf 7674674279463350894614) (lf 136904835916005) (lf 136904835916005)) (lf 3260753))) (node (node (node (lf 1646737) (lf 1035922481221517356) (lf 1646737) (lf 1646737)) (node (lf 62125695688749) (lf 8855401037858544992332) (lf 62125695688749) (lf 62125695688749)) (node (lf 51133264076869) (lf 8559964868217642598414) (lf 51133264076869) (lf 51133264076869)) (node (lf 1085497268139327664) (lf 7010555469509138186272) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14161240211) (lf 1026932871938015237) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925142) (lf 1022405086275698708) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967087259) (lf 6789077440436839301140) (lf 14967087259) (lf 14967087259)) (node (lf 136905641238713) (lf 8117396146029278461990) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1279072873855795220) (lf 8855256905078282829868) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 4765294659) (lf 1022435875420307518) (lf 4765294659) (lf 4765294659)) (node (lf 1013431976446263456) (lf 8117459186528457113620) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3391789) (lf 8560280156475442823248) (lf 3391789) (lf 3391789))) (node (node (lf 1035920284480454790) (lf 963869282075836468) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 121510062301381) (lf 7674566187574735667212) (lf 121510062301381) (lf 121510062301381)) (node (lf 9150634525732254580904) (lf 8560226081394077073430) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3342681)))) (node (node (node (node (lf 1138823) (lf 3359091) (lf 1138823) (lf 1138823)) (node (lf 12416524453) (lf 918834385179476022) (lf 12416524453) (lf 12416524453)) (node (lf 16040730767) (lf 7231979437793722482700) (lf 16040730767) (lf 16040730767)) (node (lf 7584194637) (lf 6789149501329412243482) (lf 7584194637) (lf 7584194637))) (node (node (lf 95117487743115) (lf 819754097288069172) (lf 95117487743115) (lf 95117487743115)) (node (lf 12148170915) (lf 16107044948) (lf 12148170915) (lf 12148170915)) (node (lf 122610110882003) (lf 7969714093854136991758) (lf 122610110882003) (lf 122610110882003)) (node (lf 1108019663920054450) (lf 8560145022098342395936) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 118209782145171) (lf 1026943867054456837) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711622837) (lf 1022431474689376278) (lf 16711622837) (lf 16711622837)) (node (lf 16980386013) (lf 6051252713483388846100) (lf 16980386013) (lf 16980386013)) (node (lf 211114555015264) (lf 8560172052492199690288) (lf 211114555015264) (lf 211114555015264))) (node (node (lf 4228046863) (lf 123156845821996) (lf 4228046863) (lf 4228046863)) (node (lf 1630279) (lf 8190993956846249820172) (lf 1630279) (lf 1630279)) (node (lf 128108474179749) (lf 8117261029244364079126) (lf 128108474179749) (lf 128108474179749)) (lf 3424567))) (node (node (node (lf 1220741) (lf 3473789) (lf 1220741) (lf 1220741)) (node (lf 1417261) (lf 8265060181606887161914) (lf 1417261) (lf 1417261)) (node (lf 12396716473473078722576) (lf 8560289126291302236172) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 15906480301) (lf 7969849208440028119066) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214731789) (lf 100064484294710) (lf 2214731789) (lf 2214731789)) (node (lf 12148170917) (lf 136354475212896) (lf 12148170917) (lf 12148170917)) (node (lf 9076770979996205891734) (lf 7674638246268285353998) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980549813) (lf 8191345248612301635616) (lf 16980549813) (lf 16980549813))) (node (node (lf 5973155865) (lf 16107044869) (lf 5973155865) (lf 5973155865)) (node (lf 12550758555) (lf 1022435873407041568) (lf 12550758555) (lf 12550758555)) (node (lf 53332690018337) (lf 8191093040436098662420) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326217) (lf 8117540271112959230008) (lf 3326217) (lf 3326217))) (node (node (lf 12013838499) (lf 112155823800366) (lf 12013838499) (lf 12013838499)) (node (lf 5436416069) (lf 5682272791614206427148) (lf 5436416069) (lf 5436416069)) (node (lf 9076870068535266394310) (lf 8117306065240637866006) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3547567))) (node (node (node (lf 79791760605869320014184452) (lf 837764092583575557) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 15906218149) (lf 8855464078357723643962) (lf 15906218149) (lf 15906218149)) (node (lf 8855446076609772716176) (lf 5682272792713718054926) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507192074449) (lf 6789140497428692369440) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7674638256168252850316) (lf 1080966172666970117) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101717107957911) (lf 1022424876948422668) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709622509721) (lf 8560181040999756775438) (lf 123709622509721) (lf 123709622509721)) (node (lf 2039929) (lf 8117450188125295378468) (lf 2039929) (lf 2039929))) (node (node (lf 12550627467) (lf 11543101484) (lf 12550627467) (lf 12550627467)) (node (lf 12819325111) (lf 1044959919260631078) (lf 12819325111) (lf 12819325111)) (node (lf 123710025212065) (lf 8191183112428646236180) (lf 123710025212065) (lf 123710025212065)) (node (lf 3408159) (lf 8117504248913009967172) (lf 3408159) (lf 3408159))) (node (node (lf 125906229502117) (lf 9297978767246163886132) (lf 125906229502117) (lf 125906229502117)) (node (lf 1679437) (lf 7674539165976971395084) (lf 1679437) (lf 1679437)) (node (lf 136904835915977) (lf 7305766419586253045782) (lf 136904835915977) (lf 136904835915977)) (lf 3473749))) (node (node (node (lf 7379454317793767374980) (lf 1116987273641295877) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11216124826914660876304) (lf 123158993305676) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 102762974726248130400632900) (lf 6789095451536813932558) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 974947) (lf 7969786161343779700768) (lf 974947) (lf 974947))) (node (node (lf 3556974613) (lf 1135019264605519877) (lf 3556974613) (lf 3556974613)) (node (lf 1515577) (lf 1022418280415428628) (lf 1515577) (lf 1515577)) (node (lf 122060556353690) (lf 7674521155976508391444) (lf 122060556353690) (lf 122060556353690)) (node (lf 1121531563521933496) (lf 7969849215037097885734) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 2214813719) (lf 8855274919476792344620) (lf 2214813719) (lf 2214813719)) (node (lf 1017928977795809475) (lf 1022431477910601798) (lf 1017928977795809475) (lf 1017928977795809475)) (node (lf 843875) (lf 8560226080294565445652) (lf 843875) (lf 843875)) (lf 3522861)) (node (node (lf 1384489) (lf 1116991671688134708) (lf 1384489) (lf 1384489)) (node (lf 121510062301325) (lf 8560009903114404757516) (lf 121510062301325) (lf 121510062301325)) (node (lf 893003) (lf 8560280124589605617686) (lf 893003) (lf 893003)) (lf 3375461)))) (node (node (node (node (lf 1204363) (lf 3506547) (lf 1204363) (lf 1204363)) (node (lf 15637881001) (lf 1080963973643927606) (lf 15637881001) (lf 15637881001)) (node (lf 16040845455) (lf 8117423153333391573004) (lf 16040845455) (lf 16040845455)) (node (lf 7315693613) (lf 7010555466210603302938) (lf 7315693613) (lf 7315693613))) (node (node (lf 918813498284261508) (lf 98961684070405) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12282388627) (lf 123159664394326) (lf 12282388627) (lf 12282388627)) (node (lf 135804653084887) (lf 6125057700878335901710) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121131093) (lf 8560172043696106668064) (lf 8121131093) (lf 8121131093))) (node (node (lf 963870386017198214) (lf 1035953267547095140) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 16711622809) (lf 1022405086678351898) (lf 16711622809) (lf 16711622809)) (node (lf 1826911) (lf 7010483405318030360596) (lf 1826911) (lf 1826911)) (node (lf 3227907) (lf 8117504237917893689392) (lf 3227907) (lf 3227907))) (node (node (lf 10551960982613844508694) (lf 136350985551916) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 14430052551) (lf 6051198665889813790732) (lf 14430052551) (lf 14430052551)) (node (lf 8707908163813707907236) (lf 6493974572352735019030) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3211577))) (node (node (node (lf 188423) (lf 3178881) (lf 188423) (lf 188423)) (node (lf 90673421184014633310388236) (lf 112162668904506) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14027432081) (lf 6051198666989325418510) (lf 14027432081) (lf 14027432081)) (node (lf 7584210991) (lf 8117450182627737239578) (lf 7584210991) (lf 7584210991))) (node (node (lf 5436088337) (lf 1135007170716205110) (lf 5436088337) (lf 5436088337)) (node (lf 12148056213) (lf 136354743648356) (lf 12148056213) (lf 12148056213)) (node (lf 53332287348821) (lf 7010591488410552565774) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147495) (lf 7010510435711887654948) (lf 8121147495) (lf 8121147495))) (node (node (lf 14563877015) (lf 16643981317) (lf 14563877015) (lf 14563877015)) (node (lf 1532085) (lf 1022413883442593828) (lf 1532085) (lf 1532085)) (node (lf 53332555800657) (lf 7010510426915794632724) (lf 53332555800657) (lf 53332555800657)) (node (lf 3326221) (lf 7674728344649111994430) (lf 3326221) (lf 3326221))) (node (node (lf 8338730055520019054755) (lf 123151745450030) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047094345) (lf 7010438364923710062604) (lf 7047094345) (lf 7047094345)) (node (lf 1908841) (lf 8117315072439892623382) (lf 1908841) (lf 1908841)) (lf 3211591))) (node (node (node (lf 1384583) (lf 918828891043889196) (lf 1384583) (lf 1384583)) (node (lf 34637904994343) (lf 131953878499386) (lf 34637904994343) (lf 34637904994343)) (node (lf 5704933395) (lf 6789077437138304417806) (lf 5704933395) (lf 5704933395)) (node (lf 132507057856689) (lf 8117306070738196004896) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10134659219) (lf 1116994970222804999) (lf 10134659219) (lf 10134659219)) (node (lf 105015642841255) (lf 1044959917515800588) (lf 105015642841255) (lf 105015642841255)) (node (lf 136904298930329) (lf 8191327224318187470862) (lf 136904298930329) (lf 136904298930329)) (node (lf 8121032761) (lf 6789194543922755797030) (lf 8121032761) (lf 8121032761))) (node (node (lf 6241394715) (lf 810742496564248620) (lf 6241394715) (lf 6241394715)) (node (lf 1564833) (lf 1022438073504071728) (lf 1564833) (lf 1564833)) (node (lf 123709890961617) (lf 7674701299961603538964) (lf 123709890961617) (lf 123709890961617)) (node (lf 3195173) (lf 8560280149878373056580) (lf 3195173) (lf 3195173))) (node (node (lf 8412526040113556504708) (lf 8264979113515059462196) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535388872717) (lf 8559982881516640485388) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789388457) (lf 8191210135125922136086) (lf 132506789388457) (lf 132506789388457)) (lf 3408215))) (node (node (node (lf 10403029131) (lf 11543814188) (lf 10403029131) (lf 10403029131)) (node (lf 16174686381) (lf 8855473095452583051340) (lf 16174686381) (lf 16174686381)) (node (lf 102762974726246480931749908) (lf 7674539167076483022862) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 679987) (lf 7010591498306157215776) (lf 679987) (lf 679987))) (node (node (lf 99516071190675) (lf 117656804573268) (lf 99516071190675) (lf 99516071190675)) (node (lf 94300641405253634983526424) (lf 1022435872601735188) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1810525) (lf 8559964871516177481748) (lf 1810525) (lf 1810525)) (node (lf 1121530463204868280) (lf 8117504232420335550502) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 2214780943) (lf 7896125292435443646508) (lf 2214780943) (lf 2214780943)) (node (lf 55530505150531) (lf 1044959922616074328) (lf 55530505150531) (lf 55530505150531)) (node (lf 1859747) (lf 8191345242015231868948) (lf 1859747) (lf 1859747)) (lf 3178801)) (node (node (lf 7046766631) (lf 9298167918430513791028) (lf 7046766631) (lf 7046766631)) (node (lf 130306960629901) (lf 7010510422517748121612) (lf 130306960629901) (lf 130306960629901)) (node (lf 614443) (lf 6493974574551758274586) (lf 614443) (lf 614443)) (lf 3506533))))))
set_option maxRecDepth 524288 in
private def p33988 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ebc41e8815105e201c406888b0d461c1c2888888901b203445e891f10df15dc437480d8e0215d43518707101a21bc288890490df19043639056901b144445b43d98c461c0401a803b11a2221c45a88d50aea1a8c11281e50c821b1c2d58803100a20f441987f7105e20341ec85848c0321bc429884910b215dc32086c703ca08a4833422d915e2524008905904590f66383860109fe0f6420488c8845b2244008822d06a6239282cc237069508b6008822ca0af07942d54ff9825e3f9a475c3e311d51cae39587a89ca71a1c24d86f8845b00ec828892b10fe09fc82c907b0b7e3fe4498401180221acc14a904e80230164033801300d2019484381ed1b6600e401a822d0076414400888c300b2019c00981ed10fe00e444888af125624c40e481e506aa3afa008c03b20a201a4033801300b201948438039006a08b40f68db30021327e2ba87f70f12161c15685bf05ee1bda008c01100ca016408c800f00c602ac033801303da00e444888af1256230c43f89310392079464f4db38af6415a64fcdb3193e0d7c0bf8e52845b09fc116825ca10f1b3c186829b06ae416c177900103de174432186650dfa16dc252844509c542163c78773902a1dca205c03500761134205508382c22c7a840cdff1a3605845f24f8384523e0a5f1cdfd17c6058468c50578ba21b2c82b4e179c2e34f40ad8e64a0ff0914307507d8c8a1114335507b8ba241e632186669847359c61181671d2d41de01b8035007641d66ad8e8b02ce305a7fcc61b0aea1a9c3808035007623947fc889104520a3419287a9107a1fdc41785850e0e13fc1ec840911f541ce24c86969ff323944488229051a0c943208ff8a09f00dc01c904ea0971acc82550718e0608a41a78324a0df15940d6506d855a1ff63fe88150f1d41ae11e90698ff6209c3b850678b5640dc19250658c1619aa831c77b0f5d418664782ab18793cae6ad82ab1e553e9e7d38680a0bf149c2b7504b806e00e4149904aa0bb19142228664a0b70c341ab82eca0b300d401c86670c16097282bc6430b71415636684d50de9414e18686cf0ded41462bc86b10bb6166a827c3170585413640a87fca0970c341614731886e1cc402b50498ff6209c41a5047827a01da3a4c82b0e91411626f8076903320cc40c86808e8f20b43a3504387721342820c275060240fe3d08780a07b137c81dc45500ed275e146829113ad1e5e4138796a0731aac40dc82710361a023c5c8330f151fa641187e88e8320ac3a05037a0321eba81ac34f14651cee416873aa067034c03b50318fa611ea3e6cf870f291cce26880570e661faa398c7cd0e6140be3f487cd90461f32816c3630ccd40ae3a2876190461d82496c92b125a01da814c0c900ed409e0a58076a04b0a141418076a0470bd417680e7027a046a810c2010395407e80984fb0c1e11a4233822f045600aa3f0c8270fc1407606a80768f671edc3d9501b87a617ca3ccc799203320544034ff98c023fe43d750178e060a441a88324a02b3e6c41750138d2213ea808c15f02d23422807c29b06ae0cf2806c3cf00ed402e39980569eef08c41198f768f43208c3d047a58fe21e92395c72b0ed940263158664901f203c30050078c5a4012418c69509f91c8e39188309fcb01bc03981ac8fe7191433247278e4e1fca272c0571fca0c0a270c0e7024112e6270807309c912ce25c868d09654016322860e8b5b15dc2d650038af6191c1d486d10b7940062bd857f03dd3ffe2be857f00551f2640a87c89ffb15e435a862f0b391df62bc86331f851ca6394877c9ff7089413782669ff320544074ff784520a441964ff5827e04627f9c46109e93fc628c870c9fdf194c3268f288ef720543bd4fed818a031c1b54feb809207b27f4c6cf061a1bea7f3c30100ae3f963d1873390221cca7f1c29f0d2e03ac1774fe1809216c40f74fdf807208340d981dc9fbb012410781ec813b00d4128809c9fb7118427b4fd981ca038c34b4fd782321b5408d4fd585260bba7e9c0370d6604227e8c68f0d2a12c224fc55d0cd5125e24b849f0d2d3f3e2a48653086d3eee2da83c91f753f360d981da9f97012411581ee9f933a341da8e969f8f18c431585ec9d333a6475383af1d3d3a661da83bb1d313f161e183c508013f0e116860e9f83191c3074fbb80923eea080c0e102010cee0ac833b0c1d3efe070814302013ef6037806d00b63eee0f8802907553ee602583c900ed3abe32786531d5d3ede12a8fb29f6b0ccc0ac4fb3806a02723afc82d0ebd3ec61068049036607c23dec049041e07ca3d5c82b0f791d5e3d588330ead3ebe0e487249f5b0c7418f80769f570f4c03b4fa99f521c1c417872b0f52205c19285fd0d013ea62fa85f90d020c947d3c81b104e1eb27d2c0df020d3e8e29284f48e4b143c1c186a9012615d42c587fb0e4a3e863b887c71f3f3e142ff83ea9f3b01ac2714f9b907a1ea24aac95509f93e163128f849f0315d4355861f1f013e6607d847a9f2f15d4280861d07061204155858a9f2b15e42cd4f938daa1a5a7c8c22706513e3e1e686f49f1b11847c5c52909e93e26230852909f93e1e41987aa9f0b024c1214f83851a0c927c0c1c90b153dfe23084fc9efb0a441954f7b86e20f0c35883909ef3024c0b84f7789f625562338469005517ae114822712a917a62f480750bd5) (ReplayFast.packedGroup 6 0x95e12b860ea23304ec08c50f388b643ca88bc1d7222b18cc2d1511388b611da14ac2950d2d44460408fb2a21f051c03b510d887614542b6510b8ea605c2884c3a90841441e34b910586e60e323e7d04d0b0912461c1861d0d52116c23b87d70fa641343e78585092216fc1cb85b6a20706dc0ec51018e0e1f6441c50ff8a221c1a2ddc6cb0b9e1bd437b84bd063a12441cb85b70b76180c7f581b30b3943f60a890b6a1f71f8c40b50c58a36431287cc2131fd543de0dd8fea9faf039c7eb50f586ca1bf23dac3850f6a015a879c4c3092143c631786b50e1943be1e383c90de943b672984248b3717842cd50cd8c5e4332875c083015543a6357909f21cf0f5437c50e581ce3e6609e81189453116c7cc4a1f888e15ba4b7ca19145225bc7d78a1ea1c706ac7d650e1843e17b286fc21f0be143763c2872ea1b7050c08250d99c0e122470550d7854a00840ac50d58392201a869cfd902093fee2e18f758c3a3fea79ec6e10dba3cf279ccf751e7143463528706a19f188c38350cd8d6a3e52865c6cd00e2136c37e90210df1432635a862f218f145c38650c58c6a1c32861c0e702b1430621d8420a17f12f437e4f79834e3de285ec58508ee42ee3ec87fea16f08a485b50b98a2e13d285bc707202a0ca27bac6df1ee942d624e84e89fe318d47f850b38abe13d2858c51509e9428e1038fe6a14308540f0509f8d5e1bda84ac21d0bd9424e13e827900ed42260738118a0b71cbc3c2827688cb12cc2588465023140f62df8584a047148c7f950218d6217b27fdc3830b093fde30d87069f9f08742f84fb586e20eaa7d4c1331fcd327e38e8720900f1aac64f4601900e18027cbc04321453e4602190a09f071c047d44f7d8d563e5a729c045213d21162bc9094907b114c81e483391aa408a2cdc5790b3520b61de8fce8e4b1894392482b8d9a424a413c68d1ca520960b4908890471c0c7c148218536416a40fc7031f2120760189020902b18fc7fd4811869e3fda401c07f1f690ca638183288b0b15d42c245a98aee16a20e6c0310399073e01881ce839700c40e5438780660e1a1c2c033070902560168094821f00fc08740fd805e03f2054c03d015107a602081e883cf01040f341d1806207423fcc7031ef90e6e021839a8733010c1cc439d80860e722d5c5770b551dbe419876e8feb20cc3fc4735907a1cd23eec83d10051f3e41e87dc8ed720443b5476390221d8a3c1c8110f051f0640887ce8e3f208c38f47b790461f023cdc7b70f351e4e3db87928eef1edc3bb475b8f6e1d6a3aac7b70ea91f8e3fa87e28fb31fd43ec47cb8fea1f2a3acc7f50eb11d4e3fa8752901f20544074813902a204a3fdc82710491e36413878c8fab209c3ea47bb904e1fea3dac7b50f751fbe3da87ee8fa31ed43e8480b8f6a21123e1c7b50f851fc63f8880a8f0b1fc43c247658fe21d923dcc82d0f711c76415871c8ecf20ac3b3468190421a0240bc81f0d011cde40e86808e6b205c34040578e6e015a397c73500ad1cb639780568e431cb402b400d8e42003238fc71f00190c963818324865b1c0c19643278e060c9a195c70306551c1e38087068b0f15d42c345898aea16222c5c5750b153ebe3128faea0af18b482b4ff5808e3fd2827c6b3209d42be21e906687b318ac1ec440b8c56102a7ebc0471fad42b61068fea813b033404e44e1808e13827e6c20d1f993efe01b8fbe9f77084c7dd4101806e04020f7c04903dd07c602481f083eb01240fa43ab80960eaa0f9c04903e5076e01c81da814700d4051409f806a027a0dfc57f037d0dde2be8376820f00dc0834103806e040a2dec57b0b793e9601b8fa48237011c08d411d808e0472090c0470241047e023811e8157011405540a1806a0282052c0350149041601b81048233011c08c4109806e04222cec5790b3916862bc85a08b7715ec2dd45b98af616e22dbc57b0b6d076601c81d883c300e40f041dd807207720efc03903bd0e3e01d838e871b00ec1c6439380760e4a1c8c03b07210e5601d83948b3f15e42cf45a38af2168a649c039192541463139050a00301248004f7b80763dea855c7a5060142a629284fca14f149421050a58a4a109a38ec71d0019428e06090a187621cc284fc0ab010a183a1bac3ab0afa0dd434b509d977233a40b08d84a137118c232802aa133187c0e4823ca12f012c25950958afe18340ee825ca0af0a0411643118622415a849c311022a0bc22cdc6b11f1e166a848c6cd096a1a1c37c46ff9d3a160c72f46fd8dfa1a0c37f508f8dde1bb40a6508da08a15c2845cc1f1ac6059c749504589ba4112844c15b02ce2f6a843c13f027a1be2833c645084d416636788d505ea0bb4811811520af0c3c03b4e3f9c7e05a40b58bb29c7f35fc0b38c329b671b3c2f3830f0ded36967308d2b05563a1a649c05f0036077248fcbe91a3e05b4749490589ba15c4277856e91ab011c02482f4917b31c45c58161187922de6498da503163812445cc8518a605845cb48899c1a36b40c58c988f5335a471f816118490f66322843d0cd508b632284490cd507b632285e50886199202cc511121900464a4803b20a201640098067002208b43598317209e412c144868f03da0d1437b8db30b7e1ea440383d9112220361a788c2900f214c424834f10b11ea638086010c460f6411383250f52)) (q (ReplayFast.packedGroup 6 0x22c0e88e91000e014c027804d00aa0eb40e6875d0ebe1c743cf81031a3e247c07a855f09d646de36b86f3060639fa8dac581047601548da81cd0eba001c027804d075a0e34013836d02061c7406d8d1ea36b09b404580a701ae01b40e88e91035e002400581b11cce46bc3b4c5590ed146be0e88e91000e014c02a83ad09c613ac24186d70de6173c8e48e7f03e21e7416283008ed3066474a47438b2e0e42255c411192107a674783ef071907461d98e8d00960ee474583bd1d1e0f0474b800700a2104464881d107ae0fcc21f8be9201a01e41098219043a399c72c8e6f04c208ec8d88743012907461d98e8d07723a2c050c3ad2381001e0038e91077a3a3c1d98e8d081a104474a8c912352001c74883b31d1a0f0474b81e907723a2c1de8e8f075a01ac1b880a103a20fbc1f984aa83d307a40038e9107723a2c1d98e8d06e20ef474783c11d2e01c41d68fb5081a0e341f983ef23761b3425a84ab8272247a0f4c1e91b46001c74883b31d1a0ef48de8e8e83d31a3434a80071d220ee474583b31d1a0f0474b813d095603ac7da85b505da04820e8c4570b9a0e3a0e7c07f013d02860038e9107723a2c1d98e8d06e20ef474783ad08760e32003c055075a04fc0a581451b4639fc68f91b7000e3a3c1d883b7077e3a347458e971f6a0e942da85a51cce0b2c1c885810b2e396415581b1039e07a43b3875c800f052c09f8da300d60eb48e191c7236a001c09f8da323860eb421d8559232e3a5474583af1d1a10448df4007a396471c0a2813f1b4646dc68f80db029639fc035807100aa0eb472c82ab235e1da421d855f1d262a2423a8e8b071a008c1b6837101423a3411b81d10eba00a400351cba38e04fc6d191c3029601ac1d68581239646d68da8da307e63a2c1d791bd1d19472e038844509be17ca3b4c1451a3e052c73f8e59055604fc6d191c300e201541d691af088a156426f91cb1d2a17c43b4848d0ebe3a340e785b50362399a8d7d1c7028a04fc6d191c3236e347c0a5806b075a47348da83f3235e3a2c74984751525473625c86ed073a0fcc1fc85a2a39704fc6d191c3029639fc0388055075a11142ac84df1d2a17c424685a51d1a16d473382cb036207a28e3c145027e368c8e191b71a3e036c0a58e7f00d601c41d691bd1d1a0ebc74591c7071a0e548cb80290b023964155836d2396001c2468e950ab20e7625c85db08ad001e3d58007239216941ce51cb97d201541d6875d03a2247c11d855f1cde198c22b51c980a6013c02687490e3a043c0d882c52391001e0298055000a001c0e7875d0f561d241ce810f0b4a0b1416591c983e2399a8e3d1bd1d1a0ebc74591c587de247a8e1cfc9237b10348e147438e761d0a8dbc14b00d6135c8de91b6a3830dc41c651bd828a46f474591c11d1e0fbc1f9891ea38710448df8e94a38346f474584db027e368c02e806500e20eb459983b1077e3a3474b8499094612741b883a91d2a467c7e385f10d2e1914857860f010a06f401580ed031e380a8dfc199192146f626d8071075a0eec1d783b71d2e3a3474791bb875210f42f851b7875a46e48db91b51d1d46de1d683b1076e46dc74651b9875a3a5c7e483bb236f0e8c1c68e8aa36b115c8d9c66306d546c603c80a8a35f0fdc1fd8e8f076e3a2a8d6ce950abe0fbc74583af1d1a104464891ad027e46a28d6cc911d2a0eb427191ab894a46a60cc8da2a34f1bcc1b551a5876e3a3c1d7840d1d19468e2c78390a343041468f519f8b260e428cec6930d160bc28cdc081019e027a8ccc6cf05d9403601d900ca32f165c1ca4d3188c212d23f8cfa7104510d60178033006234c2217c42f00a210d22e5c72f0fe2172a8cad19514161ab454c51958d3e1a844fc509ba13612d28c9c68f23231a5425a4fb587863ed28c7c1b10395463612781daa3170e44200517f868645fa7c9c29b1f2546260a28108a30f0524271806f0359461654b8a8314122af47d7899ca2ff14948bf518382f605ca8c0c09302e916ee2dd8ac2a2ff13fc5658ab50a522aa419f834114122674353914b106a1f5454b8a29897e28a28bec45b08f545ee06580a4a2f304ec08f51778b4607047c25175831632428b9c78d055d45c6145916f81f60aba8b6c2052015450e3529142a2d7116c24951698d4a433a8a9c6cf22a5459e073811a85a30a2c1685165812605ca8b1c29b0d2d454e3599152940707041bc85a293eb1ab450189f4a2c3191c36883a90b6d457e0e486ab0b0d280e3548a02a2bb1ac42d1515b861a1abc37c51598d7e206a8abc29d03dd45562fc832aa2a70c1c37c51518bf21c1a4c1c6211305453e19a8696a29b1b4434b51098c8e44228a5c6a7219d16ee35885baa2931b2c89e51478d9a44f28a2c6a70e0d450e3108706892704342618492a2570a448955141898611da89fc623047917d635385f5102d44f635983170df117d62fa8706954b1b1c3648aa4a27704e408c41d783ae16724c1c62313051e6636381e510de1e6416751398aee1b1c40d51378e222b2289ac35114bd44ce56487111569405e1139016a26305dc0bd8ddaa25f1cd4417512d80ea01c427550fba1f6124a895c28b13c544a61488326a24f04fc08f512581961012891c21103e5448603680710359447e2df859ca07f40fc13b511d80d6115a88dc151064d37ce6f9817f19bd) (ReplayFast.packedGroup 6 0x18ac03d437b8c4e17ba179c55f0cd50bae35c85a28583010c01f8de883d3035422b41d187ee115a0e6c603080d036606c84cb098e262206cc98d097e2642050c5c1070d013e1499198801b0fe4307400b840600c401f81292015001e179868f05d5000e1d680031cde002c06a8e8f07620edc7468e8b06e20e340e88e91000e013c2a9800c809f0eb40018e6f0016035474783b71d160efc74b83b11d1a0dc48d180cd080d001e0018e6f0016035474783b11d1a07447488007075a003424e84e2801b3a540018e6f0016035474783b71d16031c64883bf1d2e0ec474681d11d22109c2d791ab1f69002e0018e6f03a23a44003800b1d160eec1d783b71d2e3a34747821d0cc63ee401a800d081a46b42048637050d0036003800b1d160ebc74683bb1d2e000c737821d1f7200dc68f803517d20edc747866303a23a441d684570abe11d44758e928017000c73780070076002c74783b1077e3a3474b821d1f71002e01d80031cde001c1d6800d0016087403b80491cce0eb40e88e91003a467c0238da31d26001c1c683f1009e138c27586cd0e1a1bcc1798e7f059622e4024804705ee0b2c17988bb0a0622fa027c0451922011c3b48da2801700340e88e91000e0eb47e480a10016127424c84f4801b07447488007075a157c1f7839509c613ac22b85db2371000e1d6800317d200340278e8d075e3a2c1d88e8f07e6033c1368007071a00748d0900c809f000c5f481d11d22073424e84a51d2a368c06c800317d200340038035009d07360018be9001a09b40e88e91000e0eb48d384e681b3030c8df407b8b1e0e3a027cfb9043e09b41b5400d875a3a5c7e483bf07763a3c74583f32381000e1d6808b001a000c74b8fc9077e0eec7478e8b06e247141c64003801a000c72c808b075a013c74591970e860dc474683b1238a3a3a027c0031cb2086401c826d03a23a4400383af076e3a347478fb9019232448d383af1d1a07447488007075a013c273405581da1a5a027c1d11d22127425291a91d2900560db81dc801b000c72c81d11d22001c1d68b33001a3a2c1dd83af1d2e3a3400a804f020501462af84e2809f08640128fd9058201362ca81dc802b1b9c25184e6801b000c72c81d11d22001c1d68b33057e04140138391071a165c2cc8e971f923f641df84a31d1e002e21d84e28007001c00a8d1f06fa08ec02a800b0006005468f81e90426399c0d8871f054e072c3b281cd09563a2c1db8e8f00a2013c026807b012a0dec1c0800d01b246ea38fc00702110df608180e11c0507362558e8b001608ec00180151a3e07a41098e670362001c027804d00aa1cf439c8761103a0734153837d020a0364070871d00f6380a255c00b0476000c00a8d1f03d2084c73381b1000e014402a83ad0206042401380e1054e0e3470181cb07ae01ec3b0875c83d300dc00383ad00ee006408140158016000c11d808b000e0eb4079891f002a399c0d884ab1d1641dc38f8c9100f2098439f8fb900ee3a3400e83b103d11cfe0288055043e39fc15581cb205602a238fc1d11d22001c1d68045201a1c7c74783b11d1a0dc41c885e30e7d1c7e2af83ef09d6179c22b44ab875e0edc7468e8f0e3e12aa8d0c21f06d51c7e001800b002a399c0d8823b00a2013c026805500f209848d7881d039a03d41be83810e3e1d7639e8094802b07447488007075a01241098077002a41dc1d783b7234a3a347478e950b6a0eac25284110e9346fc6d1447583a23a441db84751d1e157c74942e3894a046a005cfc91d2e0eec7458371077e3a3c0e081d11d22001c1d68391071a18c42ce86b1087613aa001c1c103a23a4400383ad00063a5c7e483bf07763a3c745837107220e34318844f0b3a1ac427540038016347c0018e8b076e3a3c0648c9100f20ebc746806d04760744748800700a20eb41718381012a1cf439c87610e92002406d881d1b460aac2528e7f0de6139a171c0031d160edc74780c9192201e411d8051009e013402a82e3039a46843ae876101b21c7439e837b01290b8e0018e8b075e3a3403682e2a35f01443ae8741236146861db8e8f0476014402a81cd0ec21cf404a837b2375002e0018e8b076e3a3c064800b19211d261d78e8d009e01341be871d05c706bc0d88e670b6a07ba005c0070206037c0708da30316380a002c48309c5000e036823b000e01541d6800b0006001403c807b1922380c0648e8f07623a341b883910b0207343ae875f0e921e7c17187d181c2040a171c1d11d22022c02980551a3e247c17191b70e7f0eb41b8838d03a23a44003851509d50b8e0e88e91000e014c1d682a7055639fc379832109ce0b1424184a5021e368a16ec2dd05ae1a5a005c00b04760744748800700a6014402a83ad07220e54013837107ae3a3404a83b10e7a3a3c3d0844f09d61b5c3798e7f06060a9c15591a0801701b411d805100aa16042c982e307ae025439e873f0ec21f440e681af0012002c0d88e67235e14ac2278e8f0ca610ba8d7c1d11d22001c1d68b33235e138c6d1849b23790b8e1d6838d06e23a3417183b11922032474742e3875a16041c6837306da00a4013859300da022c13681d11d22001c59980a701ae46d46d191bb0362399c8de91c309ce129c34b82e31fd5470e26a86e7023a0b8c34b51bd89c613ac25385cf0d2e0b8c0f851bb8476))) (q (q (ReplayFast.packedGroup 6 0x4c5e81285f0a62b1ac42ce53138b2e0772988c62d0cd14c3e09b86e309a14c3606692cca617031c87553098c1610a2983c0d303594c1606783f7039d4c0e0a481ac8ebb05243ae5301803a0e4297fc1db00521d0a97ec6cd09753eae10e8faaa5f7021c30752f981aa08743318286a5ef034c22b528f819e4a3a97ac29700554bce32292f18c56183a819c95502aa00aa3e6c13b20650b4e14882d30f9a0c92857c62b215e4bbe0638e52a227143488952ed8d5e4312975d145051644ba973c6870d1a1be2134c63f04d14b5e96b92e7151d4b2636792c8a5d30cdc30752e7a5ae144455c43f987f201fc8099270a5cb174437e52db82764b6c08d92e388d213d2970c1d5037d4b7e27f8f8ca5af141496b52dd85360d5c96448eb8c2623aa96dc13b25b349448b384faa5af142c54d52d58282040c3e892d381ca13ea968c023004e119c0ac84faa3b31a241774fc5a3b210041b88fc5075646948f452cf81964b3603f8fb2a59730840b68d64a5930c341774089813208bc0444a678a26144453352c78c8616da962c68d0d0e1bd2961d00b0fd6133a960c4231f6a4afe3238426a57b4a6c210405581de015295dc6310b394ae60d881e6a56f003404f52b5878e01da91bc0cf246d4ace1558302a563007c05552af87aa4ab60a49264a05700947f581ef053e40aa955c01f1f654aa60a586f306414a9e2da81f0a54b0f3c1c852a387920eaa950c14b0de60f54273529f8196027a94ec0cb1f654a6e1b883c307194a6610f8076a52f176c3138666a52b166408d529385c20ba434b529180fa030c04f528f87e6027a946c0df02354a2e10c8fb8a51303849265287801e005c03b527fa4fe040a942cfd902054a0e035806f09d54a06082927f9fa63f6293ec6cd0d960eaa3dac04306de1ed293dc21f0bdd49e62239044a4ef191c2dc5275840600c409980bf1f2149ce15d8fbea4e30204307526f894249a2936c3d1027e1284271526b8b2e0e3a3a1c3cf0e85479610691e4a4d304fc8b3526781863eca932c035019601da931c4170c1d0e161d7836f07320e143dc87bea4c30dcc1c9525f8c4e417292ec41d0c1d496e03880730b6a17c292cc5570359495e09f84a10235495639787a505f5494e037806d072200a40ee5251895203ac08d524f81ce3fd2926c14502053e760378f9ca49707bc01080aa9f5703547d5524980660ee480552478b0e1fd63fa8804a48b020c7ff5243808e01248ce5235a46a2dd41db8b7ca4833e94583523f828a13aa91ec3cd072148ee09c80df020548e60f28af2a46f0fdc04f4b45806600c45a25235877e0eec5b95233802e016c04f5231a4622d840fd8b56a46308240ff8b4ca45f052c1e384eaa45b198c870480f901e1ebc1954b1984c22ba257fc127025a2c647d28afea45705040845229864e489e0b792258ea61ec2911c0e1020d47ee2bc857f23f548867cd8788a43f007c04f521d817a416a90dc09f003e04125b3d21b0dba1b7c5b3521b96d61b845bf521187aa17ba59bd211166d48662bc857f0432077285ec61d070642f290bc54f16f948562bc857d0721484e031806d019e03544224b37966a152459b52118a9a153c5bd520f87960e3a906cb4b160e0aac5b5520b82860422904c3cb019e0fcc22b52078af215ec030805f0bd92c165c08b3b02be05a48fa8b29160e01740804adda40e2b740b38b04a40f05a40b58acea3eb2e040af91f483a3033c0e85205a1ba09ca901cb7d0ca62d82900c167160d47fe84a909ea3fb179433250ef8d161a1487751fb842e07728fcc6ab0b060ab2598cb3116560aac57751f7841e07ba147c0f5051e0aba8facb29170205a40b58b0715be038403f8ffea3e715e42bd91f180e601c42f651ef8d0a1c320ebc6b903ad47b609f84a523d70f1c27349258dc6160c49251e986e20e428f3c21103e147960d981d8a3c703347d951e185361b4c17751df8b7a43e42db51dd8b4608647ca51db828a04024c8c69d132144960699124a3b318ac21e84250b2a101a8ebcc9b1b5e065c74a51d5818a43aa8e9c6610cb6183a8e8c51509f1473e118823312a9473633683690df9472e7d680770bce1bf28e4c21703c1471e32185d10cc9471636782eea387470c37e84dd09be19be812866d8cde180c33651c388aa15642298fad0df94706315844d0cc946fe09d811aa37b1a5427684f31eee0cf28ddc6af1fe146e60868daea36f04f408f51b588c212c28d7c3a90da212c27e0c57b1f8146b62e89052a357148c7ed51a983de0bb28d3c523216146962e686430cc9468e26a86f8a2b71b3c8ad5107a20e168a1f2c58507ca46863e587fe9f1f0e541e78f8ea33f08640f05197879e0e5287bc5cf0df5426e17b84bd0df141de1498696a0df089c192502b8da61a5a7e4c43b08013a2e29184b08eb31d640cf4de9862e1bf24c8c5c70b0923ae2e08584917f1b3c1838fd483af18cc0eb479b90de0794404879b05a522ee2ec90f70b7920763b2813f02363fd424d82e10e7d1da62f3801100ed1d9607480eb0e7d1d76069906e8e7f1bb437386968227009400f8113213511d67ec84748e7b0aac0e547399f820eaa38fc11d0b3303ac07486968b2b01f406180aa8957008406280aa85c704fc171449d8c06101224cc3ff0c1d11d60a0810287e30f4c22b837d8cba195c307407b879e) (ReplayFast.packedGroup 6 0xa7408393710046028c0ac81511735513e2308f92a89b4bec0ac50318d3e116c261873520614c5e30f828d20de072498b544b865651267cd87f6a88f0a4c18282ec87170e2c55c54459f1a510e1ec851ca8831914333438b8d3e1b5c387838b069a44cc1ab8a55138e14440a890b70c4618844cb8a77287f09fc1ec541b956244fe2e6866687171a7ca1f8a550682265c19f93390a22280441a80fb0faa506c1c593a3153d0e2e3878341132e1b5c899833f14024ce44e38225106e1dcc14d838b227d506e1a089971236247428e8a770126506c7bb900ea27f1c3c36b83d922650e2e36a891b123a09b41b18241227e42641778a7703822ac408a862b204a17741c5859ea87f1c3c36b91330d3e14440a889c704520d4c85b83290c46265c13f834514020a3407d87ad0f621e343a982af02de0bdc0d0836aa87b50948b4543b88f64f04157543781f650daa1cc62d04b950de41a87d508f550d60c4816ea8670e241bb54318b86457a9adc28d04520caa9aac1d926aa4d6a407c577101d50be1078286a7630a749d8542da32e0e541e58668a8574d2c27d5429a6364dbc33554278c521c32a12d015103d4f7e1488f3d08b64f7c3ef5423856e1a5aa10ca7715623ebc500541f846a183aa0ec14f1f11506e911934b176150667378dc302fe32c29efc7031f0e4f7aa0bc20d03dd43b68f490eca82b01e40578094a8270f342755411879212caa07c687097542be85783d8a81b055c0aa8ffea8171ad42d1531d85224c72a04c6b71fe1501e910933aa80b11a40ac53dfa7be2062a01c5cd0cd15006315843d080d4ffe6658ddd02fe3a4a9fec43d08094fee1e58394a23f070435a911ea7f319fc23d53a9a64e0f549d453f7879a0e529fac6b50c5e168a9f9c49709714fc601d80390b454fbe0628e52a747116c9d153ed836609729f5c44d0c5614542034e2382b6388a8acc57722b14fa63c9883aa7cf165c20253e5a4e2028a9cac407272a10229f1cf9b27bd4f3e14886a5279d0f061e092c2a7c3191c2db53a58d4a1c0422d93a4a7bf17f433e8324a79f116c9e74d3189aa1b3469853dd8b060e1a9edc68709f54f660b08bf2a7af03ec45753d587724b0a9e9c6cb0b6d4f460c58ce0a79f1b247c153cd8092012c2de53cb8c7a171435f85aaa79318c47ca53c7805e00cc23f53a58aee4e9290fc06b243d4f167ec8106a787149427c53c18fb21e429dfc05502b14ef62398eb0a777187c2c253b988ee205e3ec8816a76f118434b53b58a4646d29d9d1a713f94ec614f802aa75f053c195514188b645024c8c38313214eb600f8102a75701cc9d4c0710be54e9e6a5936f176138b60ad8e2ca74b1b1440d53a3898611ea9d0c5fd06594e7e1e6838ca73b3aec64e81991b614e6e7c38328a733008c0138158a72f061c658539588960e429c9d11703ae0f3c1c653918ea605ca98ec57726390906049862504814e3e6a28e1f02c2300a9c6c4c315594e2e73d8dff031e367a9c4cdab0332325a9c3cc991b5a066475b5333a6663a1c6d08199191d4cce9998dd5030e317a9c2ce011d0e063c6d0538399d234ac0cc8c3ca7032fd45c5819917714dfe0bb8dcca6fb061c62e537b8876109a712cd4b1c4a058460443fd87fa183a98ec1e526394de636684b4a6ef38b4742815d18254dd6938809ea6e71cd43fb536f819a02929b6c6030801422e9b6936f02d2422a9b8d34f26aa0e32845d36f02c637fa48fd08b123e05a40b58ba6a6df34140af8d1aa6db39e46a5815b1c494dae6aa8e2d02c2304a1d3c04b074e00aa9b4c21103dd4d9e06792cca1db182c30690eca6cb04fc08d53638b8a2aea9b0d29b1f2a0f248ee535f81f628229aed1e50b453f467e88ff509754d6e2f8859ca6b30e348eed1dd0be23e529aad34f00ea0f3c9aa535783de001a9aac1d90b394d4e30c8240a6a3473c418833ca69f168c8ee81d8a69b47a4202534b80fe028a9a4c27f268f18b4335534584da19b22c3c61b0d46161a9a1c46709e9429632290a4901f08a43208703101d4cf62e1886ea34f11848d352478c261704923933ca683426499fc777107540ee229903aa67b1704437533b851a446a837c28d20dd4c5e35587af0f5a41343c685870dbe0ab28b5c21d262d1da62f28768873b0f541ce47b5875e1ed245dc68f1175124e36484929ef314247bc437580960dd2889c6a5222540ae800902a82270194089479b8d8e1e6a79ec6c922d53ce679e8f38a19701cc86548458c0a2112987c3c1261d1f3602387cc87f30fdc1fc4fe184263f8257fc13515fd1cf6101873ca21b149488651378e2644da989c3cd09cd20b6060882ca5530864989404d84320132946c139251949b62ac926ca54f087c954526b879e49aa8c7c213254d07e60fc918ea427181490949918c262642027c307009d469631391a4a36302bc8d853398a2245a28c6c2152319260e30a8982a173149485c48218d9e2082408c7031021499e03e9266a66f05043e851e9878647a299ac3cd2429445e35c9116a15b06cc8564fcd80723f32999c17f0306331297ac29925e94cc635a8ff0a65f06cc0f7532d8bb61ac4829532b87ee19aa994c6d30b794c9e1ea84eaa64b1a3427d50278436409a991c21503b14c861e98663263f08742f9531d90321e5416752bb871a4aec1c8531b819e029298cc3d109cd)) (q (ReplayFast.packedGroup 6 0x26644b3838301f651649e0848088bb1e343fd82ad223e1b920e1c38b0e2a124c5418349296a26720a9c4930d860a4429589911296251c543850f08da192438c883f10861e0c1a881510fca2834a5787af0f621dcc3a983451342089c04981531f0a09040b88ac1040209b40d2913f04ea4f3c5634153844e143c34f87030e6e1c949a2845f08ba070c3d7815288db26442498a870a1e1a7c36182910e062b2c2368aad08b6130ca378ac1280e2834a5787ad0faa206c23b85fd06f217ec88b89a0a80f03eca2c93c1274517ee04986170f5e1eb43e48773103609042fd865307d111b62498991150e2b2c30b850f0d3e0a443818151295e1f943d787ad0f6228343e487730ea60d144d08227012609040b9865329660fb4563846d2271264628b94a5132138fe71f8eb71a5605b45fa4991868e26449efc4930fca27b24c8d4af0a2e0d1c3d787ad209a1e34a2c8a09132252f29e7c6c320e20b3c3d786df292d0b3e14882cf20e14ece31087071023204441751598aea4f7a80bcf87130d3fee1a794848e6f1a7c2ba93b90706187439b44938fca124a408cf9b295d1f961a894068eb7113420344938eb61c441c584930a2226a41a793cf27651d6e2498a0d0e3a146428f90171f1a27f238ec6350a323fea249c71d07161c441a38351034e05444088aad08b6124c08685210fca1d6c0cf481187161c440a8835105220b144e888110f5e1eb480c87972836515c56347df889a19aa38ec71d0d3e469c28887df06a24f3a3efcf87068a264a38ec71d0d3e1b0c148870306a205448d38aad08b6456428f87dea2b31c7434f83510522469c556845b02a21c0c19191d1216211a40ac8083064e1eb48ac8ac708764afa9efc6810f6652ba80bc3510d3e1b0c9ef4f878c46405a79ec50f13d92066288850f068e2a1a3efcf3d0fbe3e1c40c471d8d6e43120a9c32b02a61c72a5fc57b0c8619a4938827f23c5124e2908492a97b43c4a5dc347140952e631090b6a96f18bc9f8459f8b9a167aa5ac151295e48969128f78a967148c2308f8d235e157c88454b1a7d245c2a57c29106a2446aa56c34f1351529e748817f199141c61489070a74308a41924819a74220621c7c6d1294d0dc61b8838ea957191421254038c86500aa54c3790b15528e5018f848f9f09fca5147378e6e1b743e754a7875212ea804c64520115296314870d0d0e42e2a51c62d20f95286222949f8a4a15b2a03d40728b31a7c1489458a93b11147c4930b2149442e88587b0a93701b40358320a63315ac98c856ca93311343365497a03221ba9dcc57507064ee2a4ac6d10969524e3c69170a92304e408e548f82a205caa46c22504de090287ec51121f90b4617c82d0a8df1a7c2ba946ea91704346f8472b8452024c13783250e564d4a8b8c69f22e14cf61149484847f0894137823ea29b15ec8a64a519f364cea4bac97514a13feea35870c8feb4cf43fa8ffaa15f1914857548981d20482a43c62d0ccd5216a428324a02f405ca42d0150e0d44fe321913ea90715dc55947238f1a0ab21c5c38b0e46289a154c2a910354e8e34f93a2a8e70f6421e930b08491c8e391834328e552061aa89c6a8ff01ac143517185f245c2a3ec0fb1afd51ee1d18376a8e71c8c34f94731572280407d82f905160abc3c68835267251e61a08996a8ef144417c828b01f645ce8b99144a8eb051c0d65473867e1c8aa38c03b006a10228b9d173106951be9b98990a29b11848a6546d81f65082a35c68709e91c8e1c58a270d3e1c8c52a834714020be44e38291069e208c3d6878d22dd0b3e0f287ad0f2e0b3aa34c5191f19519e11a9465804a0562a2bc4610a52515c7c447238e462954a33838b28c9519e391835114a951961a989aca8c70d3c4e35009887a4022a30c59902411c8e1c58723144d506e361941a8e4729543918ab8a2a314747c6472385221b0c34f945d0a221c8c3ca880522a22acc4e3941b83ca21bc36f82cea2a31444321911b0f6620ec99c8707132e184430d827f28351c8e7c3872322a20c9281bc811206e21baa2fc511279d44fe313913ea8bb1b5c3879132a8b71914335545985f245ba7fdc69f1ff5515e36883a9235e493c25d5451842607caa0bc35326752b660a081ac8fb706cca0b438b8716515c56c87db0b8e184c1c5869f068e280407d828d28420d244cb50698c2609bc8af906921311f6e1c583490fb54f8e36993e0a53f01fc94f5031851a0aca3edc7db28ae0e2a3edd45915620e2c31786b50e060c8c34f945b28a243c427f8997140229dc54f822701f60a3422d84c30d8211ec3ed90310fa60d349f15451940203eca28545ba6620e2aa2cc347071550860e4915f146f1ff4159497592ea3ebc51b5221851a089c0e4832b24420aca9a2c0930706187c82687c90ee63dd41f682410b7e10ac9a24ad995b20e2ca10945786862952a10c38b0d3e16041a38a0101f60a341a48997044e0724a1082b30a323fc43c486871f364ebc27d5455a44a05ca3edc0930d3e11ec3eb87db0fb21dcc3aa88291f0a09040ba81c104da06842ce836b0b7e0bdc3724ad987160d1c1a48343156a0e2c36b86291562295450090f10d6a1c0c07d828d09fe1464a2884b9153e130c56c94538d8240c256cc99714ee024c2bb8ad91566190ca145451932e29dc049857914aa1b542308697053e) (q (ReplayFast.packedGroup 6 0x442e3039470903f024c885881ea0831aa428093b88eaf081c820419f8eae067aa78c13d22cd418e3209062a2ab45548a253918fea03ec0499391107153760bc8ccc9f0745e41b5467d81f635e233dc28d01f619dea2a832a8ce30a3435394848bef3e6c83842cf8d8e0b3a1f6c67b0ce219dc33e8f8287cf0fb42fb83e6a9b715ec2bc85eea9af20dc82685faa9ab3fc428c93daa0c70d3c83881e520c6099aa69c21903b55326150823106795316938809ca983303c0ae8e7ea96708ec6da547383ca2ffaa23c1c91685346668c8d1b04c230f28a0c6ad220303ec15947f58a2618848a246b980fe00aa35bd4ed156e12fc55546b3848200e401b82c28cf314ec7a34491992e065c6d5432d8a16521215ec1510a2642da120c33f065a1adc54d86b30e1e2a5c1208a6d0e222a3c35c86870a2a0d148804241867e0cb4524832d0d6e2a6ca60861b0d32144c38388390ea609040d0815102e2024c15e4241865a090415ec345131d090635b832d1536530430d86990a261c1c4178f9b106e1dcc113824104da0af41b5834d29a90cb634c94c109220cb4a60861b0d3219e43fa833f29e228fa3fac6b3065a1c441c587f50d721a1c1a2833f220318ac3ad844d25a25314a6491008cf31acc196870f2982186c34c86788feb1fd41969141067e28fca7994c0a2831a64a60849189220cb4876c61b28b11fd6359832d0e2214541c54679867e297ca6889cc865b1acc35c86b70d0a0cb433c851507161c54565864507b210f4979862b050a43b4a654679865a1adc35986b90d0e1a147d184fb07161c545658645087a4bcca6591e928e50cb635b84910d66530434c8687150e17f41c187ff0fb20cb47d18f8d0716536c556432d8d6e13fc28e86b70d321acca608a87070612442fe87ff0fb24504556867913a2535c0a787f71f361f7434194b3158e1fd432094d3146616ac1cb833f03c63a2c5319447097a08a419654d7892253042fe87ff0fb20e0c35b86b30d321a1c8548f8909f60e2c55684ff29ad534e32085a8a88f0d34a2354cb8c564d2433584050102478a194c15106a608a419454bf844a0544a69444f8a2a43cc204844f25994cae0da823488ef0544195432d865a19fc23b51018c561134879c51508012066305862b010202749954247848e478a248c8190d6653042e38699092243cc5418a970a1a0e0c30d86dd297e440455454bf90321acca6085c70b7e170c8b08ac2a2270cfc1ac5101a202444a40cc8190b7e52fc22294dd107d52fe34390a8a7c30d144ce50f38d6653042e190f309224f843888ab2a7c31a1ca5e50f38b7e1a0c87993e0a38328bc0e18a5ea1e71acca6085c723822a5c2488687072e144430d86990e0e20d43f0945d2162469c28f8aa90d8243ca8e0c6b923d216fc31591c1297e10128e0c44d1033124435994cb0e222a3a248c6b30d6e2a6c40c838b0a0a12420a9ca6302a628ca248c6b30d6e2a6c40c94ed071653042e38acb0b862b1c32185bf0d0645848048aad150e1b04290849090331adc35994c10b8e2b2c2df85c3158e2a6ca7b866d04da190ca7a89a123821a644e88819044a171c56585c3158e190c2df91c1150e53e43eb8773048153ee3e08842a9f30e0c8b09141155953de35b86b32982171c2228acaa9eb18b433246d9868a268233cc6790db242f2a79c61b0d3253c6a6889bca9df191421054ed89960e2aa75c3a308413a2e34386831d15532698694c8a9d318dc20054e7834e05d28bec4bf22f9538611387f8a9a70d4c19450fd868a267a359c6b329a61acc4e78a99298243f4a7054e589fa155c27d42398bfe08e2a71c0cd039d538635b86b31599537e21292ef07b15376985866ca9b71404a6b54d98bde19b2a6bc45b097e11daa6ac15106511d8e3b187a284d309bc13450fb88b612fc87d50fd86a6186c34c90fca1f71c0c148810d0d9243eaa69c33f14c153461a990fca8b31434a2c85fca99f0e948ef5425a6720544a1254c1a9821ae454954cd8cbe183aa63c1e51455530619f86b914b6531ca6086b90d320d141a990fd0c462662a65c71107155326952866ca98f1ae44e454c58a2a13eaa61c4a10971530635c86b7158152f629290b0a94b28ac0e18a5aa92f01cc03885ed0df951be2ed925ea8b31eec41a870687d7176c336423984720faaa18c0832185506e1e383aaa533020c0ac517787a64a621f4c7d70f921dcc1f683e906f217fc8bb5407861a1b3c37c5403841e4ff60dc8feaa7bf09348f253dd823e04643668598a79f18a49e0c6af0e194ece378849b0d2d4bae128930ca2bf0504080511f814602949a5936f22f6007c0358105211542965f3816d1a393e8604986251f4141b68d38992a02f007c7bac06b02091c8e8a581c90e4620d23efc62b0fbd34c67fe91e50b71264630f943092970eec9ee483f888a4292089c05d02251f9631394028e6f148c69847198c564ff22fec6a91ee917ee30f915e89871a9c975449380da17ca236c61f22be0724836445f8c56199a22ec5c31579070e0a985110d3e4ecc0a984930a221a7c80b834527bd054e24981530716070c543845d02a6070c1a287e514191176a5a89a083870e2c26581c3068e0d249ef845f296a117222fd3df0a0a132ca5a845e88bb18a41a383490d3e1b0c148896705f211743d6907112ad117e249869f130e) (ReplayFast.packedGroup 6 0x48ec161834d0d461c14345860d0c0a05447f4933b06963e6c12e828d100e0aac576880381ce200a7f4c9f929a226a25bfc71305c52df62bc87ef05fa1344171861521ce2a4c41086a514b653444e447ef85fa1a1482947a78afe15f40ad816716522b7c03f80e7006a00aa17ec4d124860bf438282e3058a1a442bc857b0bd22de4a2e8b6b16fe1c3c3d38b3b0ac2156c27a47a7928624fc4a08579157e2de4302857f026647d499a8a990abe2dd491a838316fa480c54280bf080a3f9c8c682031695134617185790af60c3418285e916f2134217ec2e30af215ec25e952505fa0c34182952089a3482c9cd42fd89a20bf425e95250e0a15e42bf921500ea07749b144d185fa12f434985790afe1a148a984d1247648541618075068a076a268c57b0af217a4a9282e30afe46748fb8b67139e2d8413790fc85fb0b8c387952724620c1415384bd2a4a1c1416286852a523fa45ba8b6b28ba0ee409b82fd0a561e9c3f784d10a220e0c5c08515150954a691884bd0af215ec8a985e8aa4f48c425e82e30af21c3c8a98abeaa470d14a69523185c615e49189523061a549aa91c579246212f4a9282e30d0a548c7d292171fd2549e3878abeaa4715e4502857b097a1a2c3428a9301f62c1c37c85e8a46312f4a9292312a45485e90b919ca4631a2c34985790afe070490c91fb03be3f7c2c38b7506820bb43fb9231069a3e6c4fc8a491046270aa92c2e30d0a16fc7f48b78a46311cc5838fa50212482c9185523897a1c1417185790af64d8c1869521a41617a49cdcb070e1e544a9b1c2e30d1615e42bd86850df217a4a849245a41a3e940849231a33a01c48004b178e1e2a62588cb110ca62c5a90bc213200148062bc857b210b01bc03685ec96f315ec5bc85c70b822b125bcc5790af64d8c55f4b198af215fc1268ae9842a076a402d20115bd1fee0e4899c855b0a3435582270392426484282ac8df71be41ea909485c715ec34586090d2615e42be86850df617a48f9830d21ce1be417883d50bda01b43fd82e3022e4a8c212926d08510b8e30482e324ae10a23fdc0ab21d6007c7c4811a8df7548c2bc8abd126e24ec49c857b15861bec17b830d060a54841b18ac923f6282435f869d0b862d2c0e38b61039202f44ce83410692297c565828d160a186c27f870722e620dc41a80f7209a1fec82d858507721b9237dd5230af22af449b857b15861a2c2bf86850df6201403a83c707a22ba41ae81ef24621bdc56485c316d62cec5bc8b7d16c204cc90b8f9695d3548c2bc8abd127a24e42bd8ac30d161a4c34282ef20a62b242e18b3b15d22dc237dc68b0d0a1bec5b38ac895d306140bd8ae91652039c9224805900a40044028579157a24f449c857b15861a2c30486930d0a0bb4178835706ba04fc4e68a5f0dee01dc56485c316c22c640648151165249a493784a508412016a918579157a15ec561868b0d261a14036952506ae0d744e68a5f0dee19041148ac90d7e170c59d8b61100a0bc458c90eb01562ca400f817d24ae2e0a402c34d03c60b942d58b1d100a05dc9cd5525aa461a2c34982ed041e0daaa91c579157a15ec561868b0c1a1a4c34281a12a420d7c1b382ed21ce1bdc56485c316e2400403689cd2a3e43ac19e835314bd439e34585790af61a142f4821321ce17b2a90c579157a15ec561830d0bd22b242e183651675547e5748b7104c62d8258ccb1916ad547632383a92651546ea838ab6a6bf4d7c54b5069844a41a2a8cc94112921c4448d55178cd654561e994daaa27282c07d8a989ed3544c2a7854d1ed1544e75885491d55540ea818a8eaa23282c50285c3140d543e50680fb15355436303860b0ccd542e54b8a990b8e2a4aa84ca0d0e1e282aa2ed45d2a122adaa2ed50728ba1c545655509a26e2b32a83c38b151d40a61e89028aa0b397c73c823b17e51de66b18f4f08e63d0a3b7c76f0ef1540e07d8a00aa03180c21354ff8bca179c03b53d38c0610a2945c43b084547fe3228428a3a30f1c1e88420a3470c3436790e923fd45c62e893d2a26700e4945498394be260c1a18aca9307260c52f5021a0421bf27c9c335276d260e380851f127a24e47c98aa90a422ad454b845b067e282489991cf21524744807834108d214444c18a2f0242041c364810d01f62bac26151339f262aa4290833f14122a5c3528ab5029e144407d8341133a433c41c875302de05cc0d08093221a2a0a7c9d1a3156a3e240aa893d1272055c7ff814f1f1a13fc0d38f9322e2118454b9133141203ec0b78755107653f68b494f986822672899c2950d9a44caa7bd12103e545c655a8f89145e069c7c684ff029e2a5c1208a090d3203ec0b7874f0eaa1e3441d91710e0e2b24a06c61b0d622af27c9c46106823e4c4ce86990482433c50488390ea605bc07d8a96a34724e449e851f234e2a0c28991a3048228243fa8a97107203ec3a9940d145e0d5c1a09351133a053c8b2540d848228243fa88350f1a20dc8268699051645c48b78ac905ee135437e86b10b7e17f455e51a3927224f428f940d23453f463478fd0a81b11841ab8f93281a4d428d1d1a7150628bc54b86a5067e28243fa828b106a1e348b8916f15920bdc36691a2a9eb145421d8402a9e718dc7e4429d8daa0a7434b54718a663a3a9dcc09f014a18b4938513b81be44ea95ac04b2569))))) (q (q (q (ReplayFast.packedGroup 6 0x15e41ad8317063e486458c8af707a643845828adf16122dbc2a6836516652b7e2bc89c91122224c56f807701a62bc2584c5790af60f4c87086630de6097c1b28b08960b15ec1b086f302e215fc10f81f106ca2c1258cc1710af215ec5598ab1138e289c50081e516a22cf41a781c928f22952584cb2f0a9a2d72582cb550a9a2cb257bc3610de60d9459b4af1969215345954adf9352224c0e491cb2426255a1b0c57b0af217a410f8b04855328745368a85038628fa0b8c2a9163e05c410f8b0882e30aa41b08685163e1814386868b0c12485c58c866b02e254548ad908705e62b7c578930706d52b7e154860506c21a14386860916322c7c33581712a2a456c179868b242e421c1e992430afe0d242bc834703be259c4578a010f9a53fc06781a715bd05c61548361068e1a1458f92171f4a2c64302870d09fe15fc1a4857903be0d0c345869304260bb41af8af112ce26a44f294bf02a21ec43a98af71402069c594817095ef2bdc1b04af185520d84342835f068e2c7c90b8fa50afe0d242bc81df0c0a1c345988b6515e2069c28b8ab096cb0d8434283490c0a1c340d38517132d2bc61a682a906c22c7c2df857f069215e41a381df0686187c57f81c90bf626d45788801044a059c5adc77704852c7e30486050cce15cc58c4aff8bf651248374adba50e3eca56bcaff15ae059c56d847320852b5e0b38ad68ed31da4576c16702ba2bb2574c21d29b50bf62bc857b05fa26622d5c5790afe2ba21b0c3610b56087c1548b09861a2c16a8a8ae38c1218141b1866a8b5716ac1b04adf95a62cbc11d8b2a8fdf17ec4e447a796122b8c0bf8b1e8ed3420c5774361a4860aa434586930f4e0d841af876886c31a2c3498b0506c20bb23b4c2ef05da04ec30485790c0a15ec335866707a6034c10987690bdd1e9e3d387ef046e0a9c1548b1906960d5c1b547a796b60aa434986850f4e0b0c5be835d15be48ec90b47a78fde08dc92187a705521a2c3068693115e0d2c1ab900f05de0bb40738fff01062c144d490010426547a582c57b0afe2d923f7cb5b0fde2c1415486930af21a147f4899912ce186c351833f058625ec5be834d06ba2b7c4ab921702a24a3485b84830a16144c4cb906d130d2df62bd82a90d161a4c2bf8b7c9fd30d141a089e50af22814351861b1fd12c1636c8a0c8fdf2d6c3d382a90c120a9c8638b05134209fc56f92171f4a2cc49a484450fdd431e153868b0d2615ec2bf835705de0bb47d2920d16ff084c0f74b0585521a2c349857b0afe2c141a68b7d85da0dac5b2c28303dd2c165ad82a90c122d9413f8adf26922c145be4af996862d8c1558af896fb26d415382a9242e3e9459881a72676271c3d9844d10761fd44de4b058c1a18145ad82a904fe097401a86a70f4e15e45be8a5b0c362c141fb8b7e960b15e452d861b0d4e0a9c1548b05242e3e9459881a714aa11345bfca3f28b229225bec60d0c0a2d6c154827f04ba15e441182290f6620ec5be87f5087a29f25bec2a90c12181430d867109fe199c1b592171006404a5b2c2a706952d6e15485790afe2d6c10a827f03b52d6e5ad82a90c12181456f82192a2d2d6e2bc857f0d0a414ca91921896b3081c05e827696a740048ce4b298c1a1814045825d165e2cac598823b12cd2c9e59f858316b52c1e59e858316a5141e281850714d91e9e3d38b0705522c663458693050640041ae82ec960f16fc1548adf8c12181433347a78b7e16ae15485738c12181481642fd933e170c4cd42e3952a170c54c42a98d0a0b8c15485bf05f90aa62b985790afe16ac15387a705520d240ef9244855315cc3d385ab054e1a2c349857905520bbc1768fdf1f4a4832154c2a912921e9c2d582a70ae60b8c342835f06ba414c9018acd28ba2d9c2af8b048f4f16ac2b982a905c61a2c34985790af617a490b87a705da20842bd85790bd20d7c34586850df20a9c90c8fa516622b7c26a926915ee298ca87815115d92bde3028685218d2b7e2bc87ef0692069c55889c711ab41a44cb47ef834e2ae23d3c57321cd16ae2d587a70ae6485c34985790afe1a141a294d30fdd1e9e2b992170af615e42f482a905c61a2c3498a0d06920d0c4b389e52346439c11382ed24760d7c4d494bf04de1ebc57a8b2f0ee6059c9a945ab8ae6490c34586930b560d1c46a836706ba2cec17787a7248123562d58349068e259c1718b6104de26a22d5c2a905c628341a289a10b5615cc34586930d0a0d7458c82ef0fdf48ec16145ab96c209bc4e8457385520b8c2bc857b061a0c142f48b790ae62834505834912ce47ec5a5868506c6480c5b087150476280456f90c5263515ce171830d16f215ec2bc85e9060a47ec154868b0d221834349860506ca0d6c1b18b3b11aa480c2b9834904ba2524a2e91f50aaa4c1427e457386b62dc41b28b3b23f62d2c2bc86050d0a15cc38685ab160e056c0b38b29260a2b7a2d5d27302f62ca22b9cac103922682268c6c50b550bf68298b7885532dfc5be84d10fde485c17e82e30d161a4c2bc857b0d0a1be487383d505da20842f6909504321a2c34286f90c2a1a4c91d82c305522bdc5ac95030ca613545b292690abe2c9c0b18b6885531a4c342923b05861a2c37c86a3231a1c042b9857b14ba29544f28a4909aa144407d8a4f0e0e2bc4362845b055220d28c6c6930d0a) (ReplayFast.packedGroup 6 0x34c2b294ff144e28bc3898a3316170d241a3897120d2276257ac32d069a05c40ee836b0c1218145188af50cce19ac1e9951500e208645858b0d161228cc388907d144d2c365a086e116912c2e2b284ea95eb05c42bd8a2d0af228ac51885c3065a0d340ee836b145e17a438a920316162d9a34ed45914390cb60b88579065a28ac0ee868b0d0a1a7437b85bf15ea0d241a3834312e2276457f8a1495eb0cb457a869d02e218243028a33162a19ac586843d14392c360b8868b0d0a077437b8579145628cc351861b0b7e2c3258ac1710af20cb451586a30c361a74345868503ba1bdc37c85bf0af61824302857d145e2c543898a2709aa288495292a328b22874200855308412c560b88b15162f1c4c5134b158d2215648594b0b8aca289a34ec171065a28c434e8361161628ca34ec1710af20cb45158a310d3a15ec51685c315ea18243028b150cd52c260b88579161228aa58acb0b1466186c3888a27089a2874586d45914412c2e0b88579065a28ac1a48347068625c44ec931714292c261a4834712e207244ec4af5865a07740b8835d16122bd45184b09865a0d9c1ae8b3302e2230c46281dd0d161a1437b86f90df6198c10e828516da41142a78a2686c305c4518870f145d0cb60ee8361065a2c241ae89cf15eb2d8c36f8af4961305c41968b0906c207743458685112622441ae8b6316a21bdc37d82cb0bca40948438b148df71a2c2bc857b0d0a1bec37b4b098af615fc10781f095f31acc4574ae59616062c5724ac58c2a186c55e432d958a0d842bc89c913a2186c1968345068226a44da933b0f6620ec8a2851113850cb61b08ac513a215e44e4861b0d46255c19689c70a162be44d4833f136a0a44583c22729092be61b08957158a27442bc89c90d460cb44e3850b219e20dc82686090c0a17ec2df89cb8cce272a196c32d0af615fc0b881f506c2077434585790d0a2be44d48af316822cf417c82cb139e1be4586813f09aa047a57cc32d06c2255c56289d10af2272430d86a303ba05c43498685067e0b0c4da8291044e521427f902306b244ec4e2810d16290cb61b08957158a27442bc89c90c361a8c302857f0382077c19f89b50522089ca428325065a13fc28987af138e26f482690132952113a562c34715892bce4e481c912ad2b1657981dd158a2d8a579c361135215fc1a4857903be2b140ee81710af62be47d28b15059607d45a84ac586862b12573c57b0afe2b7e10981f095ab0d240ee868b0d0a09fc13e89d1139a1c4c38789c7139e411437c480583922d0222ec5bf0ded0d862bd857f02e207d41b0845d16a205c4199835f16462cb40ad8af3227605dc587445d88ba0d842bc857b0afe079455d880506660cfc1a0835f140e077c4cd81c9167e2cac590826102ba2b9c9338ad488bb0d8422e81e506ba201222ec57b0afe05c40fa8ade86c311742bd857f02e207d41b08b51158b05c41ac48058af615e455d857f067e0d04503899b03be511a22ec45d05220c8c2bd857f02e207d456293a10f5e40644378b07158e2c244024b0786920d1c5834b098af615e455d81dd0d161a1437c822905220c8c0b886910d46186ca4284ff09ea404c9378359162a0b2c5b14b078af215ec55d899b15fe281a57acb6316e21b8457483d516dd2b162bd817115ea2b140e18b0495ef0d1c4fc4af58af615fc0b881f5064620161ac8b5088bb15ec2bf817103ea077434586090c0a1a142df86f708ba199c4028adf86ba2d42402c68b0d0a07742df86f702e215ec56281c315bd15ce1a7836194ba07944da415382a62a6a0eec80502e22bd41b085790af615fc2b98363266a2c1c22e89cb063a0c5c0ee8af70c9e2c9c5a694c715752bde0b885790af62bda583c805266a05c457a835b06ca0d8c1b085730d2215e45ab8b6116762dc45ba825f136227344e489c3059a480c1c18b1d137a49b45c1853d2162271a57bcac3157a28bc0f28b06939715e42bd89cb139a17044e44ac5958a28c40f289ce900b2c241b086850d161bd457b845d02e20d84306869306ca0d6c19f834116760cf4a4d920b259a2012588ca9b162e2a5a584c3610d0a1a2c37a8af708ba05c457a8b5706c60d6c5b08b7104be2bee4d8835113692bde1b0857288bb2de42bc857b159211745614af58af615fc8f34ae389124b0a56fc5790af60b8c5494ad7918a24cc0f28892920b0aec90547178d5243b21b0c5790af62b8c87083d306c205c42bf821f03e20c5c90c836306b61c5c5a38b3f167a2d0c329825f13991c5e1b1857b02e215fc10f81f106b60d84379857915c643841e98adf06ca0c5c90c90ef00d2481c90091f3201a1c5c4228109120a4d7c5618a2f24722732482c56f0ae22d1448283d709de2bdc100865316f62cd45bb8b7315f602f409a84730f6924162b781cf013e148c57b801f023a2c443298b6d03022cd238bc3610af215ec57190e107a62b7c1b2835b062e183434987fb0e2e0d2c482833c8e2f0d941b18361062e15e42bd8ae321c20f4c9039201043e47cc8068adf0a561bcc36b86850e0a431490580a50e2e21043f48b090ca62bd456b8b2e96132cd456b8afa95ef2bd4597815b16491fee55e87fb14112bc6a5689e495c72bdc5788ae2960b2a540f28a2095ef2b7c302907c95e315e42bd83d324592b7e1b086f30af605c42bf821f03e2)) (q (ReplayFast.packedGroup 6 0x224447d8939069221fc143826f10d92c6642e806500c6019c034892c88172174032806300ce01a4496840b128121b601a803b1631102e4868b45068e102c1a488af10da23ea5a2c85d006e00ec03380690be624e42e38b4516ce35b41a393d696d718a43354b6791f60e0c4864b65872e2d8e3228445214d102e28d840a96c3351460181671cdd2d7631b840496af0aac6074b55a67e52325a8c0fb27452d3e32191708b3f189c01c803b0b3d2d1e1c1850d168d2d36356861f28d92d2e12083170ded2d2601c803b0c62168a5a3d14b20923e025a2c635006a00ec28c840896870e0c0e48ed696831b4c4194b3fa3f23e0259ec6270b452cee3898948967315d481c4b379a4e2fc40b08e0a966b064c0c58dae9667326c0c78c58965f380c8ba8da2965b14848dc4b299a524f647064b239d3a4ef46944b21921a4f5c42e892b115e00dc01c81c91f5e23ec976891b0a0a146469a4b1b8c6e097258cc3830126301237fc6ff1d7124863138920962b04cc6a9437185120dc2583c8c3121a25040e188e495f3188c583493b8d5242f2490c70f127123d636a824105264eda478c151286a4cea43ac035007653d2436cfaf10fd217635a94b68d670a4c18286b28cbb13548ad4371851a2be2160c6290a2e4f02002c36f00ae1f0c002839884b3010401e82c11b8231b449d8259178e2c8c1b8862b0c623f345958db91bf20f0c58d8dc88787031ca17437192760b041e1862716420dc46f680411b822c8c49d83c30c4e3f346dc8259178e0f7c42e88f10476160c6e4865f1bf10dc60208dc1164624ec1e186271f9a36e412c8bc705820f14330865d06e237246fc8de50476160c43643c3807a31b41608b15078637e458c887487870f0c5918259178e24ec01e8c6d00823704109858f0b2237946dc83df10ba08ec6e480c7050d21d65918259178e21d404988f487872c8c12c8bc7008237041608fcd165636e46fc8b19124223d42c183c306e23792591c259178e24ec0208dc1058218dc3168633165637e459183c3163223d2591c93b0c6618dc01e8c6d05820dc46f28b15058201046e0893b0c5a18cc5958df90c6e09645e38b1907be23d212cc93b008237041608b290c6e096431686331b722cac6fc8b1916462482595c213079216d42f64b29807a499c63643c3878a0f0c6f683df1bc92c9e0709298964b0d040ac4b238b062c866f28b1f87860dc258dc23b163221d249dc93b007a31b41608b1b24b924ee01e8c6d163e031c064806d00823704160860b037207bc2da8df90cd22c6449d4b1f807a31b41608b1b083a394a58ec075074207ba58cc03d18da0b043268b15882237b2589c26104e52c3e8c4824125092c360a0925896170dbc1cc46858d16182430286850c9e1b7c33386f715912c26355942095eb193c36f8ac895e70d7c8cc4aef8a922ada574c13b03592b9e36e8ac895cb116c23f4ae18c9217b256ac6090af218142bd85e915d219aa4e5c13b22cd0cb602380e706591dae5778b3902da2b4a37dc0d326051ae6023804b096d1a7606581ac8b870fdc28e45ab828a0f44274457da75a3eca0f3c1290596079c180876b0f4515ce1fb931a899b18148f7445d818a06b21b0c4cd29da133a196c57f0afa00d435c41cb85fe1d8c0e541e783fa0b2c0f342fd95ca05dc0bc8ae082e30cb41b0817103bb0d441aa89b482e30d84196857906820d540b882fd139105c62bf85730af2077c1b0832d03ba05c42df85c315e626a217ec45d065a0d841aa83410ae60bf44d48361065a11741aa82f9139d0bf62bf85730af2077c0ee857b16822daca8881c905f91176196836106aa15cc4d4832d06c20d542bf85730af20d040ef81dd02e2117457985c288bb0774345868508b915ce2bd857f02e207d40ee86930d660d8419686090af2181419f8ae70ae60b241638b0f008e16ac37d834529a61a7237dc36106aa0cb22d5c1c10df60d8419685790af608542d5827f15aa0d3c5318a5d14b6297c35192468ae72b9c196833f0af615fc0b881f503ba1a4c3598361169e15cc56b89cb042a2b542d549cb8af60cb419f83610afe05c40fa81dd169e15cc304860515ea1a764e5869c95eb15fc57385792a452b9e196857b0afe05c40fa81dd0d260d8434282c315ce2d3c166923b16252b9e34281dd0d260b0c2bd857f02e207d41b0832d05920b1c91d8b0e8df70d1c196836106861bec1a7834903ba05c42bc857b0afe077c0fa8af115e62d041638b3c900b070c4fc46fb86920d8419681710af215ec2bf8a5b12f61bec163834703be27940e481f516791bee1a4834712f615e452d81dd0afe077c40289e48d3b2dac1638b568b872d045a582c715ce2cf21b0c1710af228ac1b0834912e2187c2e1869d04da0d1c1a18b0913b228542fd822720d50d860b8836113b20cfc50a8171065a0d4c4d8436182e226c434e8a3306c209fc4b8822504da15ec5168579145607743458685039242643b887bb0b0e26442df8af486c31a740ee86fb06c1170e0b8857b145a15e451581dd0d161a142df85c315eb1bdc518469d82e215e4515832d069a077434586090c0a15f4342836b13622bd437b86f90b7e2c343358a2f0c262c2c51986a30e26289c2b08a21254a100434e4b0b82e215e45858a2a961b077434586850df2052437b85bf02e2230c46285791456) (q (ReplayFast.packedGroup 6 0x35b601880331a771a8c2c5423f805a00c411f400f801e40a2699c00f29fd32b600792b4987f003c9a8466f801e19ba602c00f27610e9e00783a697fb003c81d47cd801e1f325e7c00f25e92e2600790329707003c8134b7d801e45aa5bdc00f24f12de600791ce96ef003c7d54b75801e472a5b9c00f23792dc600791c296df003c8714845801e21125b6c00f21252d9e007908c8623003c1884b5d801e411241ec00f10792d5600790589693003c7bb4b45801e407a59dc00f2049255600789549643003c7dc402b801e00aa03bc00f00ed2c6634786f8800b0ebc0024b138d463fda587c1f32246084c37e4b0b8d221a3434394609613003c1e8901c960f182ca654b058a4243ea514c6cd27651ace0a486b28d0b02cc589450d851a1432136c26d0d09079e0fe81e693231a547e842398bf208e2391c6a70e45252635294d09283187c58448e58a0a2392034c04300d10a762bf829c859f0d3c167492b8d5a24aa49cc3af161524c606380aa88c7118ca3d429584820a5235dc2410d75096601f8258809b090402641438286051437e492d8d524d12261c70109850cee97d833a8eb718ac3ad439d9f3a0e72236c6ab08d924ae146916e92431ab48b7491b8d5648823dac0330f69244e15f93de921b458c9df48fb8c8a10f431585191f1a3f12472c6ad145123760bc8c6a91b31c4c4a648d1830a065c6d448c983f6437458948c397e63aac1ef8e9c916b18d48c548af8096011c23088918d9a12da443c04b008e21e623092fc90e706140c08c6c839b10ec86084230b2a0732170c2e10d2d21ae0a2923f10d61b34271486b828a49fc91f4859883e183a161c24105850b762509126827b04f492882dd0232047c257859890a7107c977480d8baa41e23bbc00f1f591c86007917680d30ed403446b39fca13a2339c12f05560bea300c20104be4ae22fbc02d015e1c82187c30f233116b6037806d0be11686007868d0dea4b9c10f910e8917001c8ab82ee89033594623819919e111e6017802d1739102e0a28b0e86e3098c1308ef885c732e4656825f199508f654981c90d56187c1468227047a17eca1082ad8fee20047cd877706560584121423d855a089c1468a9303921aac30f8a9b05a6452c11e82b305c60cac3d7877302da090a11ec61f05a6452c11381c90f1e41343b98f81047a090c136864f07c62a5c1ec8a6c85c72a6c169914b051a0724355816305650b4e113828d03921aac30f8837106a20bc3b9878d1f36090c159816106550ab62df8a9305a62a64a8582e30c52190c333826d0dbe0ab2169c5bf044e0a343818a930392187c357905314420dc435e86cd0d962a2454a89c320e20d3c58286410f5e1eb416990191672122c2d64371851a201c2fb89c285d704ac0948f36858318dc117809904b901a6018916c80cf469c0e740658d5e16fc2e086f50d962972031c4810ce611e202cc00f00ee409c10e86f68077189c2ed93148073003c0239046806b3d2460f83df1e85004e2e98664801f003c3598013115e2c1a009c035001e412c16080130d46186c8278289068a102c448880d00b2521201ac8af11c9004e457800f0482018c01a8013007200ec0338065110e234435982eb1692168488b86271fd622d44648859050e2364137806911ba173c52e809303ca2ff2034c8af00ca00ec00788d100720bac31388d90e1e0b02032c00f068a003c0328063007200ec033806906e20bac496437185820dc4435862710e6180438788788c03003c3598853052200e401d82410b4216fc45782c10e02173c300437186e20b04495892112810dc6448800f0482412c18b8371125620345a4862711f61cac49c48af867e003a43fcc8d04ca398a43acc431a7609946a2459f976e05fc5c442c185822522286c6a72679003e457800f0582252449c88c310fe244c48d859f22962434286887511f5167e448859f11ca24c445748c38b3e2394457800f1272244c48d88c311f6264416087f5129126464488931905e3e6ca0b48c3806a00ec21d8b5c8b3f003c49c82c11292230c2cf87131235244e1608b3a91872244137834110fd167e1608949112222bc0328063006a00ec03380690b3e23ec21d83410806101443f84ff0c6208948a593411259167e0078939115e0b044a48891068221fc5aa87f4806f06140cb8d9e80230aac72a400f85820194031803b00ce01a4457800f20a20044315862d129221fc49688fb168e2432007c8af05822c641a0800f12922504461887f232a24343119476801f24344488b19068221fc1128941058225241ab829b115e01940318037001e00e4033806927ae144499c8837106a41343b987d52746244c05589911262167c49681c9213234bc1318c3e93231b544a0801300ce16944c881ef12560bb4313836316412c66009806716322c1c49586270b3e4fc40f786890d060b045a282ed06c641f4a8c4b4586ba2c8683e82c12a312c6644888af058223941a582290582252430d8035007218b413f825d16320d4c3384b198582252427f8513221623ea436c86d0a921534692486d9ae2153c693485d82ce056c5e748498452418a205c229044e2122160c85d12560d1c457840b12820b0448d834910fe07240328037007201a448684eb09964f5c699440b868e2c841a4887e8583102c160890d1632102c976806300ce) (ReplayFast.packedGroup 6 0x1ab407d93cf09fe00ec2ed90cd03820de4159878f044a227e28c8a3e8b3b4f3c27f83470c520d24357835112e2276451080fb051a1ab444f88a314563e542ce837903820acc3c782251141228e7d788a18a32287244fc5bf0bb62504515489b969a272244cc971069e255a44ac30d111f1b3c245488d82e242ba442c4610a4613f2440d23b009e3f34434487d835606a443e8d3309ba1594337487d835606a45ba8d3308a6473243dc45508a61ddc8d986fc90ef090418386f690d30a4c18382c290c30de41c185a315610ab655885bf06860d2452a8997044e0a3430f81c90bf60ab44a0485b8b8217ea108cfeb0422084c37b4857933a1c544cf484d812603ec2878bb0908f1b7c7f3481580e64472400c219043e0b0a3fcc71115091fce3888aaa8f970d3c28647c984564b821b9c3cf06e60e423bac13b09562c7403b43f387e60e323b7d271256d1d4601680b920150d8609583b309120d82363c4610a520e3e1c794568cef15e435886968c4b18544a445e18d96173c35886f68b4f18a436585d120f60d8c84f458b8fa61e2435680fb1256426c23d41cda3d20732268c6430c52183a1d4cb3b0cd50e7e1e98456871f4584a8e821307521b4c32393cd221212c41c7813f001e10a2121c0930f921dcca5183e6847f27f414683491326089c11f87b108ed08fe4c9862f278227f427f8a8901f6146453980930ea6523a112c6250ee61f240498f9e83af24bc0eb87f3044a0d0419f8947047e188c43e423f847e22843539145106a1784480423f847e1d5441d91450e0e1a9444f423f805a00bca734225925e1fcc1cf8225068a08fc12188990d4e13448a288350bc2232a268c615287e235a121c92f0fe608941a2823f02a200b401781730ea21d3c3a68755209a1e347cd883b0ede162c45184d104861fe433a88950e0e4cb430a88a689a308a4440423f805a00c401788e111560a340a881730e9e1e3411f82b2848700b40178676844b1fcc11288e11b822232112c5a7044a188c016803104861dcc41b916912150e7e49787f3005a00c4017839f068a134447688f710b6231c311822704861dd43a994e689a300b40188033005e134448c88e110f6089c31282430eea1d4c3e5881489a300b401886210b4e1344466822704861dcc41b916912011346310802d006213441218225844e089444244d1805a00cc01787750ea61f2c26883e68b4f215c6e0884689a3153c8c0439f925e1fcc47c84d10a3a0e7a2c5c6a710ed134648c88a1100223321cfc92f0fe623e4430834b073e2134268858b0d8e24d21cfc92f02e200b401786b10c6621a47ca859d20a63ec412a8c01176230d42d38143184e4a047da839f074649f2434c6330d6200c42f18869246609542d192091db2153c2a48e5f255e3b6a434c02d006200cc5fd8597184921861a5827f0c5a218442688678c8a4a5a430c02d0066162c3ff87cb07ce10aca2d484d909a233a2c5c76f0c3a162c455484d924e228c400c6a70fea4fa443b47f3805a00c40178349068e0d0c8dd884d0fe64f3c9e090f10c2221a4430822704861dc43ba87bb0ea61f2c0ba8867100223a2433c03311423e0448b4801806600b44004861918e233446b84d1119d1fce385802d006200cc48088e910c2227c4658fa10c4a089c3dd858b1f0a240c3ba87cb111e0f9c483842b0fe521361a4803100662134463889910ae1ab42f08fa0909b0d240188033005e2134356828d0bc20acc3c887d900c61f1c3a7802d006600bc0ba889b10ce22a442d489b805e00b43a78175006200cc7d0854d11d921360168031006600bc44d884d11423e8411387d51f0a018c3ba87530f9605d4454c54b07cd134626891a1111f00b40198f368fe7176c3f9481582ea20062a783e68edf00c4019861b1a751b1e8248b128c7b1d4c3ff461380fe05622f0c031005e37922c4c62d20ae34cc82e44d18c261622158c6a911d5075e497880103ae251a11fc6ad1211075e49f88ef0bc224bc26889290d62075c82a891083af185435890531182075c36385771216116c15841d78516223c456835503ca075c43e823f0ede2052158c6a50e0200cc01787350f121f4c15890bf08f913462f089290b7e24bc447890b0a4a1a9431e87010aee119448886c508b622a43eb87d30ee640647cd873510de134414488c103c60c3447148a98d4a00cc01788a915c90ac6018802f05ee0c5c45686a70561238e30a823f10de21f446083450682466445688e3069a208a2f0c92928de24da232c6b109aa1b3437a86f90bc2178c186831f08ca012c50f8b2088cb1b3426a8464943f2dbc50f48f389aa23ca51bc2f70df9248e313949d20f923ce36693b491df24bc40089471216186c3518d6d0f7620d487f48db8a4615aa454c511121521de018802f206120060168031006623bc8648923068e0d24454834310ee3e0446d861f1002089c5ad48ef86924bb4017851721e20d1c9e793c10c220d0c4348f77118e226c4778fab11e521a6018802f109a21a442b86ab051a28dc2c54fab8b820a344a04f7780623ddc1138f850ee21db43dd8f9b1f56162c2c488a69f57228c14693af2785162601880330b8216227bbc899119e3ebc4654f4382a2246a79bc42d07cd162e01880330d56162a6f2c7d50f1a4f1c33f82b29b8300b4017815128aa0ca26b8c6452691)))) (q (q (ReplayFast.packedGroup 6 0x18762e08afe8b9f239453643e5a0de1eb43c687d51f361abc86a8a7d0c5e43c427f83e50df2169e25e8a6d01f64504501806287cb0bdc16789bc872b06dc2d143258c3e4352112c6cb0b9e34c2111c34312e5075e1a4898680130d241a38225072a1f7444d8009044627b40eb898684470e541f282230012456c3ee8225279e13fc113834713b20a4419287af125a2bda21bc2cf13510f961a48223068e259a111c7dd086e05c4112839500120a3431486450c1e088c1928f9b07c907b60f685a68bff1484086819e8b4f0d8c1168776886f08941ca87dd0012075c217c349131d0f963fb87890bfa24ac2df8a3683af0a3457f906f0b7e1ebc3d686fd209a1e3417b8b3e81fb080c7fc4009868e18a43228009061a4a9c81640098c52226c1a4864528524f3c3ee858127ee0d1c8c482250dae169c27f81d70d5e00248298667213e1ef4141836706ba1b340f080fd038e230476a8ebf1d8e3b2c5fc83bb0416010405b8fa90596449c6da428f96ae2fe20e3ce7f1cb20aac68f40fd81fa002432286290cce0d741b3905d11360d24a14834723121f7411281c70bfe03745f441c78b020e0c9fb9074801318a40f684bd0fba0e5411293cf09fe16fc2f386e7085e10ac224855f038e187400484370bfe1aa42fe838312761fdc1f2867f051d17fe1a381a713e110de2df87dd072a08949e784ff15fe10cc1a481a7131510ce355828d0c3a17f41c187f707ca0a3e7cd85ff0649071e44d87dd0aea0e543818225279e13fc2d383490d5e03f41468aff0d56217c4c0807709b625f44bf845b0d8a1cd42c540fd91360d1c4f64009885e112433185bf0c52226c1a4864528520d1c8c487dd0b020e54112800901fa2bfc0e38437029250b406e83831a41071e5ce835f174d03f6004842f0892179c31481ed068e462411285a7069203f41af81490f9a3544699889519e2012442a82cb1a7d03f6004842f0892198c3ee858106920d1c8cf85e70c52226c322942903da4f3c8c486d70b4e13fc0eb86491a362e7468b8201017209dc3c2942d1a420e0c1c0886310ca1cbc091807680134f3c21786630dce1f742c08349068e467c2df862911361914a149189072a089436b85a709fe075c357843306be002407e8b310d562bfc146861d0c1e088c19287af0f5a3e6c826878d100e17f42c282ab038a071c431837f07020a3c046809101ef03dc64f40fd8b7e03f221bcd330126214207ec4bd01ba17f449d87f70cfe3e6c0b0832681bb024c4af400997ce2f84097820305560c0c3cf87470ebe10dc07e800901ba207c39e44378b020e0ca168bea8867187422486630dce179c2df8645285207b41b581490f9a34cc44a804908662bfc44b8883114a024ca39443390aa212c4388851052221bc3cc82ab114510be3ee858106920d1c8cf85e70c52226c3229429279e46241ca82250dae169c27f81d70c9219ac142836706ba10bc73f80031cb2347c7478be9025e080c15580bb06061e8c3e0900b02c210cc40f884e885f16048cf86d70e0a10bc44e843702ce306a21bc54f0e0a1c6c05f858110861f0421b83810762059c60b8b1f183122766a88d2f174e357c2a783df24ea356c58f8d5c885f1b5c44e8d5f0a9e10bca7d871a913b059c5fc8c0f18360aac2a7889d16ba27a246bc8d70a9a153c7a348d79d22152474748d39dee153473348cf87664b0a465c02700520a92463c167182922b609781371af5229e0bb8e2e913f36640bf8c84913714649e747ff9d2a377c0bb8e3a8fbb1f742ed88ad00751f761a48999072a08949e784ff068e1abc7f88a7d0a2e024c5028ab1152641bc07d87ad0f621f543a988e502e650745514395872a176c1a18a5b06860d1c4f2889b06860d243ee897b0ffe3ebc8dd8a0e8fff0e542df8349068625ec2fd87ff0fb2226c35493cf09fe456c25e80fb27f225023eec28b072a176c2df889b0686169c52e834912f617ec3fb87dd10de227a2e5c7350f1244021cac6290d5e414c44d83430b4e2974112834706920e547ca88ad0b96229c46388cf24160d6c46581c912d207944a748cf8686169c52e86af20a618a444d83951f2a22b42e588c7068e229c11286fd231251041ae88c1119703ec69748c19182160c79548c7942607944d948c19ace0aac79948ad8c521abc1ca8f95279e145c1a383491926078403a806d00e20c745ba84e30d9a427a2e5c6290d5e0e547ca8ff120a6089436b85a7279e13fc0eb83430c920d24456936f06c60d9c1ae87bd1dd63afc7338efd17fe3bcc10580b70266160c1dd88d30b9522b63149440872b1abc7f883470c520d244568ffd27ee0e5437e83cb06c619b2456d44106c64c8c37e8029273d22ae507828b13b522a650a828b13c9229e4d281e513a5228e3ee880691370d0c524422586860d1c2d383490d5e0d34112915b0d9e0c348298db3265a0f542df848b008e421c6998b3b06d6034c5b586091fc6226c08d88270e7e0a245248a5b12f62d344f2489f969a26ca44dc2250d9e1abc6d985a7069a0c348ad90530916011c1ea9087167634cc1b580d316d6182443e85bf265a0d1c1a4889f1f3a209c39f82891142226c1a9895691430d4c4d4489b86a6226a44fc225265a0d1c1a489f9047a263a2cec5bf128108961a193cf068e0d242ce897b13ca2854524828b044a296c7d7889e844b) (ReplayFast.packedGroup 6 0x53c108834721e20c341a185c1147e0f9453e88711e790c96357870d0c6a43c419285c10a1e29f2192c347069243c4152836306ca2414845830d21e21abc3868635064a0d1c1a482f7068611b44ed88ab08d625ca236c30d21e21abc3868635042217041b18365120a422c192834706920bdc1f2884908d63cf2192c0090b82143c5414211868e0d2487889050d5e1c3431a835b06ca247c9a581bb04220a96287886484230d240048343068e43c4357870d0c6a0a74186835b06c60d94482831d03c2180c03284590d1a498448f911f269606ec15280a30042084498d82f7103e15c437985b90b061de4381865314d227d450c89bb14fe2a9498e42a593320a944dc826f14f10a962878a43138227cc44b8a9083773a4c6b1815b1c7101961a486af0e1a18d41a18347061a181403286eb0d2e0a9405189050de60d6c1b281bb123e0d24357870d0c6a0d0c1a3830d0c0a01943758697054a028c19242a580420a920ddc6030b7206ec10843258d5e1c34032863521e20c3417b8347068600241a4846d06920d0c18686af0e1a1e64379863521e24fdc4828363068e002447b850f109a0c923ccc89912f50ac60dd81f080cb0d6c357870d0c6a24141b2834900ca50ac48f406580120c7418f830d06ca1abc38690f100ca0d0c158861d0f3217b41e988ec8f330d24186836306ca1abc386860300ca1ba430286970c6a175c9e68777117613d427d841b081a4d2c06b42b18dd2180c2b883d321c24f3442740658d5e1c3431a90f1061a0bdc1a3834300120d2437a86cb11d61e64158806508db1de41f2884913da2a04541846d14f91de64ed8a5d147622ac51c846d12e517061a3834910c90196878890506c60c3417b8347068600241a4806510c911b62e0846c88d7193c23640658d5e1bd435e90f10a1e019438183250d5a03ec146892b1ad235e4581846b0f110c96192838314090c967898f5f1ad2193c9af4065a1e20192158c6af06b61c3431a890506ca0d1c1a1800906920c943bc891f263615c41588a408ef3143c3bc43258d5e1c3431a890506ca0d6c1a483250ae24c6c48f4325868e0c944f4479986ca0d6c3cc88f70a0a3a4c2a68f4e91ef0d1c1a490f110c923be1a3832513cd1e6600490f1061a0bdc1a3834306921e6403248eda1e20d941a383491ed2141443248eb8d5e1c3431a90f106864b441c948db821622240bb817f19050f8e74d83e317dd21560af815b1afd207e1a38009064a207c84589a704de27aa424c28d052227622c1cf4d1d9a160c79f481f868e21523e3ce311c6a0f7c5e947bb84de2122354c16102ba347a31ec0c700ed149e0c68dae885f10bc6198bb302c62f72217c42f1c9a05b4689442f82c205946bf42b1931627c45458897137d0a7614e8343149210bc11382b1053a0d1c0a885271ef21d347cd832b051a27e2293c2b1085e0a741a380090a4e27c4545828d137e169e1a9872a885f0a74217459b8a1205440d3881e85631b3435788db056246ec14e8325068628d41a989b6872b191c21241bd837a08d4152c01f05490ac614e83472376279a14ec3472376166c4f6859b068e002450483470c7a0a742cd83950b4e0e0c3548501085a024c1f387c70f764eec15885bf22c2281a2d3d4bb0b370a74282859b051a169c31e48cb851a169e11380fb0cb9166e1ca863d0686166c8dd85a68b373ebc52d429da3761b341a3834306921abc465852713be25d42bc862f0b360a72293c6cd0d5e236a232c52708c9232e36686af1196236e26a86f906ca236a474c227051a11da471c78911c33e6c23b48db8a2e236a465c34714024b7c07d828d0c7a089c8dd815108ee1ec43a98173012629da460c049042601da3fec0fb0d5a1abc84f86f505ee12f4a1d465d834e054491384768c7b1abc7f8865d0692265c32e86cd072a1abc7c788a5044603ec1a48999068e05c49e28009133a0e0c28786c70a523e244cd8d6b029e0ac429e863d02dd197632e8349072a266445286cd06861abc862905509aa16fc37c82f7118225a44b9828b0bfa1ff449048c192561e3c82685fd130d11ae23587348cbb22943578349072a266432e90530b7e23043eb904d0bfa232a460c8a501f61abc1a48395133219748ad84bd1182232e7f882229183143c1c18062872b1abc7f883948447088c19243958c5e1b342cd8579068e0d0c1a486af053b11849db8395053a4dc4011890d1f110e564659371071a0e52452c3470692259a451c6cb0df12276a5a89d491371b2c84f4897851a1caa40bc45b102e2b9244acfaf1489220e9e2920b02121b2ca4b487181f6246a432c3430479217e0db81de90ab0d24192895c90a30324875484f888e110403b484b8c060114025842890871aa43568a04900f153c2a68f6a87cb0f944b547dd80de01d4143406594be279452d897b1152019423647bd8f7a194c3278e468f7b38843268e288f330d4c1a889b08e8f193c790423d93f2263c11e8a488d570d0c52f461f8d9a504437a461d94aa518c51345cf86aa0d4c50a422384460d241a9895087cb0d3c4a842238692088a192c1d706860f9451f8349054e191c11286cb0d5e0a348378f9b064a29f21f2c5a7051a0f922d3c343147d0f9654080091506075c53b861d0c3241bc3d6878d0faa1abc53e862f21e2173c27f8a730d9a0f9450e85a722b5)) (q (ReplayFast.packedGroup 6 0x33e23fec17f030a33c23fbcc5500f22ed23e2c0e702391e660c08c468f27097c1318c408f1f194c61647898c9251723bcc6531aed1db63588f948e6b150c29c8c328e4b1c9478182011d911c9610182071d891af635e8725041207ec77847258d7a3b7c0ff8f048d7b07f410582071dd11abe2548b0a8d5714aca2e45c184064aca2dcc55507ea20522d3c2a3132116763278d9a8b17193c64345839b1a380c0bf8c788af315e40c8817b031a31622bccb2f02f205dc63042e189360b8211cc47f047205dc0be8c6c88ff11fc11c8b3288ff31c46c281991c1d11b66c58cef02c22ef2235cb93189a058463f443790f6114c22a883d0eee0a0c1b5442d89aa417a1f4c2410af61b4c83b43e7828e034c39043e58af218cc30743258482508a007c045001d0ab60da81d8853b04c409a81371a39090e2cc91be847f0524271423982f22cd2112c07128fd088e22d8238842331d46ff817f1b1106f634b81bd0c1d019667b8d2502fe3132004c34306921abc112824304221ab407d800900ca46ec4bd8a3f0c323ebc049850f14b618bc878851714aa45f421683e880cb002414e8343149d00263578223218a08441468703048603ec356822500ca0a741a480091326261c22d86170a1e43244cc85750706205c23f86bd0fae427c826903c80131abc11190c50422090c1128065068e00241a4823f055a43240b886af218a03ec1928a7d0a1e024c28b884d274e4c6c3298d72855b116c14680fb0d5a3ebc4a083e50b7e226c540423f8d5e088c862824304220a741a3823f15463ebc53942238422090c14e834706921abc1118993047e0f9a111c2110486089403286af044610dc1568ab30d8a11aa156c6cb0bc20ab484f446b88b60a3438180fb0d5a15dc1f2873515621e243e9862f21e245047f884ff038229dc430847e886f088c113824304220a3407d85050cb9088e121845b04220a3438180fb0d5a01941a486af132e141425f917d0fa63fc411184370d7a1b1484f899b0b7e178411c8998886f1cd48208577133217844cd43e58aea0a3438186c526e6216a108c22506920d0c1a3829d04860f9435789e513b221241088ff113d90846357896713fa1b2422d8211296a2802108c703218a3cf44f680930a2e43c450288430aea1c9439a821087cb090c14e83470d5e456c82984bd0b7e0f9450090c5219210da1f2c6af20a616fc8ad84bd04860a741a383e50e1a43c431a84379e7a10da1f2c70b09fe456c03286cf21d20a7429584e302920d2403880091f3a0a1c1b5813f0d5e414c8f985bf097a090c112834706863fc41f28437940a27f44f6845b12750f961a683e505e20a244d4896713ca1cac4f643e5a3ca0b7c8834243868e090c4fc439d9da23cbc1558d62864b46244414243868629241a3834306921abc121898f144208f48788ff10a2e29b4a5a8a8e84870d244c786af20a6456c1468225053a0d1c1a18349047a43c427f862f044e0f548c48ff10a2e29b41ce8a8f1f3a138c0498243085a02940a487af175a2fbc0ad832a844b002454b83470012089450442398a1e24ea112c009069226740048225145e08e411386af00120c941f280fb051a0a741a3834922b61b3c8299189086e116c470858a886f0f5455090f11fe2145c537839d09c63e7454e8093029202945d6854f17390f9627f850f0e1a43c431a8a78864b08e4146822500120d2435780fb064a414c2df894113390c962c08ff112dd08e600486aa844b0024355834700122824004829d15520d24004806506860d1c8958a97133a4d7c1128ac30d96178484f859d1579089622d86ad0e0644e42354065853a0d1c00482f700ca08e411283e5064a28221f2c009044a2a5a192c92b0f221f64554851711ca2ad2112c239061a0bdc14e834706920c941f2843712e2264c14686ad08b61b2411287891255089638187350aea15dc4cc8225133510de45283e58472089c192830d05ee0d1c1f289d912560a3447143e584720c94381806505ee0a741a3834905220f943658225108610dc4fe8a0508b61b248ac446b8f5a52ba21bc29109fe1abc49587910fb20f9c22d88e50ffa145c15643e795463ebc7f88a7287cb08e414883250e06019417b829d068e0f94495878f0f221e4c82687d90a2e0f9c553823f10b62a8a1f3c6ad08b61b2447294830d010f9621b8a06864b0d244c7823900ca0c341a386af0a2e3fc419289e7113a27c2192c6af1fe2019428b8239044e1c2c27f834706860d24146832511de41bc3d78243847a2a3c2168242864b0c3411c86af1fe20d4450b85a713550a966848e0302ce2f4a11cc34304722922112c647044908e61a3834313ca019418682f7053a0d1c1a18a4f115224843c887d911ca145c52a421187061fdc3b687c50bfa0f9c11c865126a5019610886af0e1a0c741a3834921e2078431a8905061a0d0c15280650b8211ac1f28a7d064a27b2235c9db147225cc192c0fb039234d2032c2a521e21abc386863500ca498418e8347069207841a18325047a25ec4f28b4314b50c9615290f10d5e1c3431a806524c21a3422c831d068e0d240f0890506ca0d8c186829d0686002411e832507063c4c76b8e9d1ad21fec32981671eae4c6c6124325908621243818a05154628ac07d858b0d922c0c39a42a5a1e20d1c1a482a50d5e1c3431a8349064a) (q (ReplayFast.packedGroup 6 0x2e447c48ab82ce167a430c8e3115502d643080b491c7238c9be8dc8977b38fc5de9387030628d25decbbd030e060c0b48c38977b4e040b69382947728ec0ae815b17492eb61ae8acf93e2194c3d349f193e234345678e0893e327c4567815d175927c64f88d2497270194476816717252ea649d938a87c339f46e5817f19790f761f083dd17d52e4e5e0817f17252e8e5cf88ba963f2c7c6e24b9f817e059c3bc4b8f86820d1486b4b6f854200aa59ad2eb06d52a8e03f833502b12a465488e8e90bb18dc125860e8f4f2174840465191761ef4551815b0ca10bf617e87a6965f059c58ac2ab179520964128a4502be05ac5cd4861817a2182438cb15165e05e44384b2f98fe05dc6334b298bb2364c63f8aff832e38d22eccaff0bb2319a57fc1910316376248bcc9d1c22062c6d848dda116194c46dc8db11b923be45d87bd02ee23bc47bc65311ed23be45d89170c9e2bfa3c7ca191d2e36c40c688ee817f02fc327878e963f193c6f747fd86ba15e2274c4e902960daa3bcc7fd0c9e1de258ec09f04b649c254ec24105761bda4a7cb2f165122de45b894f02f205dc631487b84222cd458e8b1f10f5236e46d8a9d1a492d6e5b6834a96af09449b74b2f8ca62cba5a6c3d108ad2bfe57f87bc9687002428e48db91b6237259fceab1a4a05b45f74b358ca60842599ccb70c9e3372598c65319612cbe3268f2696533c7c3278f6e936f3b644db8d72963f05e40bb865318cd2c763298b148423084458e817902ee317258ecc8d0316367a58acda9192a062c7044aff82ee37ba328c7fd0ca21de2537d21904b929165228b2891bb390c6b9815b1d55236e0b4815f1a19222653788db11ba2222551c7bd11762bfc0ad864f1aed17660c68cc686e3176403b42e386e20b8c5518f0a95ff38846a3815b1ce92bde6b98c2902c2390a45dceaf11752bb672681771be90ade15b910295a736b40cb8c989433286471e81771bc12b467478da9031a3822548cc1b02ce357a42dc85b152231ba553c607080929067808dc305963b82158cfb105620b0a4f4c9e91b02059c61a49db93b62a9c0b58169174528e651c8ad11a292176520885d02ba2e8a568c16717bd2b3e0ad816717ad279e4f38c50954f30240b38d4a954b08cc0154aa384ca3b92550c22b12a92a760b18e08952736c475d818f1c21037e06f949090cb00fc4324a918306339253cc07514f10a5e14b82c294ff01bc03584e694f301c42734a6f91b6365a3e2c13f0f8924ee49d818302ee389a534c25320fd29164128d1102ba2ec2521c14b0641290642e8d0494772f440b38d069473056c0ae8bb48ed31da45698aed159e056c5684a37843a18f251acbc502ce33ea50fcdad1d2606347064a1982f606046cd437186e20b8a50bc25f04c6322a509cbad02d635ca507c16702d2309a4edce7913b6346a4c0cf21196e06646e244e582661392470c8e11301280e02a944c93eb34b45fb81611c21095e124825693e305845f749eb8c6e101a4f4c16902d62ed24f3c16702d22e5206bc0d7250d276e0b68be493ab05b45fb49bf8aea15dc55d49bb836a077a4dcce351e96064c66343b587760ed47aa49b785563cd2008cd1b002239b24d9c1c71b4a06748308c88934f3a041558e5a934b010c020803d195525f60178033005a2ea205bc0b712f9262e0c0817f198d219602188649303240c67481291a3925fe4bf817b02ee370a4bfce1f0302362205bc0bd016d25f605b80c101722fba4bac02f006200b45cf4973830235924b7c96f02ee05f46fc496f9b36060c728496b9c123ab40c78da8878f0f1c85a496999d2347c0cb8c3c92bb25747968dd905963bd24aec95d1b9e0b1c6de495d85920b34776495185920b34777458385920b3473245798b0615e2476c8ed192925064a0817702fa37b2494c03f1251253e63d817f1b1d251e0c38c5691a3319c4688dd8928339140c18d928af32cbc2bc8c71032e361249fc2c71b3924ee6c4817d1b9124de0bb8181030638ea49acdd502fa362a470c12d11c124be10082071cad24b64968f17075e3c6a496c3bb076a3c422fbc5f70e8246c2494c041007a316a485c03f1215249e024820f00ed246601e8c6a922f39d471081771b8924464888e1f032e3622488c1910316370a480c54f0a9a3c72403c53d100d220e4808882921700f462c4909853a2c52483cd95030238da481c12f025a04946d0463d808a18f2480c90102f205dc61c490199d2062c61e45838af2160c0c2818118ad23e605780bb196d23de3268dca914b32dc3268cbc817f30343268c06816f229405b80bf180d22965f280bb1ce902d64528c8d015e2f92058c0b1016a23da475c8eb192902d605d80b5171523de5f780af192902c605b80bf01622e4a477ce110c9a382243bc6cf10ed23b66d481991d5923ae4688e8e91c705fc0c18cba91c304cc0938cee818701140618076917739d43268e7c8ffb353c3268d468f331ff43cc8c38915732346cf81991cf5229605b80b1171d22761ea84e8874f2534387894485330a5c14c8bcf074e0dda44dc40908ad22666928d0d02f2313244bccef1a3a05fc622481f825a207a441cc3b1a0205fc673487b98fe21c60bf8d9290cb00f46324861816602e45c5485b830e05fc6fc4843830e05fc67e483d82fe2f1a40fc131024a36aa40bc127026a) (ReplayFast.packedGroup 6 0xa6630e834f18c5081671a8c1b02c2357a007c0050142052499386cd17be3dfc00784a1260e33741af82050ca609c64888c92840b11ac2ec8aff1b25030e14c914c81433e3410280c3000a0f543249327275201c409f85f10da2028428e84ef18820dba050cf8d01860282102c00507aa030c32483872752163c2c98325264e052c1b580710be204fc43d8205092e400c1388858870f001406193270c920f5403885f10da24ea47c6878906df1184384870b069207dc2d14325800a030c993864907aa01c42f893a925063e345a690030c620fbc3c4870906920d1c9ae40c381860b865a18f8c84e30b7c9fe40c39f1a1b3400286ed01860fd437984db1f1213bc04a92fb081e0b8443c42399b4e062c70340f981f231f40bf8d9081f305e40bb8c6481af08e423f889f0306251a061c0050dda136c36683d5064a035c07c800507aa0c9426d8271018621ea138c3250d9a00143768bdf09b60f5413843258d9a00143768bdf04320c9424d836f012a493c8a782c110d23fc41a5436f81f20c9600286cd0dda0c941b7859510f50dbe03f8094864b00147c686cd0dda2f7c19284ef012a020c430865317250c963668bdf159d0b86170836a85af056c45540d7812a01fc06b420592820812138c0d7159d08165d4865312d507de9db8325220503e6250849b09f9035e04a808301ad025602a8f9302b100167c680950c920f44002928308ae028628c8788812b028407c8cdd000a4a0c55180e7012a4b3207cc0a1000a48ec9419303174502f638a9512814302847c6800525064c0c2778aa2814300143a388f725064c0c0c188ba812b01fc592400589b600149838005001e02542508747014222941af819d1e1e193478340a18c9e194c599819d06be3d3204ac8f71f1a00140078057012a2294277818b0f7902567c68005001e015c327865309de23e202bc8f70e8e015c4c0864d1781015e32989e8801f136c22e400589b61b3426c8f8d090612ec24d84a500ae2d0c54e86491176074423c83d707ea0fbc3b68e99001e02d404a8e7d1a3639cc738836f07320e143df87b9070e03e42e48004812b16743278ea71d3e327449c87bf0f6e1cec3a2941504de46c2007c8bb001e105c04a8e7d1ce639c4931836f12721efc3dc894b1caa0c9412b89ba812b07dc23c859d0172193c6968ea71d3e0e1407c800480af3e345a1864909b23e342c581d10976129425086cd153a120c1eb83f507de1db44be8095125a02f41cd80b505ae1bdc12082710142015c79481871979015e1028056814304b40998d4280af010c39680570f721f0c05042719e2a061c6594205840a082c35e8fdf1d8502f678c8187073632d204ac97d094a128426d84d90906193c4018917073624ec3fb80bd127200143df82710e7602523fbcc37030e2e6204ac09502ce1fda49dcf61030e334248bc12d02660b5c6ac48039ece061c1cd8cd6800b010c002439b8192105c72940a186de02841cd458b897612843668a9d0e8e2a8c0c38189173e16544018b31166512ee7c686cd0b16245c25d88ba922f162c3668f8d122e12ee5a184ef15260fd420b926308220cdc25d86871405245e2c58f8d11ee060c27787468b17162c45d89170c9e084420a8ba8922f25bc20a89168b3b193c5fb458b9f1a13643248aa3127616740bb817f0b16032420b845707ea394a2cec93b0b3a05e43278b1e9277084420a893a963f25bc20a8c6e953b2a748c448f791ee2c7a672c26f12f51eee53189a10f762b1a66ec0cb260532de23084fa91370e4444d4cab94ee1c4c54349419752194c4a04aa391761ef4477817d09421d1a484c1690f310b862cc82e1023120960d08824915304b44844239829e08e22d3c29b0b4d1aae32486aa8b8304bc2e04849909222a2339c2030ce51a160fd868484db0bdc13643bf81da2a8a1dac3bf0769327e0a0869c902f04b440b43f387960fca268c57b09a12326346840a8083010446441cb8406072a64ac6a722e5324e6588c5d031a31d2643c33306d531ee2ca8a4498c71c4c5314c5b91ea0d6258bcb17146500dea0c803718ba06046464c4da9662efa514c183030e31aa16bc6f109b628a416b93dc988b3114786485da4e22172622d3971cdd30b660c89c6984f35bc6138e40982f1b3460b86f70bc60dcc6164c2782c2309a620d105253612ea619c683281d30b68f484ba98331c4c4e84c178d9a1a1c7bd84ba981b2ee40b68ce8980f2e2c0b68c3c97f32fa411d8e5897df0b241638dbe973709845ff485d90ba3eca59fc99704de271a46cc8d912391d1e7f787471ee124be4978e55040639b2507c9cf14c20d3c51848c3941e2cfa1eec3dd11850f8e94894f324cd0f761ee83e2962b2e6c58a8bd090ab2fbc42a8e0f02c634aa42ac85502d2344a5f7ce4d1afe056c75b4bab8682444419e4b3f975605ac6b74a45948a209459f8bc902da340259fc16502c62e72509cb3f1426059c0b48c2897d700bc7fc4b9598a22e540b08c8297cb321c1308e1c95db2f94576817d0306365a5f2ce0d1b5a063c75b4be197922ee40c78bf48b3f05ac2cf4bdf828a49fa5ebc3d51f9d2f2e97181589783194c7f788a50332372a4f4c199166527564f48eb913aa34b24a7c0bf0ef205b44a74a9390c2193c42dc85b273925be4b78a928b3b16746c448f999ba37bc0c58e4691c7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38e22c9c5931906063463544c7898e132c25f89fa898f27bc26389f695a730f40c88d00920f241c7058e91031a36aa535cad314d6376c0c58cc894d706340c88c68900f201c58f4a2994522a8c0c68c6c900f201c5354b1f900e3acc29c8ea895ff2684388899e8bbf177c2ee8076948329046474a0394063a445018e0b0322325a569cc811c6e065c6ca4aa58cc2196c9774a2983222a8a293ca290a4d2a8e6668e3b0316377a550c5d116fd2a76875842293131b3c4a344c5899213144c44a938d9e1be434482f0951b0f3c460493b817202cc5c844919276124245cc8b9021a23fa1ddc3bb075e3d9253aca7502f6537253ace3b030a3212514ca29126e36640c48d8c8dd31bbc374869694d7152429a8eac94cf063c0ca8da294a3131c25f8a6a948338040c88e7e946b28d40bd81771bb128d671a81811b2528a60bd81771bbd287e5509006920f44c44834a03940638dc0bc8cc8940705ec0c28c8093e7191414290eb084d27a64218c52907b2fd441e8b9693cf33346ef817f1d2926ee4cb89c7140241a4558458b8b162b4c9ff49918d9e4b724c0ca6714ea143c5464973825625ca3dac0cf0f6a4c6a4b9c1371b41049e09981271ba11ed6888800c8a4f149c707446f88de1ed24b5cca71b7205fc73043f987f23eca401c8031591073e06781ce892701bc249494ba26a28ba4a3c24120ed250631a8391081124ee0c0818518d124e65278a89144a070c555492d825236aa490c6a50d461a9c4f94917861a1bf20f4c7dd03d12446307927126551f963f286d30d761a5a0a9c153159923de185830900ed22ae842839e8d6f1adc54484c7097e2a62297c8f71ed10c6e29788aa86330c6c18c48ab915614d429e8eb091f308ac01548f78a86151c2a08ea8914b0384a26452f8a5e2292455cf730a9a3ada452c5410a8e3aca160c5e50581227e6b28f3105563b4a43cc7b7032e1e4a42acc9b032e36ba401d1c1152d030e12084610185151629d85451ea51fee4e8903514c51fde71d8d6502c230823e1c667045a23023dfc645087a537a3ddce3f259a21523dccd4d02ce302a3dbca351b591e4e4f38c988f2330046a081671cd111466b18e3902c2307a167c711059d0a2604d845105111e3e53b8093132d1af635e8d2b17ea0584707476d8c8a2daa3a6cc2b1aea058472247458e8a1d323aac209040207ec760474d8e9a097c1318b8c8e9b2e6c5c847458e5a058439dc73b04be098c639473b98f2098470c472d8f2634fc1308c468d7b1af4689815d17651af60b3815b17b919fe318934e8c7b03c4a648aa5067917e623f94d88bb32a643888a9a8b9318243028ad50cc916766fa93d11c99164e0c881971b2d163e6c58c7702fe380225dc4bb143d162e2c5818102fe332a2c5cddd030a31aa25dc4bb030205dc71c44bb9b2e05ec6ee44a192e633f223fc3d507a219b2167ca63141a27445198ac705f20b3a144c62b08fd03560b880d50512136c26c84a1123a2cea250c0d5000a2ad224ec0450096108a245c1eb0055035606a828909b6136459d8529110d035606a8341051203543668461052a102c0028323130611843668f890a520cd433b90a126be1fec69b40d581aa0a2426d84d906ce0d7459d8047008a005c00c81590af109ee13d828100ed03560048005152e14a400284d909b60a244438b6d1596140c35282b7091623d406a448b94be27344ce8a2f0452188c1488ffa88ff12743354319863201da170c6210a190a2614482e088f3186c4a4446b80425192144c3d905110e6e929825c85130a24170438785162482195c15106dd0c3e1a6933a8513002400284bd25ae2b2c54b86a505120cfc1a0935f141226748a588350faa1e34031847b06f219fc15981c10ff618c48ae4289801200145658a9725ae1b3452f8151061e09041a2899d044e45a44178f9b06560a249db430f952e002456592d726be282418781a106df0a340b7874d0eaa3e6c41d9154864b17e48a2430f851a002456584bd064a0c3c1b582f70de2248464a87910c361f6455e806306f24f22187c00915960d6c187940d0ded0c96146800915962ad4379836b061e17e432e430f869a4514528882e8583176c9808d32856f297c1a989cc81ab27345048acb14be2674311850c800b05c40024095842a0ada02cd23d26d9001602c80050c920d240048094814304fc2bc4059a2a200141ae836706c603540508fed0f12016426c84db124d0286002878909b2236426d8b6d0d9a0354616835d06c6118436385291f12109c21192eb093a12947bd8c17229e122c58b80a10f761c4c4cb8a55284a2a3a04ac7dd012901667f680450f12136436684db00b228dc31e868921d602ac187801f02322c5c4ae864d0f1d0a663e8857883ef4e1c5148df502fe338206ac649000a0f440f4946903ee3e347c48649000a0f440f483f5053203543c488d90d9a01645b684ef048230cc1a5840f25d10a661e8813f053200242754299800a0f447c480e701aa1e2409f8927008e129c1ae836300b21a24176811883ef136c3c440a1962e0a646164095844a13aa007c193192100160b88f8d014200140a49327001e13bc36686ed17be1bcc004835f0a3a11849db8055229e4c1c9819121012a4e6401082c103ee0d2c43493dd1322463c58b8c2d12ba0d543298a40858318dc16087432249) (ReplayFast.packedGroup 6 0x2dac9a3834a8ec313bc9cc8d89259a0d2c9a5806f21e222d21c2c70b0a321c2405180a500460084037806d26e217cc32891848413170c27d400184ee416c3c08761008600f40008cc10412312a072c4730709038e7118d488133488c91580e3013224b41a481070212009c012801f01ca01cc038838d03b2256440a84fb0e121c2c9b893ab017e46124acc07100e618a4a20940b0bde08d47e0492d81c6041c28e92d2824f2564093892d1d05038e1ec8d210a32517204ccce928ba2fbc64f824b06d633a404c8da717de3e941ac8b53200d02665f780e30131369e036807124351f96070861281c715ec690810709da0fdc1ac80e30fc9026604c8d21020e042491b802700e614a41d58595295536960688ad88e331c647da87be9a2b252c30e87151a2a0d445184d9f882a15e26cdc2710ca62ca2236c46d031a065c63b4d959112364c3708541156d364e6c98bd902d6382a6c9c15f02ca2fc26c8c13d0af1353606594748ef3546c05e87791592342e68586e11a99363e3b683d9263536261a4945c9b03007c0834d79a0ae0f6404f4d2d8236047c01280e92351187e36684b3165e12d4025861f0b4104d6696812d026a35f2696ceb5026234b26bbcd6502ce3a5266bc6cd19ad35ce73b85491ce935be297951a9adb345c4e34d6b9ad6187205ec0bd26bd35ae50787110ff5354e6a88c0f02c238aa685cd530dba3562608d2231efd236646c893c97ab1b7c36e8c10901b203435e4abf957e298259bcbd51a16059c703495b92b62cda672cce5136935a640385730635359e0b18c7094731c3c0a949f5947227d26afd4130809357636f89d4896f1b3497384b69ab713548484d5581aa42426a7c9f10a92153c59b4d4d8dbe35f26a5ca3314621c445134d479da23c2c11d8c1e859f2f441678d1b141e0e720fac1f51fd5350e30390649a7b1914a80866a9a2f273c38889d0970f2e1c0c88bb69a1f3074784823b1d9d341e335866d0c865142406c53d0a6a2cda0fac80d03e9340e0ae8c2e99d30d245f74cd789e212d2669c1b927d9328e2da8b7e97df04240838be380d64aaa5e8ca010c3a0e724a8c95117de374a5e6c16b02d22e123b7c0cf0edd0b366778d3d059a3542463c8c71aad205e100820703f63af2267c207099d14ee29d8533166d1b8e40b86e2974b059c67848a991522f8a5d0c24b04b6183a1f1c40326da0f8c9bd4b2f8d061a1c25a4a8ba6d62a2c0b2816317492a2e5e8816d1a0d29c61d783b31eb10e2e1c58a8a94a3380c0b18d1e92e7128c839481f805e00c468b46e3903e29c40958ce887831b8c1e04925808600f46608cd31946333c4928cd692cb29442da85ac92b7256c5d7815d1a1d256e0b3815b17b122a64548ba102ba340a454c16702b62f32267c1fb1c2d0a76454829d099d256609a8972927f256c4af896503862562267ce83025e04cc69342098e7a328a0ffc1ff04123b8a218c3bd086240bc26745d784120f0226cc4db09b201da1b8c5d706e1217e0ad8b2e8cff24fc6d041b790be06dc33f4d418432076269dc0fb148d231e4638e869983010c01e8cc098233a0c6a981671821044e08481072312044a267c3bd099d010605980409a6f05049404d3582c235e22a3c5410a8e34c65f8816d1a4d34be16290a29a4b35e47588167185d3486911810708d213ea68ed01516251fce3f98aac9a3728343888a0a9a2b14aca2e834314be1c545304d0d82b63142682c045009647fa516ca2d159133de9b8849299cf4b2c7a94c159aae30540b68f3a971b2e346a64cdd8146405c0524be7a6ee2f9c0b5815f17a12f9e5f38e0099a3334466e816902be341a66ece2d1aa933467008e8502c6347265eccbd1aaa3a140b38c12997b42940b4816b17492f9e0b28be6996b2914199891e945b4d7c9d146c58d8a1b245164cb3a6be4e8c54b448b8da64f8c93b83a5091517d641c85f48aeb1ab42ba4ca78c56101a64ed2f90df9325e50586a715991dc607d87710faa4e8a2e5c7af0ee652322bac5750392172a55fc99f157e282ca89891a99270a4c1614a91952219346114c7da546108a2e9c55f2512247a18cc24106310e862e983a086330c6437c47f18e060a3435687f098c70a346314c7380ee2cec4064c6f9f3644a2636c7010d4a144489786ea98c703eca294c33aa1218548a24c2b96b60daa440c8bf068a220260dc487090a379a261c6c909850bd69b482f48b8f171c2fd4c17844a0daa605c6430da6174c98883c5258d0e861d093e2973f1b2c35890f6947728ec5cf4c01a5f6507a1fec0a50f6a12641fe8bf78c5610025e0c8c31d4513a623f84e8878f05141e346eb8c2a4342354c6eb06d50a9615286a917d2056c5d34b9f9a3a2f9c0b08e008f7b30ac6ba81671d59093e066824f15b502fe3de88bb02ba02fa150c231054206fa5cdcf311736377a2fbc03d0bed2e6e1658efa9733098c1328ee6971b302c0b68f2496e73d2c3298f0c969b0d0ca2e4b338d1e1bda592c6870d1a1bda46aca0111aa2ac258ecb25163a0292592c3ff10b91ffe3a2938e8a4f149c3ff4b1f890e12146d34ad194ce380c0cd8d8494e3205c40f8d2694cb09fca434a518792496c4604a3596e613ea4fdce851a520aac72f4217842e001a265ca51099527de674818d1a0127be51a8ad0899729942658a708b27164c6658ddd0316)) (q (ReplayFast.packedGroup 6 0x39fc1658e6680fb08bc80240398c9e2b9a000c0391f4a000403e8109020e007c035836706ba02ac2bc407da44600e601c8367000100e60008039069601f497594d516ad01f60ad800100720d2c03e8a450a32546c05e87dd044a07a4275886c82b7000401c834b00fa2914385876910a60d741b18a3b02b627c41fc895b298615e20adca3b0cc627d436f8ab70a5212e435b895a80fb00042778363197a0d7448f846b00720d2c03e8d15037a283c32c8d5c80fb00042778363197a00e41a5846b029e01f40ad85292a3602f425c886c82b743c499089d50dbe2afa03ec35d06c60a0c0de94270c861a0c34491a8807309fc6c4400185aa00046a6920b05aa000416d807d293600e41f880a480730d24a2e82d5069200041ad807d02b6526c16d84090cda087c2ca80390af1056e0398075064104d69ed870c80fb0b5416d800106120c2c03e815b026a0d2c0ff865115920e2c1c285190e161c24051802300424dc48c24385a5a243c446d852f0a9e47242a1923d0dfe2af20ffd3271ade1464385870901460294011802119ed056e067931b08722b6a09ac2d500fa363c1a5407d9b12000416a82db08920e7c03e838481c71cec0ad872c80fb0c2c18480cf246e008400b807d250e1c841d683d1078a0f2c6059369134a192411b8255069210d46b6813503fe131c43f854d01c5131e39d872d04be098c0ad8c8a83ff234c0ff8f090a9a39ba0ffc73b0e5a09840ad8c90826b2adc23681350dba3c2474881ff1ac204b490e41359e1e3a5c09a875524390e7e125839e88930d6c00042db85aa000416d844929363624966444980020b54309801905b61d8406781cf087223da16dc2d500fe13bc0008d79259a4d9c1a5806f1a8619b487882da85ab00041b282d5089200049058a450ed251741ad8709054a546c09e80bd1b3e27c42a789f685ab00041b282d485b7134493d42d58002482c16a834b0eda00042248769148a0b541a58709027a0d6c6cf42d58002482c3168449000229143b487a709da0d6c1a48d6d054a097c6b588a905aa0b6c669869726d244fc35d444980020d94224446d9ada0d4c52a444980023efc277835b123e276c224834b21e211b468a8309056e194c3278a1320362752236c0011f7e13bc1ad84490696247c294876d29e213a4a8d84150a8e21e2224cfbf06b6247c1a4945d1ad60c2418588450c5a191482b8a652692513400c872087e353541a5437b9b2639246818eb08487404c27d868727890756336837b0cd506f63148349099a300206cd2fb046902667fe90cd03b200a41c6400183aa0364000809906be11b42638349037a53548bd41bd84123f9489084cb09da1c2c38482091fca44843bc8ad50be20e5468a86d3037a14a412141bd837a031400385b11ca50e561f88448837b0e542d789650b66001c0de44cba1e217cc3bc44c781b25172236cfe525ee5354a2e41d583aa000496780d91b1107560009121013203640ea8d8909de3f941a590f10be608243bc41d589de4e6406c80011fca4bdc6c4834b21e2250206cc00103aa036423680cb1fca350c2e484c70c8a2c72263c39f07b245ea236c4090692363a204c34b0496170c1cfd013200d03661cf800106be03643b643f19aa60fe410240d9873e0d2431481d500023f9489080990f9a4c1c06981490812146420a94410a5254541f882ad14d609c444d846d0dc22adc06c84cb098e024c58a818d170d226e6a986e1156e03642658c4d01262f4c40ac18b1721112671b8c1d02c23582204d3db284d0fe63708aee873f0754000912106962114a21839f0492401a1cfc62d04ba182c6a18b4500ba4c1a0eac1d500024b3c03f8d7884134a0c98141d583aa13bc9cc80011fca44841a590f1099a18a41c88209067719ac33682cf8c8617ba104c4ef0812034ca20864507e2014ea2692fb00a50756000820909de18b48ea8fe522420d7c1a493471a8619b4321825d0bde07547f092d705c635b2104c00109e613bc04c834906be3f9489087cd108a47543168645200e095ca268a6525ae082489f8fcb000e0b3a104c6bb0bde015481586d305c6345c5e84001813214a410484ef07f2276c65e8001067651748788af513aa4eac44e8d6e86770824277809907f20004a2e8cbd13b64e648788af513aa0f4c249839f0c6a226a000c20909de1914000834b0c520dac266833b25f6183c029c025046900061fc820909de5004322809913b618b41a48d71082a103405a836b14ca112411b8649197a081c13b87810f4218b419d82570002039c1ac8053058a0c0417d8815130214243888a86902b1e4c3db817f13f5000611b944d04ae039c4ba88e100011a465e088c31a4605b45f644498c1a29ba1fcc20909de4e64309802507f21124966936724ce4d2c037806d03b20d2c31a8401242a0e4435a8ffd26aa01542d98394889308246c483f98c8a0fe49b38b6b06950fe60b88645174108262948099041229141fc945d0692146425c951b12b602f4265854d01b2024c5ce43f98132082451d852907f20d2c47d836b09720d344ad86e1156e036426584c70a9a024c2cd8d3b17390fe65228349070a10f428e43858c5a516a104c209070a104c0678d8907f24c6a1c2c2090a520264224834b09720e146b744499b1208263228815087a112498d93b906921a4410448158c8a) (ReplayFast.packedGroup 6 0xa5c00340d98daa251c2548fd480a714a4029836506ce0d7c000833f068e06f406c832d018a499c3598ad9082a0f1ca2e84ed018a107c20a8ad922423f94933800103aa0fa46b58394878f1acc54592d704860fe457b439f8b6617a2196c05300020d1c1af836701b20e7c96d92d70b250aee8d281d481b3000402986b3139613bc1a380d905264b5ca8d85d90fe6352c25f948a81b3000419f8053037a0d941a39337000211ac89082c303b65174313846b0c8a036480241b7a5461754590407b8c8a1054977866a80a7014c000834728b9014e03d805325e501ee0008347067e014c03d82bb05720f1c0db835d16ae0004120923b27e651748e9832d120e27bc1fc826487971964a6641b7878e000403d82bf05720aec1a381bd0a3a06dc2ca83ca836f06dc27d88c91add06de91d800104824c6c0db8d9517cd0fc61ac836a878f00041a3945d00020cfc03d84ef164e014c1f891d329560f1c6b743f180020cfc03d82bf068e06f427787e50797546c57f85d9034e1414a82426d9b220daa03dc07b00a600041a3826d16ae4bcca2e426d837a01ec0298001068e0f2c136945c879700041a3945d07b2029498d92831add0a5e369932f058501ee000834728ba000403d8053068e09b6802862b0a3901ee03d891f00020cfc1a3832c80f7000419f8053068e0d74a2e800118b629149cc826d200a189c315807b241e19b2136c4b904d906de24b85aa80a7182c3038001067e06f4120805322224f9403582970fca0f2c0db84fa879700041a3881928b90a5e0de80530c0e182ca62800104820a5c1e5813d06d50f2e0de800100a60f2c14b92670af10a5e305860724e20cfc1ad8911052d0f2e0de80530c16181c9388001067e519a1d7c60b0c0e2292173d32b052f0a5c11a40538c16181c00082e705760ebc02992ef06d5014e1d7805305ce48ec2778578875f0004029834706ba0e7ea21945c870b0fbc28e4309916e0ee41d780f91d4104ce099830885cf000419f805309de0d1c173838484eb1e8c3c18274870b0a94196cd6d08da0d4c17eca630e222982173c001067e014c277834728ba0d746a184ed082a1e9c000824106b235b44a382e7252622a4441826105ae22f2029c0010482014c522923b0c16181c27d868d11924a140358e532a360e7c44440538c16181c000833f037a014a136d51b0bb2151c0d38b22848730bc69a8e48837b0d1400041b78d1a4a12000c001068606dc12181bd0c1a1a4c000826d067a0d743048605202615cc335945c84db1a2c349857b0afe0cb419992eb259e4b341b5826d2935090e1a08000836f06dc1a18000836f51741f8800106820bf40de838507ee0fec121881909320cf43218689036e2cf41e58fe522420d9ca6c43cb85fa06f41c283fb048600041f88819067a0d0434481b7201e546c5f7859507960d8c2ec8d1b034e03ec56981c687e300041a0835706be0d74a2e83cb85fa0e140de83ff07ee16546838bef2a3635b42ec8d1b034e03ec68c43858a3a0bf60008341048606f42ca82fd28ba18ac32294c507b10bf68bd8cdd014a028c98d88db00d6007c119900f2936046416d88890a860e12121c001068651740de800106824d2c98693670c56350c80241bd84861a4c0de80010c1a0cf4304860506860d7c1ae87691f4a5174335841505f90bd617a82c9058e2eec6c3815d1b390bd617a82cb17fe399c0ae8e18874300840128f750155090e0008343048651721cfc5411b250c2e1de905a861304a409b8daa83030c240c681811c010c266d0817b1b150bd66d18bbf02ba3632132d4c11c55090e0de8001048609941b382f50282041498382a306110bd600081bd048609947f2912106ce0d9417a830b07173e248bc430b84ca0d9c0008343037a090c7f2912106ca0bd41854385956e352c17c8a00861719148908fe5037a0004a648d6d1fd60c2c9f784150836181c0ea833d0d1e16f2185c74504e10bd6a64900f043e1f346a14265800209941b18243037a0bd47d290db0af20a8c20a83099a860cf217ac24304ca0d8c0de80010686532415287a70c8a35b41aa825f1a9622a4807830b26d2181c1d087c284cb090c1b581bd04ca3e948c48579120e2a9442989ef0cbe0fe42a48ab70dba2864744426580020d0c121836b1ada06f415283551a96403c132860710a509961a1857906d635b41528a3b068253249918283201e0a6c303823305ea07bc45482ed04ca1b5445e8719034e05ec3c78b1514010bd602383a1167604fc088895b09160fe433189f0848700041a1835f06ba510c12142db8b1e0b6c647818b1b410b6e0bc817718bd0b567c484b8848706f45228243264a4f12121ca450d06090a136c2f505dd06f60de8001068613bc16a8fe522420d9c1b294db25ae2e045af826d16d10b569118add0ed5087e00391e103dd06f62778001037a0d0c96b915f041214a4a8d85d91a361adc33e41bd837a2d3400041e9a4de07fa0dec00102aa488c19984ef037a329c509821f261607a210fc36b0cda546c297814b264d06f691181bd000107fe0ad891f030a065c606858a83d3247c00083430682056c6b6826504c6276c1b18cbd07f207fc0f4898124ae34920ffcd1b0a86153c3c891e513f507a62c58543130106f619984ef123e0cdc1a1841523a6276c6b6826302b71e4c5e68c06817b))) (q (q (ReplayFast.packedGroup 6 0x23cc39b9147141a0b9418681150b561bf45bb86770b7e2cac1b58ac110420d342198a628b430c4c28a8a87153613fc55685a122a61b3c1868a0d2a1e1be437e86ad0d6216fc56083830bfa42ec57245a1862614541fb8555155a28cc08686c91536116c22084470eee4b9c27e84e116a62d7c5318a0d13ae488ca87870306a21ab499d8aeb1f4d11e69cc886c88cb081c81f830088532de480743158e161b849994313862611141fb43138a2a0c4a172c73708c246bc21484fc8443213c08a831511ee2d6c1a5836b04ae0b942e482208853039c8448f9921950c4e18983f70aaa13fc232842915921184220844709fa11e447a86d5062a23dc608935f236a12d4685840f022a1724615447995922a5c5178803067e23eca588a0888cb13fc1fb8555062610a438784610882111c27e8465062a17ca232c14f1462119441788391f361d4ca578a61067e0d0435b44659532450c5424429a28e23cc1e2873708c2111c8d784fd08ca1ddc865908912421bf418a85bf185611e41a685a08627145427f83f70aaa10a418985c3116a17cc4e68a5f15060adc0a894b88b870cfc1a0835711f630fc41a8839029e1f543a986b70e1e32cc554431389fe0fdc2aa842908820c4c2e188030d1628e454c8a61114a28c2189c2f7062623ec41a87d50f1a1a4c5548a2d152d1a4e387950915320e1c51845c3864613fc3be85c3067e0d0447d8719106e1a4c4ad8a3b0ee6260c37086b28efb13fc98284e1190e1df419f814f11f6488c41c814d0ea62db442886b717aa216a3becfcf263e191c3be92f88853111c22087770b561bf497385bf09fa206c8a986cf24461be433b869910224e645a6864706e2423c0888159010610a459584790b420d345aa481b829e110422387770dfa1c042708b530d162d7c9118849029a213c61583710bc60d343628921158a26fc3838835105e206c7cd845b064e29225afc441088e1ddc5a986fd0b5645245af814d1002213a5afd3990fa247c49c98359182d2d4e37e833f244605345bb8c86969b16ac97386cf0cee1bf41d591f10fba2304549481186820d5c19b863906d63f0484a468b95122aa45128a4f102213420b8c5c30d264a34345407b82e201ea06cc17101b101f60b8807c86fb05c41be43cb82e20f2a3b7c1710edd2d160b893ee875f05c41d74b3d82e24ba24b9c17112e52c8e0b88ba0963b05c469b4b1982e2434a58ac17116390ff60b883fc943f05c450f46e982e21ba24c4c17113111efe0b887be8f6b05c43da4afb82e2401a4a3c171128d2bd60b8944c90bb05c442e4aef82e2453a573c17125292b760b8937494d305c4534471f82e21c7a12bc17104ad04f60b8813c90a705c44294adb82e22f7a42cc17110b124360b8890c919305c4464486b82e221aa47ac17111e9102e0b8840a95ab05c4a624ad382e24eda568c17127b92afe0b89004954b05c49e24a7582e2513a537c17125f5299e0b892ee946b05c49784a2982e24bca14ac171052928660b89270941f05c493149f782e24a0202ac17100a927a60b89284932705c493f495982e2474a2ccc1710b3125060b8916288eb05c423a473982e21ce23b2c1710ec920760b8881c8e7f05c439f400d82e2003249bc1711ca524b60b88fd8924f05c47e1460f82e2183a34bc1710d2d244638390b7105e31bc4d8431585360d5c47b86d506d60bb41778115124d0c4e1898315109d23ee6198a830fea2822461c167172d22d634d86a5153122961a8945e91370d044c9481982e2191430388188ccb181c30586648af74a442bd48798b5a2e8a436c02300522552422c359054a173e2e78afa84db05c4136481980f610923f9cacb159a28cc5638a0d2a1e171417c8d588fbb039c7eb91b502351e4e3878a848f2332fc65482cb18c11e3e9a5878e8cd3189c334478fa522028c05280d7003e01ac08d47799cde32c40bc8e1e8eeb34bc1ac476b82a250f23b4c29305e115ee2bd857888f329f451f8a6d08f226f23b0c821061a0d5c37e94c915411d564f493828e33041c911871788d213f2385c70b2712061c0c18c688e1737cc75946ef99a607ba375c9cf06a6298235bd513150a45944cf46b3939e2a14a46899e8d27170c35e42898a4e0a2456889371b191a2e6cc8bc702ba36ba33ec9e70b2a16f2250c4a11a5518360498bae8c130624568400f801e18240ca8189033a31c2304c00f14ea383c0c88c9a801f1824306800f1c0518360be818718f1182653a8e948c0b2b349c68a9a8be71c3c30a8a61139e252454c45c982e24a4c07386bb0b1a51322e1d2910af6035a2bfd5010afd16f66bb8c208b5f05c4278914e8b571a2458c45a18c421c1c4178f9b0b1e0ca499d89a88b1f296c38b8a488aff3f0463e457b823e487c090454f82e21bbc09e41f59fba07d21f1c43b07c515366ad8d548a8f053c5144543946a13e22a0c52b0d6d13a60768b8e886f21f421b44cd818a1332268c5110dd50a260be8a6685030a0414443bb87720eea04ac24d012903f601880fc899b01243ba44cb8d0e1682263c33d093112a61a3810889330b0c1a544978ac24c0a06ac4d501a9122e06a84e288db170c224c3490ae5102694880d687f314942b543f78a4a15ba1e3c06100b6115a1cac0e70c250a5e00c8296865b25343888944852f0174081405382e2014a0dec2931faa) (ReplayFast.packedGroup 6 0xda426a842d0cda157412743118622045425b460992421c1a216c7370c121114216883f02760314699460989aa22ba1b9c62b0c8a2b541ec42c186b209b2127c60910f9085628a862b089a093c87993eb0ae2032c10a81a90581093e9f582150bb6113431590f30a2a0dcc27d83bf0e7d085610a887d2932113428a875b0c561004030801d049e4c541c8424f80ba017c030824e842b526422685150eb618ac200857109be137410a805f003a48f4127803a842b526422685150ae2137c26e827b0eb618ac20080cd16ba085498a83910046478a354c6fd06d215c2349c5991fe91a2e110856a8cfb201ca8d4675a10e2b9a2b4c2210ad1182602390968bfb2a3c26a8a988be7166409045dd887a28a431591c7111a1efc58385291f69173636680d50df1170e53794668a4f1b34569451ba18a146c22687df0d6a1d6c9b6866d0c864a941e780230bde01b47d943a997fa0ea2135c8090f361ca40c5826a89b71b4c93b449993a212564e6870f139d0fc612086cd062e44f437b84db1a650fae11788f88797285c43f43b5876a34ac61e81931a010ed61da8c5302f2344a1dac18702fa30ea189c4d309ae2cea144c33f231108c68f694ee8417154c11041c3884e108c323941a816302ac945409ba59a2eaa00ac2210aa6026c00a870509fe02c428a85c3002a02c42f985fc816308842af85530136005453f8a790a2a05c418981c306ae0d0421482890f1e43ac1b180b1058a087c470933323c2001c0148231283606cc9cf83cb10ca25d442d820b076a211a189c13f22ce046c012801f12a9070e0b88a7914fe070c875906683871c1406b80ab0c8a13f40109349126e474434a862711ee076c24c4171828a1f4446484fc8137005411081710a2a12f427f809b0e1e2a145558a9908b60fac19f8a0a813708840e181710a2a12f427f8a97067e026a154c31313510a2633692a1190d070e1109127002a145453c8171038628745398a6d021a0cfc50e8a85148646244f680fb05f233ba0e1c171002a22d427f862103862a645448a21021a270c1aa8707067e20d44fc879705a1070e3108171002a22d427f81c3144a2aac383833f106a524c4fe41c3802a08840b88515097a13fc22d8621116a1c1c41a87d50fc211ec0e186c1067e149c0868b650929070e19f951282e3088400a8515055213fc0b88621116a173c5248151122105c627f85530a2a18840b881c31292293a0b8c6210d4a1c1c41a87d5097a449c22d847b01e6070c2e78359129217340868a1481372aa454183f11411005600a82210136154c26e84df0e0a135414485fd0c2a12f427f851502e20d342ee8a4914da270c0a8850d216e27e433a83450e56263a2eec6150bba116c5278949138917763828171069a1b3c27f85dd147e0fac4f2824113120d1457384f119ca0d745d445dd8c2a50944a48957068a17722feca5f152e27344a486210a2a2a0a144c3571322459c61f4171861a0dd4615409b84421354893851502e20a242af85530bfa2a24510809b138517f6110855305120cfc28a817109aa157c2fe8a73138a27f43fa88370ee6523444d45fd89fe12f419f8527224e116c19f84bd09fe177404dc33f231204341aa809b0b9917764de83eb1351173633e8da319e2061c0b38c6125222efa04dc33f2312026c19980d68a4f287451289d907e3116c1f5c6a5286e1fd204dd291175a4c2c04d83ea82e30054110855305120c8c26a8515130628bc0b88355139905c65179127155204340b883331bbd0a262e783f104421354893855305121b2c2af835906724a243238427010616540ac8a910dda01521f8c015044213545178a5f152e229455442898442154c2af84d507e20a22204cb2509f90fc61ac912706724c2c9cc941b08450a2600a822107e213542af8553224e149c1ac86a906d61bc420482888a4f0d344a5836b0de622ec0c48746881313a4278869687e31c141a5831707e10fae05f92891745005600a85d10442157c26e84df0cdd0e6e34482ec86eb1b3c1208ae7117d0ce629386090511026e19c84f10e7d0056110855309be137426a855f167619bc37686f30dce0dac00a832f06ea53ba00ac22109be137459d855f0cde1bcc1f882210abe137426f8b3b0cde1bcc373836b15b60d5c40e8015052621a404bc7db05e1005626f8d330bce157c1f58d430aa61c141a5862d002a026c1cd8280802b1b9c3798479002a1cfc17884f11fbe102412e4015980a005404b825c8b9318b449345a1a9d600aa2c7c62724be173483e85dd16f915562c78a3e8387070c4e742d18d860b42219c13d0df10f16543879315050c4e1aa89d885cb0a3407d92288443145c0a941c3938626d40e189b082a710cc23082e507ee15540a986d5096a46d41e2811511ea11842238f89081e08820a9c31308660b941fb855502a62b3422084451f121b1c19f8acb158e30442e285a121ca321c7e787f28b4312cc208831521be216a219c313155a0b943028acd0a2a2a1c1fb855509fe10cc2d08a9b141a1c64a878d271af62bf4580818918c635841ab8a628b43090419f83450526298c2b989a102a2024c5ec8c3117e213c40c181890d2e2f0c1748c1c886718145568acd1466054c19f8a9b141a1c64a87828b15fa2c04a2942e587ee11141898515150e2a6c1fb8555085613fc2d084610d9a)) (q (ReplayFast.packedGroup 6 0x1ae2066c0cd042606ac361830d019a084c41080c502221b3c14d86fd25ce19dc8428b2b0b621092109c8211322033409d828700ea084c48b80d509c6158496d428782222644066813b10420c34367835705360a1c19e94c90c1607bc1b885b7122d0a1e3678ae91396018441386fd0df219dc5958e8a82230c341ab8991019a0a6c07e89cb0cde2ba4062811109de419a088c8271f1503f619e83671a8503364c88821061a1b3c1ab836b041e044407e891701aa03341428cad169e34b2066c0fd06ae0c3448b80d50222264419f882106d6083c1a083c3050e018406686390aa6459c00746399f4a459c522428786ae0c3407e891701aa20841b5820f06823e7414340fd8222264407e80d50eca046a07ec30d06ae0dac410834102221d8410782870d9e0a6c18692e70cee20841ab836b02221d845958341078616fc4c8833f1f4a479400480ad210a03342d880fd07ee291427e8d4f22fe235461640fd8d9e0a6c9738677066e3e9414e92e70d9e1b5c1629167090612c4277860f0a5e18e41eb8cbd123e056c5098691103600f40c283b11cba03f4693481b8862284a3b0c2850a250446410830d06ae0dac4c8834100d604fc08886fd285e1d8432c865f0ee5202609f85828f7f144407d806287c74d949348469215107360e683e2887b28a421e83730f7e2a9a00bc01710111f7e00b87de80fb005c03e420b802e082a188c017062115a600b85688d17005c345442d802e10b21f8c01707e10fae00b83ea8b43005c2d0458f802e163a189c017062511e600b847882a7005c0a943a9802e0ea2110c017044110a600b8428802b005c00a4819802e21b218cc01706310f9e00b83e686e3005c1b844d9802e1362397c01718e5177e00b85de8a87005c2a140c3802e030a390c01711ed18f600b863c84f7005c13d467f802e2d6a33cc017109d07b600b81ec886f005c21b466f802e21f22c4c0170b11132e00b84ca8b07005c584454b802e4ab229bc0170e41144e00b8d32893b005c61f448d802e19ba242c01718090f1e00b8bfc874f005c5c4432d802e2e0a190c01724c90a5e00b8b7a849f005c5bc422b802e2dda10ac01716e902f600b8b708163005c5b64077802e2d9a030c01716b9017600b8b4880b7005c59d404b802e2552015c0170055012600b8076808f011c2c180bc808f19fc6d14045808a3d442a58f4a808b14dc33c401d9e9215147494019802e3f0411594cf07d5005e00c8049002e002446c40178032014c00b401b88261dba00cc525002f005c1d3849d00ba016c0228047035a035c14b8321260a085200bc3a71096127402580452612093c02d8019002e02c404f8fc1052e0f1c0ac82150ac60d0c7d186870092006c00e8061065a4b9c9628341067e4dc487043c7893a011402380d70ac613e21d3c04b008e093c25989150096005c02d83a701621274127804711fa243c28783c70ac6306c7b1848d1be10f1e127804b008a011c3858b1f090a121c0c38c64874f012c023824f09662454290891c865b01241d3893c86430a5c0258047049e12cc02281f70e161d540b4847111fe3a942448dae849f016c0258017049e02c402e806109d6221c271424f802e016c04f8049008a011c127849d078e157c14b8bbc849f016c02e804b008a06b42b28422846b065c6cc40499032017402d81ad0092341210ac019002e05640228047107a1d540b3833323ad012640c82350092142c3974049809213bc00c8017008a011c0ac8105849e162a02fc1831921012611a8045008e0124082891d00be0cb447e405f808a011c2bc8105123a012410a9113128a231402e8045008e017c19088b305f20b6a196c513065a222240cc045107d0cb6023804501ae148c02d8017003a01842a98515052e0e3404f8883116e256c16b847311724272183c34106b1041608285a50092069c56b881a820b08d4382832d00962d3c49940498092403c0248045008e0cc42bc404991ce041402280470af2035c4a2805302a22064024805f00c20d741ad821105b61b7c4498be50bde189c83e4105808e01144738151058a08d4382864900ba006436b8307020a0d2c441830d04fe08dc48182db042211940d280b318e1206e0248045008e206a11ac2350686253211ac94d002e006c3148349046a2afa40ed2e709f5206e6ce8c8b031637f2183c6cf0092011c183476989de162a183c3070ed1206602580490c864ca2408c4610d9a19da404c0ed16de05623f9c695060a102c16147e1a70a24d40c188a68fbf09045e78696845718dc115860e8e7318dc39c407d8c5a01f450f47bfa3d220622abc83f0c8a299c83e420b8aae082a3cdc8eb131623423cbcddd177e05b467847939c760d7c707441f883e2d123c7c08510b11df67158dcd031632fa3bbc0d5228d1dce59e8af48eb718a455f43b581ae48ec1da46938d26129c893472f8a222a3a395c869081644f2394c0e7223116e61be85b90826183a378c3bd026e1cba361d28301aa3e722dbccad0b6d122e24584ea8d73035411f46b787a62302359d3990385074691b857303a21aa6316807c896f0434145879a885b06ac0d4807686d3198c2b8424f8666222210dc4d50d9a10b482a86870d721bf410d866d08a611543bb421b849e135421686fd04361b3482a86870d720c7c1108bfd0d51093e26a842d0dfa) (q (ReplayFast.packedGroup 6 0x2a2c22880b9058e1b840988e1b008612ac613918f0dfa250a05dc52b01e6022c5228161005e15942ad8af7085e0d9c1b2835f0176389454584510ca604bc103819b1b2e45e42528f911c81080e079808b02c20b141014131826214ac079808b148a0584017836706ca0d7c0d581a91c4a2a2c22882070dc20f0416393d51c9e386c54687a884072e54522835f08a2164c0ce91790a5239320fec483058a04348bc8d9683f7081c37886e1215506e60dc8ca283e311ac0ef90f1069504ae0a085610256102a033c0cb00ce1a720dac1b50492534a0e8c2190b2e4bfa0d1c55915f9040e1e8810282bb1b2c36884e682b3158c983412b89c61b3427541038aca08fa070c01f126101461e88050815b05b4240409d8016027405680e102062fa2070c00b227602b4095817f01c603843f2815901062e42095cbbf0207038c3f240af815e040c0c18187177e1654630410393ce165461040af9d2a368c5f481990b2a3242056c09d2276002c36b802d020600fc057928902ba3a540018e91033204ac2438c91015a07449398e7e82bb00b40d281a30306279c7a892731e6207c40ae820726163c320f8c3bd07663d2c2088f4482bb00fc3988fa8815b4b0c05690ea815f002c89d809d020600fc01686d709de49cc0ae80031cfe04a49448e91015e0744961900b021a1e8c91182a705fd074610181f11cb102be05780bb049a32420aec02d02d6162c20a8f49251249cc79781a50dae3d3c1de9223054e0afc27282031da1040e6d1816b1bba13bc0708ddf030e3184041815901c70cfc911409da66e002a047cf31033232fa005d51b0dae002c047809d1b1a00fc0718c9f15b236945e980ad01a6031470f802d16520574535812b077a040c24186cd25862c7410383171c55040ea8d808f01c6002c04e815d15b203140698b2914d60ef46c6812b18f2327c5e98da51c3e02b436b81031c6607443658fbd1c321cec0fd85f683a305047e9847482bb3f94435410387622f4c016803f02560d8424487e72586175c21887ab040238f41eb87c70732384c1b6926a81c7002c04e8d8d011e3f94890951b0dae342407185951a9a152c4348e2b14d614a40818e3306c212243f68a230f4a0b2c2e08e19215a384a081c0cb0b2a21a47f291210a9635349738419162a13ea071c00b013a36346848125005e00fc047951b0dae2f4c1b283671c56387c10380b901c603149818e370dfa040c719815d1c320b2c7f383bd082238d20aecfbb08361532081c125005e00fc0ae40e380162f4c0478d0906ce387c05c83651c56081c04e8d8d024a00bc01f951b0dae21a429480e30206052453586fd1f7638cc0aec3b315c5040e005809d1b1a023c684836706ca38ac07188690a52387c1038125005e3f94a8d9307040a366c7cb8e331f76138c37e40e38ffe386416589ac813b0e2c047c00b2a361b5c70181a50346023c91d8d09054a06ec017859518f2003c01e852905ba15ec8db811f0242280c1fd8071004a007c718809d08e60ee47f58e1f099e1cca047ce030346069436b83390af236342ca8bd3054a00b4482826501c6023c1d6841510d627bc1de890681c7081c10181fd12fe384c4898e18811f00fc7f384e5021a0a9c9619189120d002e07181d1054a44ec0ae800b120a39fa005c1d101c60a94436913b0af205745f487790006546c36b8103011e002c3f58da30af202ac20d801f1d1a49341b089068ef302ec126c4151d1d023e6d1812917d200b42bc82a5057e462448381f10ef202e40478e6f1226093417a896c8ef3000c01f92c30912106c74641f1840e07f473789131ccd05760bb815d177d002e6d1800b1cb1040e07181d1054a546c035913b00da05444c9810302121b2c0128317067e07c413282f514210ae634782b916310746071951b07161b5c0e880c515b206b4a3a930310fa048c3fb8415040a0ffc01f8779174e303c60e802f077a0d9c601820701821cc45f54779807e00b40b080bb1ac235441b383bd1a8a428c1038731821a4b0a1ffccf102c22efa0e8cfe503a200b40b0836506ce1df413880b9040e0ffc6308cf1007a2b6443580d314d62ca46cd813706410ffe1b2877d06ce09c41038fe5007e062c0948c4715b221ac0698a6b1652366c190c3bd0e61074640a8bbe81c7054407180cb2a3616548908fe5064204ec43485291a9a1df4091854b06ce16ac9738271175613ec1038a4b119a28440e88b15021a2ca46cd84191f2e375a071c59510fe003c2bc81bb0a5252248db811f024215ec038806b004a007c04e8fb707fe21743bc82c30c163fac19e89b513be038c0e3487fa276327c2bc487d831e33c40b08595177d21b689d833915b20314434caa3109f213c0c9818f18c1213e63c81991b1905ee520817b030a31da425d481144d211e1038750853f1b4c14f8696904f018403bc22100ed2086234802a9037158c110478fa31248ac1fb476580122982397d4d7229519a62ed8668874f055c1d346b982b6067471f400d8496003235bc68323b118e63c78088837706ec8088a508b6f08bc30745459e96151474a4217841a085a229c6d5128d0ea600a8570850f004c321872f00da0ea2009c64308a6004a109c40d0cd904463058607019224da066c99110420c341ab8341019a04441b5820f10123272088c0d302761adc48b83d10aca) (ReplayFast.packedGroup 6 0x8be1eb90f1279e18a41178bf306ce43c41eb93cf0c5208bc1a38bf324562ec404b821306860b4c07d823c85a727741c189e0859f051c0a48c13050330bc37082ab141509ae037806d01a6034419d422fa6364dbc05294290cda01bc03682ce842b0d0c1a390f112ee278c44a8a5684273a748bd8c24817b18740054097a32e4fec3364051812e0284028805b0c5a41f44e34097812e03341b64097848246b404b40a1819a0024050805102560d2a050d32d00b603341868009014202f42e88643235a41ec972887708be1a6430884bd1352274428389b50e0e20dc41a904d0faa084c4e082d312a5084e4da828d1392255c4de8f7d0e45028602d862d20f6025c4d480a1019a26d42858151034e0dbc0a1c0fb138502f6066836d012f1ddc04b40a18012274203ac645126d0146186805b0c5a41ec02880750cde0d7c447813b0d9e34b40d685cd01961bbc101407580b618b483e830d00ea4b9c095805b019a00240508afb0bba147496884fb01ce0faa050c6fd0bca18b45498143029a028203ac05100b618b483d80cd061a1b3c004847f01aa138c09f85dd157e14749688fcb045e12141784051861a016c03a806d00e2179c10a866d164a03542718051017a13d2095c3170482016c19f812b0cda414c37e805b06b20dac21b86fa82571ddc19f831700b600242df85db0ba2025c1ac836b0cde173c09582130f6620ec188826b15762b1c1408ab2862328cc51382811455025e18b82410d9e0a4c1d68675012d0a062858b1284270ca409541b99df63c341308ccc82eb05d47a585351e8d05d62a485391ea104ae02d83d9025600245318a550a1605d41ac85cf037214a450a8a5506b2173c02d8a4f021a0a042e88213169d0a0652e8b0f03ca234c8bc8dba837306e4004851d1ea506e652a805b00121484a228a4e825700240ba85cf06b2016c23f80d5224e295450a8a63149e069c2858521021a37746ef8da309de04ac890854b07fe36320bac05b00124cb452a8a5b14c6069c30d86a30a161c1c41b883502ea1f5448b8877097a279452487bf07060f6451f41758bca179c2df800914c6142c9968a5b0d46186c186805b209a161c2c281c106f20eb44f287070bf620d441c897b0faa1d4c1d885ab1492155407d88e5050205d45278049011620ac18881b928710ec60048a630a164cb452d86a30c361c1c41a87d50762293c4728a488763179c2df800914c64cb426c82810aa90eb6367872a84d70a44114864103ca21bc135903687371a24599405b8bba016a1b0c14706c10e6631b863885731a2415c438ba8de163a1b4c55f103501de26e806f00ea01da15dc669057508ae36b8a38823b1c042fa40e98e06318a050c6450f85016e1b3828505060d8c1b48b4307360d8c1cc838b050609fc004835d075a028440487c5027e016c3b0811d079a199401280e920a2076c26340a1875a0d9c050835d03fe02841d6828506ce43ac52240a186ba0e6c1b3836304fe2cd45ab9267014218ac141805b04560f349b691fc875b0e6c1b181450ec22c9494484fa87370d9c142828307160d8c1b486fd06ba1964331865f0a5e0e6c30e8ad5013a247a1cdc36706c61bf4331852f0cbe1964142828307160da41ae8ad51096027465a436980c208841b486fc87330d8c141828509b20fc413f86fd0cb2197c1cc8b3d06d90e66004827f050a0fc41a5835d0a5212721c5c35d0715050e3678109020e102c0a1802515422a4a1c5d32d1102033413f836d80120d2a1b0c149292d0bfe58b8a2e859b22844f2422b8456160c37e424d95661c4c56342498e261c543b28a6284870b341218d3f059633c2121c2c9058e33aa087c951021d08fe88883fc840b0d5451842038d060e6a0fdc1fb093107f6369935683f70adc1a986eb0e1e298a079cc21172206645df40bb8086164a00cc6370031010e2ca80f306b64f0c02181fb103a014a021c0bb008648ec57641fb8086232427d418d8222283a098c1452625043e77c89511bba0b2c79740f38176010c91d84ba81b70f5446040bb808603149e18ad880872914062804306be11440c680bb0276036c16292b10231036e5228043018a0d9c712836515160d7c228818d017604ec0d6820701e6090c370813706021e8c3e0882d15ee157406d40f3948a010c062835f08a2063405d813b035a156c06dc195085d02ee67d81611789010e06d8d1117b602ec52280c506ce0d941af8e251516114407980431c9e0f541e783d304861ea42018af708e60f7c5364043948a03145ed8d110176036c1b38e2506ca2a2c1af845101e60eb403a810f1b2e04bc05c802d0c9e1b7c3ab90a304be010c70d84cd184d03ce0978207017201240988e150ce608ec3ce87a30ece1e0c30082771c36193c0794131841a086470d8e4f04be193c36f8756821f29141af8451007e043c0cd842e821f34445228bdb06ca2a2c09783671c4a02e408780bb005a10542ad8af703f6090a087c0db08ba291206dcd1117b602ec52281230276051c6cb8a8b007e036c098810f0e9607f41b388471c4907f6522814904860ef41d98e430822309a098ca450292090c09d8d97090e1224726841b184d03ce4608e4e8177080c079808b148a0584062836506be02ec5458451035a0b2409d8d96817703cc04582c5148a02ec121816103fa0d9c1b2835f1c4a))))) (q (q (q (ReplayFast.packedGroup 6 0x2429583470002008431483d70686083423c810704120d947f2835f22420e3404c823d04d653b40d6813b0c8a199c2f7813509e22bd414294a507063d6c7a0819b1bc504d65a28a6a813301641eb834308f23f941c69121068e02649fa82ad06fa1db2083c52b000211e41eb813526e20094235810705aa0b3a09ac52b000208f4a768135225a12e436386452422199a09ac1a70e322fc469380930461024609a80910692267209ac20d0e2a016404985090686297c1138a97068e28240a8867a81231c5410640598122075c53b8a6d00b229f435a862f026a0d1c386834913da13fc465898683af024402c90c914f904d602c834314b64cc451f4059868604d402c8a3e826b002409a834703ae0db4000871c86db00241a4837e83af0d1c4f6815114da03ec48d81d6826b083402c8a83068e27b40a8836d03ad01662c0834906861464a04863500121c7402c813486db0a342e38227289508361068091868600241a386350e3a3fc428c83490d0e1ad427d8059800202449678058841b0d0c10683c100120db451e420d86920f1c00483471416000455b83c10686291c51e820d08f203ec7d781a7230229643a7862f0d6a4dc43ea846b11ca3e2452643c780120f041a18978878300241e083c709fe145c55b83470692282c4c6828d01f617ac32e43c780120d2401c898487830f040048039068e282c28b815111d2489455b43c1844e002453683c114f60f1c1a38a0a878f03ec7a143c180120d1c8788a0b09fe145c14680fb0cba2ada106ca470a0228f20edc1b3041a1f6c89f81da85cb054417243bd89aa1a2a1dbccfb02fe31421d8c6e708150eb6110902284bf2e64657825f19750e4e289866c8703193c3298f6c80cf272c09d806686ff008428d436d8a2e00e219dd1a70a4a14543188fc90876101c2ca92c0865b14fc2388a8e8623213c0cd819d032a315a14fc6d523220bba14cc19d033631aa142c6b7053d0a0e64181991b2d09fe7a98199199508c607d89668447020ca028fa283d32b244c18f3880830ef40204139a706210c61c81830ea903fe155823b12c5007600e85450a5a14c4747402180b60d9c07f835d0272014c189822300420514946829880430d9c09c80ff0042088c1ae823103d22912111c05b0272014c1188222827308c409c930b09f104e607f8231027207be46484f4827300841ae823104fe0a141b3815b123e06743dd402184fe08c498684f9050a09fc9b78fb30c560d74986823106ce0a0c07f81390376007c010802306c6016c029855924ae100491e91a503de001c2a185ce827305142be40ff85060d9c02d831100a608c42b883c704fe1984226931b0cb60cec19680ff027210541ae833f15ea15e219dc367148a0d8c0a680e70ee50cb61b3805b0622014c11885711f4a105491187fc862308c402d83670ad60c6ca8d4231846209fc02d82d313e6198432d8959066e170a118c36700b60b4c118835d001d08c6118828501560214322875b146a1472118c35d06ce08842af805b05a608c4985883e846308c419c42d38416014a167c05310190a0602d836a808b011474894711d2909ee99b8fbf190d01668628687068618d487884fb089e4b4404880590721023e0478dcc845f00fc48c410389fe19bc08184450ae1088e98593c28437529c6ed421597222efc0bf8be88207040c33781f10a3e11142b6410389be162410a805b0205085626f851308aa07c4292866f0ad9040e0f884df043619b42ac81030fa213e2081c455020615643dd421384f6521a0f8c5530abe137426f81f120ce28dc063930b065a10220f8c21b0ac2154c2af84dd0cda4a842e8821b16c60eac40c8c8708f1077e5438a9b155a088c56041c586d213d207bc0fb15d6130a07ac0150ad903760d481ab06ce177c33640598c6a01bc2258fb30046016450c4091a7324e5202cc34721e201640484039869200e2048c5712a36000418d4039868600e40d381a1068e0024a8d83f903420f5c8c48091104a408c9348525177a025e0418bca81234d2c05291ab14fd02360d0888902be167a01cc34300720d1c28790f1047900e601c808d0122024c045898f21e226641eb8347070648ac3d4926109f502461a1808d21e20d1c23581df0012457c01c809306ca0d7c04890231396149427a86950d1a0bbc2e7839d127d02461a380090002546ca35942710ad02361a1803901160d1c0468043148a3e94444408d868e002487880390126266404583d7273211ac0ef8e5f07260f7474e86ff07020e0c1bf93211cf20804049808d012200b406e922310c6071469480f501ed00e61eb821500722fcc9a581511c1900e61a3800922f600e461480970a4a0d1c191800922f600e4614809721e2159c9fb9189042625f41b38bb1076e302406084f903e20d7c1b28bfb183e304c392812f055622c45789254812f000439a951a807345ec1a390f101a600e4890947515b207846098bb105022fea01cc1a922f61594617852b21e21c141b38c09045e30d436e80390c9e1c6c04b884106ca12a410987e918262ec4239930e845f0d1c878919f07ce2fec2548c1305022ec210ac3d7068e43c4117821505a645ec1b38c090012193c3298c3518520f9c60993ab260e159461783430dc225ec2548a0b109a291a140c2cf260e159414042d397e64c6c88f86531d55) (ReplayFast.packedGroup 6 0x78e367824111ea19d445f41d381f62a3a0e4c0cf14fe15c20d1c66b05e6206a0a3d1270d9e2b9a061c14711460d8202ac1f10441012e012801f00aa012a031c19b032e3c9442c8cb880bb23d40df405780ae08345668615018606840d180631416451441c875300ba053c0e4405d80ae018c50581a3041a1e2406181a1159a017453081512a260dba02ec35f093a082c29180430b26017480791788393544c0b741a380ae083432481a31599030e02b820d0f12149406140638c92015c106833f14c22c4402b820d0c922b3430a80628347144458840c380ae08343248acd0d561e2434580c3034617f428881bf234e0cfc2148341078a282c0a79391133d068e345820d159a0054588931914fe144409f8aed21d607da061c057041a1e243458acd0346005453081c92632192402b820d0f121a2c0358145027e2c44288834503ee267c93387bb018650920e4c057041a1e2456686490d16068c00a8aab14c2282c14681c9028a04fc58895130a22116c6bf8cfb1606123c63641c980ae083498c87888347015c1068acd14c2185435586490bfa018e4a4849480af074c004870f0c92018c1628057155a04340e48a0d1622078c3ca81a305a1078e50682f90f160e1a0e4c06300120b1419f822a83470d544e840638e1e00245198063158e074c32481a3067e298c24c863f04520d4c19487af0ef6204c0e485bf0c9e099c0f184da8393002436c863f0c3209bc1348655014e10ac29292be834700243248b110d3e1c3c0318ac703a62834a8781c914c61c0c0a8828d03d612649ad87ad0f661f543c6892b05661b8436d81c10d8e2ab422d8b510d0211f459c84ff0a1e0de45608a87222a53a46908687034613d20f5c009069507263878009141a19245888a3300c62b1c36981d306ae0d0414d89a109321b1c55681c9150e14542a1815702aa20cc0f5802b08ce52f20e4c50f0ee25232031c70f001228cc0e986490b4a17140318a6306ae0cfc1a089a12a1e072429186d5234e044c24e83c52696024c5d38bb5176616b40ce90eb17090726387833f0012543c3248341134228342e285a503a618140fd8ac10bd2077c0e485151a4235f469c8a7903c107ee004870f0c0a2ab419f950f0c922c4450686a1068226841ab86bf0b8a074c0fd87d70fb2406441493cb0dca078c17b85250676001c24e83c526963e941f1860c83f7116c3508b5108fa13fc2878379150e18c4227854280c71c3c0048063146507a66ba83691afd018e0f4870f0012283414686a10c921264114832303f61afc2bb81d31622543c0a8933b0fe21eb422c87d50f1a52f47d182af078a13fc37086170cf6018c1ed880e83d30024324849903d2002432481d30e1e44341e283451342172ca5f41e9801219240a8870f11ea090419181fb093217142d281d306ce06a429284790c0a07a411a91eb25460eac7918441070107a68ea81e8846b18149e98423251611049ac81de83d30d9c004834506be26841378e1e83a71c54a8d41bf850a148c4428153046a1cdc02b868b1f1a0da440191d520cd054e1428523068606fc7ed849d06be054a0dfcf8d0a4608d4142834302a612cc02b832306d20d9c39b836503a60f240f48d43037e0e8c1d341e9850a148c1a18153046a12cc02b832306d20d9c39b836503a60f248d3929b08c212d4597949502aa055c1cf91dd0c06181c0df85a083a719b40f441bf8a46464c23084b509661cdc0d481ab085a074c156848d118244cc0df42ad873e07a20e9c5231246074c0f48965037d0a16442902325120c4c2538523050a015c1b48561067e0ab416a4313850a11844428aef09aa148c14283430d76118414a840b09ae015c11a8fa30716158416ac32313060ccc9af84a0855b135c2698313091a4a9c64342858a4611e426b84d508c20a14156888521720e2c41f86bb0106005c56942ad89aa015c4014285850a0d6426a805710060c4c0ae836a850b173c482836506b6128c25384d500ae148c142836506b6148c04580ae850b0a942e994ef100508f60c18ba4844f373473f81831e61030e0cd87b680af221411e87370a46469c06186032046145c1b482270ac24a2402b9501257a10840418463002e25cc35d858d04d74c2c5d140578c924a44a718057269601fc04f86330925089e44285230186408c110860306d2089a061c885047a1cdc3248523234e1184061826b292a2cbc25a84b31f1a0da49b0839f23aa0d9c02b426b818605762b090228187030c1b48f8c81872214291868b2512135c269823d0e6e19248d3856d0a2e09ac94894e3269601fc04f813900ae030ca8480fb1621030e06185ad222e057462040c3a7ee030c2f4426b8a4622143459289047a1cdc3248461071e09ac5c9864d0ca6216c5eb886084d71924041826b083a299c5d185ad015509ae3248a9d261621e211ec52308c242a411ac729249e1a2a118c3d301a60122113d1d5084d06e612f81b882f7151c4348235190905e6520817b1c5605e465f4181830238ac9bf8e7e83af31140eb819d031232320ebccbb030a39ea0c7c18f032631aa030c0610ad5052e004945c826b052c379889c820f126c2294099861a4392048cd69059d0166284850514d900e60c18bb68013016401c851701220024a8d409180b202440108039013211243b6409980b2024401c87090692)) (q (ReplayFast.packedGroup 6 0x1da42bc417981c20d9c1ae8363018e0a040ae8151012a069c70184ef05223a4a0aeca55029b092452f40e38d9e080c00385cd0ce9013e070809506c60d741b380530502038c429825303d60f0c02740e386ce0d741b1809500a60a0407081cb05fe038c129885281c7499c1e180e3054a099489d82f481c713bc593891e81c302541b1835d06ce0d040298281019a03841e182ff0b2a214c30380e309de053429484e0829b0a4408740e3867a1a2434785cd0be60bd40c040e186820cfc04a836306ba0d9c14080cd05060bfc07081790af248ec16e85ab067a181c305940315aa22a416382a481c3038427782910b15038619a92eb24761abc27084ef095e32d40ad8677052206141fd40c780a60256010820906c60d741b3809501c2052c0639269048a459a063c6cf001e031c33a8203041e492c1e180ab0c8e094c2db40e18412025404ecb0b09c213f204ac09d04120d8c1ae836702960ce407091c5117e16ac04a91db05064c2c999813913660aac29e896a81c30bfc0ae81a71b5e2cb415687131551027601080e304120d741b3809d0236459c070800e813b038c1ae83670672052c975809d029a02bc2de823d1b464c2c02f414d81c60d740a5820906c6053442580cd238a0e6c1c0414d867e0dd430e409d86c60d7415c8101238a0cfc30e809c81c7038c09f814500422a3c1b3835d067208949858345027203ec14140e38042052c1b185ab25ce1bf41b3835d0412087412284e1029a0274071861c848b0d8c2d586fd06ce0d74140806b00e62d54a0386b123e216c45348224843b0d9c1ae8363050201ac007821d0d9e0bb433b83c323e2094c1228fc0843b0d9c1ae8339001e08249588120841300840a5846106c60d741b382810d9a03542e684b10dfa1ac41e4821d071e17b20f3c0ff0136035410441cb8c3a252c17f8351049105b644f828282bb0bfc0868aa90e260c4a07fc09b230d036e3298deb1db23bfc79a89b702520b2c0d881e704de072a04dc561013605742b292d10ab613e411181c28137026c0df809b0ab615841b2835705361b54177849b09e9026e1af8341035605b414d809b02da03341af8365079e0cfc1b38341064606ac2ad85610aca05242a189cb000e036c8f2866d129e0f545648b8d182a1b7c76e8d8301fe30da0b6c35f079e156c2b0856506ce0d948bc840b083a339c60a82a10cda1d1c51782c91bea2f1c0b68cfc854315842ad835f0a864d0c150441d8ab615841b38565079e0d7c205854326860c8c1ea82a185420e9a1eac66d129e260a150c1ab02920f54460842d04330864150440b86be0d040d58561259a150a056c0ad01e5034606980d08127024c4b841b7804206a40db866c816f02dc20a80b485070a0c50040d181a2031469e4409837e118441f85571f121b54041862702ee24321cdc5ab07aa0e6a13fc27f1bb90a0e5048713048d063e2ce818f0505101e11c84f8840b39646da817f194106ee10289ce82fb06ec9b38cb48127024c0be405b80b64a5a13ac27506250f3e1e781ab1f39100e38980a114bd0e1e1c389cc8803108ca808fc128350ffe4de809312ad0f3e4649303092e156c99b84f6857b188402b8ac90d360d341ab83cf057a297a02fc19900bd0ff65e38197172d0fee15390a113f50f9e37c83e70de90fe620a8aa687e327c429d86bc849b20843ef4009801209320efc00903bd0bf600482fc85ff002417f438580120e121f6c0091ad90f760048d4a87b7002468d43cf801212621e6c00915fd0f1e00487fa878b00244c043c1801217621d1c00918590e7e0048caa870f002460c438380122c5a1c0c0090cfd0dfe0048aae86f3002454d436d801227fa1b0c00915710d3e00489ae8697002451943498012294a1a3c00915990d0e00489d08627002455642f38012298a170c009150d0b560048aca85a300244d042478012283211cc0090a3905f60048a1a82ef002435d40639e16018c6e3403997c205dc0be803882ef2f1c0bb8bdc82cb282c4f2880513b102066a18081048d03e66c281651771029e05380f904710ad664c8889190648ec68642b398e205945c5415f82be05a46b342af808622220afcc3d02be30ea0b5cd3102d205ac5d742ad80122ae42908aac8523002496b42858b324d9213ac009021a28ca134c5491c9635ec0b08c30813f1aa4514822d013d099e0da82c2846b0ad42d54147827e051a115c9070af2152420a89ee8427466c3b7420d84ea0c0a0fdc13f0e3d012632180490baa084a050c1fb041a1774106805b10ce0c8c050822b10920d4c9d087b31076141c5898a0505c229f20fdc20d0456142c0fd422b86a60834382812b068a2bfca1285d8841b02843899137145e0a441a7820d0eee4e8455487b1021a14840a881a70eb10836389820d0a062a5a106c713014228bc1a78a090d4e44dc19187cb07da2b143588a97160a2aa436685290a4e3e2402590d681430d4c0509137061a1c4c114820d1412208c3d6822b15522a5c14691370e26140c9d2867115861784562422b8e26282489b830d152e140c3388ac50d621732106c0a1226e1ddc05091370d9e44f45a5829304820c344c486750fe60bc43ed81b30bc2548a050c50b0e2202841a981fb041a2a142cd90fc841b00841ec41fb86a61c4411487051a36325c146867115f218844cf943f1509) (q (ReplayFast.packedGroup 6 0x13bc1ac85cf1d2507a60f582ed03d201441b2912106be1ca40f985cf173613bc08741e58382069c0f5871305fa01441768a1503d20c3c52e89b50b9e079470194f71c310c3e028835885ef229454741c194aa280414682f706521eb43d9878d1076546c547829122822c4c0e0803b15610bde5008615051a0544547829101f613441b78c95105e068417b8f9b061e0382224c05106b20a02204c38f04710ca619489c6877b0ef402b421385a209bc1a1400d948a003412d8212813b192404e414d8c9205320b6c64902d903a620480e8836f06dc07441478c92051a068c0d101d10576324815c839719240e54021804203a2075c64901d5046e324811a888b2fdc07441e983d203a204fc09f01d1110ea5080e8809301240744081810203a2061c6490185068e0d180e880ab01540744103820603a20edc1db01d10a0614080e887270e4c07441f183e203a221ec7cf01d101d603a80e880a3014407440dd81ba03a221dd3eb01d104ae09580e8850719241414013802603a207ec0fd01d110dea1c80e8886310f40744287850e03a2217c5c901d101f603e80e8885b155c074437386e603a220ec5dd01d1105ea5580e887170e2c0744411a9de03a203dc07b01d1102e35480e886fb0df407441d583aa03a215dc2bb01d1100e55f80e887f734f407443f59a8603a20fac1f501d108fe11f80e880b7016c07443f194ca03a21f3c64911550f7e57d80e887b347fc07443d58bf203a21e7c47f01d10f3632492f683db07b407443c98cde03a20b7c16f01d10f165b180e8807700ec07443c38c9216b21d6d00901d10ea624680e8873750fc074438f911a03a21c3d40101d10e1641f80e886eb4d240744363945203a21a9d2e501d108b611680e886a30f64074433b893e03a219ac6490be10cae2ed80e8864b174407443238cae03a217fc64501d10bd632180e885db18b407442e78c5603a216ac62701d10b263248456858f113407442bf888603a215ec44501d10a2e33680e88407008414540bd840625c204ec28b013a02f407bc0cd02a5027628f80e90686271430a828b1386144422d80cd067e26c404e89a90e32043407b42b98536522202cc05907890ade2e087630e790a8608f812100d64ac2145c05701d1030e0a480c2838b11a40e242698e5a21d20b5c16b1a4909962b283e680bf066c02f425d8d1a1fca0f4c02120f501563378054839b0da41c241bd86d211b20b7c0212a1900663238018829b100c05e40e9952e05bc0a682d501d2140c35281bd145e3e1c9f041bd82de053416a80e9068a2674a12834d03c644da0b7c14d05aa03a42818a0926be069c195414d81d20b54281814d06820cfc504899d229620d441c87d50ea6282416a80e90a064d7c0d388e502de2aa40a780e9034e0b542818f7f22fe09741af8542829b0534074411d8a4a1a2a089c51506760732074c0e9067e2824074811315520b54288811d15922d443ea883529f904760748a0902260c8c4c18aa9019a28bca7c82d50a22116c14586c9023a1f8c38086230aea130c55e85770b7503a60898aa914be07a4504935f08b60b54352851104d211ec25e88a5145e0a341328ac902262ad40a8836f0342005407492e7037a0ea2134c28d0fa61f547cd8835064a11da132c51108b61b045a887d9023903a616a8511061a24145648b0301d107a616a8a5f068a267415b94248227099436a8ab505aa1444291805d234e044c504935f15061fd441788391f361d4c1508269156a0b5456482bd1aca07a404d83651af61b846ab41e98a2207a46bf87f510721d4c41a87d51a56088425e87bf07be460a150c8f1130509a626a94070d620c342d589170a4623cc3458b2b15e509960df8ab484bb34a49118fa5055d094e323932884931494214424587da028417e422586f20284547421d879a265a10bc4d50759083e26a8220837b0da47d1418f87ee19f20b8c3130e262a7a09ec13d0b99052e8db8f82828f03541b28fe5224240842e640eb81d6046e17f8355017903ae066814702b903960de821719250216148835f06ca079c07581ad15b204ec7bf811b09fa08e434a868d25ce0394177951b02961654042817104d21d320b8c5211271046e021818e81d73dfc03580eb018a079c1b2835f09fa4b9c0a5951a81d7046c07584fc8297150453540e586be1272042c3f5082e24da039c4fd0b2a08e41eb84691efe01cc19c928d26ca1af4152895b032a0624680808507e214841f784111c0a039459b40858d1a1a1c33a951a80e708e427e82090b2a2064234868d0d2a1a1c03989f10d7a052c2028085041e013c1ad817104b9083e0f5835b058605c629c87430dee546a042c08507d607ac1ad82e68297052c11c40738e32165411c8073029718ac31b84fd1efe0d3427f804f06b6052c973817113e21af45678539055a260c4ca876b152d01ce15f824102e2165427e868d103227a4202807300e201ac95d8075126e191c89e85f084130fd40c6420386aa255a0bcc0452a350386027836a818f1a241b585ab0b9a03fa027c36706ba0d8c07080c705020574027814786a602f61c389c6812b09043bb814722a5013e070836706ba031c04a804f02f20a440c0820304821ddc0a391530179080e148817906c20d9c1ae8363018e0a0455a861501c20574141850d138d02f627080bc8303) (ReplayFast.packedGroup 6 0x225c1db8ced040e100c329864f00ae019467f873f039e4a3c2078cf907ae33cc2378cf480fb069400c87e5072a00dc1ad88e10c2603bc0f5825b25d6092c2ca83bf00fa05a444b8c43040e183c201807f0ca6193c02b806518aa1cfc0e7928f081e313c1eb8c4908de312a03ec1a5006e0d6c00c861301de07ac9758255049616541df839500fe1f9403e84ef0e4a0edc65c8cc3045e329401782ab0066194c327805719b2338c36b873f081a4a3c2728a7119a900ce11b8b5906b21e04162803280fb21840fb93050112060c03e8c668113336c03ec65307bd00de00c8595072a1f94045803712120604057801b10e500de00c8595072a4bac1b580370c2603bc0f58255077e1f9411b881f12d201f405980891216000c1028da30402049482d864f00ae1ba474b40898fca25a4975803704c6050c166407da5d60dac648801b10aa173c1868525000100ce3d086728037017c0c4819d18b1006600c807d003200cc0f5824b04a2096c00d820b046e09542ca80890ab21dbc96884fb07e61034343868d0b462a94845843504da0d6c668829d25ce015c1918359124a0b1405080b302be0ad2050c20720b611941dd86e10dbe3d72044c0330b2a006404485790036148c105801907ee04fc96c40898066165400c81eb04a2006c291820b0a560d6c1fb808906ea0f3c20c835909f601443c786870d1a139c8458cd111b60a14091820711060abc046c02f02d2058c7cb8e068113006c10581eb0066094400c88dd1f4a21ea00dc03303d600640448fa50036014c12885950af221ec187401b806607ac125825b0035022601981eb0496096c00d803303d6096c125840300a607ac01982510032194446e84ff0b2a21ec2a7836b069a00cc045815d05060544146832701421ec43a9817300d303ec1bc4033803200cc52281eb00d2006403e40698a3e082c03481088067006401980c100f900ce00c8fa500660abc0f580d70af202341ad835d01f20acc48582db016a0844094818b040e2f2401680890a5610f43c78057081a156436b90d9014e233c1bd408986b6014c27d88c925cd00ce7d280192312088404480d70af2013c029835b016a084436b82db024e112443d81cd081a22dc432830900661dd208bc2c506b1022600c9189044204dc28f807280d3014c36b8019026e013c05a81eb011215e4441835b05ae240c51d909d117a062c08b909d031608dc209840d04ae029c6fd85c1056e1e8c0d781b100d222a487c89f4822f014c0f5801900a20a0c1558dfb0826095a044c019148a08e4936801912b6013c3d38a4500a61b5c09b80b503d608dc31b808907de25f42768191095a0ddc0c982c5061a045c51d829d0056081c6698301115226943d18fe70f0649241d98685199d064e00c88448323006402981910cea1b3c42241918032014c4ad804f0d6210c452284ff0f4e193c32589f50a9e0dac1a6815d050605c41d182290ce2089425f8360826f006406087190d79030600c8137148a030420a878e82b318741ac800a817f02fc1454137841603060f5801901821054084c04f159e03c617f837481833604084806b015500660c881bd01e200641b281eb06be0d9c0f383111f4a04ec0ac8193026e07740f980c118ee065465f41f39962065463a41dd99920654640413798fe065466340c1826e081c1888fa5018214cc0ee8151032a063c6238b3100aa1b8401788df064107760608137046e31e4370865303ba11920c9c03d032606747158e1f1c6e05d468489b9040e02cc09b802f0ca60c820c8c1bd01e200641b281a1032238bc64281eb007a08dc1b381e70f26389c725819704c6081c0598d9904e63e9409d87851a26056401786f11c8906460de80f100320d940f5835f046e0d9c0f385471f4a04ec0ac81f30322222c6628cbb19be336c06586e10ca60e4c37541f3999a2dcc7988f0d1ea235944dc803d115a081c059802f061506f60de81e5818a07ac1768074837b03c4062849700320d9402b92e709f903c627c8019803207ac21e855b06ca06f200cc00122420d9c1b281eb06be079c11b86fd0032014417683530656173c0f982ff073608b403d840306ea2b740d68ad915d206d4206938f0ffe24ec0918a6b125225d440b89b5240a05441d98e3280330d9400081eb0a52079c2d586fd25ce0d7c7f2912106ce13ec00c8ae10c661ac4a03814b03e61f2407883cd083e366a078c633073248ac078802b28660e2420c840d1646101200cc1e70b564b9c1af8fe52242191c5cf86cb16462c7411c8637168a00643e6934d0849006636591c501e200620ded4e525ce015a0c7c1c1069101f638c807d09fa3dfc343868d08d213e40f280d726ca19d4a8d82cf037a063a0f2c59500e6291203ec71903ca1654522836903d601f4010827904fa209c02b407d959e01f20f2c0d70d16221438b9364814307040f2852101423e2452740a18382079429080a11f1227120f2c1c103ca0ca41b281e70e2202844e786fd0382142c38980a100a20cac42485cf1392347488d43298382069c70780010e26014418785cf1c0507a60f281c10a16069c0f4836f00021c4c028832886df069c38987110142273c028836e83d307040f287110142273c0e0850b0e26028402881e9136107960f281c10a16069c38982fd00a228540f4832906df0d642e78e948653)))) (q (q (ReplayFast.packedGroup 6 0x4bc01788e3007a01243c8895d033236ec6ed80411b8501260248a2101f605944e982470c4a0f22024c9a301f626aa01ecb7303722e6c7868f510dc21d5a01dc019006213bc00881e703d60d9c1b2939908d6053c8908fe50472475401d87cd009216ac37e92c921f2173c01e81e903722e6c1a7403d806207ac11c803d07360ab40a681c0809300c411c81eb00ae0e6a01ec019273200c400881eb09de08e48ea803b22423f943e680d30736079c30f805680770e6c7f28423084e182c3238739028e015a019d1d5006a0fec2138647066900c60188291006200440f3801922be0d9411185250ace00cc27a81c50d2a1a3430982ef0b9e02b201ac0570515004e1768013009100c600880190062088c292803304fe0a6467081971be900c6008801922be00c4029951b012e00cc13f829907b651f41e040339fe6272a018c01103ce0d9497384f50022079c1b285ab1fca44841b3801908d6053c28f81e9006210543e692c9006500c600c801103ce0d942d586d71fca44840f5836722be4e642358031253e019c125825504b653a496480631fd60e4406d803a806300640a7851f03d200440f383650b563f9489081eb06ce4e6423589eb071a00c4964803300ee079401a839e80673fac08782e3069d00c637e915f0e5204ec7eb843300a20134075839d050500460308069006601e4032803d069a00c4030804f00fa004400c871302ba0a0c99d87b10e4e021c25e800524d20ab44308bbd0ca613fc2a840878e260d3418d84ff05ca0de203cc061034e01a60e0836080cb00f41ad803100c2013c03e803300220064a188065034e070442880570a9a0ab403487b880cb00cc02b801900624a64077806509e901a632987bc80cb00c401e835b00324a6407780ed069a0184027807d0066004427f80690e7e0194403818f03820db41728a8e80cb0f4c032406997461bf41e8806581920824164403d80620184027807d0066004400c806909e200f45b08065253203b407080570c9e1ba4611406580220184027807d007a00c42de8019006601e4043806480f3061c6238167172100f6018806100fa00cc00881eb046e006401e808b00f206144618c5280f3013c0eb80b500ca2fd464d8079118e026402b407984c601e410382730efe1d04054408b80c200f400c80330036013c043c05701320daa01ec019286200cc030929901da00f203bc019253203b4a18814f259207a41e3403d80ae4b240e5403180c201f40198011003213bc000803101d6247a018c07d00c2013c008801909de276c00084f3006607ac9cc86530c9e284c4ea8031081a1cfc00b84e905be104c043825304ae0f9458d83e68063004400c84ef00fa00cc030804f13b6194c509841502b600f41ad8cbd016e000428f816b0b560a74325864f069a1b5c00c814f03d205741418379051a4cec35687af0f5a41343c6914100621dd41dc84c9098216140b8881106fd018603e803300220064235807706d2018404484150a4615640ad840d22ce05ac01e86910dc607fc02b83b306b60d7436b86fd197a02dc4ed877512ea4aa44be408986d202245de83bd22cd02260e2929880c301dc1b4803300e201ac292806100ad01de01983f700ee137c02b4069923e38fc034819b031250c460687b680ef00640f58011006601f49cc83f7011215b427880771746022c107873f002e020c04384008117015c019407780660e0403b8056811313bc50980570ca601dc05889da80fb488c00c40698d72247a019c1eb003200cc20590c2806700840f582ed002200640198fbf06b600dc0ff84ef027201940b38215003620f2032c06500362152032c7490b7900de041822d015500ce00c803302460404470403383d60bb421680892a0e00640f5802106d600dc03293330112004403e91db027202d411b8033040e09dc3c087a10e22045c03482fa811307ac008806500420dac01b80b5046e00cc999811708c901f60088021003207ac01b80b5046e00cc0329333040e09dc3c3880b05da11ac345870b062a1194162807d034e14d46d782cb03ea39aa03ec1c10e35019600c81eb09e613bc0198011004200dc05a82ed046e0bfc3078af504ae0dd41f883af01da25d44708cbd02b6081c01e905b00ca05ac2ac873f00a501961d9840d0d2100ce0f58021006e00cc430403785da063407840338042004400c84ef2446276a008c1eb046e006423587e5072a1654125825525d6096c01b835b11c200cc497860f00fa39b40088e5500ca0bd41ac82c500a20bec505879f0dbe1d7c1f081f916fe398a032c1eb04aa00cc00c92eb00fa00dc1ad87e500220e542ca824b04b6184c07780650a4a0a0a03ec01903d60e542ca824b25d6096c30980ef006e0d6c01980650c1e0efc235807d1f82104c29283591d5e014c3678b7f05e101f60f5824b04b6100a032c86100ca23b4329809e80cb4c1427a4033806e0d6c0f5801925d609542ca83950fca01f40c3817f00ca218409c933312d605a46fa93051bda194c019406580fa05fc01e81a5006e0d6c00c861301de07ac12d92eb04aa092c1df839500fe13bc3078065005e05a46e98dc71b6e1c9415580330ca6193c02b8deb1bee1b5c39f8419251e13945388de680cb07ac12d80190496183c277807d02fe06943f28395006e0d6c470861301de4bac2ca83bf00fe) (ReplayFast.packedGroup 6 0x45453a801d2a3608e40bb80450c62357a00ed2cd00de122c0bc4013819a0cfc1ab800f00020074a8d400f80d20a6c0148017069a013c007807700a601e400d90eb10a201bc036805705fe07540398013168101e600b807700a6003c02780690052026416c807907da0f2c0c4825e80f300a400b800f00ee014c428807d0cf901de0668068801f005c19f80690052003c03ac0cd000101a600b884b00d21c4c034803d017a188c19f82a9002e212c285914510721d4c03b814f066e3de41b1807480ef005c425804f067e00a41a6800f00a6038403b82a3067a181c0f64077801e436c7cc85790b2a10546a780bf01aa04d2014c0770052005c1b2803d067e079c00080cd0dfa0cac154884b00d202f42df850b0e5e28ac1aa89c8805300a409d8077002e03440d64029869a01dc00b836506820cfc0f3801522423f948ea807923c20a7c10f802907560f6203cc1e706ce0aa44258069017a1c44353850b0376433c84883530dfa025c1958837161e16fc826825f0fdd01de00b8057019a046a03ac9bd06aa2872039c1d5051616d4208406986960d541a140678c8e1b2c8ef405d80420daa025c20306d500660f78bbc802f006402b8385057a012c292801723aa15a200bc01901d20f1415e8525002e47ac0a4856c802f012c2788019070a020c1e282bd085a03a416a8a7902ee008414583d50b660e9400b86968097149400a40198a4a006402580148033019c00c81f10885012e02e804b00ce4a2426f8019042e149419f8345221a4d2c044939917464c2c0e1405d8096019c94484df0032085c29280110226459c02e806903e20ccc01e801b269609aa034c05d0032527a02ec04b00ce0da414b8fa3063a2c92025c06709ba137c292804b002201a41b4805d26860e9a034c01900ce1bb4373804b002214942d7856c8097149403386ed0dce012c9448019042e01a42b684f1052a4a64359406980ce0da414b8fa30d2a2002033c01902390176223867911820862017cdd903063a3a00cc06900320da4220844709963e8a00cc5250032004402e801500d24e64235802f018a020c54e824d0d964a8c6f4402f8032004402e8525002a01a49cc84270c1615fc87a401981ee149400a89cb00e60da401783c906ce0cfc1a0806723aa006419982131b9206746e140738a4a01a47d186870d1a09942b3402f805e01a626a80fe805f0f2419f8525002a044c94f8155266e14ac0d5836703520d94066834102321bf497381bf0b7e0dc47d18369153a0e5c5908fbb0bc64754213863b005e02741998b7307fe0ff2017c4ff0c2a182441b8333203209a401786c50b522aec4cd8a81140e2d1c54a406780220334085873704e9017e03b810500d20cb43cd4049920235ca00dc01b00910106103820c80730cf4303860b16890066633865318b9005600a807109f20da40078365093a01c4008805d1032003c0d5809b09fa4b9c02b81b7082100561af800f80e21a2c00a800f01ae009c008807106ae0062013c13f0482010434982e915cd0056038868b002a0a2400a923b004e0ce42ca807106ba1a2c01c8ba9076225bc05f864f06d2040c5764039828a015c1e784e6804f01c4345801524760ce400888c908a60d6200ac015004e01c402e8010804f1654038802706d22912013c01500e2009c2b484a500f20d5c0df4027802a01c403381be802b16540398085004e00f40088339007201c42b7806706ba0d6c2b680150fc22b3c123843b03e2024c17c8346804f0214039801100e215bc048813f224e4d9403a80cd004e181c02f941b00ae0a1a048c35705410216038836918f501d619c82b9067901ce63d807104420f8c03883390b2a20c428a8221097a0da407a835d159e02fc1ad81f10b7e0b0c53f80750b22077a033d00f06ae181c3058339168a019a038c40709fa11840428091067201cc1ae824f201e0cfc1ad803d00e20e3a048c08509fa11a4230868d24764d945858429002200f489e80912a3501ce04280d700e613e204fc239148901c61d18171050601c45d4826f132e069c596838280e34a3409082a1023e009400f83b500e201ac7f581d91f6622a451d87a704c2217c1558c88813303841ae8c86812f147c97384fd012e272c1b38409013226441a081710a42212c5138b3f021a0d7c6e140998a3e4b9c04b84fd08120d9c4e5801122a6173c1ac803d07060264290810d167e370a04cc51f21224b9c04b81710811025e28f84f4811704b40928da2810f03348a9801080fb165487580e710a247549859299027e459c020908909363f5c7d286c301aa2504363817707160f0c5d140798b4e0cf402fc60b0222108200dc01b00bd01de248821a80d31e644b4405f80be31840c38da280cf0c440bd406580d6047c06280ff14d6034c594854900c7212c0054061834e074a024c04913cd013629a951a807b0d1401e404990e62152020c241020e1a4a01ec341002100ee1a280108063032429b402f805e03ec500815313f900be54481bf151d00660df91268027075415d817722990046008835f003200449cc846b03d600c4277803b0a2a0da40d581a903ce0d9c1b2802f002600d637e803480272dfc009837100ad00be94f81ab035208dc0f3836706ca00bc00380e301ce1f741f580352266015c21b402fa3aa0d9c8af83650e52173c047848101e6)) (q (ReplayFast.packedGroup 6 0xe0038003005a0042001c03d009e006400380292276005419f800f000246241ad83310dfa16fc018803708360e840338002806f00dc1084031a312005427686cd112227dc20d85b910f500a600c804f007a00a401880330ae600d43d34029809e006401487a7007a00de019803584de0e8a019c9970e260b42014c019002a001c01e804f24ce15cc32882390a9e00a444c8033027a2b445f18120806709043588283233e01844d34019829e001c01e8019069a0ccc008877700661c4c54f8a5505ee289a019c00706c20c4c16882f30696069c2ff94e08033013c0a780070002004418b838302ba072c3bb836b295e00640d081e7012e067a013c92d249900661c1810d02e1004e0658318800f005c01380070026004418280350026004400a846b27321b3c8a98989012a0934278808300fe0062013c017004a0cfc0f38087005d009601e800903d5001e01381e7000e021c0294007804e079c04380570026004401385230aba082c003835f06ca0d9c01e828b01ba00cc94691bf19260094a694033a64a3f52003c02706ca079c1af836700260044235915301b213cc02989cb07d21574003805716fe0a2a013c01300220c14019804b0066009c10580370ae2015c15e4037804e15641ae80330026004418282930a4600f402b83cf09ce29e409f81451926076c17886d305fe0752019c027002600441058051010e15640f1835d131213cc46488dc804f00f40278053019a0c34367801106d60904149913d004e1a5c178825d0fb617847e6402faa36015c010835105fa00cc1ee802f296a00f410e403580660d640254033802200cc1a2821c8067546c17e805300220c1402b801508d600cc0258245069a0e3c2cd82e08067005447a830506be44844e581fd1fa900be3fc82e0805700ac1698029883a00ac27680331312090401784ef005210ac027869300620ec44774033805e00ac2778029085600448c4800100260d7416e841d006321ec2ca8ace805f00ac017841d00a500be01584ed09de00f4029802f006200440078001065e004c1ad86fd0b7e00cc33b89ba80671b3436580028063014c19f898902b100be02780290856194c024402b805210ac03884f1005e546c40384b9225a4a0c01888f5153a128c9178295005500c6008801314860262017c02f00220004008833300e100be19f807109e200a44c4802d862e00ae1ac80e080530d7c0048011005200ac182802d00e2272c99b80e4805b002400884ed1312014a015c02b00a600ac7f2912106ce10ac0198070805700a400480111fca448407f842b06ca00ac038933706ce00f49678235229200d41618fc703a21012015c365005245e4004801104823f9489080ff06ce10ac277841d00ca2c340d682352292366c37e80c305863f1c2ca93e6805314a423080090022114c0f380710e524de402b838e8037090411a869680130d7c000400380120e0c1418171096e0e8a000c013001e002c00b800100060d9c394912106ca079c19f827b0dfa16ac01e92cf003606bc01481b303c220441958097052200ac2778b9b070500ae087838280531b5c0158291005100ae36b84ef19ae025c7988d6518423b4c786823b056d00a66b18ed11a8e0adc797401b86ca00f496781e70dfa0cfc1b3827b02aa055c007802b1a8225d4148801b09de1e5c60f8f0b073a3d3c3928d47007e0bac05c828320b62584264895e80374b3c4ba934319ae025c12c8ddf1e623594610889f1ea23b4c0b68f0d024a081c11d80b920b613144b04003807a00dc00580130052002c01c8017067e003c001801b09de488c65a817d00be4b340028f9c8007002c01b833f04f616540058039000200dc19f86d7001e2d8465a84ef015e16f401680b9047a000c6d18d1f007e022c0178227040e428c3a880470f4647940e38302805f0c7c329864f005e00c46114039802e000401b833f0016004c007828121ca3efc1a080390b2a32d41a882388073006c277817d00be1bcc1454037802e013a000c203067e002c0008c87006e002c009949b21d500de00080170016004c029801b0053439464340018016004c3948017001e0cfc1b2915f23aa0004047848107ba00a407d82f907822ada005c00b0a86007610580148017150c19f801500021b5c007801329920d0401b802100160d948908fe503b2079c06386fd06a600e407e823115be15cc3e6812302821ffc3be8271136224ec1218041051e0aac0b08e128017005419f803700420004007801300160d0400e828111ae4a9c1454037809e0cfc00a80010682003c01b801d06ca44847f293070eba10341e687cd02824b9c2d583ef06ee18f201bc00f0026002c0d3833f002a0004a648341006e0d9489080c7067a00e41198d9b1fd64a7489d87ff074500de07088d7254e22ea00ec0150ae60a9491d8d9e80270cfc009801500ea0924009c01313220cfc1ab8341001e005c000801d06ce4b3c8af8365000e47940f3821d1a1e00a4026889e80530f6c500401d8026264402b801706ae0384010801313220cfc00b800106ae006c2ca800f015e0d047df85bd16c208f410e8bf923920b5401b4013819a004c00b81e7067e04ec1ab800f260e00040ba951a8027005c009923b001e0d049b38cb5047210fc21c87210131004e066833f0002004c1ab8341001e0074a7880e0803b) (q (ReplayFast.packedGroup 5 0xf40f38365000600042358011046a1bf419594d3266e0b0a003c005000e0d6400480050022005c00d400980060172002c00d000300f400280130012000c00083c900aa2912000c00300420d4400180130016000400883170eee0a04007823909f5002e002800906be027a002c003000a0dcc0524005802a00440018013000a0074933800700de01ac06783a900161bb41fb8023014608e402c801f02320412011c00306e5002e001800506c6004c0358003002a0044005835b0b9a01bc06783a9064a499c05180230756105a00ac0030042001400a801d24ce001c120833f05810076001836322f5004e0098025067e006600b802e802700240018007004200749338027003214ac1fb801311b6422c2b6852305ba220c2bc82af06b60b6c4708207011a10640e4823e804f0074001931b058e006200ec009148a004e1698014800b0014008833100150016013860b0006004c12082a7003a001436b860b0012000c00380210eee04ac18b816f00b60fd43d38a3b036a0b0c347823503f6238402081110169009e3058003004d007600280090039009e217803a803b182c001802506be008418b816f00b6031c13340058032001400180210c16181c19d8014800b000c010860b0c0e002400c81a3000a0fd2009c7b501010026009801d00260054001800905a6001c89d802900560904016822b004e1b9c1d68238805b00a40038062805700a400080108053004c00a8003005201ec17382388053000c009801500120b4c36b800722760084014821106b600f416d8573016a00ac153812b00820afc43581328057000c008918906620df437e4029800e44ec0048871002600ac11c4009800e2b647f28009002200a4435914706b20192014c009005d006e18b802e80274b540098003000e006c00a913b055e148c0818029007a00b400183f7067e04c42228cdc805b001c89d8013007a499c1ac8578805300542918003000e0b1c98d83070af5006e0038cb701be006400182af083a016200cc0530029004e0018387002e0164003913b000e0abc05d800906b100361998000800b291400687b48007005c02b8003003200141488042800b00f400180190052004c0028a450eee0092002c01900520014366800722762414973801b009e009401b401380520014366802d1fca004c012402d80060064019804f0eee2fbc01a908a8053000c00c8015000e13ec357800f009e00da007c0071fca0d7c03280ff0995000e00c8015000e000c7f2912106ca0d7c1b3803d03ce009406387770296452437e806515c22b6416182b10b22165c11c800f1b3609c42b987450745003e93383f910b1) (ReplayFast.packedGroup 0 0x280070032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33988 : (runProg 6 (evenMask 217) (s33988,get4 s33988 0) p33988).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4121 := (m.poolC true [21, 22] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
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
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h63 h64 h78 h79 h87 h94 h96 h103 h106 h109 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u128 := (R u64 Z3264 64)
  have u101 := (R u117 (R u109 (R u103 Z1911 103) 109) 117)
  have good : Claims4 f s33988 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3783,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z982 4),(R (R Z5402 u63 63) u127 127),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1971 u101 101),Z6814,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨(R u53 Z2736 53),Z7296,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4189 u87 87),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1224,(R (R Z5701 u63 63) u127 127),Z1224,Z1224⟩,⟨Z2162,Z6927,Z2162,Z2162⟩,⟨(R u57 Z2929 57),Z7438,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4561 u106 106),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1419 u32 32),Z6151,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2359,Z7053,Z2359,Z2359⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7634,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z711 15),Z5133,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1724,Z6694,Z1724,Z1724⟩,⟨Z2560,Z7168,Z2560,Z2560⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3841,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1018,(R (R (R Z5472 u63 63) u106 106) u127 127),Z1018,Z1018⟩,⟨(R u103 (R Z2024 u101 101) 103),Z6853,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨(R u53 Z2761 53),Z7337,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z277,Z4285,Z277,Z277⟩,⟨(R u121 Z1279 121),Z5803,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2222,Z6950,Z2222,Z2222⟩,⟨(R u57 Z2950 57),Z7469,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z545 u79 79),Z4679,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1444,Z6238,Z1444,Z1444⟩,⟨(R u15 Z2408 15),Z7074,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3325,Z7675,Z3325,Z3325⟩⟩,⟨⟨Z758,(R (R Z5192 u63 63) u127 127),Z758,Z758⟩,⟨(R u103 Z1797 103),Z6735,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2610,Z7191,Z2610,Z2610⟩,Z3583⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3889,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1100 u30 30),(R Z5544 u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u103 Z2061 103),Z6888,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u53 Z2819 53),Z7379,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4365 u63 63) u127 127),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1334,(R (R Z5862 u63 63) u127 127),Z1334,Z1334⟩,⟨Z2244,Z6985,Z2244,Z2244⟩,⟨(R u57 Z3002 57),Z7499,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4726 u63 63) u127 127),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 (R u94 Z1528 94) 96),Z6358,(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨(R u64 Z2466 64),Z7103,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3382,Z7771,Z3382,Z3382⟩⟩,⟨⟨Z864,(R (R Z5271 u87 87) u106 106),Z864,Z864⟩,⟨(R u4 Z1838 4),Z6758,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2667,Z7224,Z2667,Z2667⟩,Z3645⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4149 u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1135,(R (R Z5585 u63 63) u127 127),Z1135,Z1135⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6908,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z2901,Z7408,Z2901,Z2901⟩⟩,⟨⟨(R u65 Z418 65),Z4413,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1379,Z6034,Z1379,Z1379⟩,⟨(R Z2289 u106 106),Z7031,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u64 Z3071 64),Z7569,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u14 Z657 14),Z5081,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u96 Z1640 96),Z6486,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2493,Z7140,Z2493,Z2493⟩,⟨Z3491,Z7815,Z3491,Z3491⟩⟩,⟨⟨Z916,Z5334,Z916,Z916⟩,⟨Z1939,Z6779,Z1939,Z1939⟩,⟨Z2706,Z7263,Z2706,Z2706⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3792,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z989 4),(R (R Z5414 u63 63) u127 127),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1975 u101 101),Z6825,(R Z1975 u101 101),(R Z1975 u101 101)⟩,⟨(R u117 Z2742 117),Z7301,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z225 u101 101),(R (R Z4214 u87 87) u106 106),(R Z225 u101 101),(R Z225 u101 101)⟩,⟨Z1235,(R (R (R Z5760 u63 63) u106 106) u127 127),Z1235,Z1235⟩,⟨Z2198,Z6932,Z2198,Z2198⟩,⟨(R u121 Z2934 121),Z7442,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4581 u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u96 Z1425 96),Z6170,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u14 Z2363 14),Z7059,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R u94 Z3203 94),Z7655,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨(R u15 Z715 15),(R Z5148 u106 106),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1744,Z6715,Z1744,Z1744⟩,⟨Z2583,Z7176,Z2583,Z2583⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3863,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1038 53),Z5495,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 (R Z2029 u101 101) 103),Z6870,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R u117 Z2781 117),Z7341,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z304 u39 39),Z4301,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1290,(R (R Z5813 u63 63) u127 127),Z1290,Z1290⟩,⟨Z2228,Z6962,Z2228,Z2228⟩,⟨(R u57 Z2954 57),Z7474,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4689 u63 63) u127 127),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1471 u30 30),Z6286,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u109 (R u103 Z2438 103) 109),Z7078,(R u109 (R u103 Z2438 103) 109),(R u109 (R u103 Z2438 103) 109)⟩,⟨Z3339,Z7685,Z3339,Z3339⟩⟩,⟨⟨(R u96 Z803 96),(R (R (R Z5207 u63 63) u87 87) u127 127),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u103 Z1808 103),Z6740,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2634,Z7196,Z2634,Z2634⟩,Z3589⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4122 u87 87),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u94 Z1107 94),(R (R (R Z5550 u63 63) u106 106) u127 127),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u103 Z2066 103),Z6893,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2859,Z7388,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z367 68),Z4374,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1347,(R (R Z5870 u63 63) u127 127),Z1347,Z1347⟩,⟨Z2253,Z7004,Z2253,Z2253⟩,⟨(R u57 Z3015 57),Z7518,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4730 u63 63) u127 127),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 (R u94 Z1541 94) 96),Z6382,(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨(R u64 Z2471 64),Z7113,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3422,Z7783,Z3422,Z3422⟩⟩,⟨⟨Z882,(R (R (R Z5302 u63 63) u87 87) u127 127),Z882,Z882⟩,⟨(R u68 Z1854 68),Z6764,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2679,Z7235,Z2679,Z2679⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4165,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1153,(R Z5668 u106 106),Z1153,Z1153⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6912,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z2908,Z7419,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z427 65),(R Z4473 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1386,Z6094,Z1386,Z1386⟩,⟨Z2293,Z7038,Z2293,Z2293⟩,⟨Z3087,Z7576,Z3087,Z3087⟩⟩,⟨⟨(R u14 Z665 14),Z5088,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R u96 Z1649 96),Z6518,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2502,Z7148,Z2502,Z2502⟩,⟨Z3500,Z7833,Z3500,Z3500⟩⟩,⟨⟨Z941,Z5356,Z941,Z941⟩,⟨Z1948,Z6784,Z1948,Z1948⟩,⟨Z2713,Z7275,Z2713,Z2713⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1004 68),Z5424,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u103 Z2010 103),Z6834,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2753,Z7305,Z2753,Z2753⟩⟩,⟨⟨(R u14 Z243 14),(R (R (R Z4250 u63 63) u87 87) u127 127),(R u14 Z243 14),(R u14 Z243 14)⟩,⟨(R u57 Z1248 57),(R Z5775 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2210,Z6937,Z2210,Z2210⟩,⟨(R u121 Z2942 121),Z7456,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z522,(R (R Z4617 u63 63) u127 127),Z522,Z522⟩,⟨Z1430,Z6186,Z1430,Z1430⟩,⟨(R u14 Z2367 14),Z7064,(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨(R u64 Z3276 64),Z7660,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u15 Z719 15),Z5162,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R Z1762 u106 106),Z6722,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2599,Z7181,Z2599,Z2599⟩,Z3569⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3874,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z5507 u63 63) u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2052 u39 39),Z6875,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 Z2785 117),Z7362,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4311 u63 63) u127 127),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1312,(R (R Z5842 u63 63) u127 127),Z1312,Z1312⟩,⟨Z2236,Z6973,Z2236,Z2236⟩,⟨(R u121 Z2974 121),Z7479,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4706 u63 63) u127 127),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u94 Z1475 94),Z6306,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2458,Z7087,Z2458,Z2458⟩,⟨Z3353,Z7702,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5221 u63 63) u87 87) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1825 4),Z6744,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2646,Z7200,Z2646,Z2646⟩,Z3595⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4128,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u94 Z1116 94),Z5566,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2072,Z6897,Z2072,Z2072⟩,⟨Z2878,Z7395,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z377 68),Z4398,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1364,Z5966,Z1364,Z1364⟩,⟨Z2268,Z7014,Z2268,Z2268⟩,⟨(R u121 Z3039 121),Z7535,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R Z5061 u87 87),(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨(R u15 Z1565 15),Z6414,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2476,Z7119,Z2476,Z2476⟩,⟨Z3455,Z7788,Z3455,Z3455⟩⟩,⟨⟨Z890,(R (R (R Z5312 u63 63) u87 87) u127 127),Z890,Z890⟩,⟨(R u68 Z1862 68),Z6768,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2697,Z7243,Z2697,Z2697⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4172,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1195,Z5677,Z1195,Z1195⟩,⟨Z2149,Z6917,Z2149,Z2149⟩,⟨(R u57 Z2916 57),Z7426,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z436,Z4491,Z436,Z436⟩,⟨Z1391,Z6114,Z1391,Z1391⟩,⟨(R u109 Z2328 109),Z7044,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3094,Z7586,Z3094,Z3094⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R (R Z5101 u63 63) u127 127),(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨(R u65 Z1689 65),Z6594,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2506 u128 128),Z7158,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3530,Z7840,Z3530,Z3530⟩⟩,⟨⟨Z967,(R Z5375 u106 106),Z967,Z967⟩,⟨Z1962,Z6788,Z1962,Z1962⟩,⟨Z2717,Z7283,Z2717,Z2717⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3835,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1012 68),Z5450,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u103 Z2020 103),Z6849,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u53 Z2757 53),Z7323,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z264,Z4257,Z264,Z264⟩,⟨(R u121 Z1271 121),(R (R (R Z5787 u63 63) u106 106) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2217,Z6942,Z2217,Z2217⟩,⟨Z2946,Z7461,Z2946,Z2946⟩⟩,⟨⟨(R Z540 u79 79),Z4665,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1435,Z6214,Z1435,Z1435⟩,⟨(R u109 Z2382 109),Z7069,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨(R u64 (R (R Z3288 u32 32) u63 63) 64),Z7670,(R u64 (R (R Z3288 u32 32) u63 63) 64),(R u64 (R (R Z3288 u32 32) u63 63) 64)⟩⟩,⟨⟨(R u15 Z723 15),(R (R Z5182 u63 63) u127 127),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R Z1787 u39 39),Z6729,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2606,Z7185,Z2606,Z2606⟩,Z3577⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3878,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1082,Z5526,Z1082,Z1082⟩,⟨(R u103 Z2057 103),Z6884,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2805,Z7366,Z2805,Z2805⟩⟩,⟨⟨(R u4 Z346 4),(R Z4332 u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u94 Z1320 94),(R (R Z5852 u63 63) u127 127),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2240,Z6978,Z2240,Z2240⟩,⟨(R u121 Z2981 121),Z7484,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4718 u63 63) u127 127),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1485,Z6334,Z1485,Z1485⟩,⟨(R u64 Z2462 64),Z7093,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3372,Z7724,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z849 65),(R Z5252 u87 87),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1833 4),Z6749,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2661,Z7212,Z2661,Z2661⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4134,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1121,Z5574,Z1121,Z1121⟩,⟨Z2083,Z6902,Z2083,Z2083⟩,⟨Z2892,Z7402,Z2892,Z2892⟩⟩,⟨⟨Z387,Z4406,Z387,Z387⟩,⟨Z1375,Z6009,Z1375,Z1375⟩,⟨Z2276,Z7023,Z2276,Z2276⟩,⟨(R u64 Z3058 64),Z7553,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z5073,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),Z6450,(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨Z2485,Z7126,Z2485,Z2485⟩,⟨Z3465,Z7808,Z3465,Z3465⟩⟩,⟨⟨Z911,(R (R Z5326 u63 63) u127 127),Z911,Z911⟩,⟨Z1929,Z6774,Z1929,Z1929⟩,⟨Z2701,Z7259,Z2701,Z2701⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4178,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1219 96),Z5694,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2158,Z6923,Z2158,Z2158⟩,⟨(R u57 Z2921 57),Z7430,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u14 Z453 14),(R (R Z4509 u63 63) u127 127),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1398,Z6134,Z1398,Z1398⟩,⟨(R (R u109 (R Z2345 u101 101) 109) u125 125),Z7048,(R (R u109 (R Z2345 u101 101) 109) u125 125),(R (R u109 (R Z2345 u101 101) 109) u125 125)⟩,⟨(R Z3101 u128 128),Z7601,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u15 Z707 15),Z5112,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1712,Z6646,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7163,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3538⟩,⟨⟨(R u4 Z973 4),(R (R (R Z5381 u63 63) u106 106) u127 127),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1966,Z6797,Z1966,Z1966⟩,⟨(R u53 Z2725 53),Z7290,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3784,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z984 4),Z5404,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1972 u101 101),Z6820,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R u117 Z2737 117),Z7298,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4192 u87 87),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1226 96),(R (R Z5704 u63 63) u127 127),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2189,Z6928,Z2189,Z2189⟩,⟨(R u121 Z2930 121),Z7439,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4565 u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1420 u32 32),Z6153,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2360,Z7055,Z2360,Z2360⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7639,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z712 15),Z5134,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1729,Z6702,Z1729,Z1729⟩,⟨Z2576,Z7170,Z2576,Z2576⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3854,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,Z5474,Z1023,Z1023⟩,⟨(R u103 (R Z2025 u101 101) 103),Z6854,(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨(R u53 Z2762 53),Z7338,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z279 u78 78),Z4289,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u121 Z1280 121),(R (R Z5806 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2223,Z6952,Z2223,Z2223⟩,⟨(R u57 Z2951 57),Z7470,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z546,Z4681,Z546,Z546⟩,⟨Z1447,Z6242,Z1447,Z1447⟩,⟨(R u109 Z2428 109),Z7075,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3331,Z7680,Z3331,Z3331⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),(R Z5193 u87 87),(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨(R u103 Z1802 103),Z6736,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2611,Z7193,Z2611,Z2611⟩,Z3585⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3890,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1101 u30 30),(R Z5545 u106 106),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u103 Z2062 103),Z6889,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 Z2833 117),Z7384,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4366 u63 63) u127 127),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1338,(R (R Z5865 u63 63) u127 127),Z1338,Z1338⟩,⟨Z2245,Z6988,Z2245,Z2245⟩,⟨(R u57 Z3003 57),Z7501,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4727 u63 63) u127 127),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 (R u94 Z1530 94) 96),Z6366,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u64 Z2468 64),Z7107,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3384,Z7772,Z3384,Z3384⟩⟩,⟨⟨Z871,(R (R (R (R Z5276 u63 63) u87 87) u106 106) u127 127),Z871,Z871⟩,⟨(R u68 Z1848 68),Z6759,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2668,Z7229,Z2668,Z2668⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4151 u106 106),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1137,(R (R Z5586 u63 63) u127 127),Z1137,Z1137⟩,⟨(R u121 Z2123 121),Z6909,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2904,Z7411,Z2904,Z2904⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4417 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1381,Z6038,Z1381,Z1381⟩,⟨(R Z2290 u106 106),Z7032,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3072,Z7573,Z3072,Z3072⟩⟩,⟨⟨(R u14 Z659 14),Z5084,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R u96 (R u94 Z1643 94) 96),Z6498,(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨Z2495,Z7141,Z2495,Z2495⟩,⟨Z3493,Z7823,Z3493,Z3493⟩⟩,⟨⟨Z917,Z5336,Z917,Z917⟩,⟨Z1942,Z6780,Z1942,Z1942⟩,⟨Z2707,Z7267,Z2707,Z2707⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3799,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z990 4),(R (R Z5416 u63 63) u127 127),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1976,Z6826,Z1976,Z1976⟩,⟨(R u117 Z2745 117),Z7302,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z228,(R Z4230 u87 87),Z228,Z228⟩,⟨(R u57 Z1239 57),(R Z5770 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2204,Z6933,Z2204,Z2204⟩,⟨(R u121 Z2936 121),Z7453,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z493,(R (R (R Z4585 u63 63) u106 106) u127 127),Z493,Z493⟩,⟨(R u96 Z1426 96),Z6174,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u14 Z2364 14),Z7061,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨(R u94 Z3204 94),Z7656,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨(R u15 Z716 15),(R Z5150 u106 106),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1750,Z6716,Z1750,Z1750⟩,⟨Z2585,Z7177,Z2585,Z2585⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1056 117),(R (R Z5498 u63 63) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2030,Z6871,Z2030,Z2030⟩,⟨(R u117 Z2782 117),Z7344,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z4305,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1302,(R (R Z5815 u63 63) u127 127),Z1302,Z1302⟩,⟨Z2230,Z6964,Z2230,Z2230⟩,⟨(R u57 Z2955 57),Z7475,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4690 u63 63) u127 127),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1472 u30 30),Z6294,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2454,Z7079,Z2454,Z2454⟩,⟨Z3341,Z7697,Z3341,Z3341⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z5212 u87 87) u106 106),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1815,Z6741,Z1815,Z1815⟩,⟨Z2635,Z7197,Z2635,Z2635⟩,Z3591⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4124 u87 87),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u94 Z1110 94),Z5552,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2067,Z6894,Z2067,Z2067⟩,⟨(R u64 Z2874 64),Z7389,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4381 u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1349,(R (R Z5871 u63 63) u127 127),Z1349,Z1349⟩,⟨Z2254,Z7005,Z2254,Z2254⟩,⟨(R u121 Z3027 121),Z7531,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4731 u63 63) u127 127),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u94 (R Z1551 u78 78) 94),Z6394,(R u94 (R Z1551 u78 78) 94),(R u94 (R Z1551 u78 78) 94)⟩,⟨Z2472,Z7114,Z2472,Z2472⟩,⟨Z3427,Z7784,Z3427,Z3427⟩⟩,⟨⟨Z885,(R (R (R Z5306 u63 63) u87 87) u127 127),Z885,Z885⟩,⟨(R u68 Z1857 68),Z6765,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2692,Z7236,Z2692,Z2692⟩,Z3677⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4166,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1155,(R Z5669 u106 106),Z1155,Z1155⟩,⟨Z2138,Z6913,Z2138,Z2138⟩,⟨(R Z2909 u128 128),Z7420,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4474 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1388,Z6101,Z1388,Z1388⟩,⟨(R Z2294 u106 106),Z7040,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3088,Z7579,Z3088,Z3088⟩⟩,⟨⟨(R u14 Z667 14),Z5090,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R (R u96 Z1657 96) u128 128),Z6526,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R Z2503 u128 128),Z7149,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3503,Z7834,Z3503,Z3503⟩⟩,⟨⟨Z958,Z5359,Z958,Z958⟩,⟨Z1949,Z6785,Z1949,Z1949⟩,⟨Z2714,Z7279,Z2714,Z2714⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1006 68),Z5425,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u103 Z2011 103),Z6835,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u53 Z2754 53),Z7311,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u14 Z248 14),(R (R (R Z4252 u63 63) u87 87) u127 127),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R u121 Z1265 121),(R (R (R Z5778 u63 63) u106 106) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2212,Z6938,Z2212,Z2212⟩,⟨(R u121 Z2943 121),Z7457,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z523,(R (R Z4618 u63 63) u127 127),Z523,Z523⟩,⟨(R u96 Z1431 96),Z6190,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u14 Z2368 14),Z7065,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨(R u64 Z3278 64),Z7663,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R u15 Z720 15),(R (R Z5164 u63 63) u127 127),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R Z1763 u106 106),Z6725,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2600,Z7182,Z2600,Z2600⟩,Z3570⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3875,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z5508 u63 63) u127 127),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2053 u39 39),Z6878,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 Z2786 117),Z7363,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4312 u63 63) u127 127),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1313 u30 30),(R (R Z5846 u63 63) u127 127),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2237,Z6974,Z2237,Z2237⟩,⟨(R u121 Z2976 121),Z7480,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4708 u63 63) u127 127),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u94 Z1476 94),Z6314,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2459,Z7090,Z2459,Z2459⟩,⟨Z3355,Z7703,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z840 65),(R Z5229 u87 87),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1827 4),Z6745,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2647,Z7202,Z2647,Z2647⟩,Z3596⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4130,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u94 Z1117 94),Z5570,(R u94 Z1117 94),(R u94 Z1117 94)⟩,⟨Z2073,Z6898,Z2073,Z2073⟩,⟨(R u64 Z2879 64),Z7398,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u68 Z378 68),Z4399,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1367,Z5970,Z1367,Z1367⟩,⟨Z2273,Z7017,Z2273,Z2273⟩,⟨(R u121 Z3040 121),Z7536,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u14 Z607 14),(R (R Z5063 u87 87) u106 106),(R u14 Z607 14),(R u14 Z607 14)⟩,⟨(R u15 Z1567 15),Z6418,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2481,Z7123,Z2481,Z2481⟩,⟨Z3456,Z7791,Z3456,Z3456⟩⟩,⟨⟨Z894,Z5313,Z894,Z894⟩,⟨(R u68 Z1863 68),Z6770,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2698,Z7244,Z2698,Z2698⟩,Z3707⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4174,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1203 u32 32),(R (R Z5679 u63 63) u127 127),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2151,Z6919,Z2151,Z2151⟩,⟨(R u57 Z2917 57),Z7427,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z440,Z4497,Z440,Z440⟩,⟨Z1392,Z6118,Z1392,Z1392⟩,⟨(R u109 Z2334 109),Z7045,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3098,Z7597,Z3098,Z3098⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z5103,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R u65 Z1694 65),Z6606,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2507,Z7159,Z2507,Z2507⟩,⟨Z3531,Z7843,Z3531,Z3531⟩⟩,⟨⟨(R Z968 u87 87),(R Z5376 u106 106),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1963,Z6789,Z1963,Z1963⟩,⟨Z2718,Z7284,Z2718,Z2718⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3837,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1013 68),Z5452,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u103 Z2021 103),Z6850,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2758 53),Z7328,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z270,Z4265,Z270,Z270⟩,⟨(R u121 Z1274 121),(R (R (R Z5788 u63 63) u106 106) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2219,Z6943,Z2219,Z2219⟩,⟨(R u57 Z2947 57),Z7462,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4670 u63 63) u127 127),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1436,Z6222,Z1436,Z1436⟩,⟨Z2388,Z7070,Z2388,Z2388⟩,⟨(R u64 (R Z3290 u32 32) 64),Z7671,(R u64 (R Z3290 u32 32) 64),(R u64 (R Z3290 u32 32) 64)⟩⟩,⟨⟨(R u15 Z724 15),(R (R Z5186 u63 63) u127 127),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1789,Z6732,Z1789,Z1789⟩,⟨Z2607,Z7186,Z2607,Z2607⟩,Z3579⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3879,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1088,Z5528,Z1088,Z1088⟩,⟨(R u103 Z2058 103),Z6885,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2806,Z7367,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z347 4),Z4344,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u94 Z1326 94),(R (R Z5856 u63 63) u127 127),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2241,Z6979,Z2241,Z2241⟩,⟨(R Z2998 u106 106),Z7486,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4719 u63 63) u127 127),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1487,Z6342,Z1487,Z1487⟩,⟨Z2463,Z7095,Z2463,Z2463⟩,⟨Z3373,Z7727,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z851 65),(R Z5254 u87 87),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1834 4),Z6751,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2663,Z7218,Z2663,Z2663⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4141,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u94 Z1122 94),(R (R Z5576 u63 63) u127 127),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨(R u57 Z2086 57),Z6904,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2895,Z7405,Z2895,Z2895⟩⟩,⟨⟨(R u1 Z389 1),Z4409,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1376,Z6010,Z1376,Z1376⟩,⟨Z2278,Z7024,Z2278,Z2278⟩,⟨(R u64 Z3059 64),Z7557,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u14 Z653 14),Z5074,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u96 (R u94 Z1633 94) 96),Z6462,(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨Z2487,Z7137,Z2487,Z2487⟩,⟨Z3467,Z7809,Z3467,Z3467⟩⟩,⟨⟨Z913,Z5328,Z913,Z913⟩,⟨Z1931,Z6775,Z1931,Z1931⟩,⟨Z2703,Z7260,Z2703,Z2703⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4181,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1221,Z5695,Z1221,Z1221⟩,⟨Z2159,Z6924,Z2159,Z2159⟩,⟨(R u57 Z2926 57),Z7431,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u14 Z459 14),(R (R Z4510 u63 63) u127 127),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R Z1415 u32 32),Z6146,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R u109 (R Z2346 u101 101) 109) u125 125),Z7049,(R (R u109 (R Z2346 u101 101) 109) u125 125),(R (R u109 (R Z2346 u101 101) 109) u125 125)⟩,⟨Z3102,Z7602,Z3102,Z3102⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z5114 u63 63) u127 127),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1713,Z6654,Z1713,Z1713⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7164,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3540⟩,⟨⟨(R u4 Z976 4),Z5387,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1968,Z6802,Z1968,Z1968⟩,⟨(R u53 Z2731 53),Z7293,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3786,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z986 4),(R (R Z5407 u63 63) u127 127),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1973 u101 101),Z6821,(R Z1973 u101 101),(R Z1973 u101 101)⟩,⟨(R u117 Z2738 117),Z7299,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4197 u87 87),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1228 96),(R (R Z5706 u63 63) u127 127),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2194,Z6929,Z2194,Z2194⟩,⟨(R u121 Z2932 121),Z7440,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4570 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u96 Z1421 96),Z6154,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u14 Z2361 14),Z7056,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨Z3158,Z7641,Z3158,Z3158⟩⟩,⟨⟨(R u15 Z713 15),Z5135,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1734,Z6713,Z1734,Z1734⟩,⟨Z2581,Z7173,Z2581,Z2581⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3860,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1027 53),(R (R Z5480 u63 63) u127 127),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u103 (R Z2026 u101 101) 103),Z6859,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨(R u53 Z2763 53),Z7339,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z280 u78 78),Z4296,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1282,Z5807,Z1282,Z1282⟩,⟨Z2224,Z6955,Z2224,Z2224⟩,⟨(R u57 Z2952 57),Z7471,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4683,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1469 u30 30),Z6246,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u109 (R u103 Z2429 103) 109),Z7076,(R u109 (R u103 Z2429 103) 109),(R u109 (R u103 Z2429 103) 109)⟩,⟨Z3333,Z7682,Z3333,Z3333⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),(R Z5194 u87 87),(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨(R u103 Z1803 103),Z6737,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2613,Z7194,Z2613,Z2613⟩,Z3586⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3892,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u94 Z1104 94),(R Z5547 u106 106),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u103 Z2064 103),Z6890,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7385,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4368 u63 63) u127 127),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1341,(R (R Z5867 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2247,Z6989,Z2247,Z2247⟩,⟨(R u57 Z3013 57),Z7508,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4728 u63 63) u127 127),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 (R u94 Z1537 94) 96),Z6370,(R u96 (R u94 Z1537 94) 96),(R u96 (R u94 Z1537 94) 96)⟩,⟨Z2469,Z7109,Z2469,Z2469⟩,⟨Z3385,Z7779,Z3385,Z3385⟩⟩,⟨⟨Z873,(R (R (R Z5284 u63 63) u87 87) u127 127),Z873,Z873⟩,⟨(R u68 Z1851 68),Z6760,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2671,Z7232,Z2671,Z2671⟩,Z3671⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4152 u106 106),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1146,(R Z5663 u106 106),Z1146,Z1146⟩,⟨(R u121 Z2125 121),Z6910,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2906 u128 128),Z7412,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4418 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1384,Z6042,Z1384,Z1384⟩,⟨(R Z2291 u106 106),Z7034,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3076,Z7574,Z3076,Z3076⟩⟩,⟨⟨(R u14 Z661 14),Z5085,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u96 (R u94 Z1644 94) 96),Z6510,(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨Z2498,Z7142,Z2498,Z2498⟩,⟨Z3495,Z7825,Z3495,Z3495⟩⟩,⟨⟨Z935,(R (R Z5339 u63 63) u127 127),Z935,Z935⟩,⟨Z1945,Z6781,Z1945,Z1945⟩,⟨Z2709,Z7269,Z2709,Z2709⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3803,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z999 68),(R (R Z5417 u63 63) u127 127),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 Z2008 103),Z6827,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2748 117),Z7303,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u14 Z237 14),(R Z4245 u87 87),(R u14 Z237 14),(R u14 Z237 14)⟩,⟨(R u57 Z1242 57),(R Z5772 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,Z6934,Z2207,Z2207⟩,⟨(R u121 Z2937 121),Z7454,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z512 15),(R (R (R Z4586 u63 63) u106 106) u127 127),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u96 Z1427 96),Z6178,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2365,Z7062,Z2365,Z2365⟩,⟨(R (R Z3205 u125 125) u128 128),Z7657,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z717 15),(R Z5154 u106 106),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R Z1760 u106 106),Z6718,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2597,Z7179,Z2597,Z2597⟩,Z3566⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3868,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1058 117),(R (R Z5502 u63 63) u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2044,Z6872,Z2044,Z2044⟩,⟨(R u117 Z2783 117),Z7349,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z334,(R (R Z4309 u63 63) u127 127),Z334,Z334⟩,⟨(R Z1310 u30 30),(R (R Z5816 u63 63) u127 127),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2233,Z6967,Z2233,Z2233⟩,⟨(R u57 Z2956 57),Z7476,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4692 u63 63) u127 127),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1473,Z6298,Z1473,Z1473⟩,⟨Z2456,Z7080,Z2456,Z2456⟩,⟨Z3351,Z7699,Z3351,Z3351⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z5215 u87 87),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1818,Z6742,Z1818,Z1818⟩,⟨Z2639,Z7198,Z2639,Z2639⟩,Z3593⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4125,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u94 Z1113 94),Z5556,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2070,Z6895,Z2070,Z2070⟩,⟨(R u64 Z2876 64),Z7392,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u68 Z372 68),Z4393,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1358,(R (R Z5872 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2264,Z7006,Z2264,Z2264⟩,⟨(R u121 Z3028 121),Z7533,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z595,(R (R Z4732 u63 63) u127 127),Z595,Z595⟩,⟨Z1553,Z6402,Z1553,Z1553⟩,⟨(R u64 Z2473 64),Z7115,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3451,Z7785,Z3451,Z3451⟩⟩,⟨⟨Z887,(R (R (R Z5309 u63 63) u87 87) u127 127),Z887,Z887⟩,⟨(R u68 Z1859 68),Z6766,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2693,Z7239,Z2693,Z2693⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4167,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1182,(R (R (R Z5671 u63 63) u106 106) u127 127),Z1182,Z1182⟩,⟨Z2145,Z6914,Z2145,Z2145⟩,⟨(R Z2910 u128 128),Z7423,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4485,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1389,Z6106,Z1389,Z1389⟩,⟨(R u109 Z2322 109),Z7041,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3092,Z7582,Z3092,Z3092⟩⟩,⟨⟨(R u14 Z670 14),Z5095,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1659,Z6578,Z1659,Z1659⟩,⟨(R Z2504 u128 128),Z7150,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3527,Z7835,Z3527,Z3527⟩⟩,⟨⟨(R Z964 u87 87),(R (R Z5362 u63 63) u127 127),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1950,Z6786,Z1950,Z1950⟩,⟨Z2715,Z7280,Z2715,Z2715⟩,Z3730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1008 68),(R (R Z5430 u63 63) u127 127),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u103 Z2012 103),Z6836,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2755 53),Z7316,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z251,Z4253,Z251,Z251⟩,⟨(R u121 Z1268 121),(R (R (R Z5782 u63 63) u106 106) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2213,Z6940,Z2213,Z2213⟩,⟨(R u121 Z2944 121),Z7458,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z529,(R (R Z4620 u63 63) u127 127),Z529,Z529⟩,⟨(R u96 Z1432 96),Z6198,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u109 Z2376 109),Z7066,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨(R u64 Z3281 64),Z7664,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨(R u15 Z721 15),Z5174,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R Z1764 u106 106),Z6727,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2601,Z7183,Z2601,Z2601⟩,Z3574⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3876,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1070 u87 87),(R Z5522 u106 106),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R Z2054 u39 39),Z6879,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u117 Z2787 117),Z7364,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4314,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u94 Z1315 94),(R (R Z5849 u63 63) u127 127),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2238,Z6975,Z2238,Z2238⟩,⟨(R u121 Z2977 121),Z7481,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4713,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u94 Z1479 94),Z6326,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u64 Z2460 64),Z7091,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3357,Z7719,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5234 u63 63) u87 87) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1828 4),Z6746,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2649,Z7206,Z2649,Z2649⟩,Z3613⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4132,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u94 Z1119 94),(R (R Z5571 u63 63) u127 127),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2076,Z6899,Z2076,Z2076⟩,⟨Z2882,Z7399,Z2882,Z2882⟩⟩,⟨⟨(R u68 Z379 68),Z4402,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1369,Z5974,Z1369,Z1369⟩,⟨Z2274,Z7018,Z2274,Z2274⟩,⟨(R u121 Z3041 121),Z7537,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u109 Z644 109),(R Z5070 u87 87),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u15 Z1570 15),Z6430,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2482,Z7124,Z2482,Z2482⟩,⟨Z3458,Z7797,Z3458,Z3458⟩⟩,⟨⟨Z897,(R Z5317 u106 106),Z897,Z897⟩,⟨(R u68 Z1864 68),Z6772,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2699,Z7245,Z2699,Z2699⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4175,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1207 u32 32),Z5691,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2154,Z6920,Z2154,Z2154⟩,⟨(R u57 Z2918 57),Z7428,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u14 Z446 14),Z4499,(R u14 Z446 14),(R u14 Z446 14)⟩,⟨Z1393,Z6122,Z1393,Z1393⟩,⟨(R (R u109 (R Z2342 u101 101) 109) u125 125),Z7046,(R (R u109 (R Z2342 u101 101) 109) u125 125),(R (R u109 (R Z2342 u101 101) 109) u125 125)⟩,⟨(R Z3099 u128 128),Z7599,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),Z5108,(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨(R u65 Z1700 65),Z6622,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7160,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3533,Z7846,Z3533,Z3533⟩⟩,⟨⟨(R Z969 u87 87),(R Z5378 u106 106),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1964,Z6790,Z1964,Z1964⟩,⟨(R u53 Z2722 53),Z7287,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3839,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1015 68),(R (R Z5453 u63 63) u127 127),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u103 Z2022 103),Z6851,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u53 Z2759 53),Z7330,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z275 u78 78),Z4268,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u121 Z1276 121),Z5798,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2220,Z6944,Z2220,Z2220⟩,⟨(R u57 Z2948 57),Z7464,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z543,(R (R Z4672 u63 63) u127 127),Z543,Z543⟩,⟨(R u96 Z1438 96),Z6226,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R (R Z2400 u78 78) u106 106),Z7071,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3317,Z7673,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z725 15),(R (R Z5189 u63 63) u127 127),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R Z1791 u39 39),Z6733,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2608,Z7189,Z2608,Z2608⟩,Z3581⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3881,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1098 u30 30),Z5529,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u103 Z2059 103),Z6886,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u53 Z2807 53),Z7368,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4346,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u94 Z1327 94),(R (R Z5859 u63 63) u127 127),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2242,Z6980,Z2242,Z2242⟩,⟨Z2999,Z7490,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4720 u63 63) u127 127),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1499 u125 125),Z6350,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u64 Z2464 64),Z7096,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3375,Z7730,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5257 u63 63) u87 87) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1836 4),Z6753,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2665,Z7221,Z2665,Z2665⟩,Z3642⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4143,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1125,(R (R Z5580 u63 63) u127 127),Z1125,Z1125⟩,⟨(R u57 Z2091 57),Z6905,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2897,Z7406,Z2897,Z2897⟩⟩,⟨⟨(R u1 Z392 1),Z4410,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1377,Z6014,Z1377,Z1377⟩,⟨Z2285,Z7025,Z2285,Z2285⟩,⟨(R u64 Z3069 64),Z7564,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u14 Z654 14),Z5076,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u96 (R u94 Z1634 94) 96),Z6474,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2489,Z7138,Z2489,Z2489⟩,⟨Z3488,Z7810,Z3488,Z3488⟩⟩,⟨⟨Z914,(R Z5330 u106 106),Z914,Z914⟩,⟨Z1935,Z6776,Z1935,Z1935⟩,⟨Z2704,Z7261,Z2704,Z2704⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4185 u63 63) u127 127),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 Z1222 96),(R (R Z5697 u63 63) u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2160,Z6925,Z2160,Z2160⟩,⟨(R u57 Z2927 57),Z7432,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z464,(R (R Z4512 u63 63) u127 127),Z464,Z464⟩,⟨(R Z1417 u32 32),Z6149,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R (R u109 (R Z2347 u101 101) 109) u125 125),Z7050,(R (R u109 (R Z2347 u101 101) 109) u125 125),(R (R u109 (R Z2347 u101 101) 109) u125 125)⟩,⟨(R Z3103 u128 128),Z7603,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u15 Z709 15),(R Z5128 u106 106),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1715,Z6666,Z1715,Z1715⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7165,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3543⟩,⟨⟨(R u4 Z978 4),(R (R Z5389 u63 63) u127 127),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1969,Z6806,Z1969,Z1969⟩,⟨(R u53 Z2732 53),Z7294,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3789,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z987 4),(R (R Z5411 u63 63) u127 127),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1974 u101 101),Z6823,(R Z1974 u101 101),(R Z1974 u101 101)⟩,⟨(R u117 Z2741 117),Z7300,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4198 u87 87),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1231 u87 87),(R (R Z5707 u63 63) u127 127),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2196,Z6930,Z2196,Z2196⟩,⟨(R u121 Z2933 121),Z7441,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4573 u106 106),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1424,Z6162,Z1424,Z1424⟩,⟨Z2362,Z7057,Z2362,Z2362⟩,⟨(R Z3183 u30 30),Z7654,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u15 Z714 15),(R (R Z5137 u63 63) u127 127),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1735,Z6714,Z1735,Z1735⟩,⟨Z2582,Z7175,Z2582,Z2582⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1032 53),(R (R Z5493 u63 63) u127 127),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u103 (R Z2027 u101 101) 103),Z6865,(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨(R u117 Z2780 117),Z7340,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z281,Z4297,Z281,Z281⟩,⟨Z1288,(R (R Z5810 u63 63) u127 127),Z1288,Z1288⟩,⟨Z2225,Z6956,Z2225,Z2225⟩,⟨(R u57 Z2953 57),Z7472,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4685,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1470 u30 30),Z6250,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u103 Z2432 103),Z7077,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3337,Z7683,Z3337,Z3337⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R Z5196 u87 87),(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨Z1805,Z6739,Z1805,Z1805⟩,⟨Z2623,Z7195,Z2623,Z2623⟩,Z3587⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4121 u87 87),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1105,(R Z5548 u106 106),Z1105,Z1105⟩,⟨(R u103 Z2065 103),Z6892,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7386,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4373,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1346,(R (R Z5868 u63 63) u127 127),Z1346,Z1346⟩,⟨Z2248,Z7003,Z2248,Z2248⟩,⟨(R u57 Z3014 57),Z7513,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4729 u63 63) u127 127),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 (R u94 Z1539 94) 96),Z6378,(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨(R u64 Z2470 64),Z7112,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3413,Z7782,Z3413,Z3413⟩⟩,⟨⟨Z879,(R (R (R Z5297 u63 63) u87 87) u127 127),Z879,Z879⟩,⟨(R u68 Z1853 68),Z6761,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2677,Z7234,Z2677,Z2677⟩,Z3674⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4161,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1151,(R Z5665 u106 106),Z1151,Z1151⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6911,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R Z2907 u128 128),Z7414,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4420 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1385,Z6046,Z1385,Z1385⟩,⟨(R Z2292 u106 106),Z7037,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3086,Z7575,Z3086,Z3086⟩⟩,⟨⟨(R u14 Z663 14),(R (R Z5087 u63 63) u127 127),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u96 (R u94 Z1646 94) 96),Z6514,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R Z2501 u128 128),Z7143,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3498,Z7830,Z3498,Z3498⟩⟩,⟨⟨Z938,(R Z5353 u106 106),Z938,Z938⟩,⟨Z1946,Z6782,Z1946,Z1946⟩,⟨Z2710,Z7274,Z2710,Z2710⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3806,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1002 68),Z5419,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 Z2009 103),Z6830,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R (R u117 (R Z2752 u101 101) 117) u125 125),Z7304,(R (R u117 (R Z2752 u101 101) 117) u125 125),(R (R u117 (R Z2752 u101 101) 117) u125 125)⟩⟩,⟨⟨(R u14 Z242 14),(R (R (R Z4249 u63 63) u87 87) u127 127),(R u14 Z242 14),(R u14 Z242 14)⟩,⟨(R u57 Z1245 57),(R (R (R Z5773 u63 63) u106 106) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2208,Z6935,Z2208,Z2208⟩,⟨(R u121 Z2938 121),Z7455,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z517,(R (R (R Z4588 u63 63) u106 106) u127 127),Z517,Z517⟩,⟨Z1429,Z6182,Z1429,Z1429⟩,⟨(R u14 Z2366 14),Z7063,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨(R u64 Z3275 64),Z7658,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R u15 Z718 15),(R (R (R Z5156 u63 63) u106 106) u127 127),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1761,Z6719,Z1761,Z1761⟩,⟨Z2598,Z7180,Z2598,Z2598⟩,Z3568⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3873,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1059 117),(R (R Z5505 u63 63) u127 127),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z2051 u39 39),Z6874,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u117 Z2784 117),Z7350,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4310 u63 63) u127 127),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1311 u30 30),Z5841,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2234,Z6968,Z2234,Z2234⟩,⟨(R u121 Z2973 121),Z7477,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4705 u63 63) u127 127),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u94 Z1474 94),Z6302,(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R u64 Z2457 64),Z7086,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3352,Z7701,Z3352,Z3352⟩⟩,⟨⟨Z811,(R Z5220 u87 87),Z811,Z811⟩,⟨(R u4 Z1822 4),Z6743,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2645,Z7199,Z2645,Z2645⟩,Z3594⟩⟩,⟨⟨⟨(R u4 Z151 4),Z4127,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1114,(R (R Z5558 u63 63) u127 127),Z1114,Z1114⟩,⟨Z2071,Z6896,Z2071,Z2071⟩,⟨(R u64 Z2877 64),Z7393,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u68 Z373 68),Z4397,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1363,Z5958,Z1363,Z1363⟩,⟨Z2267,Z7009,Z2267,Z2267⟩,⟨(R u121 Z3029 121),Z7534,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z599,(R Z5059 u87 87),Z599,Z599⟩,⟨Z1564,Z6406,Z1564,Z1564⟩,⟨(R u64 Z2474 64),Z7116,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3454,Z7787,Z3454,Z3454⟩⟩,⟨⟨Z888,(R (R (R Z5311 u63 63) u87 87) u127 127),Z888,Z888⟩,⟨(R u68 Z1860 68),Z6767,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2694,Z7242,Z2694,Z2694⟩,Z3692⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4170,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1186,Z5676,Z1186,Z1186⟩,⟨Z2147,Z6915,Z2147,Z2147⟩,⟨(R Z2911 u128 128),Z7425,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4489,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1390,Z6110,Z1390,Z1390⟩,⟨(R u109 Z2325 109),Z7042,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3093,Z7584,Z3093,Z3093⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),Z5098,(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨(R u1 Z1663 1),Z6582,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2505 u128 128),Z7154,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3528,Z7838,Z3528,Z3528⟩⟩,⟨⟨(R Z966 u87 87),(R Z5373 u106 106),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1961,Z6787,Z1961,Z1961⟩,⟨Z2716,Z7281,Z2716,Z2716⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3833,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1010 68),(R Z5444 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u103 Z2013 103),Z6848,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2756 53),Z7321,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z257,Z4256,Z257,Z257⟩,⟨(R u121 Z1270 121),(R (R (R Z5785 u63 63) u106 106) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2216,Z6941,Z2216,Z2216⟩,⟨(R (R u121 Z2945 121) u125 125),Z7459,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨Z535,Z4649,Z535,Z535⟩,⟨(R u96 Z1433 96),Z6210,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u109 Z2377 109),Z7068,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨(R u64 (R (R Z3287 u32 32) u63 63) 64),Z7665,(R u64 (R (R Z3287 u32 32) u63 63) 64),(R u64 (R (R Z3287 u32 32) u63 63) 64)⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z5177 u63 63) u127 127),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1765,Z6728,Z1765,Z1765⟩,⟨Z2602,Z7184,Z2602,Z2602⟩,Z3575⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3877,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1076,Z5525,Z1076,Z1076⟩,⟨(R Z2055 u39 39),Z6881,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 Z2789 117),Z7365,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4330 u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u94 Z1319 94),(R (R Z5851 u63 63) u127 127),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2239,Z6976,Z2239,Z2239⟩,⟨(R u121 Z2979 121),Z7483,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4717 u63 63) u127 127),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u94 Z1481 94),Z6330,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2461,Z7092,Z2461,Z2461⟩,⟨Z3359,Z7723,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5248 u87 87) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1831 4),Z6748,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2660,Z7211,Z2660,Z2660⟩,Z3620⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4133,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u94 Z1120 94),Z5573,(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨Z2082,Z6901,Z2082,Z2082⟩,⟨Z2891,Z7400,Z2891,Z2891⟩⟩,⟨⟨Z384,Z4405,Z384,Z384⟩,⟨Z1370,Z5998,Z1370,Z1370⟩,⟨Z2275,Z7020,Z2275,Z2275⟩,⟨Z3052,Z7542,Z3052,Z3052⟩⟩,⟨⟨(R u109 Z645 109),(R (R (R Z5072 u63 63) u87 87) u127 127),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u96 Z1580 96),Z6442,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2484,Z7125,Z2484,Z2484⟩,⟨Z3462,Z7804,Z3462,Z3462⟩⟩,⟨⟨Z908,Z5325,Z908,Z908⟩,⟨Z1924,Z6773,Z1924,Z1924⟩,⟨Z2700,Z7258,Z2700,Z2700⟩,Z3712⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4177,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1208 u32 32),(R (R Z5692 u63 63) u127 127),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2157,Z6921,Z2157,Z2157⟩,⟨(R u57 Z2920 57),Z7429,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u14 Z452 14),Z4505,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1394,Z6126,Z1394,Z1394⟩,⟨(R (R u109 Z2344 109) u125 125),Z7047,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨(R Z3100 u128 128),Z7600,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u15 Z706 15),Z5111,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1706 u101 101),Z6630,(R Z1706 u101 101),(R Z1706 u101 101)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7161,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3534⟩,⟨⟨Z970,(R Z5379 u106 106),Z970,Z970⟩,⟨Z1965,Z6791,Z1965,Z1965⟩,⟨(R u53 Z2724 53),Z7288,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3840,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1016 68),(R Z5469 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u103 Z2023 103),Z6852,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u53 Z2760 53),Z7334,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4273 u106 106),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u121 Z1277 121),(R (R Z5801 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2221,Z6946,Z2221,Z2221⟩,⟨(R u57 Z2949 57),Z7466,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z544 u79 79),Z4674,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u96 Z1439 96),Z6234,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2401,Z7073,Z2401,Z2401⟩,⟨Z3321,Z7674,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5191 u63 63) u127 127),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u103 Z1796 103),Z6734,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2609,Z7190,Z2609,Z2609⟩,Z3582⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3887,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1099,(R (R Z5531 u63 63) u127 127),Z1099,Z1099⟩,⟨(R u103 Z2060 103),Z6887,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u53 Z2810 53),Z7373,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4364,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u94 Z1331 94),(R (R Z5861 u63 63) u127 127),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2243,Z6983,Z2243,Z2243⟩,⟨(R u57 Z3001 57),Z7492,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4725 u63 63) u127 127),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 (R u94 Z1527 94) 96),Z6354,(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨Z2465,Z7098,Z2465,Z2465⟩,⟨Z3380,Z7770,Z3380,Z3380⟩⟩,⟨⟨Z859,(R (R Z5270 u87 87) u106 106),Z859,Z859⟩,⟨(R u4 Z1837 4),Z6755,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2666,Z7223,Z2666,Z2666⟩,Z3644⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4144,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1134,(R (R Z5583 u63 63) u127 127),Z1134,Z1134⟩,⟨(R u57 Z2093 57),Z6906,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2898,Z7407,Z2898,Z2898⟩⟩,⟨⟨(R u65 Z415 65),Z4411,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1378,Z6022,Z1378,Z1378⟩,⟨Z2287,Z7028,Z2287,Z2287⟩,⟨(R u64 Z3070 64),Z7567,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u14 Z656 14),(R Z5078 u106 106),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R u96 (R u94 Z1635 94) 96),Z6478,(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2491,Z7139,Z2491,Z2491⟩,⟨Z3489,Z7813,Z3489,Z3489⟩⟩,⟨⟨Z915,Z5333,Z915,Z915⟩,⟨Z1937,Z6777,Z1937,Z1937⟩,⟨Z2705,Z7262,Z2705,Z2705⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4186 u63 63) u127 127),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1223 96),Z5698,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2161,Z6926,Z2161,Z2161⟩,⟨(R u57 Z2928 57),Z7435,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z469,(R Z4556 u106 106),Z469,Z469⟩,⟨Z1418,Z6150,Z1418,Z1418⟩,⟨Z2348,Z7051,Z2348,Z2348⟩,⟨(R Z3104 u128 128),Z7619,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u15 Z710 15),Z5129,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1718,Z6682,Z1718,Z1718⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7167,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3545⟩,⟨⟨(R u4 Z980 4),Z5401,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1970,Z6809,Z1970,Z1970⟩,⟨(R u53 Z2735 53),Z7295,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3782⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33988 ok33988)
