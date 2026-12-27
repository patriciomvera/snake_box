import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s30291 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3473751) (lf 155653) (lf 155653)) (node (lf 8560118009301034123428) (lf 9150548933142830039098) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15906480325) (lf 101161714024504) (lf 15906480325) (lf 15906480325)) (node (lf 7584194661) (lf 792716001816215574) (lf 7584194661) (lf 7584194661))) (node (node (lf 1646745) (lf 3539327) (lf 1646745) (lf 1646745)) (node (lf 8781505959783715618958) (lf 9150666042126304673878) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 990910679371776148) (lf 6493893502061884063756) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 2023635) (lf 747685503100567584) (lf 2023635) (lf 2023635))) (node (node (lf 1220629) (lf 1080983766262743130) (lf 1220629) (lf 1220629)) (node (lf 1405189058262794264) (lf 1022425976460066828) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 9224371956382669815962) (lf 7010456380421731205134) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2089211) (lf 1153025969217847332) (lf 2089211) (lf 2089211))) (node (node (lf 1812127759) (lf 981879283478380588) (lf 1812127759) (lf 1812127759)) (node (lf 11953940561512599404548) (lf 1022425977399590938) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 131407277777063) (lf 6789122476433113088020) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293461) (lf 122058541875260) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (node (lf 6862972516324592599178) (lf 1116994970223149114) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040845511) (lf 118753900298300) (lf 16040845511) (lf 16040845511)) (node (lf 8523735143) (lf 7969849206241004863510) (lf 8523735143) (lf 8523735143))) (node (node (lf 7453250302387237781643) (lf 963865986695086126) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879686289) (lf 1144052858447970394) (lf 11879686289) (lf 11879686289)) (node (lf 119311441649815) (lf 720652910220017676) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023543) (lf 990879885126238240) (lf 2023543) (lf 2023543))) (node (node (lf 5972893717) (lf 126452897726564) (lf 5972893717) (lf 5972893717)) (node (lf 105015911211163) (lf 124804099702798) (lf 105015911211163) (lf 105015911211163)) (node (lf 16980353229) (lf 1153011674090078222) (lf 16980353229) (lf 16980353229)) (node (lf 141304358887647) (lf 122056931246118) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 11476967587) (lf 9150620983040286703660) (lf 11476967587) (lf 11476967587)) (node (lf 14430036163) (lf 1022424878290599968) (lf 14430036163) (lf 14430036163)) (node (lf 62129454227529) (lf 999895884231999508) (lf 62129454227529) (lf 62129454227529)) (node (lf 3260711) (lf 999907981678657598) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1105927) (lf 3309929) (lf 1105927) (lf 1105927)) (node (lf 792728653582860428) (lf 1135024767532449868) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16175079625) (lf 1044959920871243838) (lf 16175079625) (lf 16175079625)) (node (lf 1657386792662171696) (lf 1153049058022850582) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 11745239183) (lf 102263507681338) (lf 11745239183) (lf 11745239183)) (node (lf 4094058517) (lf 138553900974180) (lf 4094058517) (lf 4094058517)) (node (lf 66526963769431) (lf 1153018271025725452) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023639) (lf 8560262115688654241824) (lf 2023639) (lf 2023639))) (node (node (lf 3959644179) (lf 1144046255673950320) (lf 3959644179) (lf 3959644179)) (node (lf 1564847) (lf 1022418280415428628) (lf 1564847) (lf 1564847)) (node (lf 1585320401323098144) (lf 972855590743670798) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 17249018081) (lf 990888681219260464) (lf 17249018081) (lf 17249018081))) (node (node (lf 88859811084653856798556166) (lf 1135009372356165678) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646789) (lf 1022424878559035428) (lf 1646789) (lf 1646789)) (node (lf 1117024664621465768) (lf 1153029266679037972) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3309881) (lf 1153049061109858372) (lf 3309881) (lf 3309881)))) (node (node (node (lf 598041) (lf 3252619) (lf 598041) (lf 598041)) (node (lf 91277957943849737030778894) (lf 1135033563625603148) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14698569875) (lf 122060287008856) (lf 14698569875) (lf 14698569875)) (node (lf 958547) (lf 1044919782925107226) (lf 958547) (lf 958547))) (node (node (lf 1187981) (lf 1117004865827602437) (lf 1187981) (lf 1187981)) (node (lf 12819259559) (lf 1144052859924365424) (lf 12819259559) (lf 12819259559)) (node (lf 15101272217) (lf 1153002877996924942) (lf 15101272217) (lf 15101272217)) (node (lf 136905641107641) (lf 8560081973902582349860) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10805747853) (lf 8043618180232095678508) (lf 10805747853) (lf 10805747853)) (node (lf 17248428193) (lf 82470016352278) (lf 17248428193) (lf 17248428193)) (node (lf 827491) (lf 1153040261392826382) (lf 827491) (lf 827491)) (node (lf 3293449) (lf 122058139205688) (lf 3293449) (lf 3293449))) (node (node (lf 3288670245) (lf 9150666020136072118318) (lf 3288670245) (lf 3288670245)) (node (lf 1663115) (lf 138003608813606) (lf 1663115) (lf 1663115)) (node (lf 1958125) (lf 6493974572352735019030) (lf 1958125) (lf 1958125)) (node (lf 3260741) (lf 140753059430504) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 155659) (lf 3227993) (lf 155659) (lf 155659)) (node (lf 3959808043) (lf 8486484160886587736122) (lf 3959808043) (lf 3959808043)) (node (lf 15906480269) (lf 1022425979412856888) (lf 15906480269) (lf 15906480269)) (node (lf 7315693613) (lf 1153018271696814102) (lf 7315693613) (lf 7315693613))) (node (node (lf 1006739467) (lf 963864884028997637) (lf 1006739467) (lf 1006739467)) (node (lf 62125695688721) (lf 9150593986731289870426) (lf 62125695688721) (lf 62125695688721)) (node (lf 1098999269854576788) (lf 1152999579327774732) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2056371) (lf 7969786161343779700768) (lf 2056371) (lf 2056371))) (node (node (lf 1237015) (lf 138553095921754) (lf 1237015) (lf 1237015)) (node (lf 16711622825) (lf 1044959917515800588) (lf 16711622825) (lf 16711622825)) (node (lf 191321265094732) (lf 6493974567954688507918) (lf 191321265094732) (lf 191321265094732)) (node (lf 1153060609606975724) (lf 999917875538624548) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1288063580436119574) (lf 9371927868729675431980) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 13758963909) (lf 124809469181978) (lf 13758963909) (lf 13758963909)) (node (lf 9076870068535266394310) (lf 6493992585651732906004) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227927) (lf 140750642249788) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335443) (lf 3473761) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 9150620990736868098106) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071978770662473870) (lf 15235530812) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1974511) (lf 1153025968278323222) (lf 1974511) (lf 1974511))) (node (node (lf 9887797121270128132100) (lf 981880385338818606) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16174686353) (lf 138553498304608) (lf 16174686353) (lf 16174686353)) (node (lf 118211661586583) (lf 1153009474932572172) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800679) (lf 7305766425083811184672) (lf 8523800679) (lf 8523800679))) (node (node (lf 10268893333) (lf 16912523364) (lf 10268893333) (lf 10268893333)) (node (lf 1126004372998013082) (lf 1022438071222370318) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123710025195735) (lf 7010555459613533536270) (lf 123710025195735) (lf 123710025195735)) (node (lf 9445881521099733975230) (lf 1153040263003439142) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8338730055520019054755) (lf 1135039059036340268) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466154191170060422) (lf 124809469231136) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642281) (lf 8117396136133673811988) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457325) (lf 8560262132181328658494) (lf 3457325) (lf 3457325)))) (node (node (node (lf 581639) (lf 3457387) (lf 581639) (lf 581639)) (node (lf 1062944631225090188) (lf 1008918473428697164) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6107619411) (lf 1022438074846249028) (lf 6107619411) (lf 6107619411)) (node (lf 17248952559) (lf 1153009475872096282) (lf 17248952559) (lf 17248952559))) (node (node (lf 1140973581) (lf 138550948438074) (lf 1140973581) (lf 1140973581)) (node (lf 3825508373) (lf 1144046255204073572) (lf 3825508373) (lf 3825508373)) (node (lf 12691900407449987498056) (lf 972854491232043020) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 13872496543863466164280) (lf 1153042461624074272) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12550627475) (lf 138555109081095) (lf 12550627475) (lf 12550627475)) (node (lf 17114325179) (lf 1022424877485293588) (lf 17114325179) (lf 17114325179)) (node (lf 15101321437) (lf 140747018305550) (lf 15101321437) (lf 15101321437)) (node (lf 3195139) (lf 999903582692556848) (lf 3195139) (lf 3195139))) (node (node (lf 11745435815) (lf 8855401021365870575662) (lf 11745435815) (lf 11745435815)) (node (lf 1908937) (lf 124809469263908) (lf 1908937) (lf 1908937)) (node (lf 1117024664621220008) (lf 1153042460818767892) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3473723) (lf 1153042464174211142) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1187975) (lf 3449251) (lf 1187975) (lf 1187975)) (node (lf 131403519221927) (lf 1135043459230400588) (lf 131403519221927) (lf 131403519221927)) (node (lf 14161584277) (lf 140754334449752) (lf 14161584277) (lf 14161584277)) (node (lf 974899) (lf 1153025968546758682) (lf 974899) (lf 974899))) (node (node (lf 1204243) (lf 138552156397644) (lf 1204243) (lf 1204243)) (node (lf 16577454247) (lf 1022398488668962828) (lf 16577454247) (lf 16577454247)) (node (lf 1794139) (lf 6493929531958414721038) (lf 1794139) (lf 1794139)) (node (lf 136904835801273) (lf 8117396144929766834212) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 87971266199692) (lf 8855274919476792344620) (lf 87971266199692) (lf 87971266199692)) (node (lf 140750240481440) (lf 1022425977131155478) (lf 140750240481440) (lf 140750240481440)) (node (lf 1892579) (lf 1044957168870948878) (lf 1892579) (lf 1892579)) (node (lf 3244301) (lf 1153025970560024632) (lf 3244301) (lf 3244301))) (node (node (lf 7046832169) (lf 9372062977818008420398) (lf 7046832169) (lf 7046832169)) (node (lf 51132458688581) (lf 1022418282294476848) (lf 51132458688581) (lf 51132458688581)) (node (lf 1941675) (lf 7305631311597431685142) (lf 1941675) (lf 1941675)) (lf 3211591)))) (node (node (node (node (lf 548899) (lf 3359067) (lf 548899) (lf 548899)) (node (lf 11611234467) (lf 1008908577824047162) (lf 11611234467) (lf 11611234467)) (node (lf 1827015) (lf 1044959920468590648) (lf 1827015) (lf 1827015)) (node (lf 16175177901) (lf 8117396137233185439766) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403029131) (lf 1080958477495304236) (lf 10403029131) (lf 10403029131)) (node (lf 11216124826914660876304) (lf 1144034160576069722) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12618104419557713788998) (lf 999880490532110348) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 9224480056518695862450) (lf 828750296393383968) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 963853893275631750) (lf 123154228609120) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638710399003) (lf 1022399588314824718) (lf 34638710399003) (lf 34638710399003)) (node (lf 16980353243) (lf 7969714093854136991758) (lf 16980353243) (lf 16980353243)) (node (lf 2089087) (lf 140752387866660) (lf 2089087) (lf 2089087))) (node (node (lf 6509830169) (lf 1135030262943186988) (lf 6509830169) (lf 6509830169)) (node (lf 12027736542807803314182) (lf 140754333941786) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1908841) (lf 7969732111551181389844) (lf 1908841) (lf 1908841)) (node (lf 3211553) (lf 140751984590908) (lf 3211553) (lf 3211553)))) (node (node (node (lf 106501) (lf 3391845) (lf 106501) (lf 106501)) (node (lf 90673421238057828838834188) (lf 1135039059975864378) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1679505) (lf 17180680252) (lf 1679505) (lf 1679505)) (node (lf 16040911023) (lf 8117540252421261557782) (lf 16040911023) (lf 16040911023))) (node (node (lf 13758472331) (lf 1116988374025961518) (lf 13758472331) (lf 13758472331)) (node (lf 3959840803) (lf 1135033564967780448) (lf 3959840803) (lf 3959840803)) (node (lf 135804116066455) (lf 7969732107153134878732) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130791) (lf 8560145022098342395936) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805780629) (lf 138553901244518) (lf 10805780629) (lf 10805780629)) (node (lf 1564735) (lf 140752723230734) (lf 1564735) (lf 1564735)) (node (lf 14967070935) (lf 1153018271159943182) (lf 14967070935) (lf 14967070935)) (node (lf 17249067257) (lf 828759092486406192) (lf 17249067257) (lf 17249067257))) (node (node (lf 88255274378863047984037892) (lf 1144052855360962604) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047028807) (lf 140754333990944) (lf 7047028807) (lf 7047028807)) (node (lf 136905372803303) (lf 855765297222090772) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260721) (lf 1044957172092174398) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1630343) (lf 3408241) (lf 1630343) (lf 1630343)) (node (lf 26941189349391) (lf 9371954907919625748556) (lf 26941189349391) (lf 26941189349391)) (node (lf 1761491) (lf 1022435875957178438) (lf 1761491) (lf 1761491)) (node (lf 141303419347121) (lf 792718200839471130) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 3288473613) (lf 963882479369502796) (lf 3288473613) (lf 3288473613)) (node (lf 12819308723) (lf 9150666050922397696102) (lf 12819308723) (lf 12819308723)) (node (lf 12691900407449987383320) (lf 1153025967607234572) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 141303956299961) (lf 747687702123823140) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 14698373275) (lf 139654889250942) (lf 14698373275) (lf 14698373275)) (node (lf 12819308705) (lf 1044959918052671508) (lf 12819308705) (lf 12819308705)) (node (lf 123710025179297) (lf 1153025967741452302) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326211) (lf 999917876343930928) (lf 3326211) (lf 3326211))) (node (node (lf 15503515811) (lf 8855446057362144362542) (lf 15503515811) (lf 15503515811)) (node (lf 6107537483) (lf 1022413883576811558) (lf 6107537483) (lf 6107537483)) (node (lf 909411) (lf 6789095455934860443670) (lf 909411) (lf 909411)) (node (lf 3277117) (lf 999920078051573848) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1187973) (lf 3219847) (lf 1187973) (lf 1187973)) (node (lf 105015105904783) (lf 1008923970986836054) (lf 105015105904783) (lf 105015105904783)) (node (lf 16443449541) (lf 140752723869788) (lf 16443449541) (lf 16443449541)) (node (lf 111830139851395718072385586) (lf 1153042461221421082) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10134659219) (lf 117656670470230) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974287270054) (lf 1022407284762116108) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 12765696388194831515674) (lf 7305586271203111387150) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 9187586568371679461560) (lf 882795691481989156) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 120956615032972) (lf 8265060173910305767468) (lf 120956615032972) (lf 120956615032972)) (node (lf 13356277955) (lf 138003608682518) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280644) (lf 6789077440436839301140) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162383) (lf 8117540271112959230008) (lf 3162383) (lf 3162383))) (node (node (lf 12416524455) (lf 918836585276473402) (lf 12416524455) (lf 12416524455)) (node (lf 59929625468941) (lf 1022421580829409328) (lf 59929625468941) (lf 59929625468941)) (node (lf 1958059) (lf 8560009908611962896406) (lf 1958059) (lf 1958059)) (lf 3342663)))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 1335429) (lf 1335429)) (node (lf 12550791339) (lf 1135030263882711098) (lf 12550791339) (lf 12550791339)) (node (lf 1958031) (lf 107758783856700) (lf 1958031) (lf 1958031)) (node (lf 1957999) (lf 972859988790181910) (lf 1957999) (lf 1957999))) (node (node (lf 11476787339) (lf 138550008913964) (lf 11476787339) (lf 11476787339)) (node (lf 11879702673) (lf 1135039062123348058) (lf 11879702673) (lf 11879702673)) (node (lf 119311441748119) (lf 999881590043754508) (lf 119311441748119) (lf 119311441748119)) (node (lf 958565) (lf 999900283083882528) (lf 958565) (lf 958565))) (node (node (lf 3825410071) (lf 1117015861816655968) (lf 3825410071) (lf 3825410071)) (node (lf 94905178124558541550600218) (lf 1022408384407977998) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980386013) (lf 1153009475066789902) (lf 16980386013) (lf 16980386013)) (node (lf 1720444884832075838) (lf 1153018272770555942) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1319057) (lf 1116987273641754668) (lf 1319057) (lf 1319057)) (node (lf 118210990497987) (lf 1022418281220735008) (lf 118210990497987) (lf 118210990497987)) (node (lf 66528037642343) (lf 999890386673778708) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195173) (lf 127558247841852) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1155205) (lf 3539301) (lf 1155205) (lf 1155205)) (node (lf 97318390243469) (lf 1144052856300486714) (lf 97318390243469) (lf 97318390243469)) (node (lf 1974417) (lf 972881979761164350) (lf 1974417) (lf 1974417)) (node (lf 1974385) (lf 8560280124589605617686) (lf 1974385) (lf 1974385))) (node (node (lf 7527046280383705464964) (lf 963872580610506757) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550824099) (lf 1135043460572577888) (lf 12550824099) (lf 12550824099)) (node (lf 9076770979996205891734) (lf 7010555458514021908492) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783959) (lf 999907979665391648) (lf 17114783959) (lf 17114783959))) (node (node (lf 14563942553) (lf 1117024658043895920) (lf 14563942553) (lf 14563942553)) (node (lf 8523341871) (lf 1022405086275698708) (lf 8523341871) (lf 8523341871)) (node (lf 1144037465621479638) (lf 8117396132835138928654) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 141304224686305) (lf 855780690384879664) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 94569275629700) (lf 837765194913890350) (lf 94569275629700) (lf 94569275629700)) (node (lf 13490512069) (lf 1130504672546062372) (lf 13490512069) (lf 13490512069)) (node (lf 136904835915945) (lf 1044916484390223892) (lf 136904835915945) (lf 136904835915945)) (node (lf 3473717) (lf 1153040265016705092) (lf 3473717) (lf 3473717)))) (node (node (node (lf 204817) (lf 3359091) (lf 204817) (lf 204817)) (node (lf 61026184060943) (lf 138552156127308) (lf 61026184060943) (lf 61026184060943)) (node (lf 14698602707) (lf 1044959921408114758) (lf 14698602707) (lf 14698602707)) (node (lf 17248952497) (lf 999900282681229338) (lf 17248952497) (lf 17248952497))) (node (node (lf 11879456911) (lf 112159246549068) (lf 11879456911) (lf 11879456911)) (node (lf 16577454265) (lf 9372063008604333998182) (lf 16577454265) (lf 16577454265)) (node (lf 14564384921) (lf 1153042460281896972) (lf 14564384921) (lf 14564384921)) (node (lf 141303956283609) (lf 792723698397610020) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14832378011) (lf 8855220876281263800364) (lf 14832378011) (lf 14832378011)) (node (lf 17248542881) (lf 1022405086409916438) (lf 17248542881) (lf 17248542881)) (node (lf 17248821465) (lf 1153030365788028942) (lf 17248821465) (lf 17248821465)) (node (lf 3178761) (lf 140752387964976) (lf 3178761) (lf 3178761))) (node (node (lf 2751782949) (lf 138550142861358) (lf 2751782949) (lf 2751782949)) (node (lf 14698520779) (lf 1022424878693253158) (lf 14698520779) (lf 14698520779)) (node (lf 811083) (lf 8559982887014198624278) (lf 811083) (lf 811083)) (node (lf 3547567) (lf 1153049062452035672) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1253521) (lf 3408255) (lf 1253521) (lf 1253521)) (node (lf 7010555477762724118670) (lf 138552827215958) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14832672917) (lf 17181925598) (lf 14832672917) (lf 14832672917)) (node (lf 2007251) (lf 7010501426313609642016) (lf 2007251) (lf 2007251))) (node (node (lf 14161207443) (lf 138552827486294) (lf 14161207443) (lf 14161207443)) (node (lf 1107989973884518550) (lf 76972458213388) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 9224371956933029675210) (lf 8559964868217642598414) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1040507) (lf 140748494700580) (lf 1040507) (lf 1040507))) (node (node (lf 4228128795) (lf 1135019267826745388) (lf 4228128795) (lf 4228128795)) (node (lf 8338874188302428700867) (lf 1022405086678351898) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273252903) (lf 1153003977911222292) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178773) (lf 140752388030520) (lf 3178773) (lf 3178773))) (node (node (lf 15637749925) (lf 1135019268766269498) (lf 15637749925) (lf 15637749925)) (node (lf 12249124504285601103884) (lf 124809469362224) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 2056363) (lf 7010501420816051503126) (lf 2056363) (lf 2056363)) (lf 3342675))))) (node (node (node (node (node (lf 548869) (lf 3490135) (lf 548869) (lf 548869)) (node (lf 1400875) (lf 1135024766324490298) (lf 1400875) (lf 1400875)) (node (lf 13758931085) (lf 124806918275128) (lf 13758931085) (lf 13758931085)) (node (lf 7584194637) (lf 7010555464011580047382) (lf 7584194637) (lf 7584194637))) (node (node (lf 1646761) (lf 783720902088310828) (lf 1646761) (lf 1646761)) (node (lf 8781505959233624260750) (lf 1135039061854912598) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098999269854691476) (lf 639588116927201292) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 2023603) (lf 1153012774809681952) (lf 2023603) (lf 2023603))) (node (node (lf 1243006692703223812) (lf 1080983766396960858) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1515689) (lf 1022435872064864268) (lf 1515689) (lf 1515689)) (node (lf 1810525) (lf 7969687072256372719630) (lf 1810525) (lf 1810525)) (node (lf 2056411) (lf 999906880422182948) (lf 2056411) (lf 2056411))) (node (node (lf 4228079639) (lf 8855419034664868462636) (lf 4228079639) (lf 4228079639)) (node (lf 11953940561512800755716) (lf 972862188551864346) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 135805324288199) (lf 720657308266528788) (lf 135805324288199) (lf 135805324288199)) (node (lf 3326229) (lf 1044939574134423612) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1204363) (lf 3375457) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 138550948167738) (lf 1417261) (lf 1417261)) (node (lf 14966907023) (lf 120952923586620) (lf 14966907023) (lf 14966907023)) (node (lf 8523735087) (lf 8117423158830949711894) (lf 8523735087) (lf 8523735087))) (node (node (lf 1155085) (lf 963865986829303854) (lf 1155085) (lf 1155085)) (node (lf 16174686381) (lf 1035951066443448416) (lf 16174686381) (lf 16174686381)) (node (lf 135804250415255) (lf 7010483400919983849484) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523817079) (lf 122056528592928) (lf 8523817079) (lf 8523817079))) (node (node (lf 3825475609) (lf 131950321729636) (lf 3825475609) (lf 3825475609)) (node (lf 102816351084699) (lf 1022424877082640398) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810637) (lf 999890386271125518) (lf 1810637) (lf 1810637)) (node (lf 141304358756543) (lf 140748628918310) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 12013838499) (lf 1135033561478119468) (lf 12013838499) (lf 12013838499)) (node (lf 15503777987) (lf 1022425977802244128) (lf 15503777987) (lf 15503777987)) (node (lf 66527500738633) (lf 1153018271562596372) (lf 66527500738633) (lf 66527500738633)) (node (lf 3309863) (lf 8560181067388035842110) (lf 3309863) (lf 3309863)))) (node (node (node (lf 122887) (lf 3342697) (lf 122887) (lf 122887)) (node (lf 1062946280693907620) (lf 9371909871923351961676) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16175079569) (lf 140752723623998) (lf 16175079569) (lf 16175079569)) (node (lf 1657386792662138928) (lf 6789122479731647971354) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 11745222795) (lf 102263641899066) (lf 11745222795) (lf 11745222795)) (node (lf 3422855189) (lf 1144040757645852772) (lf 3422855189) (lf 3422855189)) (node (lf 66526426882073) (lf 999900281741705228) (lf 66526426882073) (lf 66526426882073)) (node (lf 2039929) (lf 1153040262600785952) (lf 2039929) (lf 2039929))) (node (node (lf 3959644171) (lf 1144046255204073479) (lf 3959644171) (lf 3959644171)) (node (lf 2089151) (lf 81370504724500) (lf 2089151) (lf 2089151)) (node (lf 193520556802080) (lf 990869989521588238) (lf 193520556802080) (lf 193520556802080)) (node (lf 17248952545) (lf 122057602334768) (lf 17248952545) (lf 17248952545))) (node (node (lf 10847144904496058220550) (lf 9371783754641110941742) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14564270277) (lf 1022425978070679588) (lf 14564270277) (lf 14564270277)) (node (lf 1080992019110232232) (lf 999907978860085268) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3359035) (lf 999917877820325958) (lf 3359035) (lf 3359035)))) (node (node (node (lf 598057) (lf 3375481) (lf 598057) (lf 598057)) (node (lf 97318524510351) (lf 9150666036628746534988) (lf 97318524510351) (lf 97318524510351)) (node (lf 14832836819) (lf 138003609223256) (lf 14832836819) (lf 14832836819)) (node (lf 958515) (lf 140747823611930) (lf 958515) (lf 958515))) (node (node (lf 11879587985) (lf 1117004866700378188) (lf 11879587985) (lf 11879587985)) (node (lf 12819259543) (lf 1144052860461236344) (lf 12819259543) (lf 12819259543)) (node (lf 16711885001) (lf 5682272792713718054926) (lf 16711885001) (lf 16711885001)) (node (lf 141303956185305) (lf 1153018272636338212) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14832378005) (lf 8264979109117012951084) (lf 14832378005) (lf 14832378005)) (node (lf 104465954111648) (lf 124804636573718) (lf 104465954111648) (lf 104465954111648)) (node (lf 843875) (lf 999920073085517838) (lf 843875) (lf 843875)) (node (lf 3326217) (lf 1044936275599523896) (lf 3326217) (lf 3326217))) (node (node (lf 3825541157) (lf 1135039059170557998) (lf 3825541157) (lf 3825541157)) (node (lf 14698504387) (lf 1044959919260631078) (lf 14698504387) (lf 14698504387)) (node (lf 1941731) (lf 6789122477532624715798) (lf 1941731) (lf 1941731)) (lf 3293509)))) (node (node (node (node (lf 286731) (lf 3277145) (lf 286731) (lf 286731)) (node (lf 3959775267) (lf 8855419042361449857082) (lf 3959775267) (lf 3959775267)) (node (lf 8707854107422429315212) (lf 1022435875017654328) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315497005) (lf 828744798835245078) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812045835) (lf 981879285692973100) (lf 1812045835) (lf 1812045835)) (node (lf 62125695672337) (lf 1135030266030194778) (lf 62125695672337) (lf 62125695672337)) (node (lf 1761367) (lf 6051198665889813790732) (lf 1761367) (lf 1761367)) (node (lf 1859795) (lf 8117360113933724549152) (lf 1859795) (lf 1859795))) (node (node (lf 10256777027746147745798) (lf 138553095569415) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16711622825) (lf 140752723214348) (lf 16711622825) (lf 16711622825)) (node (lf 15101305051) (lf 6789122473134578204686) (lf 15101305051) (lf 15101305051)) (node (lf 1153060609606975708) (lf 1153040262869221412) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1288063580436119566) (lf 1008900881242652716) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 918844288368394372) (lf 138003608715290) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076870068535266394278) (lf 738671706776043540) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277079) (lf 140750776483900) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597587) (lf 3490145) (lf 1597587) (lf 1597587)) (node (lf 33538393350157) (lf 1135033562417643578) (lf 33538393350157) (lf 33538393350157)) (node (lf 1679561) (lf 16846143548) (lf 1679561) (lf 1679561)) (node (lf 16175194287) (lf 999906879482658838) (lf 16175194287) (lf 16175194287))) (node (node (lf 9887797121270329483268) (lf 1008901982968873006) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8855234388183685070992) (lf 1144037459110953056) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 135804653068487) (lf 738667308729532428) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523800663) (lf 7969849211738563002400) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805780631) (lf 16912539748) (lf 10805780631) (lf 10805780631)) (node (lf 1126002723126591642) (lf 124809469083662) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101321435) (lf 7969786151448175050766) (lf 15101321435) (lf 15101321435)) (node (lf 9445881521099197104318) (lf 1153042462026727462) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1351717) (lf 9372026947921477763116) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 138003608764448) (lf 1646665) (lf 1646665)) (node (lf 108807456308923179341512744) (lf 999900282278576148) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3522861) (lf 1153040264614051902) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1171591) (lf 3539307) (lf 1171591) (lf 1171591)) (node (lf 1062946280693858444) (lf 8855446073854818779212) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107586627) (lf 124809469526084) (lf 6107586627) (lf 6107586627)) (node (lf 16175194289) (lf 999889287564787738) (lf 16175194289) (lf 16175194289))) (node (node (lf 2214731791) (lf 138550947823623) (lf 2214731791) (lf 2214731791)) (node (lf 4093943829) (lf 138555109081188) (lf 4093943829) (lf 4093943829)) (node (lf 12691792317210438467608) (lf 990868890009960460) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 13872496543863466033208) (lf 1044957170078908448) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14698111123) (lf 138555109204088) (lf 14698111123) (lf 14698111123)) (node (lf 140200551866543) (lf 1022425976996937748) (lf 140200551866543) (lf 140200551866543)) (node (lf 141302345490653) (lf 7969849201842958352398) (lf 141302345490653) (lf 141302345490653)) (node (lf 3227907) (lf 1153025970023153712) (lf 3227907) (lf 3227907))) (node (node (lf 15503532199) (lf 9150548926545760272430) (lf 15503532199) (lf 15503532199)) (node (lf 15638143177) (lf 1044959919126413348) (lf 15638143177) (lf 15638143177)) (node (lf 909421) (lf 140752387735572) (lf 909421) (lf 909421)) (node (lf 3506491) (lf 1044957172629045318) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1253511) (lf 3473785) (lf 1253511) (lf 1253511)) (node (lf 105015240155279) (lf 9372062994310682837068) (lf 105015240155279) (lf 105015240155279)) (node (lf 14832836805) (lf 138003609256028) (lf 14832836805) (lf 14832836805)) (node (lf 811091) (lf 999907979262738458) (lf 811091) (lf 811091))) (node (node (lf 1543675923) (lf 138552156414028) (lf 1543675923) (lf 1543675923)) (node (lf 16577454231) (lf 1022399588180606988) (lf 16577454231) (lf 16577454231)) (node (lf 12765696388745191374922) (lf 6789077437138304417806) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 9445854497302812360920) (lf 8560118002699601379364) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 990879889287708812) (lf 9150422824656682041388) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1153025970560958624) (lf 1022435872735952918) (lf 1153025970560958624) (lf 1153025970560958624)) (node (lf 1859779) (lf 140752387686414) (lf 1859779) (lf 1859779)) (node (lf 3260685) (lf 1153029269094957112) (lf 3260685) (lf 3260685))) (node (node (lf 7046897705) (lf 1144052855495180334) (lf 7046897705) (lf 7046897705)) (node (lf 42336231399437) (lf 96763667513392) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958115) (lf 7969714098252183502870) (lf 1958115) (lf 1958115)) (lf 3227975)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550774955) (lf 8486511182484352008250) (lf 12550774955) (lf 12550774955)) (node (lf 1630351) (lf 140752723574840) (lf 1630351) (lf 1630351)) (node (lf 16980484301) (lf 999900282412793878) (lf 16980484301) (lf 16980484301))) (node (node (lf 11476770955) (lf 1080958477629521964) (lf 11476770955) (lf 11476770955)) (node (lf 11879702701) (lf 8855473103149164445786) (lf 11879702701) (lf 11879702701)) (node (lf 12618104419557713788950) (lf 1153002877862707212) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2007157) (lf 7010591498306157215776) (lf 2007157) (lf 2007157))) (node (node (lf 1253401) (lf 123154362826848) (lf 1253401) (lf 1253401)) (node (lf 33539064487963) (lf 1022401787338113038) (lf 33539064487963) (lf 33539064487963)) (node (lf 1810651) (lf 8117288046444081840142) (lf 1810651) (lf 1810651)) (node (lf 1720444884832141422) (lf 6789194543922755797030) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 6509830161) (lf 9371954890327439704108) (lf 6509830161) (lf 6509830161)) (node (lf 98531217821732469624815622) (lf 1022407286104293408) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454243941) (lf 8117306064141126238228) (lf 62129454243941) (lf 62129454243941)) (node (lf 3244321) (lf 122060555386940) (lf 3244321) (lf 3244321)))) (node (node (node (lf 172037) (lf 3424613) (lf 172037) (lf 172037)) (node (lf 97318390292645) (lf 9372026955618059157562) (lf 97318390292645) (lf 97318390292645)) (node (lf 1843401) (lf 17181728828) (lf 1843401) (lf 1843401)) (node (lf 2089199) (lf 8560262110191096102934) (lf 2089199) (lf 2089199))) (node (node (lf 11611021453) (lf 138550143131694) (lf 11611021453) (lf 11611021453)) (node (lf 1532083) (lf 9150666047623862812768) (lf 1532083) (lf 1532083)) (node (lf 9076798002144061571270) (lf 999889286625263628) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130775) (lf 1153025968949411872) (lf 16712130775) (lf 16712130775))) (node (node (lf 12416393365) (lf 1117024657037197317) (lf 12416393365) (lf 12416393365)) (node (lf 4228341807) (lf 140754333843470) (lf 4228341807) (lf 4228341807)) (node (lf 140202699612375) (lf 828740400788733966) (lf 140202699612375) (lf 140202699612375)) (node (lf 17249067249) (lf 999900284157624368) (lf 17249067249) (lf 17249067249))) (node (node (lf 774711505958748292) (lf 7527109347266800336942) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5973286981) (lf 1022408385884373028) (lf 5973286981) (lf 5973286981)) (node (lf 132506789404873) (lf 972858889278554132) (lf 132506789404873) (lf 132506789404873)) (node (lf 3309873) (lf 140752388079678) (lf 3309873) (lf 3309873)))) (node (node (node (lf 139271) (lf 3441009) (lf 139271) (lf 139271)) (node (lf 34637904994343) (lf 1035940071327170636) (lf 34637904994343) (lf 34637904994343)) (node (lf 1794259) (lf 1022438074980466758) (lf 1794259) (lf 1794259)) (node (lf 16175177905) (lf 999895884634652698) (lf 16175177905) (lf 16175177905))) (node (node (lf 3288604689) (lf 981896877879017548) (lf 3288604689) (lf 3288604689)) (node (lf 12416606359) (lf 1135039062928654438) (lf 12416606359) (lf 12416606359)) (node (lf 15101272279) (lf 999917873928011788) (lf 15101272279) (lf 15101272279)) (node (lf 136905775456473) (lf 8560036937906308562980) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 981886983751221386) (lf 139654889193479) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 17248542905) (lf 140752723279892) (lf 17248542905) (lf 17248542905)) (node (lf 17248821471) (lf 999906878945787918) (lf 17248821471) (lf 17248821471)) (node (lf 3416479) (lf 1153040263674527792) (lf 3416479) (lf 3416479))) (node (node (lf 15503581351) (lf 9150593962542034059310) (lf 15503581351) (lf 15503581351)) (node (lf 6107521091) (lf 1022418281623388198) (lf 6107521091) (lf 6107521091)) (node (lf 1007727) (lf 7010456384819777716246) (lf 1007727) (lf 1007727)) (node (lf 3309885) (lf 1153042465382170712) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1253509) (lf 3416479) (lf 1253509) (lf 1253509)) (node (lf 105015105872015) (lf 9150593984532266614870) (lf 105015105872015) (lf 105015105872015)) (node (lf 14564237461) (lf 140754334482524) (lf 14564237461) (lf 14564237461)) (node (lf 2023669) (lf 140752387784730) (lf 2023669) (lf 2023669))) (node (node (lf 10403094675) (lf 1035945571099918422) (lf 10403094675) (lf 10403094675)) (node (lf 1107989974287270038) (lf 1022408384273760268) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 122610379350171) (lf 7969669057857863204878) (lf 122610379350171) (lf 122610379350171)) (node (lf 9445854497302006923448) (lf 972867685371576356) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 120957017686156) (lf 918828888695078956) (lf 120957017686156) (lf 120957017686156)) (node (lf 13624713411) (lf 1044959918186889238) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304280612) (lf 675621311992741908) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211535) (lf 1153040264211398712) (lf 3211535) (lf 3211535))) (node (node (lf 15637749927) (lf 8486421110491804434490) (lf 15637749927) (lf 15637749927)) (node (lf 12249124504285601153092) (lf 1022424879364341808) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1859787) (lf 1153009475603660822) (lf 1859787) (lf 1859787)) (lf 3375437)))) (node (node (node (node (lf 1138823) (lf 3539291) (lf 1138823) (lf 1138823)) (node (lf 11745452171) (lf 9371954898024021098554) (lf 11745452171) (lf 11745452171)) (node (lf 14966939847) (lf 124807723647036) (lf 14966939847) (lf 14966939847)) (node (lf 7584211047) (lf 990874387568099350) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624270987) (lf 138550008930348) (lf 13624270987) (lf 13624270987)) (node (lf 16174686383) (lf 9372026973210245202010) (lf 16174686383) (lf 16174686383)) (node (lf 122610110881991) (lf 1153003977374351372) (lf 122610110881991) (lf 122610110881991)) (node (lf 16980582645) (lf 1153022670414479392) (lf 16980582645) (lf 16980582645))) (node (node (lf 5972893719) (lf 1117015861950873696) (lf 5972893719) (lf 5972893719)) (node (lf 94905178115550791936065562) (lf 1022413881966198798) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1843421) (lf 738668408241160206) (lf 1843421) (lf 1843421)) (node (lf 14093884496544902529086) (lf 999900283486535718) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1843361) (lf 138550008643628) (lf 1843361) (lf 1843361)) (node (lf 14430052551) (lf 87967574491168) (lf 14430052551) (lf 14430052551)) (node (lf 62129454243913) (lf 1153012774004375572) (lf 62129454243913) (lf 62129454243913)) (node (lf 3162407) (lf 17181687868) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1220741) (lf 3359079) (lf 1220741) (lf 1220741)) (node (lf 130304007577765) (lf 963882477154910284) (lf 130304007577765) (lf 130304007577765)) (node (lf 16174915785) (lf 1022435875420307518) (lf 16174915785) (lf 16174915785)) (node (lf 62129856913457) (lf 1153042460952985622) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1171471) (lf 963872580610506759) (lf 1171471) (lf 1171471)) (node (lf 12550824083) (lf 9372063005305799114848) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061472918) (lf 7969786150348663422988) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2089207) (lf 8560181050895361425440) (lf 2089207) (lf 2089207))) (node (node (lf 14564139161) (lf 138554572316784) (lf 14564139161) (lf 14564139161)) (node (lf 1564859) (lf 1022407285298987028) (lf 1564859) (lf 1564859)) (node (lf 1843297) (lf 999900281875922958) (lf 1843297) (lf 1843297)) (node (lf 17249050865) (lf 882802288551755824) (lf 17249050865) (lf 17249050865))) (node (node (lf 1368103) (lf 8486340039101441851438) (lf 1368103) (lf 1368103)) (node (lf 1646791) (lf 90166597746724) (lf 1646791) (lf 1646791)) (node (lf 136905372803273) (lf 140747420958740) (lf 136905372803273) (lf 136905372803273)) (node (lf 3211577) (lf 999920076709396548) (lf 3211577) (lf 3211577)))) (node (node (node (lf 335889) (lf 3391859) (lf 335889) (lf 335889)) (node (lf 34637770711055) (lf 1144026463994675276) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430134467) (lf 140752723689542) (lf 14430134467) (lf 14430134467)) (node (lf 9445818464107210014896) (lf 1153022670011826202) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1187983) (lf 1035940073407561804) (lf 1187983) (lf 1187983)) (node (lf 12416508055) (lf 1144052859253276774) (lf 12416508055) (lf 12416508055)) (node (lf 136903762043033) (lf 140752387670028) (lf 136903762043033) (lf 136903762043033)) (node (lf 141303956283577) (lf 7010555471708161441828) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10403094669) (lf 9150368781461153497132) (lf 10403094669) (lf 10403094669)) (node (lf 12416589985) (lf 1022407285433204758) (lf 12416589985) (lf 12416589985)) (node (lf 15101272225) (lf 8117540248023215046670) (lf 15101272225) (lf 15101272225)) (node (lf 3211529) (lf 1153049059767681072) (lf 3211529) (lf 3211529))) (node (node (lf 3288670247) (lf 1144009971320258606) (lf 3288670247) (lf 3288670247)) (node (lf 13758980235) (lf 1022425978204897318) (lf 13758980235) (lf 13758980235)) (node (lf 811051) (lf 1153006177068728342) (lf 811051) (lf 811051)) (node (lf 3178821) (lf 1044957174105440348) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1384593) (lf 3441023) (lf 1384593) (lf 1384593)) (node (lf 8781505959783715651750) (lf 1144031961552814166) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16443482261) (lf 140753059471464) (lf 16443482261) (lf 16443482261)) (node (lf 2007219) (lf 7969732118148251156512) (lf 2007219) (lf 2007219))) (node (node (lf 12013756563) (lf 138552827502678) (lf 12013756563) (lf 12013756563)) (node (lf 1515577) (lf 124803965485068) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675162) (lf 1153003977508569102) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007707) (lf 8117423166527531106340) (lf 1007707) (lf 1007707))) (node (node (lf 2214780943) (lf 9371864818334892130348) (lf 2214780943) (lf 2214780943)) (node (lf 1613893) (lf 1022413882771505178) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798918) (lf 999883789603913748) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195157) (lf 1153049060304551992) (lf 3195157) (lf 3195157))) (node (node (lf 12416589993) (lf 9371864826031473524794) (lf 12416589993) (lf 12416589993)) (node (lf 13758980293) (lf 1044959919931719728) (lf 13758980293) (lf 13758980293)) (node (lf 1663147) (lf 7969732112650693017622) (lf 1663147) (lf 1663147)) (lf 3359063))))) (node (node (node (node (node (lf 90119) (lf 3178841) (lf 90119) (lf 90119)) (node (lf 3154485291) (lf 9371909862027747311674) (lf 3154485291) (lf 3154485291)) (node (lf 15906611405) (lf 1022421581366280248) (lf 15906611405) (lf 15906611405)) (node (lf 7584194605) (lf 8117360108436166410262) (lf 7584194605) (lf 7584194605))) (node (node (lf 7379454317793767374980) (lf 837764097616855084) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1450033) (lf 1135043459901489238) (lf 1450033) (lf 1450033)) (node (lf 1098997070428668052) (lf 7010402336126691033100) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2056419) (lf 792721499374354464) (lf 2056419) (lf 2056419))) (node (node (lf 1220755) (lf 1117012563281772634) (lf 1220755) (lf 1220755)) (node (lf 1515673) (lf 1022438071088152588) (lf 1515673) (lf 1515673)) (node (lf 53332555817037) (lf 999883789201260558) (lf 53332555817037) (lf 53332555817037)) (node (lf 2056379) (lf 1153029267752779812) (lf 2056379) (lf 2056379))) (node (node (lf 4228079631) (lf 9150566939844758159404) (lf 4228079631) (lf 4228079631)) (node (lf 13490495683) (lf 1022435873004388378) (lf 13490495683) (lf 13490495683)) (node (lf 128108608413863) (lf 999887088138846228) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162391) (lf 140750239547452) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335435) (lf 3408225) (lf 1335435) (lf 1335435)) (node (lf 26941055131661) (lf 1144016568390025274) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040648847) (lf 124809334456380) (lf 16040648847) (lf 16040648847)) (node (lf 16175194343) (lf 999903580947726358) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887652990688889487364) (lf 981880385204600878) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 132503030833297) (lf 1080987063388242016) (lf 132503030833297) (lf 132503030833297)) (node (lf 122609976631495) (lf 8117288045344570212364) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121147495) (lf 1044923081459990560) (lf 8121147495) (lf 8121147495))) (node (node (lf 5972959257) (lf 136348368306276) (lf 5972959257) (lf 5972959257)) (node (lf 1126004372998078634) (lf 1022425976594284558) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2072797) (lf 1153012773601722382) (lf 2072797) (lf 2072797)) (node (lf 9445881521099734106334) (lf 999903582021468198) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 11476983971) (lf 9371981911925203976236) (lf 11476983971) (lf 11476983971)) (node (lf 127008023044291) (lf 1022435873407041568) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500738601) (lf 7010591491709087449108) (lf 66527500738601) (lf 66527500738601)) (node (lf 3326247) (lf 8117540274411494113342) (lf 3326247) (lf 3326247)))) (node (node (node (lf 188423) (lf 3391851) (lf 188423) (lf 188423)) (node (lf 8707655931444491223180) (lf 1135026966555738188) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1080987069563076752) (lf 1022425980218163268) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 1657386792527921200) (lf 7010483408616565243930) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 783705509597364358) (lf 1080966174076698682) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 4094107685) (lf 1117024657037197412) (lf 4094107685) (lf 4094107685)) (node (lf 66526963769417) (lf 1153022669072302092) (lf 66526963769417) (lf 66526963769417)) (node (lf 66527500640313) (lf 999920074293477408) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6107389979) (lf 138555109081093) (lf 6107389979) (lf 6107389979)) (node (lf 17114325167) (lf 124804502355988) (lf 17114325167) (lf 17114325167)) (node (lf 193520556769312) (lf 122055320633358) (lf 193520556769312) (lf 193520556769312)) (node (lf 9482770506747171700960) (lf 1044931877553012784) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 10847144907794660253702) (lf 918829988206706734) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 15638012101) (lf 1022435873675477028) (lf 15638012101) (lf 15638012101)) (node (lf 1117020816129196200) (lf 1153040261795479572) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3391803) (lf 1153040265150922822) (lf 3391803) (lf 3391803)))) (node (node (node (lf 79791760605869320014184452) (lf 3408249) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 105015240155303) (lf 1135039061183823948) (lf 105015240155303) (lf 105015240155303)) (node (lf 14564352197) (lf 1044959922616074328) (lf 14564352197) (lf 14564352197)) (node (lf 974947) (lf 7969849208440028119066) (lf 974947) (lf 974947))) (node (node (lf 1319057) (lf 1117004865827602439) (lf 1319057) (lf 1319057)) (node (lf 12013854871) (lf 16845135932) (lf 12013854871) (lf 12013854871)) (node (lf 16711884953) (lf 5903633721598635327502) (lf 16711884953) (lf 16711884953)) (node (lf 141303956185273) (lf 828752495416639524) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14832377997) (lf 837764095402262572) (lf 14832377997) (lf 14832377997)) (node (lf 140750240546992) (lf 1022421579084578838) (lf 140750240546992) (lf 140750240546992)) (node (lf 811075) (lf 8560280120191559106574) (lf 811075) (lf 811075)) (node (lf 3178765) (lf 140749836877880) (lf 3178765) (lf 3178765))) (node (node (lf 7046766629) (lf 9372026949020989390894) (lf 7046766629) (lf 7046766629)) (node (lf 14698504331) (lf 140752723427366) (lf 14698504331) (lf 14698504331)) (node (lf 2056429) (lf 720658407778156566) (lf 2056429) (lf 2056429)) (lf 3342661)))) (node (node (node (node (lf 548875) (lf 3293529) (lf 548875) (lf 548875)) (node (lf 3959775243) (lf 9150566947541339553850) (lf 3959775243) (lf 3959775243)) (node (lf 1827019) (lf 1022438074040942648) (lf 1827019) (lf 1827019)) (node (lf 16980517101) (lf 7010591492808599076886) (lf 16980517101) (lf 16980517101))) (node (node (lf 1812062219) (lf 1008900883591462956) (lf 1812062219) (lf 1812062219)) (node (lf 11215841098488869093392) (lf 9371954915616207143002) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106587207) (lf 6493920523659648335884) (lf 48934106587207) (lf 48934106587207)) (node (lf 1859763) (lf 999895885037305888) (lf 1859763) (lf 1859763))) (node (node (lf 14429659287) (lf 138553095938138) (lf 14429659287) (lf 14429659287)) (node (lf 16711622809) (lf 140754333827084) (lf 16711622809) (lf 16711622809)) (node (lf 15101305051) (lf 720654009731645454) (lf 15101305051) (lf 15101305051)) (node (lf 1153060609606910172) (lf 999920074561912868) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1288063580033433614) (lf 8855446056262632734764) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 1630279) (lf 1044959918455324698) (lf 1630279) (lf 1630279)) (node (lf 8781695141208057757862) (lf 7010501419716539875348) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3490079) (lf 990910671452045372) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597603) (lf 3514795) (lf 1597603) (lf 1597603)) (node (lf 33538124849165) (lf 9371981919621785370682) (lf 33538124849165) (lf 33538124849165)) (node (lf 1843405) (lf 127550328954940) (lf 1843405) (lf 1843405)) (node (lf 17114718439) (lf 999907978994302998) (lf 17114718439) (lf 17114718439))) (node (node (lf 9731940491) (lf 95666437914670) (lf 9731940491) (lf 9731940491)) (node (lf 1466419) (lf 8855473106447699329120) (lf 1466419) (lf 1466419)) (node (lf 122609976533143) (lf 7010501415318493364236) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986798679) (lf 8117423164328507850784) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416393367) (lf 139646903238756) (lf 12416393367) (lf 12416393367)) (node (lf 4094124077) (lf 138003608616974) (lf 4094124077) (lf 4094124077)) (node (lf 15101321431) (lf 8117360104038119899150) (lf 15101321431) (lf 15101321431)) (node (lf 9408965512754617893054) (lf 140752387883046) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6778298403) (lf 1135043457082916908) (lf 6778298403) (lf 6778298403)) (node (lf 4899528773) (lf 1044959918857977888) (lf 4899528773) (lf 4899528773)) (node (lf 108807751456828358694338600) (lf 8560117993903508357140) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3457327) (lf 999920076306743358) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1237127) (lf 3285391) (lf 1237127) (lf 1237127)) (node (lf 1433647) (lf 9150593979034708475980) (lf 1433647) (lf 1433647)) (node (lf 6107586579) (lf 1044959921273897028) (lf 6107586579) (lf 6107586579)) (node (lf 16175177961) (lf 1153011674895384602) (lf 16175177961) (lf 16175177961))) (node (node (lf 3288473615) (lf 138550948454458) (lf 3288473615) (lf 3288473615)) (node (lf 11363716799950966112292) (lf 1144050653250650212) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 12691900407449987498008) (lf 122055186415628) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 141303956300009) (lf 140752387833888) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12550627467) (lf 1144050653720461432) (lf 12550627467) (lf 12550627467)) (node (lf 17114325167) (lf 124809469132820) (lf 17114325167) (lf 17114325167)) (node (lf 15101321433) (lf 8117423154432903200782) (lf 15101321433) (lf 15101321433)) (node (lf 3260675) (lf 1153029268558086192) (lf 3260675) (lf 3260675))) (node (node (lf 11745419427) (lf 1135024765519183918) (lf 11745419427) (lf 11745419427)) (node (lf 1663051) (lf 140752723410980) (lf 1663051) (lf 1663051)) (node (lf 893003) (lf 1153049057888632852) (lf 893003) (lf 893003)) (node (lf 3522875) (lf 140752388145222) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1384583) (lf 3506553) (lf 1384583) (lf 1384583)) (node (lf 131403519221903) (lf 1144052857508446284) (lf 131403519221903) (lf 131403519221903)) (node (lf 16443482329) (lf 1044959922884509788) (lf 16443482329) (lf 16443482329)) (node (lf 811059) (lf 1153040262198132762) (lf 811059) (lf 811059))) (node (node (lf 1812111379) (lf 1144026464464650316) (lf 1812111379) (lf 1812111379)) (node (lf 16577257623) (lf 1022401787203895308) (lf 16577257623) (lf 16577257623)) (node (lf 12765696388745191374874) (lf 675618013457858574) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 9445854497302812360888) (lf 1153022670682914852) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 120957017735316) (lf 1135009372221947948) (lf 120957017735316) (lf 120957017735316)) (node (lf 140749837828256) (lf 1022438071759241238) (lf 140749837828256) (lf 140749837828256)) (node (lf 1859747) (lf 1153049057485979662) (lf 1859747) (lf 1859747)) (node (lf 3293453) (lf 999907981276004408) (lf 3293453) (lf 3293453))) (node (node (lf 11342766245) (lf 7896125300132025040954) (lf 11342766245) (lf 11342766245)) (node (lf 51132458688525) (lf 124806381404208) (lf 51132458688525) (lf 51132458688525)) (node (lf 2056431) (lf 8117288050842128351254) (lf 2056431) (lf 2056431)) (lf 3260743)))) (node (node (node (node (lf 1138821) (lf 3440987) (lf 1138821) (lf 1138821)) (node (lf 11611234443) (lf 8855446063959214129210) (lf 11611234443) (lf 11611234443)) (node (lf 1958111) (lf 140754334187576) (lf 1958111) (lf 1958111)) (node (lf 16980484269) (lf 1153022669743390742) (lf 16980484269) (lf 16980484269))) (node (node (lf 13624254603) (lf 1116987274514333740) (lf 13624254603) (lf 13624254603)) (node (lf 132503030849709) (lf 1135033564565127258) (lf 132503030849709) (lf 132503030849709)) (node (lf 12618104419007622332438) (lf 6051207673089068548108) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8121131109) (lf 7305739403486046912544) (lf 8121131109) (lf 8121131109))) (node (node (lf 1677910037) (lf 1035951068523839584) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124558541550665770) (lf 1022405085873045518) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832853197) (lf 999887087736193038) (lf 14832853197) (lf 14832853197)) (node (lf 14093884496544902529086) (lf 792724797909237798) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1297089471455625232) (lf 1035922479141126188) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12027736550504451858438) (lf 1022408385615937568) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 66527500755045) (lf 8560027921910960783380) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277089) (lf 1044956066809086012) (lf 3277089) (lf 3277089)))) (node (node (node (lf 303109) (lf 3457381) (lf 303109) (lf 303109)) (node (lf 97318390292621) (lf 1135043458022441018) (lf 97318390292621) (lf 97318390292621)) (node (lf 1974473) (lf 17181925436) (lf 1974473) (lf 1974473)) (node (lf 17114718383) (lf 1153040261929697302) (lf 17114718383) (lf 17114718383))) (node (node (lf 13758505101) (lf 138550143148078) (lf 13758505101) (lf 13758505101)) (node (lf 1466531) (lf 1135039062526001248) (lf 1466531) (lf 1466531)) (node (lf 8191327264458147414166) (lf 1153011673955860492) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2040055) (lf 999906880153747488) (lf 2040055) (lf 2040055))) (node (node (lf 14563877013) (lf 1117024657909678192) (lf 14563877013) (lf 14563877013)) (node (lf 69823216705583) (lf 1022399588717477908) (lf 69823216705583) (lf 69823216705583)) (node (lf 17114587355) (lf 7010591488410552565774) (lf 17114587355) (lf 17114587355)) (node (lf 17249067233) (lf 8560118009296671146032) (lf 17249067233) (lf 17249067233))) (node (node (lf 92370051022980) (lf 7896044228741662457902) (lf 92370051022980) (lf 92370051022980)) (node (lf 7047028805) (lf 1022413883442593828) (lf 7047028805) (lf 7047028805)) (node (lf 132506789404841) (lf 990873288056471572) (lf 132506789404841) (lf 132506789404841)) (node (lf 3375413) (lf 1153049060707205182) (lf 3375413) (lf 3375413)))) (node (node (node (lf 204807) (lf 3457393) (lf 204807) (lf 204807)) (node (lf 26941189316623) (lf 1080976068271964236) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728707) (lf 124809469542470) (lf 1728707) (lf 1728707)) (node (lf 17248952553) (lf 1153018271965249562) (lf 17248952553) (lf 17248952553))) (node (node (lf 9731956877) (lf 1008918475643289676) (lf 9731956877) (lf 9731956877)) (node (lf 12819308711) (lf 9372026979807314968678) (lf 12819308711) (lf 12819308711)) (node (lf 14564384969) (lf 1153040261258608652) (lf 14564384969) (lf 14564384969)) (node (lf 136905775325369) (lf 1153012775078117412) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10805797013) (lf 139654889267326) (lf 10805797013) (lf 10805797013)) (node (lf 12819243169) (lf 140754333892628) (lf 12819243169) (lf 12819243169)) (node (lf 123709890961569) (lf 1153029266276384782) (lf 123709890961569) (lf 123709890961569)) (node (lf 3514795) (lf 999920075367219248) (lf 3514795) (lf 3514795))) (node (node (lf 8486285992611741450374) (lf 1135030263077404718) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679563) (lf 91266109374502) (lf 1679563) (lf 1679563)) (node (lf 909387) (lf 7969687076654419230742) (lf 909387) (lf 909387)) (node (lf 3326269) (lf 1044957173837004888) (lf 3326269) (lf 3326269)))) (node (node (node (lf 1384581) (lf 3359103) (lf 1384581) (lf 1384581)) (node (lf 131403384938639) (lf 1135030265761759318) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443449493) (lf 127558584352872) (lf 16443449493) (lf 16443449493)) (node (lf 2056437) (lf 6789140497428692369440) (lf 2056437) (lf 2056437))) (node (node (lf 10403111059) (lf 1080981567239487574) (lf 10403111059) (lf 10403111059)) (node (lf 1107986675349635222) (lf 1022413881831981068) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 122610245066907) (lf 8117243010447808053262) (lf 122610245066907) (lf 122610245066907)) (node (lf 9445854496202495295672) (lf 990882084149493796) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 2214813719) (lf 8855355984270085161004) (lf 2214813719) (lf 2214813719)) (node (lf 13624729795) (lf 140752723296278) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076771388835266596) (lf 7969669061156398088212) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244303) (lf 999920075904090168) (lf 3244303) (lf 3244303))) (node (node (lf 11879653541) (lf 8855355991966666555450) (lf 11879653541) (lf 11879653541)) (node (lf 12249052438445024641036) (lf 1022435874480783408) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1859755) (lf 6789140491931134230550) (lf 1859755) (lf 1859755)) (lf 3457357)))) (node (node (node (node (lf 1204359) (lf 3195229) (lf 1204359) (lf 1204359)) (node (lf 12550758563) (lf 1035930175722520634) (lf 12550758563) (lf 12550758563)) (node (lf 13624729743) (lf 108858295500860) (lf 13624729743) (lf 13624729743)) (node (lf 8523751535) (lf 122055857504278) (lf 8523751535) (lf 8523751535))) (node (node (lf 11476885643) (lf 1144008872278605868) (lf 11476885643) (lf 11476885643)) (node (lf 11879686313) (lf 1135043460169924698) (lf 11879686313) (lf 11879686313)) (node (lf 135804653084887) (lf 6051252709085342334988) (lf 135804653084887) (lf 135804653084887)) (node (lf 2040053) (lf 855771894291857440) (lf 2040053) (lf 2040053))) (node (node (lf 2214797333) (lf 138553498574944) (lf 2214797333) (lf 2214797333)) (node (lf 94905178124557991190806554) (lf 1022418280012775438) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 139103322218701) (lf 7010501416418004992014) (lf 139103322218701) (lf 139103322218701)) (node (lf 141304358953183) (lf 8560118003799113007142) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 2617548835) (lf 1144008871808630828) (lf 2617548835) (lf 2617548835)) (node (lf 15503794375) (lf 124805307662368) (lf 15503794375) (lf 15503794375)) (node (lf 62129454243881) (lf 6789194534027151147028) (lf 62129454243881) (lf 62129454243881)) (node (lf 3211559) (lf 140753058463804) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1351813) (lf 3424615) (lf 1351813) (lf 1351813)) (node (lf 130304007577741) (lf 8855401037858544992332) (lf 130304007577741) (lf 130304007577741)) (node (lf 16175079629) (lf 124809469476926) (lf 16175079629) (lf 16175079629)) (node (lf 1657386792662171752) (lf 1044957169407819798) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9961448974183116652550) (lf 981886982274367546) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3825623077) (lf 1144052858850623584) (lf 3825623077) (lf 3825623077)) (node (lf 9076798001593970114710) (lf 8117360102938608271372) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 1153030366995988512) (lf 16577781975) (lf 16577781975))) (node (node (lf 7969822190145161576596) (lf 138554572333168) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12819325103) (lf 1022408384810631188) (lf 12819325103) (lf 12819325103)) (node (lf 53332555800609) (lf 1153022669206519822) (lf 53332555800609) (lf 53332555800609)) (node (lf 17249050849) (lf 891809487940714544) (lf 17249050849) (lf 17249050849))) (node (node (lf 56628003282983) (lf 8855274920576303972398) (lf 56628003282983) (lf 56628003282983)) (node (lf 14564270279) (lf 124805576097828) (lf 14564270279) (lf 14564270279)) (node (lf 136905372803241) (lf 999903580813508628) (lf 136905372803241) (lf 136905372803241)) (node (lf 3227961) (lf 1153042464039993412) (lf 3227961) (lf 3227961)))) (node (node (node (lf 598033) (lf 3424627) (lf 598033) (lf 598033)) (node (lf 91277957943850287122169894) (lf 8855473095452583051340) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430134419) (lf 140754334302278) (lf 14430134419) (lf 14430134419)) (node (lf 974965) (lf 855768595756974106) (lf 974965) (lf 974965))) (node (node (lf 10805715085) (lf 1035940073541779532) (lf 10805715085) (lf 10805715085)) (node (lf 16577405095) (lf 1135043461646319728) (lf 16577405095) (lf 16577405095)) (node (lf 15101272265) (lf 1153049057351761932) (lf 15101272265) (lf 15101272265)) (node (lf 136905641238745) (lf 7969786163542802956324) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14832328853) (lf 1135002775152082988) (lf 14832328853) (lf 14832328853)) (node (lf 17248493745) (lf 1022408384944848918) (lf 17248493745) (lf 17248493745)) (node (lf 141302345441441) (lf 999917874062229518) (lf 141302345441441) (lf 141302345441441)) (node (lf 3227913) (lf 855785088431390776) (lf 3227913) (lf 3227913))) (node (node (lf 3825541159) (lf 8855473078959908634670) (lf 3825541159) (lf 3825541159)) (node (lf 1663171) (lf 1022435873809694758) (lf 1663171) (lf 1663171)) (node (lf 614443) (lf 6051252714582900473878) (lf 614443) (lf 614443)) (node (lf 3195205) (lf 140752388325468) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1646737) (lf 3473791) (lf 1646737) (lf 1646737)) (node (lf 8781442908838841073806) (lf 8855473100950141190230) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16443285653) (lf 5534662810227242549260) (lf 16443285653) (lf 16443285653)) (node (lf 2056439) (lf 999889287967440928) (lf 2056439) (lf 2056439))) (node (node (lf 14161240211) (lf 119855693725786) (lf 14161240211) (lf 14161240211)) (node (lf 8120639529) (lf 1022421578413490188) (lf 8120639529) (lf 8120639529)) (node (lf 9224371956933029609626) (lf 5903651735997144842254) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007675) (lf 999903581887250468) (lf 1007675) (lf 1007675))) (node (node (lf 4228128791) (lf 1135024765384966188) (lf 4228128791) (lf 4228128791)) (node (lf 11953832472922519257092) (lf 84669039607834) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108203214782563847118798886) (lf 1153006176934510612) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227925) (lf 882809985133166652) (lf 3227925) (lf 3227925))) (node (node (lf 15637815465) (lf 8486466146488078221370) (lf 15637815465) (lf 15637815465)) (node (lf 13758980237) (lf 140752723509296) (lf 13758980237) (lf 13758980237)) (node (lf 9224444023323630321834) (lf 1153011674626949142) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3408215))))) (node (node (node (node (node (lf 548871) (lf 3211609) (lf 548871) (lf 548871)) (node (lf 3959791659) (lf 981886980059775034) (lf 3959791659) (lf 3959791659)) (node (lf 14832738445) (lf 1022424879901212728) (lf 14832738445) (lf 14832738445)) (node (lf 7315693645) (lf 999895884366217238) (lf 7315693645) (lf 7315693645))) (node (node (lf 1138699) (lf 918828890909671468) (lf 1138699) (lf 1138699)) (node (lf 62125695688749) (lf 1144052858179534934) (lf 62125695688749) (lf 62125695688749)) (node (lf 1098999269451923604) (lf 999877191997177868) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2056403) (lf 7010555469509138186272) (lf 2056403) (lf 2056403))) (node (node (lf 1253525) (lf 138553095569413) (lf 1253525) (lf 1253525)) (node (lf 2039993) (lf 124809469067276) (lf 2039993) (lf 2039993)) (node (lf 1567305453124927564) (lf 1153006176531857422) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 9445872513900345131228) (lf 999907979933827108) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 4228046863) (lf 1135026964408254508) (lf 4228046863) (lf 4228046863)) (node (lf 13758931139) (lf 1022438072027676698) (lf 13758931139) (lf 13758931139)) (node (lf 131407143297191) (lf 1153009475469443092) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211543) (lf 122058944577596) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597579) (lf 3440993) (lf 1597579) (lf 1597579)) (node (lf 33538393350181) (lf 8855473085556978401338) (lf 33538393350181) (lf 33538393350181)) (node (lf 16040845455) (lf 14898978876) (lf 16040845455) (lf 16040845455)) (node (lf 17114734831) (lf 8560145016600784257046) (lf 17114734831) (lf 17114734831))) (node (node (lf 9887797105876965343236) (lf 981880382318559239) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16174686377) (lf 1117015860944076896) (lf 16174686377) (lf 16174686377)) (node (lf 122609976631447) (lf 999887087601975308) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121147479) (lf 140748226265120) (lf 8121147479) (lf 8121147479))) (node (node (lf 5973155865) (lf 16912252933) (lf 5973155865) (lf 5973155865)) (node (lf 1126004372998078618) (lf 1022435872199081998) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16980353229) (lf 792711603769704462) (lf 16980353229) (lf 16980353229)) (node (lf 9445881521099734106302) (lf 999907980068044838) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12013887651) (lf 9150666019036560490540) (lf 12013887651) (lf 12013887651)) (node (lf 15503909063) (lf 1022438072430329888) (lf 15503909063) (lf 15503909063)) (node (lf 66528037642313) (lf 7969822183543728963604) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440941) (lf 999917877283455038) (lf 3440941) (lf 3440941)))) (node (node (node (lf 319495) (lf 3441003) (lf 319495) (lf 319495)) (node (lf 1062946280693907596) (lf 9371927886321861476428) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1728595) (lf 1022435875822960708) (lf 1728595) (lf 1728595)) (node (lf 16175194345) (lf 999887088541499418) (lf 16175194345) (lf 16175194345))) (node (node (lf 1187857) (lf 138550947823621) (lf 1187857) (lf 1187857)) (node (lf 4094107669) (lf 138554572144740) (lf 4094107669) (lf 4094107669)) (node (lf 66526963769369) (lf 855760899175579660) (lf 66526963769369) (lf 66526963769369)) (node (lf 13872496543863466164312) (lf 8560280130087163756576) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 50031738707987) (lf 138555109187704) (lf 50031738707987) (lf 50031738707987)) (node (lf 12819325103) (lf 1022421578950361108) (lf 12819325103) (lf 12819325103)) (node (lf 1585320401323098144) (lf 1044913185855340558) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3162371) (lf 140749300006960) (lf 3162371) (lf 3162371))) (node (node (lf 10847144907794593103878) (lf 1135019267960963118) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1777865) (lf 1022438072698765348) (lf 1777865) (lf 1777865)) (node (lf 9150666052579047833768) (lf 999920073488171028) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3440955) (lf 999920076843614278) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1106053) (lf 3424633) (lf 1106053) (lf 1106053)) (node (lf 97318524477583) (lf 9372026965513663807564) (lf 97318524477583) (lf 97318524477583)) (node (lf 14564352149) (lf 140752723837016) (lf 14564352149) (lf 14564352149)) (node (lf 974931) (lf 999903581216161818) (lf 974931) (lf 974931))) (node (node (lf 1450129) (lf 1117004866834595916) (lf 1450129) (lf 1450129)) (node (lf 12819161239) (lf 1022395190134030348) (lf 12819161239) (lf 12819161239)) (node (lf 9150593986187843141784) (lf 6051207674188580175886) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 141303956054201) (lf 7010591500505180471332) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14832279693) (lf 8486340038001930223660) (lf 14832279693) (lf 14832279693)) (node (lf 140750240546976) (lf 1022424877619511318) (lf 140750240546976) (lf 140750240546976)) (node (lf 811043) (lf 1153042460416114702) (lf 811043) (lf 811043)) (node (lf 3195149) (lf 999903583229427768) (lf 3195149) (lf 3195149))) (node (node (lf 3825606697) (lf 1135043457217134638) (lf 3825606697) (lf 3825606697)) (node (lf 1679437) (lf 140754334040102) (lf 1679437) (lf 1679437)) (node (lf 1941707) (lf 7010483406417541988374) (lf 1941707) (lf 1941707)) (lf 3162439)))) (node (node (node (node (lf 548883) (lf 3342681) (lf 548883) (lf 548883)) (node (lf 11745468587) (lf 1135026965347778618) (lf 11745468587) (lf 11745468587)) (node (lf 1663119) (lf 138003608961080) (lf 1663119) (lf 1663119)) (node (lf 16175177933) (lf 7969822184643240591382) (lf 16175177933) (lf 16175177933))) (node (node (lf 9597722763) (lf 94566926286892) (lf 9597722763) (lf 9597722763)) (node (lf 11216124826914795094032) (lf 138553095651418) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 48934106488855) (lf 666609714691473420) (lf 48934106488855) (lf 48934106488855)) (node (lf 1728691) (lf 1153018272367902752) (lf 1728691) (lf 1728691))) (node (node (lf 14429642899) (lf 1144034160575987719) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 1022398488803180558) (lf 1531963) (lf 1531963)) (node (lf 14832853197) (lf 7010483402019495477262) (lf 14832853197) (lf 14832853197)) (node (lf 1139548161054703836) (lf 1153042461892509732) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1318945) (lf 9150593961442522431532) (lf 1318945) (lf 1318945)) (node (lf 12027664485213765386246) (lf 140752723329050) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9076870067985174806694) (lf 7231862348601457147924) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178785) (lf 122060286918716) (lf 3178785) (lf 3178785)))) (node (node (node (lf 7158066364012550996100) (lf 3375461) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238059478307651620) (lf 9150666026733141884986) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1974477) (lf 127558583386172) (lf 1974477) (lf 1974477)) (node (lf 1958119) (lf 1153030366324899862) (lf 1958119) (lf 1958119))) (node (node (lf 11610988683) (lf 1080959577006932014) (lf 11610988683) (lf 11610988683)) (node (lf 483379) (lf 9150621011627589025888) (lf 483379) (lf 483379)) (node (lf 135804653068439) (lf 7305649320498383061004) (lf 135804653068439) (lf 135804653068439)) (node (lf 17114800375) (lf 999903581618815008) (lf 17114800375) (lf 17114800375))) (node (node (lf 14563877015) (lf 138553901228134) (lf 14563877015) (lf 14563877015)) (node (lf 173726931304492) (lf 1044959917650018318) (lf 173726931304492) (lf 173726931304492)) (node (lf 17114603743) (lf 999895883829346318) (lf 17114603743) (lf 17114603743)) (node (lf 17249067261) (lf 1153049059096592422) (lf 17249067261) (lf 17249067261))) (node (node (lf 6778363941) (lf 9372062976718496792620) (lf 6778363941) (lf 6778363941)) (node (lf 5973286983) (lf 140752723378208) (lf 5973286983) (lf 5973286983)) (node (lf 108807751488355205487591464) (lf 1153022669609173012) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3211569) (lf 1153042463637340222) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1368199) (lf 3375473) (lf 1368199) (lf 1368199)) (node (lf 34637904994347) (lf 1135030265090670668) (lf 34637904994347) (lf 34637904994347)) (node (lf 12470404365078690807826) (lf 140752723673156) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 17248952557) (lf 999890387076431898) (lf 17248952557) (lf 17248952557))) (node (node (lf 2214731789) (lf 1144016568389681159) (lf 2214731789) (lf 2214731789)) (node (lf 11363716799950563344404) (lf 139654889193572) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 12691900403601495359512) (lf 140746884087820) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141303956299993) (lf 1153049058693939232) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 14698111115) (lf 139654889193477) (lf 14698111115) (lf 14698111115)) (node (lf 12819308721) (lf 138003608666132) (lf 12819308721) (lf 12819308721)) (node (lf 141302345490649) (lf 999903580410855438) (lf 141302345490649) (lf 141302345490649)) (node (lf 3293443) (lf 1153030368069730352) (lf 3293443) (lf 3293443))) (node (node (lf 127005338427555) (lf 1135026964542472238) (lf 127005338427555) (lf 127005338427555)) (node (lf 5167996995) (lf 140754334023716) (lf 5167996995) (lf 5167996995)) (node (lf 892971) (lf 5903651740395191353366) (lf 892971) (lf 892971)) (node (lf 3244349) (lf 1153049061244076102) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1646727) (lf 3187075) (lf 1646727) (lf 1646727)) (node (lf 105015105904807) (lf 1135026967226826838) (lf 105015105904807) (lf 105015105904807)) (node (lf 14832836757) (lf 140752253116508) (lf 14832836757) (lf 14832836757)) (node (lf 679987) (lf 999920073890824218) (lf 679987) (lf 679987))) (node (node (lf 1812127763) (lf 1008923973201428566) (lf 1812127763) (lf 1812127763)) (node (lf 855785096216887446) (lf 1022405085738827788) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 12765696388745191309338) (lf 7010438366023221690382) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 9445854497302812229816) (lf 855774093315112996) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 120957017735308) (lf 9371783753541599313964) (lf 120957017735308) (lf 120957017735308)) (node (lf 4765294659) (lf 124809469149206) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 5903633724897170210836) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326221) (lf 1153030368606601272) (lf 3326221) (lf 3326221))) (node (node (lf 11879653543) (lf 8265060181606887161914) (lf 11879653543) (lf 11879653543)) (node (lf 51132458639373) (lf 138000520937520) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958091) (lf 999887088273063958) (lf 1958091) (lf 1958091)) (lf 3293511)))) (node (node (node (node (lf 1204357) (lf 3473755) (lf 1204357) (lf 1204357)) (node (lf 11745452195) (lf 9150593969139103825978) (lf 11745452195) (lf 11745452195)) (node (lf 1826959) (lf 104460248924220) (lf 1826959) (lf 1826959)) (node (lf 15906480301) (lf 855766396733718550) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403045515) (lf 1116987273641295879) (lf 10403045515) (lf 10403045515)) (node (lf 11879702697) (lf 9150666044325327929434) (lf 11879702697) (lf 11879702697)) (node (lf 122610110882003) (lf 7010438364923710062604) (lf 122610110882003) (lf 122610110882003)) (node (lf 991349) (lf 7969822190140798730272) (lf 991349) (lf 991349))) (node (node (lf 2214797335) (lf 1035951068658057312) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124558541550665754) (lf 1022407284896333838) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353243) (lf 8560009904213916385294) (lf 16980353243) (lf 16980353243)) (node (lf 1720444884832141374) (lf 8560081975002093977638) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1319065) (lf 1080958476085919788) (lf 1319065) (lf 1319065)) (node (lf 12027736550504384708614) (lf 1022413883174158368) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 57731273498697) (lf 1153011674492731412) (lf 57731273498697) (lf 57731273498697)) (node (lf 3178789) (lf 140752253059132) (lf 3178789) (lf 3178789)))) (node (node (node (lf 565253) (lf 3506533) (lf 565253) (lf 565253)) (node (lf 95119232770189) (lf 9372062984415078187066) (lf 95119232770189) (lf 95119232770189)) (node (lf 1974497) (lf 1022425979815510078) (lf 1974497) (lf 1974497)) (node (lf 1958063) (lf 999920073622388758) (lf 1958063) (lf 1958063))) (node (node (lf 13758734477) (lf 1144009971790233646) (lf 13758734477) (lf 13758734477)) (node (lf 1466515) (lf 9372026976508780085344) (lf 1466515) (lf 1466515)) (node (lf 9076798002144061571222) (lf 792710504258076684) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114783975) (lf 1153029267484344352) (lf 17114783975) (lf 17114783975))) (node (node (lf 12416458905) (lf 1117024657037197319) (lf 12416458905) (lf 12416458905)) (node (lf 8523341883) (lf 1022401787740766228) (lf 8523341883) (lf 8523341883)) (node (lf 17114587351) (lf 7969822180245194080270) (lf 17114587351) (lf 17114587351)) (node (lf 17249050873) (lf 1153022671488221232) (lf 17249050873) (lf 17249050873))) (node (node (lf 94569074278532) (lf 8264979110216524578862) (lf 94569074278532) (lf 94569074278532)) (node (lf 7047159881) (lf 1022418281489170468) (lf 7047159881) (lf 7047159881)) (node (lf 136904835915977) (lf 122055723286548) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424565) (lf 999917877686108228) (lf 3424565) (lf 3424565)))) (node (node (node (lf 204805) (lf 3482023) (lf 204805) (lf 204805)) (node (lf 34637904994319) (lf 1117004865827799116) (lf 34637904994319) (lf 34637904994319)) (node (lf 1728659) (lf 138003609075782) (lf 1728659) (lf 1728659)) (node (lf 16175145137) (lf 828746997858500634) (lf 16175145137) (lf 16175145137))) (node (node (lf 10805715087) (lf 112159112331340) (lf 10805715087) (lf 10805715087)) (node (lf 12819308695) (lf 1135043460975231078) (lf 12819308695) (lf 12819308695)) (node (lf 16711885015) (lf 999920072951300108) (lf 16711885015) (lf 16711885015)) (node (lf 141303956283625) (lf 6789194542823244169252) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10805797005) (lf 783720899873718316) (lf 10805797005) (lf 10805797005)) (node (lf 17248542897) (lf 1022401787874983958) (lf 17248542897) (lf 17248542897)) (node (lf 17248821469) (lf 8117459183229922230286) (lf 17248821469) (lf 17248821469)) (node (lf 3383707) (lf 1153042462697816112) (lf 3383707) (lf 3383707))) (node (node (lf 1384489) (lf 1116988373153382446) (lf 1384489) (lf 1384489)) (node (lf 13758980291) (lf 1022421580158320678) (lf 13758980291) (lf 13758980291)) (node (lf 909355) (lf 999883789738131478) (lf 909355) (lf 909355)) (node (lf 3350935) (lf 140752388292696) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1646725) (lf 3383707) (lf 1646725) (lf 1646725)) (node (lf 131404458745999) (lf 9371954913417183887446) (lf 131404458745999) (lf 131404458745999)) (node (lf 16443482309) (lf 17181728990) (lf 16443482309) (lf 16443482309)) (node (lf 2007267) (lf 738678303845810208) (lf 2007267) (lf 2007267))) (node (node (lf 12013723795) (lf 1117010364258517078) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974287171734) (lf 1022418279878557708) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 122610245001371) (lf 999881590177972238) (lf 122610245001371) (lf 122610245001371)) (node (lf 2056315) (lf 122056797028388) (lf 2056315) (lf 2056315))) (node (node (lf 2214813711) (lf 9150503889449974857772) (lf 2214813711) (lf 2214813711)) (node (lf 14161600707) (lf 140754333909014) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 999881590580625428) (lf 1892455) (lf 1892455)) (node (lf 3293455) (lf 1153042463234687032) (lf 3293455) (lf 3293455))) (node (node (lf 12416524453) (lf 9150503897146556252218) (lf 12416524453) (lf 12416524453)) (node (lf 12249124504285601153036) (lf 1022438073504071728) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 2056395) (lf 738672806287671318) (lf 2056395) (lf 2056395)) (lf 3490125)))) (node (node (node (node (lf 1335431) (lf 3342685) (lf 1335431) (lf 1335431)) (node (lf 12550758539) (lf 1080966172667314234) (lf 12550758539) (lf 12550758539)) (node (lf 14966939791) (lf 124807857881148) (lf 14966939791) (lf 14966939791)) (node (lf 7584210991) (lf 140747555176470) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624369291) (lf 918829990421299246) (lf 13624369291) (lf 13624369291)) (node (lf 132503030833321) (lf 9372063002007264231514) (lf 132503030833321) (lf 132503030833321)) (node (lf 122610110881943) (lf 6493974566855176880140) (lf 122610110881943) (lf 122610110881943)) (node (lf 2072821) (lf 972865486348320800) (lf 2072821) (lf 2072821))) (node (node (lf 3825410069) (lf 138553498591328) (lf 3825410069) (lf 3825410069)) (node (lf 105015911276699) (lf 78071969841166) (lf 105015911276699) (lf 105015911276699)) (node (lf 16980386013) (lf 7969732108252646506510) (lf 16980386013) (lf 16980386013)) (node (lf 141304358953151) (lf 1153022670817132582) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 11208532131) (lf 8855473077860397006892) (lf 11208532131) (lf 11208532131)) (node (lf 127008023060679) (lf 1022421579755667488) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642341) (lf 792714902304587796) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227943) (lf 999906882167013438) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1613957) (lf 3457383) (lf 1613957) (lf 1613957)) (node (lf 130303739076749) (lf 9150548943038434689100) (lf 130303739076749) (lf 130303739076749)) (node (lf 16174915729) (lf 138003609010238) (lf 16174915729) (lf 16174915729)) (node (lf 13577312605488510992432) (lf 140752387751958) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 96216999387275) (lf 981886979388424199) (lf 96216999387275) (lf 96216999387275)) (node (lf 4094058533) (lf 1080990361923141732) (lf 4094058533) (lf 4094058533)) (node (lf 1777753) (lf 999895883695128588) (lf 1777753) (lf 1777753)) (node (lf 2023655) (lf 999917875270189088) (lf 2023655) (lf 2023655))) (node (node (lf 1269787) (lf 1144046255204073477) (lf 1269787) (lf 1269787)) (node (lf 17114325179) (lf 1022413882368851988) (lf 17114325179) (lf 17114325179)) (node (lf 193520556802136) (lf 855761998687207438) (lf 193520556802136) (lf 193520556802136)) (node (lf 17249018097) (lf 972874282441343024) (lf 17249018097) (lf 17249018097))) (node (node (lf 10846892702916925472774) (lf 9150422825756193669166) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 15638012103) (lf 1022421580024102948) (lf 15638012103) (lf 15638012103)) (node (lf 1117024664621465800) (lf 1153025968144105492) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3277113) (lf 140752388128836) (lf 3277113) (lf 3277113)))) (node (node (node (lf 335897) (lf 3506547) (lf 335897) (lf 335897)) (node (lf 91277957943850287122169870) (lf 9150621000632472748108) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14698569923) (lf 1022438076188426328) (lf 14698569923) (lf 14698569923)) (node (lf 958563) (lf 122056125939738) (lf 958563) (lf 958563))) (node (node (lf 11879456909) (lf 1080976069681348684) (lf 11879456909) (lf 11879456909)) (node (lf 16577405079) (lf 9372063014101892137072) (lf 16577405079) (lf 16577405079)) (node (lf 16711950553) (lf 999880490666328078) (lf 16711950553) (lf 16711950553)) (node (lf 136905641238713) (lf 999895885305741348) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14832328845) (lf 7527109346167288709164) (lf 14832328845) (lf 14832328845)) (node (lf 17248493729) (lf 1022418280549646358) (lf 17248493729) (lf 17248493729)) (node (lf 9445746397716005191840) (lf 8560262105793049591822) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3260681) (lf 990893079265771576) (lf 3260681) (lf 3260681))) (node (node (lf 7046766631) (lf 1135033561612337198) (lf 7046766631) (lf 7046766631)) (node (lf 1794251) (lf 1022438072832983078) (lf 1794251) (lf 1794251)) (node (lf 109412288176133264657432618) (lf 6125039690877872898070) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3227973) (lf 1153049062720471132) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1384601) (lf 3506559) (lf 1384601) (lf 1384601)) (node (lf 8781505959783715651726) (lf 1135033564296691798) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1098999269854691524) (lf 5903597691702104670220) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2023651) (lf 1153011675298037792) (lf 2023651) (lf 2023651))) (node (node (lf 7748434236364146507923) (lf 1035947769988956250) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120639513) (lf 1022424876948422668) (lf 8120639513) (lf 8120639513)) (node (lf 9224362949183415074970) (lf 6789095451536813932558) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2072827) (lf 8560145024297365651492) (lf 2072827) (lf 2072827))) (node (node (lf 4228128783) (lf 9371909854331165917228) (lf 4228128783) (lf 4228128783)) (node (lf 11953940559313576148996) (lf 1022424877887946778) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108203214782563297027211302) (lf 6051252713483388846100) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3277077) (lf 972881979022753852) (lf 3277077) (lf 3277077))) (node (node (lf 15637881001) (lf 8855401027962940342330) (lf 15637881001) (lf 15637881001)) (node (lf 14832738501) (lf 140754334122032) (lf 14832738501) (lf 14832738501)) (node (lf 1941613) (lf 1153012774138593302) (lf 1941613) (lf 1941613)) (lf 3424599))))))
set_option maxRecDepth 524288 in
private def p30291 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d9e438877a89571d9c2558290a19342ec3ad50c790122184862c7930329430e21c86e90b7a1394042804f009a19f434482f4a05f40bc3b350c1875210a285fc443010942f634c885d90d22174338477190de1dc285dc8710ecd42e609c80e30109230e33a867d060e1bb2186d0b70bda230c18681fb0b7a196a85bc67d0cea16ec85ac3c70dd50c361868929125610e404250b181ca0212461c30d0cfa19d437685bd0b76305461a88c3065a0b1c4cd90b516a9230e38288c3118242c404280e506d942d62fc82a306da0584123430d8cfa19d461a830d0dde305409a82c716a942ce27286eea163230c46090a8a15f01940d887990eb51d7e3af8103109a1dfa819c0652066202a856c0db010942ae09d8084a1530aa41538084a14f18ac13f50a58dfe14947f650a38632427c278448985f20bc407a812d022112062408679091142861bb837108fd427e3e687d9103540fe37f903e94fb1bfc34f8a7c8fff21a43ff509d81ce021284dc7d90f994266149827aa12f0a4c13f483f90ae20fa823c5df208e1f2284ac3a70b11424e37c83370e2d42463558712a11f18fc142827aa11b1124276508b889213aa844c6fd028a13ba832c72f20c9421e4118542a10b054483850838d52188438950818be61a2c27f507f8cf60ae423f8387005d41f631b85fca0a7183439d87089fd30f14042450f87b2114c28784fe9fcf1c147f3832b1fd20ae415d9052a0f740cc0324fe78e0a17ec10e821f1fcd1ef643087bc901b20343e0c8210f8141e62248492a0ef16142e250758c3a1c4a839c8490bbd418630883df20c14146382868f05720aec8288500a0e31c1410c833d0651417e355844909221c4c82f87fea0df19ec3478482a0d7185c835506d842641ae05b8246a0d321dc40847198df21c62833c3a71fc54196382900d8d3e4032415c33b0e0a0acc19347558eaa20aa831c69f090512ee17d828506c5115622a8457005d12d625d86810969418631485fca0bf21a443d505d87c20f7401747158df21aa431087148aff158c2bf505b8ad218bc1d386bd0b1d41662b4856d03a9415e7f8871290331d5440c505590e6204a829c3e520a30f8c01743db87b60f5c01747538ea6204a827c83d10f541362b5856d005d1fd642b87f48a3b1474309870ca0973fbc42750498c2e40a2822c6f90e2940ee1599044907b21a441e425d840a0a1c12e43258be217b41924845908a177a38dc71b20760972823c857109141162f885ed06760c92821c2a30485410605b82488e271be4389503f8a321a7c38347f389d60fdc40888770fe51eb642b87aca07b1be4104833504c21c6c81dc7ad10ae21f281cc6b5206f0c1c3785035860201943df9033909a1d7a2c0c2b70d2203e41794269809e160413481d4a06300f40f6819f036940be4388790a05b1b040884fe38d7e3f8a24ec6830d1e12ca24bc497093a1a42815c03b026602122c3c5690b0e17f2137c26f0642069411050298e0a084c2fe50278c5e0f542fe5025809e07c4042502382b6360a810c3d90bf912ae43887ae894b12ac2528690a03f01441df80848b8f0f2437286550b8d40761a8835b06be3d2a3ccc8710f311f9e43787e6a0371c0435790198c6a0d14393430b86160c34042500187920212285c4530a161c0c2959000a02f18dc214501590ee1f0a809d0070a7d1d4e3a988789fcb3f9428047c58df21f143e587530eaa21e440c87130baa13ba808c615048d3fe62b086990c123fe2807c6c10d21402e38183d909fd0c4e189900b15a14036292870aa0172b4c802c525200940260a2831ca00f3fbc41150058d361bfc39b870aa0071c0c22c853120030f7c27c4feb8e06116429883df0a012afe43c8a9390e61f1253ec5250e0d0c4e1898695157d1d5e37f85250e1d0c4e56986ff15aa0c4c513875706620ce44ee82b304320c923abcad50d461be438b887f0eaa1e3443a875710c6208c1898a2715a61bfc53e86cb05f60cec1598327064a04fc2f49001031e0d9c7f581511525400637f85410a06062438781090ce60bca53ec8750eae20bc37f84bf098229f434f84510a4a1c3c23f85ff0c2a0dec55f899f0ac23fe60d7857486272b5435186f9066e1c5c43c87530f8a0c4c7fc813f055e0c5a7fccad50d461be419b871710f21d4c3e28ad31ff2397418c8209068227727fcc6ff028a2a4c28b90010e1e179c22984fe86272b5435186f9066e1c5c43c875310b62b4c37f8ff9027e0c4c0a28a930a2e400438785e709fe2afc22385610ce1400637f867907be13fa7fccad50d461be419b871715a61bfc8008ff9065a267c30a8fec9ff321e43a988130a4e145c52e8ff91525400656a8ad30dfe140c34f870f0c2a3fd44cf4fff85663ff638283249ff7051410484ed0cde0c727f5c2b306763faa7fcc3d109dd3fde37c871710f21d4c40983d10c163fcc33584ea9fd71c147f583249feb1a8c37c8207055e0cb419b83150f8a1d4c43c87169fe71be431182050e2a3fc62ef8879108b21cc4224fef90ee21d27f5c5e90e0a3fac2818fed15a53fae5698705064e04fc2f486fb1fd613bc1e88a5d0a423fb634f870e9fd708644ee88130ea621e47f5872f15a93fae31187130d461cdc5684fe989fe1a3c1954fe789fe3f9622f8461005d3f8e2b4863103a6163a2e0c6bb0e5916fe2df80830b81) (ReplayFast.packedGroup 6 0x3fea434c04b2205219e00d90c08913438424448618e063f9242fc6232079216637e90088afb158c2be48578e0643a242ac61121bd09960278264909b0acc461484b8df24232423c6fb2115097630f825c9063185c820482d82ae408a18cc6fd063115c62b085708af7158c2bd41b1806a06c21c0c03707010df601b837c86ff00dc1bf40a9806202a2052c0310149029e01880a6815700c4055410b808a042a05ec0430179070602381c08387011c0e141bf808e06fa0e3c047038d0e0e01b8382838b011c0e241038066040a1c8c04907210e4e0248392871f01241c7439780920e5a1cac04907291c5e37c87168ff721cc418476390ee1d8a3f6c8770ff51d36426874c8fc321343f047a1909a1e823b5c84d0ed51ec642687b08fd721343f6474b90c21d2a3efc8610fbd1e7e430879e8f1321843c4477d90c21df23ecc8610fd51eae3ec87aa900720b440147f7905a1fda3c6c82d0f19210e42b90729083215c42a483390d2219a3dbc8690f6d1f5e4348832889f1f5c227481f8fae207a3f2c7d70fc920863eb8842901f1f5c40747f18fae1fc240ec82110811f4e41087d28f6720843d947a390421e8a3a4c8710e911fe6438881c8fbb21c43ee474790de1d1a3cdc86f0f3519c642f86708ec7216433845df9096177a3b0c8470bbd113e3fc844e80cb1d8c032475b8ec201923acc75b00c91d463ac806480271d44009474d8e9a004a3a7c74f00251d2e3a580128e931d2400947cd8f9a1f64440904490270cdc0a283170cde1be418c85dd0cd2175c822887910e6204c27843158dfa0c5218ec6fd06390c5e37e831686371bf418d44ef8df613ba278c6fb09e113ae37d84ea89db1bec27645738ac215ca2bac5610ae9189e380862690eb15a443a506d8c2e41b2829c6ff20a540b6026902c84d307bc1344fed8dfe3fb2806c6ff2019147637f851c84df027413745c783fe171a80cc7012031075602781d4875301441d447298e021ca2393c7010e4d1cae380872a8e4b1c04392472d8e021cb22e0c7010b8113f638184fc89f71c0c27d45018e06140227cc70309f113fe38184fe8e171bfc38541a98ada06a21bcc56b06f1163e2b4858e8223013408840c58096031205cc039017116362b4858c8b1715a42c545898ad216220d9c03d036506e601e81b8836b00f40da41b7807a06da1c5c03f07150c9e382832686531c14194432b8e0a0caa387c6ff0e1d1c3637f870c8e131bfc38447078dfe1c1a287c7030a1d438e01e90e2a1b7184486d50818e06420282cc04f20b1406e398901aa20f08ac1138cb48e8f1d1c00951058d3a1bb2881c0c50132026e04d85fca2030ea42b583770d2143fe34880ff21f543f62fa821f043a1a4422ec45b08ba00ba87dc5f50be6028482650f982e605b404880b88afb18842be50f78cee19fc37547c38ad2074c3e150f58df61bf450750f38c1206bc11750f18df61be455050958d6618a42b485b1212912d602884b4a1df15842b18ac0a1671a748594fdb8d521aac53f4fbb9fb63c342b78fba89b7043426d50ed8d661a7426b86eea1d7188c31089dea183009c1f090c08deb114424246f38de619cc37a44db89b612d2874c69d08a61a42873c6b521c20be41788489021a0c2404250e59cfa36141648e98a1c701b400f81b4a1c3013402782f8a1b31a7485a50d5860e0d041b250d39fde20ba7bec11f206920ee01d803f10753b462b487c28f53215c3d44d1b9df236ec1648f649077137c24047c38b621ac443a430d835e3be2033cf830ade3df200cc30d0b6224bc2c88929003218ac86d88990536406c4a881af0c421aa437c86090ac21a642b9882f10ee1f0c41d83410afa06ec13d820304322324157832d066e0c5200cd0d9060e1ad4459807500ce0c342d8801903aa43542c889290ac21a6468d82f1055a0acc46486fd0412434c44c8609065a15cc41788770f860ccc18a4d1b916601c401c801500ce00f41aa833b1192092c0628899065a3b4476c82551a35437e151824aa1bb114c24350d9a1b20a6c1a08368906b0b343dcc83510ae1ee286dc039007a0a541078244a1b322cc86a8929061a1644183836d0d32158414282a3113218241028573106621a43d3822f065a0d9c19d88c8a1af20cc43487a6a1ab24a40d7889921a70a8c01e8039049543460d78bbca19f07645f150c9a1920192866c065219202aa461c30706760bc2313c6270e4d0c3634e830c914718a432d48758c4a162a186c30d10ea254435786270dda196c1a7872690eb10dc48e88a30d021a84358892f0c421c4c43a8877104600ec01f8485090e12fc281853e914700fc21b842f0dd6135c47c84bf11d2247401d88a31212114c289848691471be41e884490a0a13ac408c81110ee208c29f48498c560a6c32d46f7860e1ad437645f985660bc2186c8a3007200f4461830d0bf2195c122842f0b62158438187010dee1c14474860712122544464892f11320f4410386210bbe212442b8817086e0f4448e90cb8a0a4222861c4d70965202642b88348ebb21843ae806489a3218440484d0a16f04b4042426584ca07523c2c86f0f09216e439885b0ce1228e46190b7087219f433a90c30dde195c2f6830a8ebf1d7c03245ed98d22ffc343867d0bf217b4026804b009e01445bb8b3317ce09f462e84b904aa123c451477b900e)) (q (ReplayFast.packedGroup 6 0x493e825863ca49b0c4c55640198b7a0064042524b888a492606d8428a48f03dc07c86d38dba1b4c348524581f203dc3485243842e073c920c63104f548fe01280d7039a0312907c12f241d48f63e08780a4770eb41b78103244a0df291cc579038148de00280a6a46b033c018804501d61d7a919c3c9088a191e32686470bf948c6031805f00b6431e86384ca9c5b0dbc1be4797820212122d0c049008a38b22cdc047006a06742cd81c10f361e5c3a885a103611dbe1be87e50edd48be1da8872a45b039c2224fd980f2139a794cf291fb148ae2038444a4530bdc22252278ce61a0424152258fca1e0a857c13909cd166e01a859b0b2642ba911c3b10eb9488635f863103a6162a90fc5e70bf6090a17bc3fd081217f2177c2f70d060bba90ec12101d6123c085521b88ca11c434851ef81aa47ba90cc2230365485e07d8690a42b03ac0815213834606d2908c0290369483e2508110a41b0b7c1698690a4170b9434852098ed20292903c0ed020548167f68744a4071d9c0815201833a070a8ffc089017947f6346867f05e947ee8228abf062947e60fa81b4a3ef07dc0d951f58d6a0bc28f9c5770b893fa601f8fe8a3e341ec032878b0fe2042c007838ea3df023c05c4d8b9b3e362c1148c8ea3db20cc36451eb900621b28f4c6a7098212428f3c6fb0df22a7a8f2c76310c5478e6288bdd0af231928f0c20904bd3fee1dc8ffaa3bf20cc43d51dd847206ca8edcb5105962f2a8ecc5230905475e38c9007a00e150a193c513064d475638282b3201d0c9e2928326a3a73fbc8d851d183b641028e7c6232089343e0c08d0ea39b0acc1794327864e2a628e5c76b0efd471683d91c4a3932a940d7898ca38f1a8c38b51c59016133a8e1d0fd1ff94706159914ca37f1aac38b51bd83a60be28ddc0f5022146e633385d509d546ce1598690864f149419351ab9036206484d887f236546a630a87088e37188c38d518585660cec7fe47c58c5e1af41d385888e4306bc34c8572864f1c8428191a9064e4614333866f14622b840a2833721121f142eec5dd06390c9e27482b3067646ac159833b22b24454193815906ce0da4181917f055546de19c8716a3531c8440d8819213621fc8d48a3115c246d60a291b3866e1c6438b85d70cd20c728d8c339235f188c38c51a989d20acc19d91a92357152c3a285390d6a0c1c17984ad094e46ac18386b5109a0cec159870520763ff488a83630bea08740f7869103aa1b5c2c451ab82b20c9a8d4c51b2351464635a9190a35313a419d82b3103221fc29c8ae123522b74183832702b20d9a8d4c6a321061c5c5698339074e3f8c4f14721a32a1c8c2a587210d76140c397873114622ad456e81452356278c29b8a830892130435384ed102a1ffc419849120f20e340848fe315a6158c8d486fb235b1a5c42e51ab828a1aec29b8a830892130435384ed102a206c3ff8833213641e48cf81092353198c15686cb05f60bca8d3c6bb203146961998e64a3471a9442e51a1856a07528cfc333041221628cec30721d9466e1078246a333083c13f5197819e02aa8cac6bb22d70d0c8bb5127828a0c6a390c3250e420d241598503224d1c86397873115ba1c841a486bb0e02205c404893b056643841938ffd0bea084c10e821f135211543488693158e18240d785730b2216545698589029245aa8bec6bb22ed449e291912722f9464e0d782cc864b0d2415986bb0649464634e83070ddd45f629b917ca31f1d4c277518d8c661caa8c5c5d909d5462639887298d5e1ca28c3c08f005d461628184eb09da0f440a2852313e9460e358858e93bb188c4ee518185260da28bfc0e706d145f627784ed07a2112451e517b828a0c742ee9088a2f302dc30b820f0526091a8bbc6330e4d45d62fd8246864b0c943935173870e11fa8b8c21d1ff945be2299166a2db18cc396516b874600ba8b4c0790889459e1ef84f8a2cb0d5c3965163840e0cb418d5161840e457e157831aa2bb1854387515b890e04e41e184e6a2b3084c7fe515787b2145427f51558c2614847f645278c26149c3875153843a087c22a51518d7a0e9c22884d30965453e35b862d0e49453619e9114a2972afc38b51499fde13ac8a3c5d50e2545164048570a2870e342c4514188a611fa89fc1511fcd44f606d827ea27705d424951398c5a1adc2c7858903e6172289bc10702e544d6228847e817f086c05f827ea267149423f513181ea40b2897d05509d544b61be87e500c944ae34a8570a2533b0c75e848f1be5449e09f8326a24b1be419b82af208a216c43c5123903219c2890c0970189447e34e84e30ddd44760ff85c2a2371a542ca86c89f531ecc3ad4ec19d8238cc0be8fa8a2333b3c76186c51d35445e3ad87b3051d40268048fe0a22b08647fe511387be114c28984f8a223042c3c2875085330a6414b8084a21f14141e88846a21b114c27c510b8a0a4332884c2af0639440e157885ca1d3149c309870ca1bf184c2938706a19b0f4427550c18c6614bc39250a39a3205f467d508d8d7214dc7f2508b83ea06e283fc1fd0b8541ce150829d010941063ad87b3052140f626086c6a047082418e4f299e5215e47e250099ef21b147eb4ffb86e20ea27f2c6330e49230e2ca86c690ef0aec83f487380624332438c6fd21451c6e37c871a8fe71bec3f9486f8666) (ReplayFast.packedGroup 6 0x3a12252cd9f17da2fbc25281150242047c7008f3f1e62491c9b49244894b32dc6cf80e9003a005c08184a5018e033c0648e851a4e0f249b380851e7e160e095933b1c021de43c2921c894b03a46cf936b05ba008c00e8017005200ac5f68bef0ebe0eac9b183af1e7a11543f58bed17de1a0c2c183a9094a3d0a9b1cd9f26d603a416e875f07563cfc9b18f3b08d64d9c0b9536387560eb479e936726c54dbe79d85c9085e0e2a9b5c04526d63802125c3cb01b9090612085e904954da62519368a6d700ac02480471e7a3c5408783bf0b0a0ea29b3c13901ca4cd29b2c13926c73a147a1842326c147ce1bf87db071f1f9c1c7480781964d0a06ec13901b90b7601482dd1e62078c9b28ed88fd70adc34844cf899e480c40344b18962132a3c3d30f06fd1b7e3728f4685bb008c00e8017005200ac5f68bef056e4d9c76c81d903ca3c547a282dd0f0e16149b5845d0d221b7c83b4787860e3cf49b38ed903b23c5416e81e51e8a0adc9b18e0100c6017c0eb80e90046007400b802917da2fbc3c383cb26d2122c22e810b0d221e2c23887eb1e760dbc8f983928f0f3cf49b38ed903b23c5416e82b726c6380402f80e90046007400b802917da2fbc79f848f02161e1c3c587670fd61154348936f1e7611f40818d9ea6df018c9b6c36f071d4dae1df83a8a6d304ec1e59341a682139a9b3c02926cb075c0da536383ae4d9479882db26c54d960ee81e31e2a40c476c53639e2a48440ec8ed8a6a34d4474253619a4e39460bd81771c0203d4728535b8d8a4d6a9afc08b014d4d7635c853722d94d6e9a88f30a6b307fc04253578a264d5622984fea6a73ce41ac8f46a6a30d7c7a3534f8826349a9a6cf3d269710447a15349a48a04429a3c13b20494d1617182eb0d214d0e20b8d26a6833d0c2a78f46a67f03c408842d185b20b44348533d83f2407a99dc4131e794ce622984faa66f0f1c2ad84e6a44701249115335802e00740425333802a006c042476f801e00241f7876f014d4cc61f780a6a65f4914983437386e60e2a996c6b30d620ea2995c04906de44b2994c1ff0b894c9e317858aa64b07e401f80e108060e2c010802706e6021405c84e1046e48ca04ac11d240d024e04980950bf94c8e24f931aa54f07b4953475f80661d7a990c36f0af20e4298fc519263b1a7c385531b825e46ea98cc4510979037601c80dd01094c5e20784190bf94c561e3855908894c4e1d6836f071e4c461be930f8fba1fa2978c63725e1107620e84250bf909b6131826d0bf94c3607083fd012a02e2985c02d07460752984c3c50b914c1e097849f02214c1602383b10af21d6c3d181c28ef70484081877b09954c0e25380f902214c061ef84fea5ff075401280c4a5fb114426b869d0909000e3f5907b00060e3a800c0e720014bee01b83b320f54be604b904ca5cb17d497252f7809a013c8fe4b45968a2edc60182cb16814b9612492e9048d1d5e30a86770ead297e2c98a5ea19f4b948678bcaa5eb1dfc08152f381aa4bc604780c4a5df00f401c8248a5db033c975c08b01494ba62b691f8968b4ba45a282c516754ba616382c917794b9e2ab922aa5cb07940ef8bb2a5c74b8c5fd81db17c54b8e0f481df17a14b361de92cca573095459752658c024992556c56d25712a8e9718aa30b3e2ab2971c5950b322a92970d0150f694b7e2b78ba0a5bb01240228b68a5b7034c82052d9973214f460644b78cfe1a2c25c8411096d4b5e33f868d0ad215b40ea834d05e54b562b692d383f206d2968c44909d94b3e40e875aa59b15a42b5849b07514b2e1ff92c987820e2a963c29f03fe196a95ac03b25694b165e58b51059230421c1c0650fca0e0a961c3c101c2100c22252c18ad201bc03685c2a457038491552bf9f520a3295ed03104f542d633f8677079242d295dc3bb08514ae60fb81b4a56f07bc0ea52b581e6024482652b38ad2020403f85c2a563053c0a5802ea55f18743519044a0ef0efc83b52ab808a4aac67d5033a066132a406c301101a133a956c5e10bd209fa955c0471a4a0b6c69e90311a424aa61628d48a0ef07cc83b44b18fc2202a254c4a909621a42905d02d24154a9e0cf81b2a3d311248f4517185661afc17942b9857245c2952c6170491497e34a925ea5231abc948517f81ca45fa36dcccd1dee08a47a146d18da21b6c34852a386ce19641b152a181ae448294fc6530c9617f2828c68f20a121862fd821d043e218294ec44909e14a6e151865aa4ab4954431529983ee06e294bc69b20a54a560c38d0ca52704ac0885291867e4a3e3988726a51b15ec363838d097e12ca2cdc1e50b354a2e299872ca51349d431e5287908218f2828c50107ca4142862c75d21894a1635a91b2a507167c3635281858a15ca93fc5111fd9409e2b49026a1bf1a7439b90dea3671c148d9527da4ba15ca93dc0d1051a029485d87aea4f3497436352778d9249d64198852a4e7477c822514f8a5e453a938c57107e61fdc41b526f83f206e2936c3c5071549ae30e86030c790c561038314a4d31644933c2850c7d499630e86a30b3e493c822525b870e0de2428d25b10f91fee3fd8850a3db47b443d52638b3e15cc92e86c8a4c31144273525f8b3e15c292ec7fb10c945168a2886aa4b7210431f525988fe495e34086f0a4ab3fbc3895253a0961c4a928c5791fbd))) (q (q (ReplayFast.packedGroup 6 0x4e7e56e8ac70b2a2b4a9cec59f15ad4e6e3408500a4c7180493153998ec620ba9cbc37b24bd4e5630f863e9c3705cc06f90f89a87350c750817b1c354e4e02883a5005d4e460f881d4a71f164c56d538d825e0442920c1d3248146f635f91bca7171664561538982760bba9c3c83f0afd44be8488449225e21e29c2c1ff077e1722668cf01045a33429c1c12d02214e060e986bf24420bc42c882fb0d9149a6318827b24d2162a9bfc50d08c34dec95884fb09fa11849bec3e5005d4dee22f83e309f14de61ec80b726ef185c20552878c02167c94353758c22084c12153738b3e4dc68f692ae90a3187430092af0b3e2142847c6312442074c2c8908ea6df18ac10782950c2209ec8188242a6d7084c7ff52a5841e18442fe4871828a1c6438b85d70baa199c43851f98c2e4a948fc8246a4ef49dc31f50bf888242fa18ac2af065a0c52406c127101948a60709228803316ec00c51c38e0a470a43bc68f10ed4da637c936880030ebc00044b1876612c2992c3c72649133e09084cea6570eb4995530583be4c1287ec70521f9440602891008fe70f443f9486f8dfa21ba001c12700054d4e1db9352838b077c0e25235822e48d228ec73d0a393cee0268f3a9c5b07ec7165321876a4c82963c611258d4cfe08e8102a473077c91c511b8d4a446a99bc139266d4c26094933ea5e307e4984525f8c02497a972c5e325c947fe06491fea3bb07d48ee457d8d5215f2132c1ef04c9213635a884c9c03035497847398e723802955c04325554da62b18ff10e2934ee0bd8d3aa3370a548cd53678d7e163a855c1fb21554d961c58027017147c60fa81b2899b0f2432b81fd0b9113262648061099912961e285c488d311a423e869080071b1418040018092123c8f88003000212929b1c04502361d729b0c1df0ade4d6e0ce81b084eb086c13a809aa6a707ac9a8c1270eb9001e01b87df0eba001c1be534f81b244829a6c5f10bf610a29a5c639052140be8178194a68744e42df53418bc217c4121533b85224cb63d88794a46704e40728fe88da70384369500183fa400290ac09f013a17f2901c0e703fa195c15550b186e20e2a853c0e5088940fe201838a9fb300b40d94f3d8c520f5430785fc9e7704ac85844b189620df2798c14d0292413278ac26d1ca303644344e2d83ee0902700c60d207d0a0603e8fd884f30a042f8827897df187c12f480791021c623e0d16d06b23f923c0c2b306764562370c12b0dc2044423084f88b070acc19d85828dc304ac98191bb09fd14ce22c853309f11b7e14d90a68c4f19ec1794583860e0bca1cac11524290b7681693030d21092e256811081ef1ccc313401197da2fbc008808300fe39447008395091603dc79f86df268103de12583af01ee3cf2125c24b1ca238040788d9f00220b74074934b1e7a01247a181030ebe1e0440387c11d0a0c0c798830126b60b247a281f91db10e561ca934c81ef394470080f7002201fc041802b17da2fbc2c18f45076e0ed479f8f3b09424d04996921a8b07394470080f11b3e160c00846d3880602e21cace511c0203dc07c801100fe020c5f68bef072a0ebc1d683b11e7e3cec7a286d308e24d042519244872b394470080f11b3e00441ca8f1503e23cc40f682c91db10e567288e0101e2367c00886e1072a15e471646e19ca2380412580f11b3e03a490187e88497394470080f11b3e004403f808317da2fbc090811f1e7e3cc412592450dc24d0424f8f42a43b4c9c1d4521781fa485a908c089242132de0648cb69ca3394474293532466061c69341c584b60712908c0c9014d08de11b85fc9c5b3d142c1c1f903fe160a252c78b02150046082801089370ef404240119b3e38b40088f4509363cfc1db84a505ba03a43af804900864d3c79e4e2d818e484400e8017243a02140958e85019638b2919c4171e8548761e08f3b1b3e129424d8f3f00223d149a58f3d06de03a40148103076e1dfc3f0837f0ade06d476c521180223d1424d8f3f076e12946cf82dd01d23804022875f2422123c9a6521182061e0c40783b7099e132c362819326a23cc283bc7510fce0e5224dc49b1d0a39467288e2da6863d0a0e2c57903891b7e7a386d58db21b3c92244a59b3e04740908e851e7e126e1e3936684971b5425193408023367c00e849b002204740908e8504963cfa008c49b24223b646cf801d002e004479f83cb04963a14252808501aa4d82252c13b0949004636f849b1b3e0b7407481030ef21dfc3cd87e1243a0f9c2018f3b076638b41be8f3d00220efc83b85c51e2a15dc0e1521da422126c6cf936b01c2008c05c921f01d2040c3bf84bf05ba0f2490e8f3b24664bea326c64d0b9148ce01180b917da2fbc24081650a363a1491980cb041e0314693521d80560e2a36fd2110dbe1fae6cf85839db212961648f308937129424d86d71e8d126e6cf936b196e129424d8f3f02420f2407481030efe0b7401587eb0b064bec9b74583a66a3cfc06780c91d0a160c69347eb81d20484081877f26d60b7401580c725f63cec2e486dd887e0e2a24dd36b05ba03a400e801707961b742388f3b0fd6380408a921d010a4d04063875f075a3cf424d8f42a43b045416e813926ca3a1479e83ad24691fae1e5936b05ba03a400e8017025e021406387eb0ebe0eb479e84a126811fae1e5811d26ce) (ReplayFast.packedGroup 6 0x52e669e8e1502f63a6aa5bc59520794eae30b93aaa96b1124a59c14509e152c62088378a07b1a9c81e519b8c22466a946c6a525194a6e308929aa95f3d342b78ee2a8ef16542cf8ae115b61894a3b4851866a2142a56c23101a208baa55c5590ab63b328a4d069229152a629684b2a8931ec414643cd879a5122a53c6a32836477c94154a59f5a05fc6b154a38f8a259aa50d2211399526619a871886330cdc18c4801867e03da033c0671ddd12564008494a91b187438c54858b26519280cc735203150f61df81f90b914ede33d8673276d430639a90c0a86350c430882950392196c1e485c4a7ff035c06251ed8d4647b4a0d52cf8b32164c5654a2d89be1a7437745afa59e16ba515d013283528a60bf8d66944f0ef41d449f38d661bc24b3c9f312ce51bc5154a1d870e4de24f9c9f3144e1814515900d143a1cdc3978a29145a493e351859f0c3a493c83a5133a87a0fca504c2a320d527ce4f98a09268228aa509c2a327fd27ce4f98a2a93fb11fc0b1848493e7521451694a114521a8ca468a13293227cc1e88505201a1cec513861d226644bc22889fca9434014515549f904a208c82a8fef2216199c38b5485a90a4652a4ec3430e4d408690a9020a937472c1ca5499a2aa28aaa4bc18f0a85525607a9493812e054aa48c10709015236a46873d14554d661e49358a91f35ac0bd8e3ea91b4034515548b8e5e43a2a44c5910e4129f63068a7ca267180c34f85050e2621f443f87f50eaa0fcc29f837b097e44caa43c3c1249552163978a2a8e0f1a6c3835483835e3bf28a2d11b0b2a4512891c6fb221e1124891507d843241f2a40c7b3051951fe1bd8101090d51f6075875ea8f70f444214813866e204a9fec60927f938163818e04800707ac00151518a5a45429fac34127e915fe354857e8e431824390547985260db2a3bc5910b2a162456d5475814651c2a39c07b0b9151c61e8850507ed20d63048721035e20d2307c60f0cb551be292946d8c2a3fb2a35c11d0ebd51a630a870ca7a31adc9e852c785464b1aa33c32d1361459e29a9166a8cb186c31e54639d5605ec6a55461868a4d72a2fc72f211947962b091e5250550b635e942ca8bb179c7f645dd952641542ee545b8c061902a2cc61d0c79515e3018978a8ab10542fe53a387aa102a013c0272745514e80184e6a8a304fc0b8544f8a264ce2a26c483090e13741c545dd8bba13c2a25c19f25a551262b086072885511e291816c8a030f7c2958500a1970f4486554458bde102aa21c6fd0c46082442154418dfa081c3028842a87f497c941943d86f612fc23f52838d2a4a0a98fc73d263d50ee1e18486a8730f0423f5437840e2572a1ac6950c0e15caa19c69f20a521c6260853e9027204c84d888110e150c6107862b052a09eaa17d09b11021f2c40c8449208a1754278542d874e12f2a15c60d0e762122a14c19b06d1509e119823b0bf95096312858ca73716cc35e8625073e162227ec15109f912ee30d84ba9fcb14d41ef939b1fc9508e308865aa767167c9d95421a726163a84bc635212d01e603c82aaa83f0e841bc5387a8124aba9a0c51728154b1e0fb9341258d20069c38800839f085c0e752798b3e49e492f541d8b3215eaa0dc6a320e91d4e42587532121506630e9090a3171bec389887b231621e2a0bc5690b7e31ea86bd0d721e549a635f926886d70a1417d836aa82b06bc39087b98f720b3a970c2af040e06bc18d92e1059d504e19b8314a8230abc35191fb866a188c10491fa857b15cc15e86c8a81f18143018970a81b217440a84eaa817183439d870ca7630c6c80ad015105d176e0a286fd233e176c3e393b109e1380e70185ef0a65502643c8a930629501e14d8278a80b400c0ac8feaa8071454801537d8be2091a9bdc68f27720f8c28044f9a6f64df427c5401829e0f9428053ff8c22091a9fec5950e414fee19c8fa68aff18842bf53f982a220aa9fbc6bb1d0d12ee2cc93bb097618fa9bcc51526f14fd6107829324814fce3008842a7e305b40b9809102a54fbe07181ef05554fb61a1935ca7d71aec1a180f6a7d340c413e53b9856a4ee29f3cf911f3a1b147b253e581b644829f1c6b90d214a2e0a88fea9d0f14d48b64e038d724a2a694ce871c0605ec69444ed828a46ac276518b90ba41548c553e18d7e21d29efc43f20494a9631592a4a7bb14d49d253db9d8635840bd8e349fcb14d47f24ead9a9a388c0bd8eaca7b3083c83553d7827e05b29eac9970b2a267a0b5c18f02d54eae9d5840aa7a706ac12053d18c5a16229e7c6c51d494f363fa83f2a7971afc17853c9a3de05a28d1c563234543f636090fc89fb143427e52698c5e16220e7c1cf24d1495e33c9256a78f1ac42c453c58cf61a0c37853c38f3e070a9e0c04f00a2163a828c61b20a14efe0cf82f4a77b067c0ea53bb8b321a9436449bb936a1f144dd53af8ac64eba27ec3df0a5613f29dcc2b7005d4ede0e982f0a70b48849c28fe2a76b020403f85c8a767497c3fdc7fb0c794ec62ec885ca75f1ab442e45db8dfa205440d885d2136176c18e53ad8a5e45b29d5c5e70bf609229d4c03d007209029d3c15301e605ca9d2c635069a17029d1c02b02a5408690b81529c0b183c8104d2d9a5a05ec70253a181be02e26a2ce1d02f6351269dce991a76384a828c5990c7d218643090510655)) (q (ReplayFast.packedGroup 6 0x2f2c2fa85e30cee461461791db23524754384870f06a60d740ae8c4117f62e34113831112dd475656781af136146a661785f50bc61d5c121824912aa28e41a792b518820c445c6519da15a00ec082904d020e1a2c33b81f320b23fa423f815d02ce030c87d516ba2d615a42df919d261140be81780a6816317cc2f180b0989315b42b58c48a2d719fc34682f323fa0d048685103979a2ff41148b0a98272f3460982c916a543460f99058a15b15a4827c07d00f6170a809c0f1005d2b662b48ad898934ac48404ad99892167c2c98ad8989315a49c58acc980706bc4d54ad5978e15bc62449438786120a49fc009267d165e564856915aa17d42f1856d209e4614519910321a2165c18191d5036a404a2cbcac9127e250c2b48ad5215a300c5ce8bed185e07ac09180d30b2a165c81a50d1a2062b242b48ad50cfe19dc86891a9069e0d5c8b550d18bea46145198ac90ada0a5c14981b313560cb486851a98bea46145198ac90ad22b5433f868d0ada46a44d591d524ff4adc17851d585f60c1c16686950b2a0cb41578834a20715a42df83070bea4614519910323531d5c57051a7978631642b78c44a31b03d497c516b8dda0b342ca8c7aa1bb19fc2b486770b7e07cc37783cb0b85413e0c7904f0bea461451990dd22064b5497281611689440e2c88ac90ada26ac74e86090d322d14157832d0202505286ec18f209e4374166867f0cee1bb439b8ae0a1bb17d48c28a33159215a456a86c30b2a16fc61790ad95c21d5c19689aaa09f2b242b48ad50bea178c18385bf059a2ab42ca8bcb175a06bc1ad9013848626aa5f1d2b917c5403e16382c91de93fc61e494c68aff12e41c6857e95bf0f1c856457fa106413c2bf493988a224e256ec4510d3e4752568d3b9201d16f62dd85bd01092b16034806f08892a061ef8a80952f18cc1ea842894e7404c38948119022443a461c6a511851ade31686b7278129362d893c6945f00f499e49a78e7e1bda49cc69d23a924d6136886892670cdc8db8abf20450f4e1e984f087e30fc41f6884290c31ad442b449b80a2126a193c3d5070e507a166c933145e0b3454b8939126a2184193913e90c324cc51782cd152e24e449a815110c124de289900292672b7452682cd152e24dc499927f0c2a2b1411789a6949b437456f83371499298e31989e1868617024c7c12d23750b3656e852515ba2b14166946f134d0b3656e869f15ba43744c78adf13c228bc16681af065a088c293870f14c6178428290831dea2b4435f858a859b27845178937126608be43d87b710fa1ea44048609040e0abc1968699035e1c8411782cd295a0b3c2ba83b503d23df24f0d0dd15be2b745398ac50c12440c4f08623040a1a7c56e8ac50ac2437456f86fb0a4e298c1e88ff11499440e10c8ac5044606bc19e8add21ba2b7c539898f05723ff40db867b1df6149c2828a62a1bb520c56e5099827e20aa55dc52302e5263e4c783f90a162a5c55d8a2f15ba51bc4d3832d10252aee56e898f238227843118a7307f2146c2858a970df651b48529155134e17fc5318ac5040a29341e885611fe1263e1fc8adf0686263a4e9c52f13a52ae631082070c164da2559c1fb0555263e38886bb131d2a9e9878392951305dc6a74a818c6610a2539d1c106722782526c7190e2e1c5431186ab15a227848338a80942f1124a1785dd063a21e42eb904493a71cd48c6498fa75a2b7a48cc715209e15f2440c3bb07511d86289845322cd0fe655c83f91232285c3b094bf07f2246450b8315213622044e994c48ec31cbc84c43f987f22a2448c8a170ec22ae428b9469131e2a9c304832d055e1a6418a81af0f921f1c40487b70aea0b3c1bd81010d3e4372392c68109ea1c923b0c919142e0cdc8d38aba87f3440c539845115721a7c1fc8abb0dfe246450b86fd22aa414c5268ab307a21874301946f0a4a42944c785e3040e2a9c2b085df0ec21eac3eb86c10d220ad41968699035e06dc77a823107de15d2881cab9297e2ae488194331565440e48c8a17040e0fe455d861d212221ec35584491572246450b86fd22d617641e88a4d0a4e1a4c881516b87f22aec30e909110fa246450b86fd0d422a9a1fccab907f2184c52683d122d6517c55c43f995721cbc1fc46a18ac24fca1fcc3f90d42263a8b5ca730892530440c89192966285a350cab9235219cc8b543f987f2246450b8207055e0cb4a6486a110bb1f1c89346a195721cbc48c8a170dfa18cc8468a7308922174350949ca993158455343f995721a4c3978708816302c420543f587f217341fa54c78ad21712a62c72f1575274e48c8a17066e274aa61c8090e41530655c948315761f2c48c8a1728de504c4c754bfa8de263aa41c72f2019426619b8abaa0cb083c84c4919923220aa74ec1f90365246648c815115112abe69f8e9d02f6385a48dce1f02f6352248cc9191576419455c49198292053419d871109d2520c417891b12320ae40178781131e2a9c30481af0d322abc2ba905d0a720dec22e941ea90752fc7f789d2955f52fc3c0898f154e06dca4149d38e321c5c84186230d562abc4e9906714e552fe55c90651576470419c89d2a13318d484c54bd812200ba3e6c66f0cce0cd43e69022a87b3f8c0e9842304f1469e19991a713a5162e953858f287a162a6f5cd11030e37aaa5dc33f26b9) (ReplayFast.packedGroup 6 0x2ba257bc30315f60b1c57b4b3f97822bac0aa8ae915e70454a3e477787822f0401f8aed0eee0604575477795da02340f480cd0762039402180bb009a3cec09590fb01d203c4574875f023e2bdc81281f715e62bc412a819d017a48e43d1877695fb06141aa8afc8ee72f041b08b0a851f0f1414780c9019a2f043cf8af4851f15ac1e2838b07ce1a2c2fa85e30ada19dc14787690eea48449658bc10f3e2bd442480bd011a1dca424c24d04aa4344579428f8d1617d42f1856d0cee2e541478089011a4b2c5e0877395da055424182471fe23a745a2428f972a2cfc2b583c507160f9c02180bd0eee1dcc3d990bb014e2f0457a8ba50caa18e4147884903b62bca5d2c3c50ad2170c88e81d703f22bdc578803505922e7c574847316052e561e2879e967f093486883c517821e7c59f803115e6095457a479f8ad21e7a59fcb3f049a43440218bd104ae2f5c1a88bd303ce2e7c5ee8473167a0b2496a8bb2967f010c12a825b172a195c5f88b3f06a22fa259fc56b078a0e2c2fa856d03ba2e7c5fa8473167e0b245048e9d17692e7e1d79350972b0f1433f85690cee170c2df911d20fe07e45f88be9176a0b2459f847306b21bba0e2c5690ad60f045e0838b15de0f9c01880890192029c3b487650ee202f412681c521a22e5412a8b970f3f195c83f41c58efa010c5d683b1038a2e942398b39072a2d643cf8b99023e07ac3ae479f85b62e5412d82d7173d07161d8879f00864d4c5cc8aad172607949b18b5905ae0b6c5cf81c51729306e62f848f16d9250e345856b0cee250c1c54c07820a2b625e0c56b078240fa5d0c12b23752d2602680f529792bfe37185be8a97152c5a48afe96ff0ef495c4b498ab2313a2a5c54b29d52c8e522814513f1152e57f854b18952bfea688b490ad2312c8fe8b23188e31342568c4500920ebc96b815d02c6059c5bf8c1b17422bfc0928031019e2f0497687690eba313ca6c8c07155a0b6c2e390cea5af2c8ca754c4d964653b25ecc67f0d162d9e026805109712c8e591804f17b201b403791fd1896127c5b394e7259a31142f185690cee1c3c49884d70af2531c6264b23989653445a4810516462e8420b8ad8964747f4625849f16462d9a551caa307f147f662594d1169219fc346930916ce4b5c17c91fd29d2533429c51fda9de4b5ca688b49261204d48fe806f060e139a96bd4d116924c245b38c4b009e53a4a77813525ad53bea688b49261253b65b394e729d71a2c33b847ea9cf5344a738b48a9d353445a4803b1892539e0b18b2317414b5e984867f0bd614e496b82d50e4e1b9ca7152d78cfe1a3433b82f325ae1c8c04181f30dda139a8c3c04b230d539632c922ca9c704d4a70c3c709cd2c8ea688b4902ea05ec5bf8bf316452a8e2b48aa28f4303c482641bf823206fc18087a10f7d53160789306a35319542df4bf380965312440c5690ad622025e0c223045a08ac5e091a917e5152e2a58c4ea97b15b42b580392979537e0f7826720b1537611494db8116034405254d1a9a2301c1638c1aa9b315a40eb81eb03ce31345f986570792170aa6bc8650d8d49c63039270a9ab09ac89054d382ca121aa68caad18360b2c5e054cf81d604540854ff183fe1ba47f854cd8e46313a86ec04703be1d62005c00b014906fe0ee81bea1ab032c0698b1a95b300ec56c48498bd6178c86e884921a2196a424d0d50bc621240f98ff0a1ab0a6c39f90d4a99716542c982cca99353240ba8177162100662f180e5003153265ac81811629531601d856d0ad6025c079802ea8cf057c2435013a8ce28e2621cbe52026310aa60cba9169a2c1c91a8b6ea96752cc5d154bf87620ebc63252cb8ad64b2aa59cb950af22eb262dcc7b17ca15e462d546998f6313c2b78bcca8bf31045d64c0398062b22798c5f50d1a3cc2809c25317f9165e2cb90130cee414aa17c721202a0c528eac3cb23a94fce0ff8ff0a3ab07f4a6351a98ada47c2821cb97044e2e72809d013208607fc1838ff0a087404c8d48597155a2f2c8ea85f50bc6410a252c56903fe12925abc24703652c4e5ab8b1302f62de29d6c1f303a94e3e1e594c6a71701f403d94c6a6d32ef45f6822915f54cfe5fb8bc704522c128cec1e303ce2ed286ec5690ada0a9c14d81d4a027165c8ce82a31362165c8ce82a30bea461480990dca33b17d48c290130bc6467286eca3923aa4372809d2f7235219fc346856d0ad600f40db903125aa0bd460892e5185e0b1c057901316a14cf633f86770de21954377530f8cae0db297cc1e701a60a4296fc1c904014ae62b4856b09420ea2959c6c520691b7601f856b07821b741854f319e620caa8d4c5970cee1644567856915b616544d38ae2a2d719fc34685690ada0bcc13291fc98834b7c5c94ad982c2055487d47098a0a2a822cbc5690cee165c384859115b21bdc39b938f159d1c26384856d188230448b58757036e46a28b5c7091882304433f868d22d60bc481891a997960b14617516b867628e44a887091882304497b867f0d1a15b42b58c2f058e0b141968b51179626c481892e505ea02bc8094c418e1219fc2fa868d0bc615a42df92d518820bc44268b4522d642941ab919d9472090c8ea89b121bb0cb45de4c418e1242b495985690b7e4bdc345867721ba07cc3718fe9233a1212384c569060e16fc2cb8ad9155a)))) (q (q (q (ReplayFast.packedGroup 6 0x1b742524777a6961b962b485bf0d86063c0ca830125b1171e2b48bc50452171c60592f9060218e436185be896f152c01f80bf078a15ac1c5868b0cee120c08392d51092166c0e2879f17461b941f38569096e2dec7fd877716d62f1411480ab0eda1ecc2e38c0b25f20a3431c817b02ea09348568b2722422e122e3c5690b8e319a424c79f0ad2075c8ce81e103b6170c5db93df17651dde96e884904522f1c5ad8bc30a7a1dda424d2dd10e602ac1d790bb18a61e4429e81948b37071405f8b03160a14f42cd4777875e2cfa2cdc54b078a1e7c57a92d515e207840e2812517461b942cd8ae710922bec1138195265a0a322cdc1c5024a152c1e2879f1746104c5808049051f0ebc86240bf838a152c33f868b0cee2f042418b47017e166c067828f15cd166e2a5803f17821a2c33b83c1090604145a380bf0ad615b4026802f010e0e2c1f381c50b36017c0928727164e2c0c55682db0826029c5e28bdd23c61da40ce93c28b37152c01f8bc10d1619dc1e08483020a2d1c05f856b0ada0134017808707160f9c0e2859b17e62cbc5938b2915ce4c241db853d014e122c3bb84ca8b37152c01f804d0d1619dc2418bc10cfe43ec147c4132612105c25940bf8a960f043458677090604142b5856d007e2d1c026802f07160f9c0838bc1038a178c05d80cb21f61c3c97281b72612122c05f828f00c22e542088431085e10b4042859b05ae0b9c100835718ed166e2b692e5036e07140c7854b007e4d742cd81f103de0d8a2cdc67f0bd617d434682f10506439c0fd874522062f946218c7b179a166c4ac428f8dca032c0218b4b24221da43ae81250e4e0b5c0bf8c3a817f01342f581d7219e0a3c04282e701ce02fa5a5c6e516122c0c5828af1024a14f45d24b478a960f04345867709060414083856b07162f042fa856d168e2d2c8fc81b69697071406585690a9612dc7fd8b9516f64b745e086e516962c245818b0515d62c04578853d091e2e960f290329697152c5e086e5038a032c2b583c107160f9c01f85eb0ada48443b4875d03ae433c147804f005e021407380bf02f6467416a8b5e968f15a42a584b71ff61a2c33b8483020a041c5e081c50ada2d2c5f98b4716a34b940db4b4b838a152c5e0868b0cee120c2b484b71ff62e545a5803f16a22d1c87190fa96a3071406780310ad2152c1e084b71ff64b742b5838b07ce2f0401f856d0096036c0178085010e075c5a84b4b95ce2bac5f98b4a9747034c0678af496a32dec5a84b95a97e31441db8c5896f7049408b8b6a96a31d6485d80a715d62d2e0ba8aec968f1b9496e8b2f164e2ca458b8ae716222c941db81250a7a07940678b3f891e40ca59ec049008e2f6a57bcc1b18a51f0634a91448ee715b40da4727824a048c60546e5806a00c4578428f83ae416486741c58a961dcc3e086e5038a0a3c1af87270cee19fc37883c106b2066c2f186770e1e19fc2f5856b0716105c396842f0e891c9e06b804b007e17d42b68473078604e44a1808506c20d7c83581b70e4e4b7c0624af396e60ec45b44727811e025c0b8428fa596152a0e2c6e50f821dcc0e2854b051e2c3c1af8b21058e2c72147c163007e178c33b815502c20f043878c07051e1c9a372c7c10ee62bcc3728c070caa4b02372c54b038a1dcc57986e5078a15ac1c5868b0cee4762372c6e5163a11cc58782c716412bce3b9854b078a1b9433f868b0d1a15a433b92cb0caa104c2e185bf082e07cc37184b309064c2417a46e58dca12923e0c1c50f822c5256cc2cb17391f0620b8ba88ee707143b947778ed6202a3b9cb31082e31da393c5690096013c5928b2f163215e449845978c024eca12bc1db0456095493d41c5838a095c5d184111751095e2a5856b07824b2c5e0838b07ce095c58080c9011248443b28771017a02ec34586770e4e2da40268c071696120c2cb8c3706a230241638c1e8e4f48443b4877d03020e545c081551695095e2b583c107162f0496580bb007e15a47fd8411085a10bc12b828f80a219fc345868d0d0a19dc87d810509064ae487f42578cfe1a2c2f1867702aa1c3c24184d70f821d1463b41c58a960714147868b0ad619dc1e092cb07160f9c3b992110eca1dc48ff82570eee120c2cb8af30e4e0d541ac8bfc8e4f2fc45a38c0525d20b245df45978cfe17ac19883390b2e1c9c398935d266d1dde12b87730ad60f041c583e724221d943b891ff0cfe17ac3bb8331067206142cb872702aa0d845bd477784ae1ddc56c8af386b60d445f84ad997d20d54602477788e652fc3b9856b07820e2c1f392110eca1dc48ff824d21761da40648031008600fc2b687771e7641640da90cf0eb22e7c08c8b6a8eef010c05d806d03ae1d645cf811916d603c456c42578ee615ac1e0838b07ce48443b2877123fe09343b490bb019200c402180bb0ad215b412b82550eee2f8c0ea81f103da075c6088bcb173e0b24632847316a11dde5e092cb071a1a2c2b4856d0cee0ec40f487590eee0404579811f090605c457b8b5d27222d7a57bc5eb0be64c8c2144777978200fc57b8b3d009a43ec0788776967b2f0401f8b3d08e6041487d804f17ba046c5ae4af795ee055459ec5690ada2cf459a81d503e204645a04af782aa1dde59e82e7168d1dce1e08bc1008600fc58483b10ee62bd406681e90eee2cfc79d8af702aa) (ReplayFast.packedGroup 6 0xfc34f8b1c967301cc01d803f00ee514c2404b378ac242f2595c34b165640344a84b2b86961cdc4a84b2784563b7a587c073007600fc03b8673161d2c9626086a70d952c762888486963714942434b1989ce14942404b0f8d021ae4273848486970d2c587803b007e120403980772036406458d434b807600e400b8015007e144c28d8b1902d2054c1a591150cf61a3c242807300ee406c58dd46109cd2c6629185250a26140c0ac8af320e2232444c890911d2051410383d109de206c84d832d22bd2c5e0c08dee962b39d41658e9096231a3c2434b0f807600fc581c6730d02121a580ce451a1e379a28fc51f0e7a1c2a57ec721065a435a579c29327512bb601d803f09a61202574c20f0c2a4bba56cc6c1263116860218cf7082616821dcc3b921612a8e12a828c94e307bc1aa82ee9287119c23a8690901b0b246dc479f90124a02393c6c5101905ae02d816b0e4e05843cf815b16f253242b691dd017e0dec0b0854b28be178c33b81670e1e15a4a6f841329662b023cfc16b0e4e016c0b08b97019a2c543cbc10503891c9e0b580bf06f61a2c33b946702d6016c345868d0ada03fc0e2872716722c540668b9723ba2b645c94787817e0dec3458677090d1c9e345816b017e0dec33b94d2886702fc1bd868b0cee12120e2c0390ada15ac8c3416b8866071406880c902d62c6a219c43306b645aa219c1c50192016c58a841700b62ea2195c0bf06f653aa0e2c1c51602016c57780bf06f61a2c33b832b02c611fc9668b0686571a2c05f837b0cee07145808b07259a1212135d2e91689071658381c5082e2b9a0e2c1c515d202fc1b78aeb00ba033457a854b161209ac2b792e915e109ae05f837f0fca1e0c1ca41c580b62bbc0e28ae7019a2bd40aa8afd15d9016e02d80cf01962b9c0e2c417160d016e05f80cb04d61c9c592836f038a152c597856d23ba2c5c2b7803900ba031c02d804d06560f1c097808506fe07bc3ed8b190fce4c82195c03904d615b40e291dd01962c5c393805b009a2c9405f854b165e0174063837b0d1619dc1958433163207bc04281290f2e2c3a219c0bf06de15bc3c39320865700e4135856d038a47740658b170e4e016c5a48b25017e152c59785f50d1a15a421984350f3e0b6c58c8b2106564c842bc87e912ce1e6419693608f3f032c1358b27017e07142a58b2f06f619fc34586770de22a8c3cb853d161e059c594405b81962c9405f81c50a962cbc2b7867f0d162c4402d83c708662c9c25c848f032629c202dc0cb162202fc1b781c50a962cbc2b7805d00b62c9c24791f280b7032c05f81c500b6031c3cf8b19264215e43f787a324011e7e02790ab22d51c9e065826b08222caa135c26b0cee057c05f837b00964ad4345848684d7023c20b81c5018e09ac5c4454b87921e7a135c179018a09ac61e41c581a643540b5c41717f102fe2a581c502d602fc5e08ba2817f07142a580bf08e611ac5818943166e05ac1f3856d15e61c9c0eb8b3f168e1e8458e87690efa0e545ad81b515fe433c96282db16e51e860eb81e903ca1e8259fc0bf02d62bd40f48b4c95e72c0c59b854b017e11ac239894307ce07145798b47160e4b345804af3838a2cfc0bd854b017e0f0c5798c5525722dba579d2cd16d24c8c5c04727838a152c05f847308d62c0c3938943166e047401983e700920e343ac83b1169a2d1c58e87690efa0e545ad8aff171a31d49918af296b731dc5ba9323171d2c760e2854b017e11ac239894307ce2d340b5856d2422465c1118b1d15fe3a748814aff8ad22bfa5abc56923512d362b48b0b15fe2c22393c54b017e2cdc0e28767012a11ac239894307ce1c9c1ca8bc1017e2bb45759323160d2bfe32a8afe8e4f42ec3b387269697034c0ca4b3f817e2cfc59292cd16552cfe209841718a92c76597841718e905ae2a580bf078611cc581879f038a063c01f8b1d0096104ca6f92e9219e05ac20b918d18ea31541d894c0963b2cfc58e816a968f033c04a91cb26bd05ae2a580bf08d611cc581816b03892cfe59b854b017e11ac23989430be62c0c1f383c30bd62cac58392110ed210a43be92b9072a2dba58ecb370a9602fc1e18b030f3e039c0e2803f259a4c8c59f8ae7165e2c9458883b1246a07ac0ef8b1d268e2c6259fcb37038a032c08e80330a9602fc1e1846b08e6250c581879f07ce15a42b6817b02fe2bac5798b7316ca484413290bb21ba2d7259bc54b017e11cc0e28b4d082e2c3c0bd8177166a4c8c59b4b039782152a49fc3b120f5223613580c4909315b497191dd219d1e862fa85e30ada2d5c5da477781b25352393c93f014d02fe2a592cb017d1b96076875e8b3715a42cd94c68dbb07a40f081e717962ab460845c783fe3fa22cdd33d0b8507c62f585f50ad215b40f881d5204a0b54073913c896f01343d044a58d32505205fc54b178202fc345854b0cee120c1e281c50f3e166c25b8bf517ee049429e92d50a960f142f1856b07161e7c5da85f5048a15a42e3911d094a10f448981af1119171e2a583c50ad60e2c3cf81c5174604141f3803f0ada4bdc0178087205d12de2cd81c5017e152c1e2856b07161e7c5d1868b25aa19dc241810507ce041c01f856d109212dc026802f010e029c3b4876d21761ef43d98791094a1c9c96a85c70dca1ddc32a8229179912961e28569223a)) (q (ReplayFast.packedGroup 6 0x223c19d83390b3e1a54351803d007e4dcc03382c51dfd214603a830d00ee1b0c2e486a3058200ec01e888b10a20a1414393a9111e221434a859f066a22849b882c5058e3652445c6a30a320c3416088c511420cb4a37889090a31464a37830d05820d2c03880750556222c44788511109222e03a830d00ee1b0c2e482c11116230419a9386911700f42cf81af1dc1220e1168f468a331464142830d12760b0431189291106180442786408a330c3449d82c10a3220ee14388988a330b0428c89470d46222c41d884e91172294186893b0582188c445863e914b0c3449d860511334ea444c4883a3a60b0228cc30d12760b04311803b007e4bf447c941910fa210449486010c810c3645288830a3200f445689290e7e0c32456c8a50a3222b40d78928915b22941608883128e1a8c45088c9007a0cec19c8eee9107229444185190582089c1158039007a0cb4464833b067232b2452c8830a3200e439d88a5115a08a466748ad8a32220c39d88ab914a00f477c48a5807200f48834883a866220c1608519007600e419688c9067222940cd891d236221e482a842f11d222ac46d89089157141488586671fed2296160851911060cb446483390c4600ec01c817302d2140c09f815112121c6443c905509de0f4421788e8910750cc441892891430abc8fd48838a3206bc441489f86723b6a441c03d1df2196476c4519a86600e401e885511310b061a582c1115e50cc45942c1869622cc45682c1035e220a160c8d30c720d2c4598071007600e401e803f00ee238c8aa889f0582322c6c78d9707de364c2ab844485830d2c8aa889f163a229445686990ac200ec01f82c70582498c45892fd0a32228489188aa91c70d2c47188b2910751bc44148e3869600e401e803f22aa32ac778889f07de149477a480d858a203246fc4110b11236e289815102e1235635186ca91a70d2c01d803f0d461aac45892fd114123463128a4c910f084c977483b9fde46da39cc87d108251622e2c61d0c7d0d2e2e2834b007600fc39c92fd0d3a23e4355883b10fa210449488871132436c49d861d0c0218f42c88593244224ba443c87d101217143908591244224bc2c989a7127520ee2e2834b21061c4c497861d0f8624ea28cc51910751ce680285c48deb1cfc37545c5807600fc2e286f5110e1ce449481af11a2146c59f848091a300ec01e803f0a362d1c240488b9252167c49d47398e7210dc2e2473995d21ce4579888e8e73171401d803f06961ce4a5384bf0a361202443d31f0b891ce62e2851b0b8a2bb447b86f5069600ec01c803f128e1a7c39c8b1d090e0b3448284470c3a0f44848887920aa514427846f58b8a1bd421688e28deb171437a842d11ad1bd62e2842d0d2a15841a586a30dea12fc269888710c64a0c46f873911d1221e468834b0df23fbc3f6850b11a6112483c871721061d8c084833111b60ab48de46f5807600fc240851911d1171647685c511d223b42e2807500ee2d9437a85c921b6221c2c888d516de1a541a586a3007600fc34f8b1d169a234c281888b090a12fc59586c691171a8c223845122922344431903c8deb23b42e288d516ca2dbc34a834b0d4600ec01f922111b61654841887b106623a4363903d0d3e12fc37a88d08b8b1714445859116ca2dbc2ca88ef00e600ec01f807709022ce427387c511fd23be5b78b65111616542c885c52442144c47f48bd808a4442445c5c506962dbc3518b6516f223bc86d888b21061c5c19888bd08a62c7449780730076005c01f807720ce139c242867b022246f245ec331069623fc5c083371179222e47a8b1b111523d658e8b1b113123be4808b1d12751716039807716ca2dbc2e288ef09ce12fc34a834b0d4623d436388631fde2ae483389149573420c1a548f58b2216543e2891491df1a541a5803b007e120428183d10d46247434f8485088e1a3c22888ef225e4524275862110c6206448a887f0e2e0cc49c045c58b8a0cc419e88f48b8b2c645b28b6f0d2a0d2c351803b007e01d403b8ab90b22171459586c70d9212fc17d8b7b276e12125bdc34b0d461a3c9c04b2b970a2d9255ccb1906962d945b78b791572442c40c887f210648841a5871116552ae61a58b650e2211249108ab91636420c595cb7b24992c6ea61887c95732dbc5b2834b0e2216545bd8b2a91eb2c641a58b6516de2de41e886a30e2e21f443c880920aa443c47a87210b2216549108b7a91eb1c4403a80770b92231447a8ab916352e263638b85a98621aa5c0d0710566419c0e986bf09112dee03a80770b8a50ac4974b1986962d945b78b7915d2436c58c889895d32ba44484b798c0e493a574cae912752dbe58c894696d7199c83a4b69909e3fbca0d4b6592522c6634f8b18965716442cf859511ea2c6e3e2924c91fb24042cf88fc91db10bc5ad894716b624ec01d8b5b069600fc4948523090212fca53434b86962cac58d88ed16b625425a6c073007600fc03b8b4c96b701cc01d803f00ee1a7c29090e90902121c228855909cd2c6e5ad8b1b0d3e0f9c03880770a3e11125aecdad05963d8a5adc34b12a12c6e1a58b1b0d3e25425a6c48124c2121a58dc34b12a21ce45958b1980e600ec01f80771636114458c4b1b807600fc58d4b47968e15347864b47807a00fc1f7854d1e052cfe01c803d0a9a32ca58ec4530076) (ReplayFast.packedGroup 6 0x2f145ca870d0f8621fc38a883713be259c10c862b0e7e0cf414d827b20622b0447789a30e4206bc2c88efb0c1e14145304bc18e2e1c643558bc0978b21fc3e591b4977f21fc8d74b958e1a21fc8e3871515ae2e5438c8623173d1c3639d860d0f861c325d1c9690e42287a3e1c52510fe46fc43f91c70f861c5438c8623177d1f0e43f948d0f862e5438c862317462f048338a82972b21fc8df48d18d6223442d8838d0dd612fc24847c390fe1c6443f871710fe43ac2eb91c70f9619a442c8b950f852f0631185b1212a52825dfcb9f15ad2ece4ff89bc974b2884390896a8f871c544b3948d146a1f0c51849ffa0ce27fa5d1c9cd212a278a5cfca8520ce279a5cad1c121d52e3e7f181d305360d042098278970b1aec8604adf83da4ef2049c093017119361e4844489b71afc31793c120b60e9c3e281d103e624bc343845d07c210a41e480db010a21a426d864c925f1f1482d81f303a20e9c35f862f278212cca16810f025e24bc56f8428970318cc2e04b65850e4e5245cc6fb28f5222601a803116ca32ac444832d11712dee9428a4d949a46125bcc199032e16f25b7c3d1225d2d960188035195e32c42478c9485770aec4974b5d81be0aaa516c741060e1ad45164b5b8dd20db25a6c337255d1ee63dc8ff883e303440ed90c929b5005600a81f0896f005425b4adf802a2b7a5a3c0151e612cfe00a8c488b7b00542de449b802a126a568c01515a12ce600a9420965700549dc44f9802a13e258ec01526f52c6e00a90fc963300549bf4b0f802a4e4a57ec0151c35118600a846095e7005485f4aed802a3cea574c01521552ae600a913e954700549584a81802a4002526c01522a5285e00a91c288bb005422e4299802a0a624d3c01521f1254600a90fe929b005487d4947802a41ca4a0c015215121de00a8876927700547f3492f802a41721edc01507b5115600a8454925b00548264929802a4092492c015203d00be00a802e810b005404249238456410248ec3ef11ad245666782291df1244638093e292130a0498a4905802a0f1c84e4901a146061c0bf8df291ff01245cf41bf83ba06fa47ec6ab142d129630484a48bf314142fc48f98e0a41f22cdc3c90b3523de1038afc8f9b188c3e648e3865a238a446c3ad26d9112e06c888c868f0d1c5c043d388960f4a47ac45b283d0c9e22d832691e314d45404345868a4192469c34511a5168602285a091df0a8c9ba45db8666176a476c6ab227520d634c883491d31a5493c48e38d324b82000c11b0001236e5e0932491af00dc99548d3841e425a464c015079607f485c430d81e604a4088815d06192316981920a91833b347d9817f1ad522de17c82f101f24e0a459c2af12651a6e34d870e916338ec6b3817b1d9122be36084b8915b05148d590889157114426b872a914b014402686b309ae227e22884b8913b076c7d48aa2913319cc33c84b8912b049409186ca912305fc0be8cf6911f43a44aa488b82c21202443c2e30d21221609693032419220e2138e5090e308aca6d430b802a0c2a436c01526b1219e1b783ad06fd214601880c90ea10c2618491f4907745f429c480d8d6a1bc23f6c4510d66430a396c2ef23420bca395c69d09051abe1e394e48c7f1a9c26092828c2b025c43345f9a21e41a441188708a33046c08c8f708697056407a8ba12542025c186d1c12006054a132c241048e06840da4077802a039c80090ab0dd901d6179826505e9019e00a804d216d00ee2f085f1049100e639a914e802b00ec01c895100ce0054142803b069620ec459406780ce00ec49d40738c660d0c160401782fe061c6f040158c6600ec1a58073002e005403b88b300ea0bec1a1935d11f2044416089470d760bcc8608e8705662474273890902a62324260814523490b06357928e80eb00ec033893b00760d2c459861f00ea14bc29a8537123a242447c8449068645f439889470d2e130435386cb10d6218c43687ad10821fb43aa84930c8215142e7817b02fa2fba03ac63306864624395872d0e6a2c3a038c6bb069217e2033d3eb007600e44a8403f8d76527201dd483007500f634c9192807700e4496900d0e6e253434a873b1282167c300834b116e187c03a80770b9200ec01e889d27520a141ae863f10a61f5c2b9880d16b900f61a58071007a01d41118287035e0aac77040398a3251bc28c803f0072401444a403985820c340338519007e00e414381af059a1cdc45542c39dc6220c660406780e20c341a58075055600fc28c803b007a019c44a87371dc6368c1658f4680cf0b041868519007e00e4038834b00ea0aac01d803d035e3b8c6c48ed9058e3b5c1a9889e807301c41a58075055600f4491888f124a0a1c39b8ee300723d1a01fc51910a200fc30a8886807f00fc4288075061a0b041a58071007a0aac19d889f10a2146416086230d4601d418680770d86172401f807106960aac0338885230a17d434b888f007600e46cf8beb1e8a3d1c161873d163a2d6c56e891111fa235c89188f0807300ec01c822d05963232442c03d0d2a18042cf8ee124ee0b147a2406780e20c341a5807505560b0401e892311220cec0d7889e807f214403a830d00ee1b0c2e482c1007200f401f8285275222144918891067606bc19c8067045632b2442c2852752214403a830d00ee1b0c2e482c1050e))) (q (q (ReplayFast.packedGroup 6 0x1112623c1191af109f61b68139188d026e10d809b04f9339638081110e3e4912664c22b015532ce2cf8593134132be0bd8d5e9957010c6784c998452267263fc0cd01a231fa1bbc377090d325629b84e6991b39040bd8d6c991705ec71e4c6782f635da632c17b1931317e08b81251ae931560bd817f1c4d31466bc817b19c1313e99986d2927f012449f4c4d81b62fc236ac6d50221001685d8005014930ae0708444890b48ac96183c70909303e60782c71855312e0ba8b8a989304bc2734c4783320212622c7010e0614e2621c239274130f661e8c4303d2076c78e4c43987a3c4c0ef8f34987b07740f581e71e2d30ee78f81db1e6d30de16382cb1dcd306e17b80b89823489443345498a9210140404b1b85662c6a47cc6bd097123de8c787ca85770cf48a688f905720aea41ac59f285d0dae157832d11ee0dac41a4c0b9ba639140bd8d00981330240c2817903063392604cb0102ee05d467748878932221a58bcc05162e05d467b4c059c8e2c5c68a4bfda936029248ac11f0ebd0b0e161910712292fd61c3802e97e30f0422240df81be2aca456c50507a222b25f7c13701ca21b25f2c45109aa12125f1c3c124592f7633d868f08fd2f6e0908125024e36025ebc02301892f4e04b809d04fd2f467ec926c979749149494b1782ee2c5a03cc07f00f12f162b082af0dfa1ab49cc857a978339646bd82c91c95271619a89c4977f03640424bb38a720b0631982c0972b013402782ee964f013c0f9808496333fbca464add8c3a188c4ac41a3834606da36dc6db149b2934113822d197d29365938cb2939308b44cec56f0e6d266e03e8083055526661148cc8932f4a9c0dc829704f525966eb817b1a09255e7cf8fb10ade3bf239bc95712ca0cec39b4981868e2064885495793361cdc1a089571392267439b83311332265ca46887915260abc8cf9023130204fc515c51712e526664e4899d0e6e0cc45158999238e21e41a08a9312ae266c157919f26822602515d2971335277609f898b8a2625ce1ef9354925f3bbc7ae82c91b611cde39b899a87cb0f8c1f2802e8e6f25cc80690a50bce17a42ff860d1ffe25944978737133124be39e89c9133a1a8c4cb869f0a4a262c157869713ba26049aa813f283621f4499884112ae24bca2c49dd8d4618743e5850507a2462c43e8a2b088e1fd489949c9a32a1cbc4cd4973a2aa25ca4cac1e7218924be2c8859924422652468c1591d1d212e348847f06f602fa2bdc5930e411236353883d1066468c2bd848d0d8d1fce944903c8f87180c32246f58a4a46142f48fec8cbb0f4428284ee8b6314ac58c4081810245a2248c65d0a3614942488abd0a262a842918a6d221e205437a8a390b6243c422382af166e2b3a3a9c60328c91bd6340868f149a0cec870465d892214942288a868b770ecc1bf45b1892211442928a87092214943538ae30cba124423184470cf2148c28d85250a26140c5368aa1157a443c40b88091082464439f903915c216443018acf0fe61914390857301460a149e989b0892314942918463092216c453485bb0e7e46422e6c2af166d16ee292852308a2144c33c844708c612442d88a410d5629942818a450c3a44bc2e687532292213c53485bb138e40e42c885c5050e2c8c3c089788b77140c5228a650c3a1d4c8e08b228b63144c292851b0a4619e4223868108a2118c248884b0b6216ec88588171032210443f87c321060cc446886f515092346340868f21225064311924d13c6074c45b46f59506180ca2c8591207116ee5378a9d15321aac301907510fa2104a2c8591206d16c624885130a4a146c2918679088e1a042288463109616c440c910b153a1bd437786eb0b76243421c830a8deb144c292851b0a4619e422384510922212c2d8881922161cfc54e45b188c6114434086790a4a21fc2d886ab228e1bd22d8c87f21062a142d88a7e8deb420c23186810cf2149428988d1153a2a542d8c5b10de92346355871706621c4c841868f088e19e42928503108e20543ff892f0e7e2344875911509da259a497c6ab0e2e0cc438986230d1e111c28189e7222a13b451a484b8a060fe453a8a8b149e1aac1e889dd102a20643ff887f225e420c30e8ab1156a1cfc46844918a26149428d8523088e1a3c228892f0d461a0428189c910f621e443f87ff106641543aa89dd09821504249849115ba05d44254add95ba40f4476c595151d124635189dd09821504248838d11da2a5431785890b221b1c56ec695151d23b6476884a93bb2a2c8668a4e93931a8c28189c91516424438b86230662275488a84ed1431272635185030e261c5c31183311392273c88a8337141d272635187130baa1c5c260914909d6208c40a85410ffe05f4249492f8a0629bc5208a752216206443f87c30f960cc431189cd222a13b450148efa876120a41bc6210c3a2772258c53d024a12c23e5c6a30e25116622c8531125d17462ea85d128191c369ae81108cd30d1c38b8719103246e2307c335239d0d1e43f871710fe1c64355887f238e523430782cd0a761c54388924d0cd20d1c28290671506437c51e43478baa19a429d887f0e2a5234388860f249a188c3558347115a2eca334c53b10fe1c54a4687110c1e493431185d70d5619a42b487cb13c6272442c8add1765183e3078b950e1a21fc5e0460f977e) (ReplayFast.packedGroup 6 0x3c5e19b8a3093cb28cc19989e498b7316c4904e2982f23eca6a8cd511bb7376c0c1818519f5376e68381871bb535466a88e29030239a2602c1cb05dd2c5e3f3839292cb2c5c4b28c0497172eac5c5817716593c4e5c8817516ed2c76a008b1c987f30fc5d54f039b7e35f40c18d789df7523c7664ef596560bca45bc68f116d35166a28ea29daf1a7c76b4b17827e2c5a5b2c60516c929c61818a709de30764900423f8d7608fa62fc11d18bd2f460fc8bd09dd707649ad46af8ab21aba47ac3dd11e92276023889c80ef0f1c03b462b8c5650c2708c69523c92ce635e8b389a53359c76481771ce130fe61f8179171534264b38593144533a67418dff02f6349200bcd29002e33a40be8d089bef52947624c5598aa302a6abc7bd060117de02480431aad17962f285f708152fb66fb8bec9a73372c1ca8e3e94bf38440bd8d3892e725cc29c47fb8ff615ca2f7c5ef14bd3b9e82585c49dc7048c08b8e129dc32cac9e54edf8246045c7084ed99ac63b140bd8e369daf45548ae91ee9dab054429c4c9d844e08ac64e4da9865a27e26c9cdb51b520b146c94eb18db21d121f2c3e526a939de0198f7c9ceb039498a4e6fa4a61902728c6010c0a1cda6b4cd691d89392e7668e3d9ce605d471f4e0799520fbc75b4a5f94be295a645cc8b1d9532ce659873699bb3f047ef83ef19b935fe1e38d7e9a5f078c0ee8ed498ff34bc746464598fe1912697cd2f1c0d33f608e81231b5d246e48d8ea68fd733f43f54c8d991a3b3a70dc0cb019e3222701c505139d36e6524942f13dd367608a811f1c2936266dc8f5a99fb33f46ce82c51b112c4ea648b1298ff034c63f4df58c2e091a6e7c117024638526dccf190af23d3a6d6c5e1288902b605691949b07247c47585051219360628289868bb711242ed493580de01ac273441f883e24d26bfc08109cd35d60bb8d50837f09540df4d71878e11126afcd5f1ae2341c0bd8dda9ae305dc0ba8cfa9adf16e40424d699cde05d471b4d1782fa05fc6764d139bda061c68940b9812202e2687c5e30be6102a1edc3db17ea3022141c2e5050503fe346868b01fd33f63f582cb058e3b5a655c04519552fb65f68e451dae079479a4ce583fa2efa640c3d526ed09262f185f50491294e2f185f5048d1dbe3b783ef247524462f391748e3f17849be45f18d2e216ca6b45ef8b3e16645294281850233f2299c1a1036d118e300869524fa4a0a056c463015a0d649ae438785e62cac1c38b1088db4cd46b844638e624cdc056423f8692473211bc23f046d02b6056812f0e3e1b9c39a8463093e5382231c71f015a1c0416986bb05ae17042f885ef0bd6250c299816d08da118c906453385a603d44c78451122211b4299918527e106a60d48c09805e11541bc471f8e3e1c8c1b1871f0a9e02b424f9323261205b429186ae962b06d401481108e3f0d0c9ae80ad0e3e04149c6471f8e3e02b4236812f22da4d7433f8c80905b2c546bf8d81058a360a38fcc09015a1c7c9ae80ad0e620f0c097882c95831814a2b4887a59e4e74560471f86f602fc238812f0e021c7c4438ce48dcb04743724c95810606e25dac1b52426386a484c13b078e3252056ca630e46153c05687310c7224242918bb49957012465549098a9e14dc4844cfd9aea35bc08c8d8098ab31546b24c8b991635a24d0c59f13412fb67228df4800f0fbc0034bb59a1e05ca57ac0bf04822bd45f68bfb13922ed2242d03105f102b63988735090a02b409d872319f9302e68b8df1030e3ac2056c4850e3a1c8c0568c0b02b6057c58882f2981712143918363090a302c979872304ce0bba605c4850e461ae660586b8890b02b4242815b02be2c0c1a1916c962319ec5884d959b2a088222bc45708a64fc2242c48506a62e0267ec3c71b59121667e84850e6a1cc41ab8d0fa6ba538a07fc0ff1259121631c816d08da1cd4231848499fb0d0c1b14c09960645b225ec15b09792c061ca8db8905b1cd427340ad880602b235ccb01181233f40c38dce897b2c5441640ad8e6a02b2235c17502fa399a056c3c30e620d0c6d683c3015a0d0c1bd80bf0e0204ec71e83628503047468740ad86f602fc238846508d611cc39887011c9601a405682810d7205b490b84bd1c0646cc0a944bd8d720dec05f89110e4612f41b88b2a9c9711ac23989a69c7b08d411e83730c6617f2003c0071c7a0032722c1e903c2079c6fb8eea801b00dc3ae876907de4cc4006912c9c7b1da491b4df59bee37d2713d215005d386e2b686909bef40c461e4df583c607ac7704851844e1cda1a6c34d05dd0e0e01a856f076a0e0a3b8c77110a137860be817b190a1c8c6434dd3809e07bc0424db99b7237d41658e0a962b2c5416382c91ced20b64168d81058a35fa6dcc2c7059237da69acd3502fa33aa6d8cd311caa0604704490192023544759817b1c5136b69ae84e69b3f00946cac02902a5363e6b581851f6535d608f811d022a378a6b8d33302a52efe0258bbe99c74ccc05c47718ee247fa605cc09181605fc0be8ce28c8b191468480c9193d357e7248d19030237ca697c17b1a5d343e09181171ae1340602580d501093206380811119ca1aec2c04c5198a2361a627c3c1189d191606780cb1901190e1e584e68b9719142e5864299ef34c4747817b1c11313e0708c4e99e3181444d4cefa746)) (q (ReplayFast.packedGroup 6 0x48b216cd11308220da41b186450e8a0bec18190a50d3e06e42ff914106f60f0496485c9005a49a40ea80171da60b6419b833912ce26e43e089be85b3000416c8f7e80030c4c6f380011d510c4e29e8fc085a30d040d583192226104420a8ab905a237b434e88610d6a40e45f882e10b1e413a168cc9f0102052c0889113082e104409f82d1201a1a7c1a9835722820f045f892c900f600b40dc85c9111249a40ea8c3d07ea14644eb8d43062615c24ebc9d91d8d0c4e3228cab13ae0c4a4eccd6502f638e24ebc3b720f61efc0018a5e87eb30f43228cab07ea15c480f8e9e8ae315c44eb817b1d2e0b1473d49d79a3e0b1469b45719c1e0b146fd43f58a7a0c4c75d80011be10c4e1898ddf1bd2378c6ee819d024e4c12189c3b70236000483d8e950f7e000a16cc8370e3221fc3aa854505b232bc71942d9906e1c6443e884105b21cdc1898641050e275c7fa89b88627287c7b182cc85b3532c1898967065a32ca168c33108a61c0c3a28fb120260fd42c8926921d63f6c2b8856329960b648a082d117c60db216cc69313b106ae18c8c9f02e6444c2088415082e052c09f8ab928da020408881ab05b237b45f18573860e0d8a16cc745120106ae2b981ab05b251b43a288b08ae70a4c10793e9048106ae22983df0e0606ac16ccded0d3a218481c8be3056a4b4c12041aba8da1d140d58be327b614f475e8eb72252381c98941aba8da1d14198836d04820b4416c830305aa06ac349847d0b1e06d481782110bfa17fc2b98ae114da221c66e4573a1de43ac7ed904513b221f44048573110e532c9264c9fa5861b7e0ad848086332ae418c421984320cf436f4afd87820eec1bc4869887210d439f830b0de6198e32a930e8bef0c141818084863310bc18c43f58bee198a18cc3f5054e0aa418c8afd020e10d404243f589f60c641fa881f86da10d421c89a7060640aa1fac31907e91f5619b83391381198e38b91c70d562a122fbc87b10f220cc54987d50cc617dc34b8a348fab1f44501903d14691f4615785f7a04650dc18e457192ce268c7fa8ad687eb0f7c3818655086a10e479d89a7020e0214299830306c609bc10043f18d46495436443198546444c21783f1193e088c22986390e060f7c7ec84fb254a080c18c8f411d423e3409280d30caa104420b8f950bee07a41db9041006600c46da815b19950c6609f86290e7e502c32a8411082e10d421c87d5027e0a8c111940b0632120c0ad8107261221543228085203e40c47168e851d3e34346508e911d023a941db8031024e227218cc6730d2616248778fdb21d61c4c4ec887b10f220cc5498319103d0fc68898c9f07e21cfca05870307be3f6427d92a5040604fc3ea8fd904222a8c0a5813f04061c0c1ef92a50c520a8c308822308a6502c31c83f5090642840ad930910aa329481881b525a6509403d81d71c5a3f6c875886906c61c4c198887923ae2a4c82687d10f620a4469643f584220854314873f281619cc2b8837b077211f40b980a30caa16247ed90eb0e2621f443f87f50eaa0fd429f8a41098229a264fc2a3193d0fc615183f1193f0db49638439086a0c14042481f9406259ca5b8a3487e31cfca05870309f604fc27b8fd9254a080c1f887d593d62b8c5438a39159e0ccc1578699063a1f1c419903d0b22165456d8509882249a21f8cfd904222a8c38184f7254a053c0a5813f09d20fc4284857188223022284c6930ce6080c314873f0546088ca05837b077219542c48fdb21d643bc389887d10f621e440488331526276428483311f3e0d8c17d86cb2236130453f4509a09a1f5440f85090c0e15c488489670b2a28d24ecca231e3a27621f8cfd90422080c38184f7254a18a409f82a30446114ca05863909d2120c850815b10aa4b4c81881b50b1a075c716841706c6191419886f91fb643ac877871710fa21e4549904d0fa21f543d8881f052214241f88c9f0a7a32ea826d109065d412e1dc9486a06f51b47519037207e335c115822d1eaa422c7865037a8da3a8c81f90370a7a329c115822d1d1a422c73e5037a06e334a81fcfed0c1a45542f385e11dae4aec6155037845608b47a8908b1e11173637e85cc9d473a8c7c94fa79d5e3e9c29e8faca05f413c3264fc1882e33d27d8cfb11f2d3b7e7e08fdc9bdb1a748a045199dbe14646f6443f887e10ec0425025834247c280fc53d1c3205ec6a044fb88a625cc27d501996562182800cfab0a7a3aca7fbc53d1a9605ec7104ff1a41a20327f3c69d22e53f663819060812703840494fc19d9a14f47eb4f8fa21e20641a34ea39d4614f47c74fb19f2214f47534efd9b7a3d9c1648efc9f5334540c38dee9e77192479d4f9f93ce0cd451a4bc3817e0e0c46b8bc28e371a8c38d4f31866e3cc2769c1e903c2076c7694f7d817e0dec05b8d0e9ee33fe4a3f82ce9ec70c5455f91c69e8b105c6af4f3b8c9e17f2721c0e11835389e7178e410af237fa701cd9f004e03d47134dd19c06271a67fcdd119fe05ec7214e8b828a2a2a711c71710f22a4c50c8315132135367458a6499eb33d40be817b1a9933d6711817f19e93a2e2828a98997f18a42144cbd81a6033c65f4ca5997a3a2c0688ca4997b034c0678cbc9e6b02fc1da83ad18b1201e84d88069e57074401742a59f924944795429f853e0a940424f31867226f278ec7cd2249) (q (ReplayFast.packedGroup 6 0x335c1b980f31d463b7ca05915528da3fb45ee85e70bd209bc7aa822b0e6e2a8c06d864d088a32547dd425986e6502c76f817301e64554a368bdd1fda179c2f4826f0bfe178434f90050dfe297c81b825884df0d5c91683131ffa0eeca49901684b303cc984873708fe1a045ee8ea31dbe09641a9929907ea036c209864d04de14f475a83ef05ed09be7db8fd50ade3c2212cc13f06c60cc412c80db22420cf4a4942598c2a034439b856104de10a404483bb22020294222858b0eda01f43d987d31c8a0a34197864504a2096437e910907da411a1b9d40b078245547f6844507720dcc2f092488ca7287481f80aa8c9f509c84546498472422a2cbc1eb244504ce2cb8ef313323cfa055c13301564c240b641a981c210d42fb4133815605b40b78a1d1dbe04cc32c835d25861d14083869d106d04ce055816f143a038476f816d0c92023c20c81a906c6193c062813323de083c13d8929086a0c62207ce47030637ba0d4ca1d015605bc32481a902d90bde75f8def1d723ad424793128353103c20c8413011e0384062827304e235a476f8bf505ee390c79d8237209604145ee81a88c9302ac50e89648c8b16843228def1d323b2c75a8e7d02320e0a322c5a11dc614f47db8fd507063c2221dc67d0d120bca049c6530546024a15dc435087240aa0d5c363027a251a055c0010c920aec50e8edf035602ac9848173141202d4986840908761d1418383630dae31ac1368df681573a8c1f3864502b602ac4ec8fa68157335c0188edf06a60d5c6528f55045602ac7e88f750ed2079c47f8ed908263f1a322c6451d463b7c327835d111119160b98ea31dbe0d4c4ed41ab8e5605cc984872b143a0aec32481ab02e610ac3278edf085e1d140798ea30c8a053415c802f08aa3f9a322cfa720261f54083829883571cac0b98a1d1d460aec3248001035518567a8853d1d1906ae76f843106ae0d4c0d5830f067a448452f864507ce18541158c7e8c2b02ac3b687d3065d06ae19881aa84df345429e8d5c83572fd476f842f0e8a10ac21880f31b3e054c083869d266606ac6d6847f0c2a16e492b41ab813a10bc09f8401242a409c31b81b7202629340d58879152609ba21dd2a3087617da5facc630a7a2eaa504c0f506764fc2395c2bb02b6100c240464f885e0d8c1b4872b0e890aee3248a1d1dbe02e40b980f314122fd40a68aa301b6103c062833d222a0aec15c868f0c9e00bc57e844497eb192405c817301e60004a498a1d0c9202e4504817315474c2476c4a098c92287405c817301e63a8c76f800113ca28240a6930914be08ac55182b907ea00bc22a80db081e2bf406284450c9e0aea551c357067a4f9463f4a5f994e14f46694a1d800214e2504c32d141e14144fc49e59b0225e21facfa707ea3ea233ac6750cfa1bc24edc15b11133dd41638dc68c932224183864893b338dc0be8ec48fa30cd481146498c9200043a287d09113192464f8173020e03cc00087d10e8a1a7444489111502251c92b94389223185c488906b081608541088bf49113192400087d10e8a1a7464f8173020e03cc42a89110e3e0d8c198853913b240a498485ff209611fc92b85910c9a036c444858d1a9a3b624ecc53904821c7c488949308520eec222807b13af367c0da4889954229b42828ed890ab1a745f18837950249623e8c5391dbd192632487d102b602cc24083c10bed1f46151861110aa091c71682110369192632482a30c2202dc50481731222085410880f317ea102a324c0010a720a8c1b686490c221f441099029048e103c0ad88368fa30a8c3e848378902222441b445788ae120a444c3c106e520de24083b9197d1f463088027259212040ad80f3048e08540a94739a8ba4d52395c43108560c2a36bc0e724060aac9e281ef06111b3636b86cd0d21189e0da82408b1f114c395458d8e72523203ec07d28e50c66183874485a30cdc4b642a58ce6189a137c7d112d9085e7f39018834f074c17740df82b602cc09e8084800300041ec935500020c6438181a701ce09bc1ae81fb1dbe1054215902b02e64b0c05b82f705a2085c06f426f80020f64886858f02e6069c0008ab906321054208842b22aa20dc08383670662039c1428a81128e374c14c86f30b1a3ec413782a5202520de8aa81730e8a041c34e8a8120710fd667a853d08c10a960d5887d1082221c2e5426fa49a0b341528f290a7a44620d3c00107b2443400084310856163c1ec8319034e102c309826f06161d1428c426f86da37b43a241a7882a0004218842b0b1e0fd41ec83190e0610042fe8519034e0c2c3e041a782e64c240a78ab906c609bc3e083410d6a08840d382f48f8345543a245978b2e32ec1168edc8b2f08ac1138cb08b1f0c6464f45718ae2034c0658d2a8ae33a240668d108a3317dc1b6446182fa05fc67943f5a0d60b661088a1d1545000600084fa85a30f7c2308aa309ea52c205cc0e1017106ae41b8718800306ac18c91130822105c0a7814b15720b4400083df07ea2f8c1b1830705b10fd68a08bdd181219cc0e6848885b30da4956920480030c4c1b49113082e327c3228363082202040a58111060e0c0c16c87450d3e06e48a0801706f60f0496485c9005a49a40ea8ed3000227941fa8c0b18aa14f476043f5996618ec14389e90b2e276a000c0011f4a3fdc75543139336) (ReplayFast.packedGroup 6 0x2d025fac5f50bc6091405f837b17e91bae34286d3060e194c3758569267a148c8174b939726517c8218736973b01340258b12972f09245ce80be95f702fc57d8bbd193230ba577c05b172e03445774be98ada47da375c67f0cee2fa43a0867f0ad219dc37590b5086e44725f4c7410ddd2ede5f4919d03c22eda5cecb93173a2bbc4e48bac97d346745f44c378c4223da479c57911e5245e1db936292270fe44898595122d2fd6a3491030e6d2f962989308973317ac2f193f30cb52d7e037806d298d2d665af8b9902322d625afc11702462d7a440c45322b6220221fc2a7087d2f6e08c81231be517261e485c89603127c580445588aa120a3b6c76d187509be137817f02f2341a580c3c718912afe67f8abf1a1606046f14abf82ee05d46754837906e0bca552c2ef22e20752551c72306c52a3669f8e170302397209ec4d902792a260f381e11dc929de36082f494bf19f49534a4d8d4649cc3654a1d9b3a311a39cce1b0e7232a2504c45107760f04259867317c9097e311825e940316149d6438383ca0e0a4edc451090d27661b783ad26220e4a25cc68f097126767cc8ef71f0e1b6c4ce4999824e047c6d9493b823e04646b949239efe3d743628f8289b715a426d48b3808a010c67645b78b6e35ba44ecc371b1a0b146d24889819a2272440c4530905099630b826490ef0eec8534231835e182411848358b321d4a102c6f90c46081482b448d8b32123442987528ff718043fd43a9805a0ea23f5c6bf24d24c9c1d18f2a86d720d42cf833106d5118e2cf84628d63221c9cf45b98c5e0e742db93c683971ac42dc81ca8b6716cc3f548558d461aac50045f1855e17c215ec8330d2e18042cf82bd166d212e34f8511228120de9c882f8905b167c390481f855e23f2369c67f0da51fae1ce92688fa72afc3e847b389ca138c14c477180861dc2207c5eb110210a20e5c1cb264d0dde5138ffb06ed06ae20781ab1d5d195e04482550cad1ec65ca8ef484af022412b476d83ba079c78c47399c36032468c472b83ce033448a46d7806600c464746d38cee1a34345884a8d1302746ca458b8b161a2471081811a951a260c1818519e519f610792bc8caf079c93d46538cee19fc378464b83ce248a322c0d103ce12aa30ace291d99179e045808d1911162e6818e65030e37522c1ce731f36336c7ac8dcb1f9a3f84438803101a2048402483af03d243222b8cdcb1f3614661638f78895708ac255887089ef24a490e440f8356103a25ecd4f1cce0604712446b878a2c9a230c3af076e3e8a22bc4611bd50dce02380431a45094e12981db257d0c6618c817915110c66733817f1a0906ae0d5831886570a6c9a7431988d6375a146c0e70cae1932140cc43047200948f8426f9c9234640c28eb28127192c04941ab82f205d471240fd9f6605f471f40ab98ce337a000c32b03561bd40d580ab000205bc0b693091dae2592000c26f000206aca3680fd02b604046cf813f200a0fe4a0580ab22aa3fb498e85ff036e0a0418c861d283621f443c8a9306e60a3417b43739422504c39b428d86ae1b6c943873681fb4fc407e906284df06ac39c8001035651b4802940b027e09ba0d5c1ab105606ac0a68ab90002115c146887722990a3625e800103562ae41b984570356053414644f1994e3194643428da61210c406281ab015608dc14644bd800206ac55c842f08af04fc55e8a75149e2a2c355844907a213c440c887f236e47044ea43f59a9e38940bd8eae86e706ac1b98173029a0fb6369848086e71e040d5428d8e8a3bea0d5c00101560a3499c8a191d1606aa146c28d000204fc0d5cabd14320abc19b81aa851b45bc055c0ab1daa24ec29c40ab92e60004055946d2816401409f853904df0fe434f8457228204041bd8319051a506c43e880904de497c39b833d866e4e1a18cca15131a238c55242f78d2a167c30e941b23da21f417d884124ce0d8a140ca7714362a345288aab0d4e11241e885cd102a13c2137c9631ff2284212cccf51a263ab2055c0ab12e5085e1e48c2a815702ac29c40df88025152055c0ab02e64c240a784f51daa09bc0008259085e085c0d48745067a037a12cc00104de3b5405581732612096414082f703520c641ae8f85067b387c0be8ea68633041c1b388550e890bde0b98107086a2502140c0010eee0d5c0d4891a84b30a0412c82bb86c60c641b44259800204fc76a8258851b286c4c988e3155509661a08258850302ac0b98ed504de0a041b1830305750a060008331103e1cfc06fc3f901be2af2137c0ab1daa000413782930c6e083c1a092bd048109be09f825994ea286455e89d50d5622ca11bc6b50b0506ae54588fd14e906a64c8832d1431037e3518e22815714e420a84f70e0603840ad80910002327c2408639086a10bc3698093044608dc28c8655015606a406f836317b60b9c61e87eb04b220b206fc15b035612f40ad8c5f04460d4c06f81d70fd609665a580d3267502ae07084350a3219541118639082e056c2b8828d04b202ac1a98e9f1e7e3bcc14081e104dd0a360ad91bb131e044c1b182e7187a12f4137c1950f2a1ec414887ea8157038421a851902b609641a982810156065425e40ab8f221d9c055425983524a8a055c3531602369c1628d908003000450e80ab207e05ba000ca1d01560004329817304b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fc5bf931318a5059e00280a10f0e04d40b3856d0ad6091c1228105005e214405781b6848f00143578c70848b001458280bf01421e1c09a816718da0ed45d3805b00ea00dc5fb8245155a3034091877300f607b46b88bdf0c72011c3258c24848b001405f837b15aa09120b3c005174e016c00a856923aa16fc13583cb026e18e49948b2703ae07e46068123048e10bc0b34247800a02fc1d68c53259a104c5bf8ed882cf00145ef804717ee02fc01b9041222e088c99f91ef096d04de00a938e80eb01d405085eb00a217cc025854d085103fe5ec801516be0144027804d000a15a46368bdf18a62bdc47940b3802a15a447388dd0b2a236203ac137014203fc05985590bc617ac32d859b078e250433f868d0ad215b40978074816710b42ac854d0be61a2c00280bf0ad619dc269944d01660fbc5858797081d02ce00a80b3282d04de00a8569086e16fa07fc0a10ab20062059c0150ad217bc52a94cb14b9028634280050da500666388005800a0064050835f25ed028600280190142155400a806f16be014402785eb0bc6148c853865b25d22d6a050cb070033001428d801516be014479a804d02d601ac034806d00de17d434685e30ada0064291851301422b1435786390166057c23682471ffa06cc1a98b59061102ce5ce8004814301340258baf16ea05ec59840778a462b1200cc005009a012c219815d1625001629280770cfe001428d80150bd631dc32c80fe800b00140b180a100ee17d42f1856d048e00640db85f50bc6091c5de4019802a2d5c00c40a182ce00160508005026e02cc1b0869a816702840028015017e0dec345867723aa27f2050c0770bea178c09b8247014202cc57a89c915f504de0b28005826e01dc002854b25d209245de4137800a15b48ee8b450ada47741ae84de81ff45943a24005817e00dc2fa85e3014203fc1238aef016604dc57a8afb17521cdc8ed83b50f4215742b7863915e22cec148811d0f5e001496d40ff814201dc28d867f0d161a1433b866317da1bac0598bb52062088c041815f015e03fc2198b7f1e6a2cf4915863916811bae5a2866381c210cc1e385f68143028400a8b5684d700549c540a198ee01de03b866304d6059c0ae86eb06ae19fc2f985f50ad6105c4a680a101e21ec2375c54b0d374ba4513426b8cc609ac03b466380ee152c1ae8b5300ee166c219465380464e822cdc0e7078e2ba22aec0150ad21cdca6589a1133d0c262fa85e3048e02fc01b837b15ea2edc57d8ba90e6e410402491a680ef01dc0ae8167082e04144a641f3802a15a42df93f30cc504de2fa85e3048602fc1bd8b9280ef1494219851b002a19fc345868d0d0a19dc03b815902ca2c0420b895080ef10cc28d8015160201dc0598a53015e2f32059c56d036d01de21992cd0a36005403b8b0125ba05ac2f18137078e18e40598f35017e00dc2fa824303e605a45cb8af509e62cd457d8ba90e66410429c81d70872136404241f382be105c5894077802a146c21980b30e8a242403b40b386da04dc2f185eb0cb610cc28d85f509be2fa4529906b016635c209bc433002a15a41e594c7265207e45a2407795461d1200cc0150ad216fc5cc8662802b02fc1bd85e300ee006403780690dd600540f9855d026e0c220f9c0150dd6006403b80bf06f617cc2f187070ab604dc20581f302aa42046c1813725ca006487180150bc61c1c6128b05178e08b444d41f3802a1e1a09bc077002a05843c340158dd601dc46b8163002a09aa00cc1f300322ca403b80e5078e156c2f180bf06f604dc0b083098e7e33ba09bcb290f0d0066594813700ee07cc09c80e5078e02142ad85e30d3602fc1bd867f0cee1bb400c81f919de058460941f3826e01dc33f868d0cee1bbc329859b03e60d64184413780ee039409b83c7061504de03b813701ca21b41af90f6977b27246144b2980ee1bac33f867711ae232400a83610dd9235e03b816502c617d42f1856d048e235c0db8b4491af17d42f182470dce1ba45f488d6960f1a2c33b80bf06f627f24e4c0bf18ea2c1c4e48bc8848b17d42f18245267e1cda25bcbf717be0954594407780ee4bdc25b4b49817e2ef42b78c2e896f2fe43758b4917ea12dc05f837b0d5e02c4082892c96931bac5fa8077096e02fc1bd86af17f2343c0b68b4922d52fe65fa84b70dd6148c3574bf5896e19fc33b80770a961bb25e6c15f01fd01de25b80158dd619fc33b86e702761ba40fd8aad078e039c00a807709362d6e05f837b0ad251a462d4b53955a059c513c24911af02fc6198c7b161627245e644df98662d4c1658bcc896f137c5ad856d18762d6c05f837b09be2fe43758bf518561b8c5f683e7016212dc5ac816b017e15a42b584d711ae289c62c92dd178530ee7be81b698570db45fac6eb0276137c05f837b16b6343c5fc815b09ae04140e28bf497f31e1c5adc52309bf1bac27184d716b6137c3a0873f0ad215ac3758a270bd617cc562924b167e1cc429c48518bea178c12180bf06f630945fb8c6d178e2b544284b5b8dd6137c1e3856d16b606dc529873f25cd2d6e37584df08de2d6c3754bf582222c4a5adc6e71689137e375867f0bd6178c33b8b5b0cb61bb455684df078e30ac5fa4ba9844e08ac5784b5b96b61baa59ac11d022e2cd226fc4df0dd52d0605f803717522fe496d811d0246) (ReplayFast.packedGroup 6 0x11c4848d310826105c22884b292133d5c064892112123d62490c12717fe0034490494d86ca250e078812b17fe058c7ab82d31eb2092c7a7816119824c2424582db205a01340cc84691e9a0fbc4ec886d1b1113461e48b2685fb1e4c17e84d0927307ac49f493582aa368a48cc18f123233dc496c4171eb1246648c8f58924311a47a64919831e105c698817f1e960b5c1b649139b460b1c7a34909875e10447a748f3882e34c2476d30905be0b4c23a84990929239e0ff892491bb1bcc80483f8906307740ef8f7a8427237415c906d06aa41b40738213106207d405b842b010a148c89b48dd842602dc8fc48d98a46251c48848d789ae27ca462cab509820b3245bc4e109ba2502392c6331fca1c948b348958a5e02b4442c51b0abd106e20d8662910716642c98a2090c342cc88f894090af283c1968986896b013425a48518c664a42424d15d0e6d17be3d7900510a217bc42488570b3e51bc98f90a512e217a48c28db9066e27ba42bc69f263e414c52545ef8f5e401442885ef0d3e51bc852905312ea17a48c28ff513e917be42884c10d5641d443d8833294e51bc85287370bd21a5c8c286c713e216442f78f6324422712428c6ab11ca238434f946f0a4a1c3c82989770bd20b3452b918520ea08be11789f690934c7c52447eba4d201443f547af9482520c52087af286628f23d7ca3b14861ebc4f68337148240149328a3e8f5f1bd452046a588a21252122c6a50489150640c875510064b442a0817520f11e8661c872318c11e5e1ae835b12011e1e35f932688030dec47442d985b2143a141c6dd05050fee20083fb09551dce5b88c4b1755185630a8e728dd71bac72547578cf60bc23a8c5910b32528a383c6030c1626aa377c61f0ddb08248cf866d11711bae8908efa8c8f4f9477d4005800a191a36ec0052689037e00280de8127001404946cd800a1b3236ac0051fb11b4600286d08c9f001432746d3800a380a357c0051c851ab60029348883f001420f469b800a306a348c0050da9026e002809a8d1b00145e5468b800a2dea342c005118919fe00288848cef00144414663800a509a32dc0052419192e00289428c8b001443045fd800a3c522fac00515a117ce00290208bd7001490a45e3800a38122e9c005254909d6002827488d3001423445d1800a3cf2136c00504d91606002932e8adf001490b441d800a10722b6c005262d0b7600282dc8ad7001494f44a9800a12a22b4c0052451157600292468aab001490d454b800a215a26fc0050b0112de0029048892f001424b44ab800a17f224ac0050d2110ce0028938881f0824884440b912a431218cc36f07250c260bf8e0c85234c2435c426f8c421654946426b866e0ce44df42478d4a091a124cee7210502ae0558d84848f186ca0e42458ac616642f841f3a442259a0f8c9e9066628da0e2c0051fe105ae35186c882cf059c18c8e47030a34520b3c3191d5d04de0dd891881ff0cc413740bf8d1e2c72059c3c7141102c617d8a1c814f1a0445b40a1806207c202dc05b2315021e299899680eb1a645e2405b8ba61742020c6ad092900665ca8ee0802b37444ea40058cee178c2f980bf06f60014020801500ea1e1c00c815502c21c3c840840b1b0500560028015008215b43c38c0702c24b940db84171779005602080a10032001405f878702c200541f78aff1615005600280bf06f617cc2f18015014201043c3816108162d1c33b870f25ca04dc0fc91d512f236a49b4401980820014050808718da02c431c8019014e05540b0805b170d02c60028041017e0dec2f985e30032029c0b0840b1ce9029e0028786810f010400280150ad216fc8ea83cb0c722fdc9948787181a05540b08c25170e1914582405b86c200145828c2517ee1e8406884aa8083005405f837b0ad215b402d806d009e01445af804129662eb44908c4103661d5c498404180b601340b5801516be0144027804100da01d400280bf06f615a42b680a71226021c1f38d0f1efa21240d981911785021e043805b014e012c02680bf01660fbc0588aeb02f62b9a058c00500b6021c03a878700d601a4036806f19c6056c3ab90811b05021e02d8075002a03fc043848b1269029e02d801516be01345b9804b02f62cba043c01516be014479a804d02d6013c0208005017e00dc5b68bdf18a631b408b81df06de15e458b875080b7001405f837b00b602c449681050f0d016e2b6805b0b22029c0438b51172d021e0438005167e059c02d85e30cee07cc38781c483e7059c04380a700b600143c38105167e164405085e30ada19dc3878b4702de4b944f28bf3036e2ef46d49307164205ec5b14087814e01d402d8591168e4b9404340a7802a0284002807502ce016c3c394e3091615b42b58105005e2cfc2c885e30cee02bc3878b47010e279405381c5802a15a42828a9d11da2a52053c677000a178c38780bf262636a460f92cd1851021e2b681b70cee00142f1870f03522d24554405b82ce028403a8005002a02fc2b6856b0f0e538c0f98bad00b604140178087038a2c241f780a70ed21f7c1228c7b18ea1abc966849f17f63cd496e86dd0019091605f8061022e0df45b9836f16fe31620e2d2b5038a2e340bb8b2e82cf028403a8005002a02fc1bd8ba70f0e059c1f38d0f29c64ad45c3824502ea2db2122c48b000a)) (q (ReplayFast.packedGroup 6 0x1f3418e88b50406173c1039479000a1634449401f803a006c80288fa803b006c10c88fb0432247c00e82191295007603b86ab003601aca70806900de130400f8513004206cc2229155003906ce03b87110036444c2898973027e4d04217833f0366471c43c8a932212504c10186d5113506ce19b8076804301dc025804d0a7e356c71888231fde061c38b401f898201dc355801f0a7e29cc41288230baa188c30e90551fde211c38b88a912060cc44a6401f8a06007c8aa940b1589007e6c1842f003b130403b893d294e24aa00dc051009a2b6400e819b0432247c00d818f003e21fc3aa85430a6210bc6c1401f80ee420c49a8930803700740cd821900ee1c440348051003e0134036806f088a1054206801b0cf6226401084b7229a06cc1558eb11056055c161889a8043013400d867b00d200740cd806f088a500c035804f009601b4236831f1aa20d4453b401b803a066c10c891f009600740cd821900ee01b4035806f00d21114a01832108da013418f8ddb127a523443f875508a235441aa818f003600842f68544864320ac382806900de00740cd840d088a05540ac84510906276c24b832301bd0c7e00e819b063e0866034806f0a4d007610c9155003a14b4277831f80ee1c444528744803b01a420a840d043212d400d9403003a054c25b870500960134202890106420c7c34d849708ea2aea202c4ef00d210542068219096a006ca01801d02a612dc3828051009a01b444c84b9229a0aac1b483210956037c202913489df10bc10cc52d096a04fc03b804f003a006c0258ac50a62416c2fa81531b060864452890d129623ac87588f6896b012c02684ef096a357a277c0770e2214c4027892d0096013435c8331114a18c448f890d1262252c1a386210d52357c40c874506a619542178abf11d6360c1e884ef14e6475c362817702ea33e22fac73b0be9149e34f90530a4e11122fad0e90d3e414c56244b58ab2154c25a45c38c1a25ca297c62f00a2013c8c1433f9b0605444664077867e01dc4a1833f0a5e40144aa452f867e01dc297873b12a914be19f807700d201bc3e08444867f01dc028801d0036012c02689510e6a1ccc48988f10e46054c341407780ee170c0cd8051003a006c025804d0a5e274c478833f02a625922e1d00d12a901de44793eb00ee1adc034806d00de42342fa8445291624c449e88fb015a170c49545f580a2012c478908d085e502c0258035009a23ac48f88fb121a360c8878e3b20d205ec84345c38b86164c4b845ed897e17b42fa471f82321c7a447c88f14fa2552447c06900de223c222497180a2013c0268fcf1e52123c71349518d760d2415990e0929b013c02594068d071ae41af8b94897301440268683097123de1e888f692871cf44aa493580a2013c3179366925b416c29c42f78c020bda490c62526cd235e2c888d692130f544844919816e3202489c04b00a22a5c56249098c2e12aa479ca31065a26a22c7c00102aa163a148c29102d90b661ef91130e064de416c80de91a3205c43e8b6b09d522f62709490915f3ad46a9817b1c55161617585848edf048c3acc0d313291c3e289935502aa1202385c105205917d63608b670be918c698f860d8a4a073a2f3ceb31aea39a22b4d09f2195073e34f870f0e16455430681cf09aa15a473a816e8ad31a7c387860d0bd2178437f856880fb416c3e2807d164d073e34f9135039e1c3c306915502de03945f844db88a222ba0e7c69f0e1e1834961419da0ce136a050c6c1211e074c7f18631039e086c1d28b391656043c8de40359a9200d468c80a102ae22f469e804d06a23542050c0351a3201446ac804f1a4a013467d801f00da4aac64480310eb205540b18d071ace179c07780a11aaa0eb41b783ef06fa1f6c3ef87470ed2067405492191a4102860268cfb006a34643ac81551a0e322445e8d3d00a235640278d25255623442398d6102360d6c1dd822b01411d6667082cb0edd07666088102806b1dbc47987591aaa013c69281d9006a013467d811700a235649558e1b0596338423c88d108e6359c6b0848f0a7a40ca3acc04f1a4a076401a804d19f6045c0288d5925560eb44798c891c3608b4439875905960fbc85d8ce11ace4bb40ae8d0691e70b2c670815b031e01346af48d1875a0ebc6aa84731ac122f6954876e8fc31b0c180476fa1c6348238fc1dd1179133e0b7847b02d10eee48c8e8f0776133c4968db0899f3d6447989191d1e24d448c8e8f077638240c3901d1e6e046438f8f57099e10447a781030efe055c3b5803312323a3c1dd8e090232330404480c924222ff4998893907ce088c1618f4d17a23d6a267c919099e3a3a38fc91911a11616171864a87530efc50085850751133e1dd8e0901de03ac49a8e54877703944848da3099e055c1a58159198234c47ab80c90e3e0eac1e383c107763d4c7a68f4f02421dba38fcf47009a17dc38f44cf9212368c2678121023e3d4c79b83c70fc1133e4848da31caa03b4095804d12263cdc5f78f5b0fc20f1c26747e181ca01342fb44cf9ea60edc6d1808307820eec7a68f4f02061de43bf87e70fc2219ca578b1509160c6626785950631244e48489128e3f0b1c79b467d84821c7c33e49099286242417183649213250c79b8bff01e204ac4a69293205a0584325816305ce33047a98f190eda) (ReplayFast.packedGroup 6 0x7f403442998ace158c02b8bd503861e743ee80550343308408dc5650ac216ea02bd03100aa308416d8c010ac2159417282ed15ca046c2348c1907660dfc3f1881d023a30b43f2803702520b9c60b802b1776078c0d08b9b09a2031c032804900ae30742568c26834300ac0b1816118462be400380c709a1046e16d811a823b158c2b086c503d60edc2d6411b9686068460040dd8aca15841bf4095872e307202bc17923762df202ac05516862b942b3856300ae2e6c06e847108ca196c600811b05922eec04a81c3023a2f54a258c2c812b1e743b3809516fa4c8c61340dd80ae2e6c02a8b430ace158c2b08c1907020b6c5ea80dd05310e0660c8057173601545a185670ac61584600811b03422f5414cc1c30f3a1d9c3ee809510ce2df460e84a12635068681882c91775046e0ee81e317aa40c45dd40dd83b6017e5f5835d1861015e02a8b4315ca0374616811b0fca015c60c847108ca017a08dc0dd185a01545a18ae50f0606845be8ba10932046c60c847100bf017c32d81c197760b24600411b81ea483c60e8ba1091615942b18057075a2a9a06ec11b00aa2d0c08e8c1900ae1f6c3f2878303421f9c5be80dd174106860159206823b2b942b3856308e2119432d8c0103d6070c5ea82e505da125208dc055168600ac572879d0f4a1d9c3ee87f100ae306423884650cb630041648bbb00be30b406e8ba1022f481c5be40dd8aca158c24584a1183a0ec41c9405f87860c2c969926f03f200b40d080dd1bea49b202bc12f0aca15841bf838110ce0eac1da83e7183a30b42ad80e5214e128414c90ae80ab017c02a8c0115ca077402b8bd480bf03c457285670ac615842398c1900ae2f540e1879d0fba219c9078c1c80af0b94176864a80ab2b94476402b95ca00ac5cd811d024a048c08b8b43184230044768b608057016402f85670ac600ac61081210236049c5a18b611802055416982db05be2df45ea81c30f3a42ec572816302c2308c57c808b266211a460c402b80562d8408a8b4300b2015c02a85670aca058c0aa816118462df457c80ef01161d1c3b2933108e63062089c16115f101860aa8b7c8057015c02a805f0ace15942b1802b163e018407480f501e22df45a1808d023e1d24600879d05b6070c5ea406180c2017c0898ae50ace15942b19293241e40b42458c1d07261fbc3d181c3038100ae030805f02262b942b2856301ae00ac949920f205a122c60e83930fde1e8c34581c197aa0b6c1728c010c96047c5a1402b80c2017c08985670aca158c015810f17ae03c41268b43023e300416d82df17aa07043d287f1072230741de88e709ed1a2e2b3856303851a0e6de8d7b030635da337d3011765128e25186b529c1195664d8c8902f632a227ec1f900d1137e920821b09f9069e91086bf270a069c83393b5276e137c08846138e9a4bd2306c37b1ff117ce177913105e1053610f814d06511486a098337100d073e290860d039e26d422c89b709822704a1989bd294e26e20e7c1cf0a43270ca4189c0839f27040e7940b0a4a27020e7c1cf08b34c7c4e041cf937a073c306845910fa506a22cc9c10c1a1664420926b22aa26ca0e7c60d137a270437f848b12ce26ec35e84590c5e1644a0d887d108249ac34f89b30c2614842f981ce8c1b26fc80289c08bef1f4c29344ab842a0f8425544ff8482487c0ab84fe8beb4e9c0b741e583ca1b922f6c33729190e6633c8673073212ca2e3c04f15f916f6716824103da0bba2dbc3c9253513b6276866f066e45ea2d8d03d23be420a2cdccbd1d1a0344653458f825e0c7a297c12f0d21149e311949889fb3f8c9c083a304310016002858e85b3001416c40a1800a028227cc00510c113be00288b68427001410944bd800a236225cc0050b3510fe002843e896f00145f74455800a115225ac0050b6d125e00287b2890700144344001800a000223ac0050bed11b6002891088bb0014369429f800a0a7a05fc005017d0f9600283e4870f00141c3440d800a30221edc00507b509f6002827c880b00145bc433f800a1a2a191c0050b610c8600285c6863f001448240dd800a0372185c00511910ac6002886c853300142de4219800a2caa0dfc00509f106ce0028b1a810b00145794077800a48ca037c00515d101b60028ab880d700145404069800a3fa2028c005142d013e002845c809b001414c404b800a251a017c0051281007e002802e803b0014042401b86160016002801d003610dc49e401b80ee006c355801f006a0a14025401f803e00743018cf122f223aa025c01f009e012c1a08278806b1874737401f803a01dc45a862300361aac19c904510f2007c4668a9310fa001421b893d085a23ac30186ed0a16243200fd055000a10b400e88eb003613f448683d121324a7200dc01b11f6007698f8005806a012c026801b000a01dc3888539003e0cdc036830f00d601bc034846d097a25941a88355003a4014361804f028a23ec68288fd1c9e375c7298e59056206fa01ac005003a4014486401f803a4014466801d009e2132002c01d200a247c03b801d0a5e4014498801f210621f442083df0e064d5c09f8151119a001439f893d125600863009484800b4644025803500ee0cdc841887f0eaa21e4549887b0ffe1aac8028051009e013425f8545031e05ec6748e2f1c4e124c2bc86e90cde))) (q (q (ReplayFast.packedGroup 6 0x4841d78ccf01921b5c1ad830300c60eec44482230371008e75380dd00463e4429e8f970a76017c04084f310760d0c29c40819d4e398c0bb806480473a9c04093231cc6044ca6284231b764c1c7c58029004601240778f6502f20b247c28ef905ce112c969876d1f3a0ec43724113a646044c73140dd81ba046e2088f8a81bb3a9c02480dd2646398ca628dbb0066046c7b2817702f24c1c6a48f850052008c22583bb0ede0ec468d92d31f39046e06e80efa646398c0778ea6822735240bb8ea681bb017c9848f91075e3a9c024805f010203744c78e6301df05e416b8f8481bb36ec06e8f90811b3d940f1808c81bb3a9c0198125218a3d94753812505fa065202fcea70102122c24f84ad1f223e2c0928049075e03bc6dd80330226046c667805f246240ca046c08d1df1017e7c883af00923a9c092853b0a7a3e5c06e8417023a35241f383ff24223e243b487df00bd037620b80dc823b3d946dd80331f220a347ce93e703d6471208dc49f1f2212b47c58ea70102046c29e84171f2e35240af81771cc5046e7c883af1d4e049424590c6822703bc6dd849f1f2212b47c583af1d4e0494245811309961dec402800f071d044e089812d01de36ec24f8f91095a3e2c1d780491d4e020429e80e11f2e0ac4203815f1f3a398c076811b077607a4a35411b825a03841588f9d1b760a040f28ef8822f01ac7ce41139d4e03bc61a867f02e619ec0b482d701ea044c7c2817f1a91044e27994931ffa47042f4867706d103be24f8f91095a3e2c257848b1d4e020461a811301de045c667867f08fa11ec7c48f9706de0fbc2584117895e3a9c040811301de0b5c0ad8f8502f2398a089cc35006e00c47c48ccf08d2056c731817905c63e12077cf65093e3e442568f8b075e01247538125094e122c61a80ef206614f47cb811308f61b747c241139d4e05fc03240ef83ba078c79190311df103766a48ea71eca0eec051817712363e6c73180f5260e3e4406e8f230cae088c16180ef1f16092c03f81b881df09540f38123075e1dc206ecea702fe0b9c7c240d3832e01aa03bcf65199e00c41dd80d103ce24e483d8f9d075a0ebc7c48f9100ee07e42398d1a818f08d411e856c812b352420b8f9a811b3d940ee81eb1e46512c7ce408b81920192040c0cb00cb105c6a44063808e0d6c1a883bb0586094c7c24061a58648ac23f405f86de0eb41be40578c720202016c403078203849b2402b80c22d0c02b8c21012a01945cd802b15f2055c0468b7c8057015c6108061168602540168b6101d6034c022802b0ace15942b183950c261de404487e701162c7a02bc05f01de307406e8af9005a2d840308b4301d6034c02b8c19008a159c2b2856301121d3c3a487a30fd2031c1c88065185a018c5cd81c3027203942358bd481df104461340dd805a2d840308b4301d6015c60c802b0806040c06e8779185a1f9c06383b91839031e1d880c681bb015c60c80e100c22d0c57288db17760b2460080a982760ac2030c0a900c200b45b0818100bd0256016809516c1034e019803116862be40b080a980ca2e6a04ac48f184e104460e408d805a2d84022802b0ace03bc01985650c26023458f81030ef21f9c2b1808b984e108c04a405780ae068402b85650ac20dfc0328b9b027203940458b43076a0eb46168c1d096e28bc0e0408b80ae15942b0808b185a0ed41bf408b80ae15942b0837f026a159c2b08063075a30740358beb00ca2e6c05480e50f3a28bc3cc8bbb036208a40894065805a2d840bd805f80be2c7a02bc08b173601941d68c1d005a2d840bd805680cb022c5cd87e5006e0192063c5650ac60e42032c02d16c20114015817502f605f45be8b1f182e1ddc5f580d300ca079c0ed8c0105aa2f52054c56307660ed41d68c21185a307409c80e509a228bc5ea8ef11775022e3f28783005a2d8404583951685022e3ed8037005a2d8402285670aca05840aa8af916fa022c077874680bf105c613405788262c7a02ac08f089500b602b8bd5005a04b416b8c170152306402a81d703be076c6168beb00d2038c06c805f17350156016805503ee02a460c82d7182e0f0457680671736036c02fc17f163d01562b3856300ae2f540e1879d0f3202a460c802d025a0154610856117763bac111805f076e30b403581ff17d6313c1148af880bf159c2b1805717aa070c3ce87990ac22eec775802d01ba1e9441087a3168600cc0548c19025a011c015875b018e0c8461685ab0516017a06ec0a9183200b416f82d315ca11a2054c02d05ae305c096805717aa015461085670aca158c2b083b301522d0c078829903be076c6168beb06fe1f8c3ed87a30fce071c12d8b1f19ca0efc60e839309160442054c05518420ecc01682d7182e015c5ea802b0ace158c06e87e30fca1e8c3c181c3038e076c126825b17d62c7c06c9121022d00b602b8bd500aa30842b38563180207740e1879d0fba00b408d8c18805b300402b8bd503ba159c2b181c30f3a07f45a182c91776015461087a5104204746168767217600ac93792d3044600b493683e7016e040c57c8009015107f602a8c211802159c2b1805717aa07740e187a510420474616879b0f1e1e7485d8129053230641e2847918460e5c5cd815502c22df457c8aed03fa07e45f594dd17750e5e015853d169606545f580c70703) (ReplayFast.packedGroup 6 0xdc93588530fae2e9201bc591110607ca015c037045e00ac19b82bc805708bc802900d0e7a0fe439d82cd006e1cbc8f386f528de1494852869f22aa17fc17e861d07a2141446887f510820fdca2d824f005608943508a2080570cb40159440849f210430e8849049e1a8217ec33713ed093e30e85cf0c82093ca2c8203066232cc847895a845f4014806873d07f21cbc54f915514d614141e886f5146e51bc1174037a01a1cbc80286f50e7a0fe401b8a9f28de4554535850507a228dc117c9af040e025415781de806f1bd401b946f201a401439d82cd291a09fc802915514ae2384472822e84ff40148aa8976806f4014806873b059a187439e83f90c060bf41a3827f07a2527c282858d10321fdc01b83b5225e23441fb84eb0a7e475c42080a30cd6033c092945b11720a140f48203044a4714808889685fb4014806873b059a0af4a3789852812523215ed0050dea2832158c7350336225214fc69d0da21ad436686f0853b182c7f94299a26a0002146c5fb043e087420640ff81fe179a003c3b3000d09fe1e88505279a234213ac5110b864ce204dc21b013609d413f427b84f2380413d428b86be0032140d00f1dd20b2c7af426b82ba000212dc5191b95095634e849508ce1bc2129d3cf1d3d092655e870914d908f609a82a7063d08d626c84d5005d07fea318e2083fb321464b817b194507c614f942283cb1d1400641e38d4e13042a041dfa112427c89341db8cd221e45498347103213b20e3c5391fb9070e81e925d22550706a5a88171036426c37641b9a61246ec0b441b7836e0802026c73f060e1ad4026836d080a4412066c1b9019a32da0dccd2701a2320a0d8c45f06f106861988112823b0d3c3cb40df87aa037a071c0b701c5034e21380d282371a54461411787ae496a089c36500520d9a087c241133903e67a28e4a81df1f5c15e40eb8dfa17c2071c52308d9034e06c841e811b1a7419f408b89c6139400e404d860e1cfc35a84f880530d848ca835b00520d541528a7101c6065c00e8081009a0d541ad8361005229c40cb808d01c60074177808b1aa2058c97f839d0d7e49a4179830b07022f72046c36106aa0d6c014808d05dd022e177843b001a038c6a8826725e64bfc062862f02e20f84281864f0226056478182c705963bb2026c15502b223ba01dc2b923822a92014c0ef0076038c0cd812b06c2003404580eb06b60d541429013009a1f5419b829705363c5c08b802901e203e48f880d3021e046c29c8591124a455c7f18ac10492259a08dc0f92026043c910853912ce455c3548ac10069045e095929301c60a148768117124a3f8c2df4117a442259c728908311063b9a026c12b1ed23ecc02680f126125314125848b1f5601ac7da846103d61c9a026c04d1ed103be095829300760d84006808b01d60d6c1aa811701de0374095804b06c200341ad83551ed20b1c1628dbf1e024c2481884d5010201a41e089fc81df140c51c80ef1cd23da416382c5028a36fc7808aa101e240c41f2902d056a0bc208bc117023603bc51c411b81ba045e7b48faf02c601361638dbe807704ac075835b06aa0134149829d009604ac8988117025644c45d0803b280a367a01dc0e302b2055c0aa81d5073e1354818848100760e042c4411782b2055403482f10d1e23ba089cdc9058e3dda077c33313d50136095815502b244c41b0800d011603ac1ad83552026044c03482f10d1e0ad48f880ef11de0132089c361001a022c07581552026055c1ad8355050a4a9c077829b03a6045c6688f17066e18140894117a0260b4403b411392ce1aa401a40ef8faa01da075c12b01c60d6c1aa82b9105647049b582b3174244c417881ef1ba64fbc9cd81d481bb0cdc19c81ce81a7372c7bc82c91e21025651b832d135d02361338d5081170d8480640818cf21a1c347868108a21a341794077913a24ba034c6730ead019613581f080c7187c30d89de80bf02dc12093ab0782012a02ec0b70979014e1e58b26801b014c02e8f91001a387c7cd848f0235017602e819b006700cc0318e62806700cc2458053801a387c02f8dbb01d6045408187790f0a533a019c3c7001a387c02f8dbb01d6045401980451f36014c09c90af01ca055c0ac801d199e019400d81d70206022c7c5877f127e045c03b4065878e04e485780e5003a1a740e5837680bf017402f8063801a387c0c0809480bf0554731405d9f36014e20b800d1235008e02e8059099500367cd8c35004604ac02f800d0aa24c1c24f94e109461574882400d801a014c0458cce80a7008c02f8f6500c600340b08e631b7603b40298f470c920b2477c40539b76014c02e872b00c900367c88023001a333c0b080631cc636ec076805f1eca049c2088f8b00920ebc3af81e703c63d1c3248ef8801b046c02f8f651f22049c1d78031009201a483d877f00c6398c011812b240e36ec984816309160032034c05f011900367cb8f91075e012405180311eca049c47f800d238a1da47c493e725d60394069806903f20b0a031c05f1eca008c0958ba1264605542568f91133236ec7c58049075e055c667834b02b235247cb80c901ca018c73b800d27ce346c27e8f8880c7075c0f5801d07923e7202fc02306a23e1420b8d4900be0614731405f882e35240118ba1264605540ab84ad05b63e446dd8f8b1e46)) (q (ReplayFast.packedGroup 6 0x296204cc02b14f102560158a22811f00ac493407d987e059c0d5807d06d2044c06c808f025901f65c08c3f02ce06ac03e816f02d2155c0949309025a0d8c06c8095018a02640158169261204a40b7835508de127420e839b0ca233949e28744812b00ac14d8297177e1d141cd87ec80fb2e0461f816703564bcc06a83ad23de0ed403e829701290ed60158363060e10bc2168744875b083c149827b05a70b6c1b1412d825a0b4c1aac4cf06aa06e21d0c2b5277d0a061408d92873f0c7c2af422984520e7c65c822719590e7e116822b1db508a67778f390452331a1cec20310890e5e0d786990f710e46953926f10e9026e31a809a871f441486c801a870318cc484437586ea007a1bfc15511010cf6097833c83e3189400e85b503e10df62898645056e0ad41f2436586ca50ba1bcc96722a2280a1b7c6a90af6434c83a436ba47a0c021b3c2190c890c5e1578337062d0d960d786090d32081c19682af0f921f1c40487a90f6e3fe487994ad007a0b3c1da81e71ced07ce2c8859503e50d860d787d70f6e3dc21adc5a50b4624521aac6c10d4903be0778de31a16061c749402ba63e00aa1a5c69717110cfe1e29342867b1ad435643219ed60fbc662425384a63a42185c5910b320c2a18dc78712cd0c2e0f98458861347048c2882b20760ae42fd821f02924f9400f83a108510bf619b8295828a207a13bc341230109d647a801e84e31a9c131426d83362212131c697055e176a0dfc68f056a03ec0df4231816e05bc0b88029020a038a07ec0fd1d9908161e481fb81ca00720efc2af235907068348449296a17643b141a787a20702077cd3502f60c2203ed2f304c60a5403e40c7826a012a049c23903ea4c345ae90250ad5023e04781fb0126025406393a0812b10241fe80b704da0aaa049c42f0125021e979808f04ee09c4357407d8ba247ba01bc13b0dd2190a004c009241100ae37a91550a4a00ac34b81df28de50cc077807d046213a43518711200a1bfc13a850507a2016c01b8a1f12d2181c0d78205039e42941a085e1010e3c3404a81a7027e30dc4b34275806e27d20efd46f286603bc03e823100561a7c8aa852504ea0cb442488ad03be25d213ac231102601f2118d43300fa00aca3782750d2e0bf450589610462281a17ec2fd1fea077c39b4275a8de00ac03e87110d2e0c2c157831b22aa09d409f85f70642256439b8975066e471c43e887910122a4c18e83170bae0cf4a1a82c507e10cf62c8922127a90c860158ff500f90c6e28b946f055e00ac03e86a30e221a7c2298275027e41d443e887b10f220244198a93287e458c39b430b80561a5ca37807d01de1c4401b8a1f04ea053c0a5830b174620bc4048fef10d646c4841903d039e27fc4b3430b8b2216543f58966806f00ac03e86a3200a187483a887d10122104185873722aa27c4a2d926b050e00dc0e7430b80fa00ac2cf882d24d645544af42fd9fea260a077c0ef05fa50cc50a42fd81de01f434f802b0d4651bc85290530bc247244c682af065a47ec4e88341010e0cdc77740ef8a4a01f47f685e928da455434f802b061603bc19e884881df1a8c37c831b0fae20cc17e80ee863721ec5a6430ba81e28444b1882d0b3e20bc3eb8fef10a64abc2e28b6521060cc414281cf2482259a17ec447287d08c62cf81af0c3a1fea0efc33724c9016e335866d00b50256318853880fb0c2ca4186f5005651bc292931f064201f45558231132501f601586f5012a520c185946f263e0c84292807d0e6e1a5c157832d040e077c17e8a7b1456053c0a5813f06361f1c419903d0b2216643f58ac283bf0abc80181df152101f604a830b0056520ca3785250d3e401419f834b0b3e1a5431c900313120f44282927106f644d425f84d909aa01f44d2875324ea046a1a5d48328de0cfc185802b012a4c7c31c83e7200a25fc35384c10bf223a44c4837b1afe212a19fc30b00561bd4a41946f263e0c842928231840e167c157832d105a0af42528839027e04043d58171014608c2190c96f144a286c34b859f035e20b43fd88090c3e186c43581cf12ce18fc8338a04861750cc34f9483012a1bd40158a3328de147c2928697055e26ac3838ab71592300c103832d06422a6c515830b027e0404471432193560cb410382af03bf0f4428281de86171a7c2298a2b090e04fc1bd831b202a15d217eca910bf229ea04ad48322aa296c37a8095290645544fd4095a2aa520c04a943314cd0256a378095290625ec523802b045f051415e40958a2e02543978724812b4d0404a946f005614740cd873d12f60dac53340958a2e02548aa822e857b0abc4168207065a4ec2117d0030f5d02569a0946f005645544bd8a6714a220b492e863e80574014806872f045e00ac8aa8a6a805740343979005045e00ac566946f135e1bd451b873b059a1cf404a827f8f5220242b08207065a3fe439090f3046218ec1f59440812b28dca3789af040e1f2413a8095027e457a117d005201a1cf4a37822f0dea25ac19b873b059a523443e884100561cbc13f926b0b2232cc13a814f02961faa13fd46f04fe08be015851720061bd41179005201a1cec16691550bde181430e82bd050e14840e742bd8c3a516c01a884f0d5621547f78527139508be8aa91c1200a403439d82cd0c3a1484117424f9fde17b2117c22313ee) (ReplayFast.packedGroup 6 0xb8c16b8f1b00a601941ac8f2c80a7011c0294065a612133c25440418b420b9c10c81d72226168416d82ed22da0194818804103a6035c0bc40418b424c24020890f0452233a020c045008e012412d8967117622fc31084490081096e19b8efc82f31684032930905b640c40eb8efd178205e48724229828a2f0206bc0d717ae4a4a032c41303ae01247358fa100ca48fc11440658092168416d82ed1eda3e84233819d22da086412d8679009e12640618fc3275a40e47e586c500c9096e02485a105b63db462b819d05da0b94259864b1b860b247838adf0c6e297a114c1791d71086641581d78b42025c0238049082610649f28f2704ce0c3413982db1b863db452f82c91e0d060e29381af081904e6a4691c705990456480932301fd02c601480fc802b00542dd8249067208a2019c4af0a0a13e200dc19b078e42bc34e8199016200cc00d80e502261b3c39f93150a4604546228bb312e616040a78386822b066c09c83c7215e03940198113033200740eb869d0d86006c10c833d022a36dc7b08e1d12760dac1ca41158336006c1e390af0272066400e873f262a0f9c0eb86c3006600a407281831b5636846bb811506021eec85d82571922055c341418383360f1c85781990e7e4c541f38033005203941638f671c263ccc1ca877f0ed6095c66181570306396212bc0d1199108666078b4e822f17dc1fb40b1878e00cc0cd80e5215e1cc40894033868600ca029cd99058e3c82019c05306b2066c019811702ca02c400d8973058e372a058c11702ca014c1ac819b01ca02c208bc19b06b2014c00d80e502e2144c29c8570816325cc7bc40538036066c07281591742014c05890af07862c4458182f481631b0c0298ba10336055c1ac8199003600a40728117077600cc10c876d01623c7c12b8d3d2242466c9ec8d70816308ac06880b1058e366c12b8ce1060244843df824d2891086664982c71989045e08b80e517421ad41d08e9d0bdd045e0cd8359006600a40728053003606645d081590272055c19d833104820b0c1e2825b06860d0435a804d0a72168c17a8add029e13d435585ef0cf608648228591096a0ddc08b887d1082175c93583d6871f12f419683c480a7066409c805306b20ba41c793368bdf0d640cc838e84b7096c0194115823204546d545e79f6635ac0c38e3e81cb03941e384748bcb03742d141b383663ffa2ddc5bb077d00162898005260109ae0aa826a8b631e7c43e41fb832e07ea2b4d44310fa183a2abc54d295513ee92193812482074c15b821b1671139e28984fa8497092c27e446781b2099c0f7819d25fd0d2634a85950b610cfe2b48858843b4614415821f043a05241ed43258c7201c2181c5570abd0a3673c8df902f63472125c32d09d908fe296830883ab1aec40080708257148c1184071a3820d24159915910a20c94415903b13c20ae40a4812b06ba01e44cd823f00e2092c0f7913903a904ae0958851230a20ac0a4823f06060a32194c21f161e0f6a095c82b02920d2409583050e1904ae4158149069204aa146c6bb05660d2415c883705f2087c146801e82570d8c095870c851b4c2c3f5833f051909567648a291f5d08063238e4a834720b404a413186b20032087d35d0abd006e0cc819b09ce058c0aa933700361cc439484670cdd006e99b84e7021e044c271801a821f4cdc0b0815502c600a4273847302620d7c39f86cf0dc6179c11883c70bca33bc00e825512e617a40d1832904021b6c08787370b46072406e89568bcf4cdc39f8d7089cf0d0c0aa816302c20d441ac8029026225cca2794e1261211cc36184e3003a075c2f384e70775179e6668e5f1f263d847a18f871c3a03441f7935f0232355c3b444e78a7216847bc8e731c7e3efc7ee8cdb03ce0464068822b07de21c4439876907561ef43f084e687070e0c78843a5874a23e21f6c15b07d91786239826a863f04d418f4185830e06146ec44ff9cc206146a34379805213fa015c02b06f1079601581e480c700ac03145d980563ac22ebc02b11e5174601588c48b8b00ac42b45c380561ac22ddc02b13c90b4601582d0857700ac15d41a9805606a22dac02b1b5116b60158d08802b00ac00a4249805609222d5c02b110d16960158b9e8b4700ac809458980562c8a2bdc02b28ed15b601590f48ad700ac8784567805625122b2c02b1291157e01587448abb00ac554455b8056254a2a8c02b1215150601589068a4f00ac56745258056253a28fc02b139d147601589de8a2f00ac4e6451180562b2a27ec02b135913e60158a6889ef00ac54244ed805628d226cc02b1569132e0158a8a897b00ac50144b78056232a258c02b118d12be0158a9c894f00ac50744a5805629ba251c02b152912860158ab0893f00ac55e449d8056286223fc02b14e911e60158ad688e300ac4f3446f80562b8a236c02b149d11ae01589d488cb00ac4f54461805629fa22fc02b150d11660158a38889700ac56d443b80562a0a214c02b158d109e01589e2883f00ac536441d80562b82206c02b136110260158a30880b00ac550440380562a621ffc02b15a50ff60158a6487ef00ac4e343f1805629121f2c02b13f10f860158a6087af00ac4bc43d5805625721e4c02b130d0f16015897c877f00ac4c843bd805625b21dac02b13450eb601589a8825b00ac54740c58056)))) (q (q (q (ReplayFast.packedGroup 6 0x146c15382a9000600a429c92a30cb2019c058400f8222194c0dc400b85460a9c15480030052002c08393eb010a0002005c9a7244e03dc21e800080131f4418e820707a9001e6a28d3b058e02aa001c00306ae001c20b8c78800f00a400480030eee015417181748007028c00481f50b1e011c014835700060024173800d2556002c0078ecd00120b8c023802901460d5c0068007058e361c09480f105ba1924267400780120b8c19d80470052028c17383571d06077476192ab06860d3c018800709e6057c012873902ba3b3c88c8d87076e39da003c0f51d86049c0068ec900020b1c0868d8705ba056c23e87391952001c75b403180120cec023802901460d5c0fa800d058e361c984852913ad000e1ab800d008e0b1c00140259b3e4b4a001c00b02ee032c023812300520d5c006800905ce4aac0078025000637147368fd7261204a407882e3095a0b740ad815d1f8a33547e9847d123a3ee2012c357008e002417381eb03ba366c797812900d5000e005817701960d5c95580251afa372c19d80470246028c0fa83570006065429e8dc909e6275a001c7930f2a1ef497d8301000637043618dcd24de0a8c9784025801605dc023802906ae003400480a305ce4aac00781f5069e04a40128e7302ba3b7c1cf806b11b9009600482e3067603c409480a303ea00a416e847b211606d411c802517ca17d2007c7050e062ec45f38123019605dc0ee8b9118f203d40a99323012231a458682c700622d54984815d095a31cc62e853d051d002e1a0835701462ccc005804700120b9c692800d0126161400740938052346459980a503ba048c95581f51ac20b1c67081290126322401880e724060aac00e809f1ada18e41d58d590af20762049cb330125029604987388017011c1ab8009001a002c6ac800f013f4c242568d6a8017011c1ab800d0016003e1638ce080170d5c0518239191200a439c8223008e3464091800902520b9c692800b00d635b2004c0a303ea011c1ab800d00522f6c092822305260a8411c823b0466033c02286eb001e05ec05280d300121ce46af8655191a00c40f580c7033e2b7c17082e9058e3144079809f1ab20ec481a86c50c96358204fc587013e0dd2063c1eb006201145ed8ce9058e31440058d59018e35841db92b2818f04d424d400b8062165c98287690015029659987771e250026067800f02f60d5c014812505420a4c37580a3047608e4111804717b6003406987390caa40c467482c718a2031c1148d611ab207740188045075e123c38f875d0011003e1ab8029024a0a8414986eb019e028c11d82390446011c5ed81f5001a2ec465480d300621ce468c8089014a1da43ec8789058e361c10c8ecf018e3b0c12d810b001e08a475e83af11fe0e4c0ee857715be3a0a12dcbb1225208a6210841a818f0f2c063421983d6245c18f8ec2819f0d5c0148df30146049411c8c9b019e00c45bb823b05420a4c111804717b6003437580d3255633ec04480a50ed242ec3de8791032a08640cf8dff03ba08a210cc357001a011c01480a3024a08ec5bb82a105261bac0698d5f04ce096c10c801f07ba198a133c0f3058e35e210cc02906ae011c5ed8df30146049411c8c9b019e088c11d8b7705420a4c37580d319f6022405290bb0f2206543b487bd255600c410c800c84b700a41ab804717b637cc05181250472326c067822304762ddc15082930dd6034c67d8089014a42ec3c881950ed21ef46af92ab0062003401285eb04330864114c75d0756012c18082c7098a35e409a8e34843307ac0ee8e4104d237fa0ecc6c50b5d049684580a3808e0d5c006802901460b1473f40a3808e028c1ab82c50019028e1ab812506ae003401480a3179e011c17382e305d634bc0ec8d210eee01540bac17502d107665e7812302ee3c4472693231e160b1c6cb815b02ba32d47878469000e3c120bac12906a9028e06580a300aa3482092cdfd02f605d469087771c99028e73f80cf1969011e1a78357008e33140148e9b04323de402a8d3d02ee396c9918357069e3dcc0148e9b024a08640238cc5001a1ddc04880f51a7a057c0658f770a7a06543c887f90676054c0ad84e91b5e141c1f382cb18863bb2023c34f06ae00a474d80310146033c0ec82191ef208a40148357069e0d0c74d8219024a0b9c0238f1e84533a6c991822902d1011e023853b1d363dcc29e8f771ef2105c2088d3d1ede05dc1d78e5b09e614e4245810d00d63dec418857920ed08a61718c15025203c42c28f730a7a3ddc7bc847b05b907661a783570052076410cce151d3652e40ba87771cb507661ab834f001a00a474d80cf024a06543c890bb03b208b4776822301460cec10c81a9069e0d5c60a812905c600340148e9b019e07641168eed03ea028c1aa8c1501e204a4051877702ba34f41cf8f7724220b7423e8320843306a48f8816902e614346cf4125982a049467e8dcf0b0a3dca0ecd2eb014a396c04487771a79040e09081030ef21f9c0ec83b30631075e2c9855c82f318e42af40d78a464f22032c123024e3afa029d3e500f9012631c83028083011c0eb82190082393c024805306823c92029c4b7008e0c4479040498092011c0208f27084a075c72782192226014c7928065066605144534065839e0ce42e088ce80a7011c02080491e4e075c5f085a125e6) (ReplayFast.packedGroup 6 0x1034143846481470d0c9ae8b810c661aec3808fe3287a074c21183a306ba0d3405382f10146086c00c42a78d3a235a151c34109bd083e107823c800b114c00241c58d6a06ec2be857f0b220b6c33a81c4813f083c04f40f1824e10b40bc404781e2011a033c63900cd04e631c81388017002c02342a18c722aca14ec921008d07c60f8804685370e4402342959146011a0f2c63903c9018631c8060809b0134023428f8882011a141c5b7008d09ee31c85d884df110c023426d971e011a134c6390b91085e31c821684cf18e443b42638b66011a12dc6391899091694d8046847f18e4189423d8daa011a11dca13008d08e62418046846b18e415d42338c72429a114c6391ae1088631c8d7e843b18e45f842198c7215220fac63917c501e631c807883d718e432641dda7c2011a0edc62b008d076621e8046839b4fac02341c98ba6011a0dfd36f008d06d631c9314836318e496141a58c7244e20cfced1008d065639f804682eb18a4023415b8c4a011a0a8c611008d04f631c8444826b10e40234129886a011a093c42f008d049631c85be822b10dc023410f8e86011a086c01f07460f6a078c00b01e103de34e815902aa22ac00d845481e31d0ca1440eb88ee05ca067c1550bc1016e332805a81970cdc0ed409b8e02026a063c51b117902fe22d83a481771c041c040b1837e02fa055c3e3036101060208372814b0f44311871910f24154275866b0cce0a72051c67b0505021637e824480e30db4001811280ab392c16b8f78808f011c02a83430839015602a84270682011a02ac055080602142048145055e17da023c0850812011c0388337015501c605280a300e2011c05880bb26ba157c08a88c08177028c038804726ba157c20b8fb28163029403880e50146011c0878112814b028c0388047021e011c05280aba6ba1072052c05508060214204807109b222b40ed83fd20020664089842b08e9028e160841d010a102403884d900aa100c02381452356204c19b90cb03b60ff428184d70d3a22ac89a85d7020a041c1c4805c810b011ca5d841d00e2136402a8403010a0d1c40c80470676461441582b9013a04fc0a4865d003e0c9c1fe4071808e01c439a841d0e820b3405186c1081214b40ce83ff066e1c5443e887b107e20cc05284470cc209bc21440a580e21cd420e80a30812011c2968337033a0ffc38a887900aa100c0a282af0bb9028e0238093867608fa042c3392382109a038c0470a5a09b4269804680cf0d0414980930cf9015602385310ec210740238feb2006067409f83ff00aa109c0338409066e1c5443c8a93062e175c1a0829302be19f2033d28b008d01563b0841d008e06741ff86a91fd604fc8db8879152601540a8840880ab1d8420e8339081d011e033842700e21074311843b0d560ce482288791526021419d8409008e04fc207404780ce109c21d8071083a1aac02a81bb010a0cec204885f01760b9c02384d90336259429582fd0805021602384d9033610ec038841d00ce109c19c86ab00aa06ec051882b0812217c04280bb028a059c29584028147019c2138071083a188c21d86ab0672411443c9055008e136409f808508124fe4201929d07a210b41fe40858c46411443c8a93081d011e21d8071083a1aac0338427010a100c9fc84091e62183c10488791526442409f8046810b14ec033842700e21074311843b0d5601542248085097e174435a83070d3a1bc41d4909110f6028c43c408588761124038841d00ce109c31186ab010a0b343e5905f10f621e41c680a3a0aa443c1fe821d08121734214408589d201c420e843b010a0bf4204408580e2107429d8067084e0cec41582370a724c6c9fd407180ce109c21d834305820b343538761080601c4051406b8d2e112437d86a710b603ac3fe8591228647a202ac06b083a0d0c4e9843b0582174416686bb00ce109c02a869708761a9c4e984d90d76021415980a384c61022042c4490d4e0be4178810905f6124c8f58b2480d701ac2bb8067084e10ec214808508120cec3c0884d230a0eb42e185bf0a660ce40d78efe810b1aac30782af10fa21ec49985cd027e1124201850f26ae0f341fe406b87fe1afc035840900ce109c19c843b0d561c4415782951266100c09f84530a02139a035c33b05661224415406788760d04033841d0d560214204833700d6028c1ff93f5075a452ca0940a3866e1c5443c8a9328260eb41078293013f09ec33e406b80ce10740428409066e01ac1a081c903a607341ff871510f22a4c19184e728260eb414986270127055c15d4085a10a01ae21d8067083a100c17e91c10811019e1a0843b2036274c16685d10d4e1a5c03884090dfa0abc9ee84030382218c36385912442170a02ace870805011e29d84e68063057c36f402f894e147c2e288a0801f1a8c35584f6801700a40058003001e0d7407f84170c29003e00180292545002e15382a9000600a4005843500ce4a8a005c00b046a0cac007839b09b5003e0058029005e041c08e813c8017000c00593eb09de0a8c14d82a9005200c40078047269e08f402a85390a26053c31489a70bc610fc11081a5271101566a285e507e9011e014800b00064fac27784e70a7201f2007c12f26364c24a23800e80630a9c00184b900764c6c415400ba7d6002a012c4750225002e21a800b0a26)) (q (ReplayFast.packedGroup 6 0x1164051840d0b464582051c19b102a20cc40b884127ea28b4237844b0d2e12ea03cc45f0c0601de232850b034e1012027c761068600b49f682b1009e15b430180770baa0f4425384a517020b0401c82af0d2e123425187f30b22142203bc02d27da0ac402786bb22ee15b40568603170201dc25384a5058200e426082af0d2e01e405184a30c36123203cc51f0c3e0ccc10487a1082e21142ef8d4b104a426c2a28177081d01de35d91770582141401c85f9097a085484482af08c2206c051909b233e145a027c56d093a11fc265844907a252d41a191950582205401c80750d2e028c15793af094100ee28b910f0a3d00b6016841f039a00b420f83430d7600ec74383f0807700b420f8343058213e40ea83e5007611b402787af098211248ca808504e20f8405183f680d70abc035404f805a4fb420f403b805a2e1420f402d803e0f9401d804d09f200b41a08ff5037e0f5a016c07710f22a4c00f83e507ee0cd4207804f027e00b2027c07710f22a4c027801f07ca1c443d7807907ee0cd4207813f09ce162203cc03b009a13e43518697009e11b4260807710f620cc363859124420f8408d80c480ef00ec02684f90d46007c84983e48077013c01d84f90d2e1a8c388817908da007c1f282af01261ebc83a887b106601dc03c811305f647b49dd85910f8a0f8203bc04f007613e4236871102f21a5c04987af003e0f940f285b500ed024e35184c1283221ec43f88330eaa1b2c17d8071031e1512046c30700e1013e02787af003e0f9417e808c809f007c02783f70a160f9415785890bed013e00f83e506820454296850b01261b042c48521066e3ecc1eb87191cce1d0414993f50cfa21f443d8d9f09f20f84057883f1066013c2cc86972519024e310915107c1023628583f0808f501400d403b808e00ec1f8407787ae3fac1578711027e019c08b40478d3a01dc04680470f5d0236274843307ca0abc03c84510c3a16242f685210bee21f41eb83f7107e0a4c9fa809f038a0f8203cc3e50682162408b4047811a011a03bc4bf09ae1ebc355941910f61ffc01d83f120f2042411b804785fa0f9201dc7110c3a19149fc837d055a0f9409f85f70a420fdc03383d6805b3fac2c4401f90561c140169185207617a42fd801f0bfa047401d401f805a0cec00f819b056645341b485530125007e0a493f9067600540ea8077003e0554023835f0a723e046de82c71ecd007e0ea802d02920cec0a682b9003e0acc8a693f90e0a01e4049c05301ed01e6049853880ef46142f4802d06761c1403b80fd06d2034c4804077805a0cec159914d029205349fc81d527fe011c29c85e680770cec17781ef007500b607a802d1742011e0aa8781067605340cc918502b20ae400f8533008e13541c28480808f0cec00a847500ed00b607a833b05661e048e082b9230a01e42fd821f0d82013c00f8afd005a02e4070832908ea0692016c33b057203d48c2821f003e1e048e0807903660acc07388f4802b461410f882b06620ae41598015008e47040ea8705017e00b407b93f9029214e400f80938d82024c47a402d81d60cc415c9185043e20ac07a801f06e200b2075c331238200543c0882b00f20ae407a9185043e09d203cc079131e03aa016d185017e00b49a640eb80160d8a073c7050ce6039a016c3310572461410f882b01ea007c1598781002a011c0ea870527f214e40d986c111ea00b4073c46901d502fe41591c127c9024e2aa80be80a347dc8f88362802b1e04028882b02ae470495082b306be00a4023833103aa4fe40cb814902b2024c07381790be64a9c0938309002a4a4c14640e78126065c4158331046e0c248dd40938662014415c9185043e20ac0a493f905660d7c02381d50e0a14e402781b3054a4c1c14f93f903aa011c19880510572461410f882b0292007c29c88f523820f041af81b300d20a9457681ed02b205543c08157005203c400a828080a3011c19881d500a2068415c882b230a17ec10f93f90332052429c84750b8e007a028d1c10662068407282b9029a06649ff85e7056620ac16f847502922e840288399003d011e0cd804701ce4704198807d27ca03dc3c0809300f1011e1988046834b49fc1b140bf8d8202fc41b40e78aa6039a03cc98f237601e41b140e78662011c3c0819b23820cc4a14807101ce0a8203ac3f9099611fc138846a807f075c2504039807200fc316842b034a10444f0403f807200fc8bc832509da12bc27e8479007e518427b8511089201d201fc4af064a13b40a28471064a13b41998479081e14443e48841004100e627c8603095e0c942768145050e11e4316803907f2197440b881b213600fc05186ef08e10a1e27c84af064a13b410a8b8507f1085630d8563028a180c1e8865d102e1fd442088b9288251c4a2d863d041208342ce927a842302749d341ff88ae07fa100c6cf04f6125207bc0f707e9048e934844a80cb01947718e9881ef22447d440e38a4602dc07b817302460414160800301c503de29180b7005237d41188211042a03da091c42d0d3a148c05b8173020e041402e84e307120a6208fc35306a20d041004119955e345c143406582460464032811f175637bc2c28d8483e30a3c0f8428d9f5a358c0c38e36850f4a546f241819c16395c0c08d3284371c8c006417d851a05fc0be8ce6814f) (ReplayFast.packedGroup 6 0x9c2528711064a00840718523007204b448c84c10d4e1002013c711064a00848bc8145004e145c157833320461f2440480e30072148c04c93971231009e38883250042185c8bc80ad0e02465439880390c6612ac1a186bb0d4e130422481450ada1a5c1578271010a070428e886300d62c945c182fb004e11743d8405381c60082024c0b70c2e148c2fa85eb02dd00c69f68061064a0e3c01880730496130402981090d4e4c243b085c520f201243fe813f01ea41549f8850325a1014e1a180ad00c207fc20b93a500a50186192838f033606a48ca8731049613043538061077a0d641af8029031e1c4401080ad0d7601942b685c5089201f408490790ffe209c2a2407d85e60ab4708809480cb0f6428a86e105e60bbc34792a72016055c099406186b24fdc157832d064a0e3c0cd81a90e62092c26086a70dfa17142248e110e6d0126024834300fa105c291829080630c9415881a8802300c40148199032e14e401c8633064a311400388b300c2131c2628081049a4ab413c809b14be004426880648023055c0aa8153019a1b5c074801115121d7c6c592be8103001c0cc8197009e05640aa868909020fec10e404f800e018403284d105dd00c6003804f0062162a030cf7f1c32061c6a0404f8a7200e4027806104d230140924061805214e43198325000e10449e8806503524664152872d0102020c03085bc80cb2a340c086c5030a351a027c007006305640aa906f05e5005e29c8723064a046400b81a90092148c05b803080930c9402740318d720c942fa809d0176013a00bc0070a721c8c319873100720c9435c8d9f010e311400b80310092019448c804e80cb0c94028c523009d012601383c10716037c2918210806306c4018401783fe130408c86b900a20f140458049002e32740488064811714f40be8259044e148c11f8016810f046435c81ff0e620c9446981a900a213041e280870a7a05f412c822d02be07f46f0817f18f9021e35c81ff0092005c5e98c9d00cb057c1f6404986ba133407786c51815001e05680370156001c2a78538800f025c02480ab0036021c045800306a600dc056817900ca001c5d58b7102f62cb204bc55901550126055801b010e02b498d9309171605b42978048811703dc98d8166810f006c043812f263606e4045807c810f02ac01b801b015a021c00180d9003e06ac8909493092e0a5c0798179009205cc26e84e11a01021e0558037003602b404386e706a605e4024801f0356137404b85f501aa11d2045c34125e5021e00d8363015600dc056855901b606d40bc808b0a461b8c058877302de08c404340b1a7ca007c13991791b3e06da003c01b1a7631fc0f389650e821b3c36c86e30ade322c00380b1019f024400f815281633b646a28c7f12ca16842cd84f102e608ac06788af07de48ba003c96502ba001a055c0ab003602c4073931b05ae1852073c0b10156006c069c11f01f902ae01b80ad0a9a14e201bc0d30a16006c05586e3006e01c2058c01b00e102ae056850b09ce053c38180d30d3a144c229801b0dee08041b380b101ce11cc20880aa81cf121c0d8817281a7142c00d80ad02f25384182807080ab015430a40c5885a00b205fc30b093902f605e818a8173424425e40af96d25162051c523005902361048333067d011e23785270d2a158422f86a708b200b40238405055e448a023c047004211644c5814f029604fc293846f097e117c03385910b2a1fac2254067855e0f7c38186950d4e40f41a58865081a2a4c11e81c904061194199831c808f14ec22f802d008e019c237898b0a2609ac24092270d2e0dec29383b90c0e15ec0e14067808e14ec002404788b20084016845f080a443c40a84490a76092437e8539008e11bc26086a718c2077a023c405028a14ec29c8195038e39cc0ac82388043013c22c80790042011c22f808d0a7600b4051800509ce11bc09f8067081a0af429340a388ca187c29d845f0dfa180c002911308de0abc34b87f3091a10442c88122811b00b4202910f102e206c84d82af042a467c22584650a4e4fd413f840c808f008401680790a76013c22c8937080a011c0bc821508960e9c82d86bd113e0b6c1738112808f00b4027845900f2008449b853b04921acc361840507a2122c292855b0c06432c10a881720d2112c3fa884110461f141d3905b07e614fc2a1859106f60ecc0c881930f864bf48e2869d0fda227c083810503ce0784818868505b62ee2010c02d00f214ec0278459097e00840c78047080a09242a3882520aa432a023c0470043008426b80790a76013c01081e502f200b422c808d0b460abc13b8465041208a48bf833105ae047c19f85310809023603c853b009e05e4038402180f214ec110804f00f212fc22f80a30e0614ec22c86b5011a1b9c371827b09ca152c27382b70d5a04fc0a787eb089602bc198834108ca103c3e488410042149a057c6b50a960ad42b982ef092e4ada051c53b005a1014124881080f3013c24f80770a16101430f84650c36112c2ea845920ce117c0a294b50682028a03bc04f093e01dc360804f005a180c26984510a5a0674a54844b071a28b42378599048e20f4429863c80ef013c22f8459005a180c03c834100ed01e60278459005a01e4285804f08be1164016840507a20514a5a80a3809e00b4301881b2136))) (q (q (ReplayFast.packedGroup 6 0x169c2d48591077a01041a081cf0d2e506c43d8833096e12c4351819b0a760a242058557001a0cbc3e7875d00560bfc46a402b896212dc3ae84c300550036006835304a5012ea0d887d10820126a2c86030189010634b941b10fa210425b84b100820a1414981cf0b960a14a0d887d108218742c88599008f011c2e78640808f1c6c0dd831a8083506c43d88330d4618740cd836306d20bec526816b076e0c2c02085531e9101062d4819b0a760a2420585531d5d00e619882f7012900d600f80030a76181401a8337067202fc0574035803e4abc43e88090c3a14840d1401d8a42129a00bc4af1fea0f22001c01d003e00c400b818f0006180c05140178a06148c80380408007027c0388305003e02b40018285002e187401a86410d46213c12784ec802f0084045842b0095000e04f8071003e007401c80ab06620b5400185230081000e001801d003e140c00b803110fa21e442090551526144c03e809900c618f4023802900a221bc03940478ea213b2014c0cb081e147a001c09f003a007c2818017006204fc0018523008221fc3aa8543031e00a2020c0210bda506c276402980e202ac16b80f8800704fc0018029082e03fa00ec017008214c400e809f008e088c3c080b70c2e006c1188cd9082e10546398d6700921174064808902aa38ec5fe8dc8808f007c00b80410a62011c034807500af0204030822f00a1011e02e8e5100ae17b440988791526011c257405780ae13b202ece510496022ca0d88791526011c02bc751015d011e19b9265062a1cda020c01d002e001c03e82d9000201b404f80310a1e0dfc34980ad04960e3c049808a803b011c0208017013e122c298801d01c206c410b8411082e08a47de8fdf1f923f4c02b88b11a5203d4067405782ae05847388dc901da040a020c031005a180c00b809f0082063c0cc80290776011c2459405003a021c6378cd90a86104420b81eb043a03444148fc91ace3f7c7de81e90c760fac44688430fde09441129480808f010400b807d07be001c0cc821d0e1d010600b8041007e0076298801c8083027c00b841704aa22c416b8070803b00b40188505012e00cca0d887d108249ac41a85910f8a128a00bc09f0062007466d80411fba005c01683ef1f7e07d410e83c104b601ec0cc88c11df63b7c16b827c802f005c04f8041003a336c63c83e700ae065c0148155001a0eec12b87690efa011c8dd8d3880af00c476f83c7086205cc038806f11da047c1b44017802e011e04f819d024a16ac7f04017813e010499c8fdd0062001c7eb801f008e00b401984c1002d011e018801b015a0e3c260824a8083148c020801d013e015c02381592376034c038404780ae001c7eb8047033200a40b1826703d6160a023ce731d9a18547258177022235ac1a080db17ad010604f8c79003a148c048805d00be0104023405f80ba148c0ae8071016604f406d917f05ae3bea02ec52302c602cc11940479ce6015c7668e4b02ee35ac06d8413027a12cc38580b28083392c0b488ed00e1007600e80e1036208a402081651115010604f8031003a03841148ecd1dbe01c40af861505ae38f200ec09f0062011c7668191032601c400e84071dbd007604f80b501523f8409d83e7036210ac7df801d125207dc0208382808f0f9c04f8161015a372c28c81571ce605846e580ed06a203946c78fd7082604840d88fcd24763efa00dc503016e011c041807f1c5a017c0f6805d016e04140b9817101f603d453b82f50036489a023c213016e140c023802902e605bc16c810713ae017a023c0b704c90046008804680cf004403340a78022029a056c01103c902ae0088234813f00440bc409d8022139a04dc01103050266008892c80030044000409780220922048c0110921022e00885a2810f00442b540858022156a040c0110a4d01f6008853880eb0044237407380221192035c01108bd01a6008845880cb0044225406180221032028c011080900e60088341046900c601c8030807f004400380008073004401f846b055e00e4265849f028a17da01fc011068200e4265849f061e204c19b81a905264fd40df809f094200fc09b4039802200c41578051061e00e402681a90a26114c1fc8937093e0efc007941108d601843e3941280c30d042ae86950fae20cc1b093fd0cf64e042504051802200c4157849f126e11fc355803909ce04fc499846b009f0d040df4039802200e41fc81e5002215742cf86950c02127c8f685b1283500e649b80058022001201bd403005900c600f849c804f504c8db81ce800b00dc00240178a0a1292008c1cd004e00345318537064a004439a8535002e4c243198701006246ec07a845d04324fc2018c03114c614dc19280110e46014414840318022298c29b83250e6a1c8c29a8017261252540b4816d25e6035c008829305a60d1200bc417002d00460138031043600c420b80610062009c160800d0e3a14dc056853500720a2c0148199032e066c008804f02ae05540ac824120de1212030c031004e0b04006871d0a6e02b429a8039051606640cb870123761ab4034806109a2248c27f85090b55018620b8031804e04c45c040278ec200c49f680270e220c940108b85093a45e48ca873100e9009e388832500424fb42b68031004e12f4253844901c600e404a84c10d4e384415f8462804f) (ReplayFast.packedGroup 6 0xbc34b80110d46007c24580350036001c2a08551094e147c096802d055e188c8d885610c0e17dc892887d0ad205040a18809079e0fa42278575035a004a01ac0030022007c00bc005032a005c2534033800600140ca84ae805f000c0028195095e000c00f8005032a00c400884ed0196204c019801b049500262538f8f09790016001804d000a004400484af0d4600e4006851f238e21e4549801f094e00bc207813f006a04ac0164039800600240028011003e129c1a0803903b6005a01ac003095e1a5c00886a3001a147c8e3887d10f620244198175003e129c01788a1048a164401a86c88013007c0018009003a21ec4198031006e00b401e807105f6002c1b48011068e206432e813f2196260433386611f1e13b425e86cb0d820b5c02a84bf1abe108c44f403d80220d1c3aa8505292d00e6001826c80430d9418a40058006013400293f90012007443e887910122a4c18a84ed004200964b393fd0129008600183150446056c35f829b012a06bc3908f110b22237a004c331000604a409a8024800b0014010801109fa4fe41de82d1055e007443d8879152600e44ee80088073000c419869700221a8c005803106820a8c7d983b50a620f141a48736804300443c0802101ba007443f875500060544005803102ea04d414a828308ea01c40c78197040a150c0fc850308a60de2010c003041d007600890830e2e46c48e384790d561692008c085003e01a437e802100d60abc01c80510892001403a86a70d2e0044030808b040e020404d8561166e18243b187a70f8e20bc3da94ad003a1c8401e82cf028e0d6a008c003007e043c00280750d2e008403586a700720144224801f00d21bf415780810ac219c401880110036078a01fc003007e013403a403f8d2e0084035803900a2112400f80690dfa0abc01f8065275e205401b802d07a252d201fc0030d2e008403586a700720144224801f00d20abc37e803f03ba0a742c8838d010215843388763100620bc8f487210062018413781f1018e07641dc403f8d2e008403586a70072014400f8069055e074c2ed8072807300e428580311316053c0a58021003e001401f81d1021a004201cc0030072013401fc00300ca142c018898b027e0084035801f00d201d426080810b2a019a01cc0030a1600c44c5814f029604fc010806b003e01a40cf87eb00ea16442608067010100de00181268043000c49b8051002a00c4010802b824e00b2010c003003e01a40a282af2196023440d807321360d040df801d80d201840459160802b000c08a40078006013a002c04d00070054003805127f2005400380510056000c010842d0009001e00a8003000e018400f8052800f0054003801f00d1001e00e80030d3a00ac157832d006e1f5c3db8721007a164417d8007101900de1968207055e2172015c01d002a000c34e802b003e01a415780e30a46135c22891d900c2022c89a810106f60e5a015c015003e008200ec0150101003619c800c802b00fc01580150792187400f801c802b00dc00a8041005a006c00380430a7618748eb818f0071010601b8007002a523443e8841008a000c9358591278a1bcc92b8675053d000629d85450a7e063c2818000807f010401bc02b006e500c01f8601025900fe00a804500060a9c2c640378006011400a948d10fa210401682a724d500561988015066e037401f84bd006e1874429887b2106259c9fa8e51014100de00a83370fae011c4b386a9006d011e00a833701ba4fd4910809529120b4201bc331002a0cdc01584a7007e12f4001861d20ea21f442080470ae60a14a2d8036808f00aca0284a6807f010c2458003002a00ac19b803f094d011618380028083010c001803f8a760012015c003005628b4018402b803e010430e803f005600b41e88b6f11a212f4420926b0b221f142d6402b8056007c0208045000500ae00f804100061ad418380070056202434e80e30de20ef4a448094807f14ec00f80410006140c282802d01c60ef404a836f12ce072c2dc81fb007e007c02080030a0a00b4022c0e3077a02541b78967008a419c41780dd1631010602080310196011c282802c808f000c34e80470b2240e426b8006808f0cdc065801b1ca21632022c00309ae1a7429180e3012a44d430683bc808700c4020ca2d000500e629180008057187443e80b88047197c02d400d802a0cdc0e740038006003403a80230a76007c03c917900d2142c02b4023801a01cc30f80030a76008c3c0842d00ed008e006807300c2029c00f8605001a01d4034833300461f243d6884104ba2d9482881bb0b221e1c032402386660c52006c01f001a13b419b85670aca000c29d813910f2415454982af004612bc0a2885905fa0f4c2ee820d041613dc226801309a6203c26491510a5a16ac0928fd48047142c001400d8006142c015859f0b4e16a4006800300720cdc957887f0f1a0514020887920aa0f4c549853b0d2e0abc17e9109081e17742e7820d04161134047802280830114021818c80474abc43f878d10f620cc43e88410d4618743a6874b10161e2c3ba804100b2008c085864111aa1d640c44041881602f201cc02b0b3e04b201ac2c5286a04b2015c00d066e4abc43e88410092000a006c003003e00d40cd83bd0072506c43e88410c3a01041a081cf009616442cc80470b32)) (q (ReplayFast.packedGroup 4 0x21ec419903d03e60252005c003066e007c06e833102ea002c841801b12ce09e49b382630182030c1d184750031006e001800d000a0654007801f21061c4c4b3862303a6073a009c003000a065400f84ed055e003427b80110026001c23885f7027e027417e80328027000c0028195003e13b42b2801109fa0cdc0108510801b24dc00f8011001a005c0178013000e147c311801b0d4600c42628a728037000c00880310036003400f8017000e147c311802f0d460cdc38b88791526004c01485510a823fd443e87ad23ae064c0c8817710be47448f0401b801a007c253400d8006001400980110062032c011801f010e0654005801b02a200944b393f5001a073c00e862310f200dc01683d120b602548188607073a090a012c01f0026004401880cb096212dc00d802f006e001c016800d039e000c018908310f2415432e887d0f5a1fd431082230d46475c5398193032205dc26280250406173ca3a823a804b000c310826104be06f4820401b8026004401880cb003e0ef4012800d039e029400d40258026004401880cb003e0ef40138809005e419c0124027800600bc34b80050026004401880cb0d46007c0ca800b004d004e01880130a0a006a013c7c910d621f400e90830f96009c19889670c3213ea00dc0030055005e00180168027) (q (ReplayFast.packedGroup 3 0xf1438b812710f2001c01690550a2e432c2fb84a5027e0272000c003006200340028195001e004c260800b0e2e21ec41980010b221a5c363400180060024018800d000a0654007800b0e2e21fc3aa887920aa004c260801f024e00b48658019002e0abc003803b0a8a14fc00085f7031e140ca7193d68033000c004800d000a0654007800b0e2e21e4549809d027e052c0a787eb003208f410191088033004c018801906923fd439b401980263fd41da4009800600c40068005032a003c005871710f620cc009801f0d2e40f42c88127005a002404e814b029e1fac4b383490129002e0188013003e037419b86970016) (ReplayFast.packedGroup 0 0xa8011000600c40068005032a003c009801f000212f47fa82af066e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30291 : (runProg 6 (evenMask 217) (s30291,get4 s30291 0) p30291).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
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
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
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
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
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
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h26 h47 h62 h64 h78 h91 h94 h96 h103 h104 h106 h114
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u90 := (R u26 Z1288 26)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30291 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3721,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1018,Z5556,Z1018,Z1018⟩,⟨(R u104 Z1962 104),(R Z6493 u94 94),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u53 Z2754 53),(R Z7228 u94 94),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3886,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1180,Z5811,Z1180,Z1180⟩,⟨(R u106 Z2184 106),Z6719,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 Z2937 121),(R Z7413 u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z440,Z4634,Z440,Z440⟩,⟨(R (R Z1419 u27 27) u32 32),Z6002,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2347,Z6923,Z2347,Z2347⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7538 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u15 Z716 15),(R Z5166 u114 114),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z1737 u42 42),Z6266,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2646,Z7071,Z2646,Z2646⟩,⟨Z3418,(R (R Z7738 u47 47) u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3756,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1070,(R Z5574 u114 114),Z1070,Z1070⟩,⟨(R u103 Z2020 103),(R Z6549 u94 94),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u53 Z2817 53),Z7260,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z225,Z4218,Z225,Z225⟩,⟨(R u96 Z1222 96),(R Z5837 u62 62),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2224,(R Z6783 u94 94),Z2224,Z2224⟩,⟨Z2999,(R Z7449 u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z561 4),(R Z4676 u114 114),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1487,(R Z6062 u94 94),Z1487,Z1487⟩,⟨(R u106 Z2391 106),(R Z6958 u64 64),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3245,(R (R Z7594 u47 47) u94 94),Z3245,Z3245⟩⟩,⟨⟨(R u65 Z843 65),Z5184,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u103 Z1802 103),Z6318,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2678,(R Z7115 u47 47),Z2678,Z2678⟩,⟨Z3503,(R Z7779 u47 47),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z88,Z3799,Z88,Z88⟩,⟨(R Z1123 u94 94),(R Z5678 u62 62),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u104 Z2073 104),Z6594,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R (R Z2883 u40 40) u64 64),(R Z7292 u64 64),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R u103 Z317 103),(R Z4398 u114 114),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u26 Z1294 26),(R (R Z5855 u62 62) u114 114),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2248,(R Z6828 u64 64),Z2248,Z2248⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7481,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u15 Z611 15),Z4718,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z6126,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z6996 u94 94),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨(R u96 Z3309 96),(R Z7648 u94 94),(R u96 Z3309 96),(R u96 Z3309 96)⟩⟩,⟨⟨Z940,(R Z5233 u62 62),Z940,Z940⟩,⟨(R u104 (R u68 Z1857 68) 104),Z6370,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R Z2714 u114 114),(R Z7151 u64 64),(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨Z3586,(R Z7817 u64 64),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3854,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1155,(R Z5700 u62 62),Z1155,Z1155⟩,⟨(R u121 Z2128 121),(R Z6677 u47 47),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2917 57),(R Z7360 u94 94),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z4501,(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨(R u91 Z1378 91),(R Z5871 u62 62),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u106 Z2281 106),(R Z6900 u64 64),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3094,Z7510,Z3094,Z3094⟩⟩,⟨⟨(R u78 Z689 78),Z5107,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u96 Z1652 96),(R Z6193 u94 94),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7030 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3357,(R (R Z7694 u47 47) u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u4 Z982 4),Z5307,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z6440 u47 47),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2737 117),Z7190,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3637,(R (R Z7852 u47 47) u64 64),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3727,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1038 53),Z5561,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u104 Z1966 104),Z6506,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u53 Z2760 53),(R Z7237 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z176 1),Z4153,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1192,Z5820,Z1192,Z1192⟩,⟨(R u106 Z2188 106),(R Z6730 u64 64),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 Z2941 121),Z7429,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z493,(R Z4642 u62 62),Z493,Z493⟩,⟨(R u91 Z1429 91),Z6022,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R (R Z2373 u14 14) u42 42) u62 62),Z6934,(R (R (R Z2373 u14 14) u42 42) u62 62),(R (R (R Z2373 u14 14) u42 42) u62 62)⟩,⟨(R Z3206 u94 94),(R Z7558 u47 47),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),Z5171,(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R u106 Z1749 106),(R Z6282 u47 47),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2660,Z7083,Z2660,Z2660⟩,⟨Z3425,(R (R Z7747 u64 64) u94 94),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3761,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1088,Z5578,Z1088,Z1088⟩,⟨(R u103 Z2029 103),(R (R Z6558 u47 47) u94 94),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7264 u64 64),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R Z253 u14 14),Z4224,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u96 Z1228 96),(R (R Z5841 u62 62) u114 114),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2230,(R Z6792 u64 64),Z2230,Z2230⟩,⟨(R u57 Z3010 57),Z7454,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4686 u62 62) u114 114),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1497 u94 94),Z6086,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2428,Z6973,Z2428,Z2428⟩,⟨Z3260,(R Z7626 u64 64),Z3260,Z3260⟩⟩,⟨⟨Z859,(R Z5188 u62 62),Z859,Z859⟩,⟨Z1815,(R Z6338 u47 47),Z1815,Z1815⟩,⟨Z2684,Z7124,Z2684,Z2684⟩,⟨Z3531,Z7789,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3806,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1127 u94 94),(R Z5687 u114 114),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2095 57),Z6614,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u104 Z2893 104),(R Z7306 u64 64),(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4414 u62 62),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u26 Z1302 26),(R Z5859 u114 114),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R Z2263 u42 42),(R Z6843 u94 94),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R Z3074 u64 64),(R Z7485 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4723 u62 62),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u91 Z1592 91),Z6138,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u104 Z2482 104),(R (R Z7000 u64 64) u94 94),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3319,(R Z7657 u47 47),Z3319,Z3319⟩⟩,⟨⟨(R u91 Z948 91),Z5281,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u104 (R u68 Z1863 68) 104),(R Z6390 u47 47),(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R Z2718 u114 114),(R Z7169 u64 64),(R Z2718 u114 114),(R Z2718 u114 114)⟩,⟨Z3594,(R Z7829 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3861,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1162,(R Z5705 u62 62),Z1162,Z1162⟩,⟨(R u106 Z2171 106),(R Z6688 u64 64),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2922 57),(R Z7369 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z387,(R Z4506 u62 62),Z387,Z387⟩,⟨(R u91 Z1385 91),Z5958,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2295,Z6905,Z2295,Z2295⟩,⟨Z3098,Z7518,Z3098,Z3098⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z5111,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u96 (R Z1656 u94 94) 96),Z6206,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7034 u47 47),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3375,(R Z7704 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u4 Z989 4),Z5311,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1929,Z6450,Z1929,Z1929⟩,⟨(R u117 Z2741 117),Z7195,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3733,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1056 117),(R Z5566 u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u104 (R u103 Z2008 103) 104),Z6526,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u117 Z2783 117),Z7244,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z206 65),Z4174,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1208 u32 32),(R Z5827 u114 114),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2210 u47 47),(R Z6745 u47 47),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2945 121),(R Z7434 u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4650 u114 114),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1450,Z6034,Z1450,Z1450⟩,⟨(R u106 Z2380 106),Z6941,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3211,(R (R Z7565 u47 47) u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z765 15),(R Z5176 u62 62),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1788 u39 39),(R Z6292 u64 64),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2666,Z7090,Z2666,Z2666⟩,⟨Z3470,(R (R Z7762 u64 64) u94 94),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3776,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1101,(R Z5582 u62 62),Z1101,Z1101⟩,⟨(R u104 (R u103 Z2060 103) 104),(R (R Z6565 u64 64) u94 94),(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨(R u117 Z2845 117),Z7283,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u78 Z263 78),Z4242,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u57 Z1253 57),(R Z5845 u62 62),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2235,Z6801,Z2235,Z2235⟩,⟨(R u121 Z3027 121),Z7459,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4704 u62 62),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1553,(R Z6098 u64 64),Z1553,Z1553⟩,⟨(R u103 Z2438 103),(R Z6981 u64 64),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨(R u96 Z3297 96),(R Z7633 u94 94),(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩,⟨⟨Z887,(R Z5192 u62 62),Z887,Z887⟩,⟨(R u4 Z1828 4),(R Z6348 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2697,(R Z7128 u94 94),Z2697,Z2697⟩,⟨Z3548,(R Z7794 u47 47),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3827,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1132,Z5692,Z1132,Z1132⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6634,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2900,(R Z7333 u94 94),Z2900,Z2900⟩⟩,⟨⟨(R u4 Z346 4),Z4478,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u91 Z1368 91),Z5863,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2268 u42 42),(R Z6855 u64 64),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3085,(R Z7491 u94 94),Z3085,Z3085⟩⟩,⟨⟨(R u78 Z635 78),(R Z4730 u62 62),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 Z1638 96),Z6162,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2487,(R Z7008 u64 64),Z2487,Z2487⟩,⟨Z3327,(R Z7679 u47 47),Z3327,Z3327⟩⟩,⟨⟨(R u91 Z958 91),Z5294,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u53 Z1879 53),Z6402,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2726 53),Z7177,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3602,(R Z7843 u47 47),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3868,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1169,(R Z5796 u114 114),Z1169,Z1169⟩,⟨(R u106 Z2176 106),(R Z6698 u64 64),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2929 57),(R Z7394 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4598 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1389 91),Z5974,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2321 u47 47),Z6910,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3102,(R Z7523 u94 94),Z3102,Z3102⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z5131,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u65 Z1689 65),(R Z6224 u47 47),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2581,Z7042,Z2581,Z2581⟩,⟨Z3382,Z7723,Z3382,Z3382⟩⟩,⟨⟨(R u68 Z1004 68),(R Z5526 u114 114),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1944,Z6458,Z1944,Z1944⟩,⟨(R u117 Z2745 117),Z7200,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1064 117),(R Z5570 u62 62),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u104 (R u103 Z2013 103) 104),(R Z6537 u94 94),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z2806,(R Z7252 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z213 65),(R Z4182 u62 62),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1216 96),(R Z5833 u62 62),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2219,(R Z6761 u47 47),Z2219,Z2219⟩,⟨(R u57 (R u26 Z2955 26) 57),(R Z7441 u47 47),(R u57 (R u26 Z2955 26) 57),(R u57 (R u26 Z2955 26) 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4662,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1471,Z6050,Z1471,Z1471⟩,⟨(R u106 Z2386 106),(R Z6945 u64 64),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7577 u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z5180 u114 114),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1793,Z6306,Z1793,Z1793⟩,⟨Z2671,(R Z7104 u47 47),Z2671,Z2671⟩,⟨Z3489,(R (R Z7766 u47 47) u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3783,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1114,(R Z5586 u62 62),Z1114,Z1114⟩,⟨(R u104 (R u103 Z2066 103) 104),Z6581,(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨Z2859,Z7288,Z2859,Z2859⟩⟩,⟨⟨Z277,Z4385,Z277,Z277⟩,⟨(R u121 Z1279 121),(R Z5850 u62 62),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2239,Z6820,Z2239,Z2239⟩,⟨(R u121 Z3037 121),(R Z7471 u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4712,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u15 Z1573 15),Z6110,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R Z2450 u79 79),Z6988,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3304,(R Z7643 u94 94),Z3304,Z3304⟩⟩,⟨⟨(R (R Z916 u90 90) u114 114),(R Z5229 u114 114),(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨(R u68 Z1848 68),Z6360,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2701,(R Z7135 u94 94),Z2701,Z2701⟩,⟨Z3568,(R Z7811 u64 64),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3833,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1139,(R (R Z5696 u62 62) u114 114),Z1139,Z1139⟩,⟨(R u121 Z2121 121),Z6646,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u104 Z2905 104),(R Z7350 u47 47),(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4492 u114 114),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1374 91),Z5867,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u106 Z2272 106),(R Z6880 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3090,(R Z7502 u94 94),Z3090,Z3090⟩⟩,⟨⟨(R u78 Z682 78),Z5069,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u96 Z1642 96),Z6174,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u104 Z2497 104),(R Z7021 u64 64),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3351,(R (R Z7686 u47 47) u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z5301 u62 62) u114 114),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1905 117),Z6418,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2731 53),Z7186,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3620,(R Z7848 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3882,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1176,(R (R Z5805 u62 62) u114 114),Z1176,Z1176⟩,⟨(R u106 Z2180 106),(R (R Z6708 u47 47) u64 64),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2933 121),Z7402,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4614 u62 62),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1393 91),(R Z5989 u94 94),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2342,Z6915,Z2342,Z2342⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7530 u64 64) u94 94),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z708 15),(R Z5136 u62 62),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1706,Z6234,Z1706,Z1706⟩,⟨Z2623,(R Z7052 u64 64),Z2623,Z2623⟩,⟨Z3412,(R (R Z7731 u47 47) u64 64),Z3412,Z3412⟩⟩,⟨⟨(R u68 Z1012 68),(R Z5530 u62 62),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1950 u40 40),(R Z6482 u47 47),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u117 Z2750 117),Z7206,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3722,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1023,(R Z5557 u62 62),Z1023,Z1023⟩,⟨(R u104 Z1963 104),(R Z6494 u94 94),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u53 Z2756 53),Z7229,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z173 68),Z4122,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1181,(R Z5812 u62 62),Z1181,Z1181⟩,⟨(R u106 Z2185 106),(R Z6721 u94 94),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 Z2938 121),(R Z7422 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4636,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z6010,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2348,Z6927,Z2348,Z2348⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7543 u47 47),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z717 15),Z5168,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R Z1738 u42 42),Z6273,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2647,(R Z7072 u94 94),Z2647,Z2647⟩,⟨Z3420,(R Z7739 u94 94),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3758,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1076,(R (R Z5575 u62 62) u114 114),Z1076,Z1076⟩,⟨(R u103 Z2021 103),(R Z6553 u94 94),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2821 53),Z7261,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z228,Z4220,Z228,Z228⟩,⟨(R u96 Z1223 96),(R Z5838 u114 114),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2225,Z6784,Z2225,Z2225⟩,⟨(R u57 Z3000 57),(R (R Z7450 u47 47) u94 94),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4678 u114 114),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1490,Z6070,Z1490,Z1490⟩,⟨(R u106 (R u78 Z2392 78) 106),(R Z6968 u47 47),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3247,(R (R Z7596 u64 64) u94 94),Z3247,Z3247⟩⟩,⟨⟨(R u65 Z845 65),(R Z5185 u62 62),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u103 Z1803 103),Z6322,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2680,(R Z7117 u64 64),Z2680,Z2680⟩,⟨Z3505,Z7780,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3800,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1124 u94 94),Z5679,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u104 Z2076 104),(R Z6598 u64 64),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R Z2884 u40 40) u64 64),Z7296,(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩⟩,⟨⟨(R u103 Z323 103),(R Z4400 u114 114),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R u26 Z1296 26),(R Z5856 u114 114),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2252,(R Z6836 u47 47),Z2252,Z2252⟩,⟨Z3052,(R Z7482 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u15 Z613 15),Z4719,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R Z6129 u94 94),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨(R (R (R Z2478 u40 40) u47 47) u64 64),(R Z6997 u94 94),(R (R (R Z2478 u40 40) u47 47) u64 64),(R (R (R Z2478 u40 40) u47 47) u64 64)⟩,⟨(R u96 Z3310 96),(R (R Z7649 u47 47) u94 94),(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩,⟨⟨(R Z941 u27 27),Z5234,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1859 68),Z6374,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2715 u114 114),(R Z7155 u47 47),(R Z2715 u114 114),(R Z2715 u114 114)⟩,⟨Z3589,(R Z7824 u47 47),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3858,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1158,Z5702,Z1158,Z1158⟩,⟨(R u106 Z2163 106),(R Z6680 u47 47),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z2918 57),(R (R Z7361 u64 64) u94 94),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4502,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1379 91),(R Z5872 u62 62),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u106 Z2282 106),Z6901,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3095,(R Z7511 u64 64),Z3095,Z3095⟩⟩,⟨⟨(R u78 Z691 78),Z5108,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z6194 u94 94),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7031 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3359,(R Z7695 u94 94),Z3359,Z3359⟩⟩,⟨⟨(R u4 Z984 4),(R Z5308 u62 62),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1914 117),Z6442,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2738 117),Z7191,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3729,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u53 Z1041 53),Z5562,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1975,Z6514,Z1975,Z1975⟩,⟨(R u53 Z2763 53),(R Z7238 u94 94),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z180 1),Z4158,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1198,(R Z5821 u62 62),Z1198,Z1198⟩,⟨Z2189,Z6734,Z2189,Z2189⟩,⟨(R u121 Z2942 121),Z7430,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4643 u62 62),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u96 Z1438 96),(R Z6026 u64 64),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u106 Z2375 106),Z6935,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R Z3207 u94 94),(R Z7560 u64 64),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R Z5172 u114 114),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R Z1761 u114 114),(R Z6284 u47 47),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2661,(R Z7085 u94 94),Z2661,Z2661⟩,⟨Z3427,(R (R Z7753 u64 64) u94 94),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1090,(R Z5579 u62 62),Z1090,Z1090⟩,⟨(R u104 (R u103 Z2057 103) 104),(R (R Z6560 u47 47) u94 94),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R u117 Z2836 117),(R Z7269 u47 47),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z254 u14 14),Z4226,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1231,(R Z5842 u114 114),Z1231,Z1231⟩,⟨Z2232,(R Z6796 u94 94),Z2232,Z2232⟩,⟨(R u57 Z3011 57),Z7456,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4688 u62 62) u114 114),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1498 u94 94),(R Z6090 u47 47),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u103 Z2429 103),Z6977,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3261,(R Z7629 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z864,Z5189,Z864,Z864⟩,⟨Z1818,(R Z6340 u47 47),Z1818,Z1818⟩,⟨Z2689,(R Z7125 u47 47),Z2689,Z2689⟩,⟨Z3534,(R Z7790 u64 64),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3809,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1128 u94 94),Z5689,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2100 57),(R Z6618 u47 47),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u104 Z2895 104),(R Z7317 u47 47),(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4415 u62 62),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u26 Z1305 26),(R (R Z5860 u62 62) u114 114),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R Z2264 u42 42),(R Z6844 u94 94),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3075 u64 64),(R Z7486 u47 47),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4724 u62 62),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1594,Z6142,Z1594,Z1594⟩,⟨Z2483,Z7004,Z2483,Z2483⟩,⟨Z3321,(R Z7659 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u91 Z952 91),Z5282,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1864 68),Z6394,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2721 53),(R (R Z7171 u47 47) u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3595,(R Z7830 u47 47),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3862,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1163,Z5706,Z1163,Z1163⟩,⟨(R u106 Z2173 106),(R Z6692 u47 47),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2926 57),(R Z7380 u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4508 u62 62),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1386 91),Z5962,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2316 u47 47),Z6906,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3099,Z7520,Z3099,Z3099⟩⟩,⟨⟨(R u78 Z700 78),Z5112,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u96 Z1657 96),Z6214,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7035 u47 47) u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3376,(R Z7711 u64 64),Z3376,Z3376⟩⟩,⟨⟨(R u4 Z990 4),(R Z5312 u62 62),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1931,(R Z6453 u94 94),Z1931,Z1931⟩,⟨(R u117 Z2742 117),Z7197,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1058 117),Z5567,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u104 (R u103 Z2010 103) 104),(R Z6530 u64 64),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u117 Z2787 117),(R Z7245 u47 47),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z207 65),Z4176,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 Z1210 96),Z5828,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2212 u47 47),(R Z6747 u64 64),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z2946,Z7435,Z2946,Z2946⟩⟩,⟨⟨Z546,(R Z4652 u114 114),Z546,Z546⟩,⟨Z1453,Z6038,Z1453,Z1453⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6942,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7567,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u15 Z767 15),Z5177,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1789,Z6294,Z1789,Z1789⟩,⟨Z2667,Z7091,Z2667,Z2667⟩,⟨Z3471,(R (R Z7763 u47 47) u94 94),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3778,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1103,Z5583,Z1103,Z1103⟩,⟨(R u104 (R u103 Z2061 103) 104),(R (R Z6566 u64 64) u94 94),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7285,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u78 Z268 78),(R Z4246 u62 62),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5847,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2236,(R Z6803 u47 47),Z2236,Z2236⟩,⟨(R u121 Z3028 121),(R Z7460 u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4709,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u15 Z1567 15),(R Z6100 u64 64),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2439,(R Z6982 u94 94),Z2439,Z2439⟩,⟨(R u96 Z3299 96),(R Z7640 u47 47),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨(R Z911 u90 90),Z5223,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u4 Z1833 4),Z6350,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2698,(R Z7132 u94 94),Z2698,Z2698⟩,⟨Z3550,(R (R Z7795 u47 47) u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3828,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1134,(R Z5693 u114 114),Z1134,Z1134⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6638,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u104 Z2901 104),(R Z7340 u47 47),(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R u4 Z351 4),Z4482,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u91 Z1370 91),(R Z5864 u62 62),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u106 Z2269 106),(R Z6875 u47 47),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3086,Z7499,Z3086,Z3086⟩⟩,⟨⟨(R Z651 u79 79),(R Z4731 u62 62),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u96 Z1639 96),(R Z6166 u64 64),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u104 Z2488 104),(R Z7013 u47 47),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3331,(R Z7681 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u91 Z961 91),Z5295,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u53 Z1888 53),Z6406,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2727 53),Z7179,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3603,(R Z7845 u64 64),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3875,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1172,Z5799,Z1172,Z1172⟩,⟨(R u106 Z2177 106),(R Z6700 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2930 121),(R (R Z7396 u47 47) u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4604,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1390 91),Z5978,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2325,Z6912,Z2325,Z2325⟩,⟨Z3103,(R Z7526 u94 94),Z3103,Z3103⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z5132 u114 114),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u65 Z1692 65),Z6226,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2582,(R Z7043 u94 94),Z2582,Z2582⟩,⟨Z3384,(R Z7726 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R u68 Z1006 68),Z5527,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1945 u40 40),Z6462,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u117 Z2747 117),(R Z7201 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3741,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1065 117),Z5571,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u103 Z2014 103),(R Z6538 u94 94),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u53 Z2807 53),(R Z7253 u94 94),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4184 u62 62),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 Z1217 96),Z5834,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2220,(R Z6763 u64 64),Z2220,Z2220⟩,⟨(R u121 Z2973 121),(R Z7443 u64 64),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4664,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1472,Z6054,Z1472,Z1472⟩,⟨(R u106 (R u78 Z2387 78) 106),(R Z6949 u94 94),(R u106 (R u78 Z2387 78) 106),(R u106 (R u78 Z2387 78) 106)⟩,⟨(R Z3237 u47 47),(R Z7585 u47 47),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R (R Z5181 u62 62) u114 114),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u103 Z1796 103),(R Z6309 u94 94),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2672,(R Z7106 u64 64),Z2672,Z2672⟩,⟨Z3498,(R (R (R Z7767 u47 47) u64 64) u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3784,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1115,(R Z5674 u114 114),Z1115,Z1115⟩,⟨(R u104 Z2068 104),Z6582,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z2866,(R Z7289 u64 64),Z2866,Z2866⟩⟩,⟨⟨Z281,Z4387,Z281,Z281⟩,⟨(R u121 Z1280 121),Z5851,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2240,Z6824,Z2240,Z2240⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7472,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4714 u62 62),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z6114,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2454,(R Z6989 u47 47),Z2454,Z2454⟩,⟨(R u96 Z3305 96),(R Z7644 u94 94),(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨Z917,Z5230,Z917,Z917⟩,⟨(R u104 (R u68 Z1851 68) 104),(R Z6361 u94 94),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨Z2709,(R (R Z7136 u64 64) u94 94),Z2709,Z2709⟩,⟨Z3582,(R Z7812 u47 47),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3835,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1146,(R Z5697 u114 114),Z1146,Z1146⟩,⟨(R u121 Z2123 121),(R Z6650 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2907,(R Z7352 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z4494,(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨(R u91 Z1375 91),(R Z5868 u62 62),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2278,(R (R Z6882 u47 47) u64 64),Z2278,Z2278⟩,⟨Z3091,Z7503,Z3091,Z3091⟩⟩,⟨⟨(R u78 Z683 78),Z5070,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 Z1649 96),Z6178,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u104 Z2498 104),Z7027,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3352,(R Z7687 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u4 Z976 4),(R Z5302 u114 114),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1907 117),Z6422,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2732 53),(R Z7187 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3632,(R Z7849 u47 47),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3883,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1177,(R Z5806 u114 114),Z1177,Z1177⟩,⟨(R u106 Z2181 106),(R Z6710 u64 64),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z2934 121),Z7406,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4616 u62 62),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1394,(R Z5990 u94 94),Z1394,Z1394⟩,⟨Z2344,(R Z6916 u64 64),Z2344,Z2344⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7535,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u15 Z710 15),Z5137,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1712,Z6246,Z1712,Z1712⟩,⟨Z2634,(R Z7065 u47 47),Z2634,Z2634⟩,⟨Z3413,(R Z7732 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u68 Z1013 68),Z5531,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u104 Z1951 104),Z6486,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u117 Z2751 117),Z7210,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3725,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u53 Z1027 53),Z5558,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u104 Z1964 104),Z6498,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u53 Z2757 53),Z7234,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z174 68),Z4134,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1182,(R Z5814 u62 62),Z1182,Z1182⟩,⟨(R u106 Z2186 106),Z6722,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2939 121),(R Z7424 u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4638,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z6014,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2350,(R Z6929 u47 47),Z2350,Z2350⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7545 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z719 15),Z5169,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u106 Z1740 106),Z6274,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2649,(R Z7079 u47 47),Z2649,Z2649⟩,⟨Z3422,(R (R Z7740 u64 64) u94 94),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3759,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1079,(R Z5576 u114 114),Z1079,Z1079⟩,⟨(R u103 Z2022 103),(R Z6554 u94 94),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2833 117),(R Z7262 u47 47),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z249 u14 14),Z4222,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1224,(R Z5839 u114 114),Z1224,Z1224⟩,⟨Z2226,Z6789,Z2226,Z2226⟩,⟨(R u57 Z3001 57),(R Z7451 u94 94),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4682 u114 114),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1495 u94 94),Z6074,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u106 (R u78 Z2393 78) 106),(R Z6970 u64 64),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨Z3258,(R Z7602 u47 47),Z3258,Z3258⟩⟩,⟨⟨(R u65 Z849 65),Z5186,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1805,Z6330,Z1805,Z1805⟩,⟨Z2681,Z7119,Z2681,Z2681⟩,⟨Z3506,Z7787,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3803,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1125,(R Z5685 u62 62),Z1125,Z1125⟩,⟨(R u104 Z2082 104),Z6602,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R (R Z2885 u40 40) u64 64),Z7298,(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨(R Z328 u79 79),Z4406,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u26 Z1299 26),(R Z5857 u114 114),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2259,(R Z6838 u64 64),Z2259,Z2259⟩,⟨Z3072,(R Z7483 u47 47),Z3072,Z3072⟩⟩,⟨⟨(R u15 Z615 15),(R Z4721 u62 62),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u96 Z1588 96),(R Z6130 u94 94),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R (R (R Z2479 u40 40) u47 47) u64 64),(R (R Z6998 u47 47) u94 94),(R (R (R Z2479 u40 40) u47 47) u64 64),(R (R (R Z2479 u40 40) u47 47) u64 64)⟩,⟨Z3311,(R Z7650 u94 94),Z3311,Z3311⟩⟩,⟨⟨(R Z942 u27 27),(R Z5252 u114 114),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u68 Z1860 68),Z6382,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2716 u114 114),(R Z7166 u64 64),(R Z2716 u114 114),(R Z2716 u114 114)⟩,⟨Z3591,(R Z7826 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3859,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1160,(R Z5703 u62 62),Z1160,Z1160⟩,⟨(R u106 Z2164 106),Z6682,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2920 57),Z7365,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z4503,(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨(R u91 Z1381 91),(R Z5914 u94 94),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u106 Z2284 106),Z6902,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3096,(R Z7512 u94 94),Z3096,Z3096⟩⟩,⟨⟨(R u78 Z693 78),(R Z5109 u114 114),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u96 (R Z1654 u94 94) 96),Z6198,(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7032,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3372,(R (R Z7696 u64 64) u94 94),Z3372,Z3372⟩⟩,⟨⟨(R u4 Z986 4),Z5309,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1917 117),(R Z6446 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2739 117),(R Z7192 u94 94),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3730,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 Z1043 53),Z5563,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u104 (R u103 Z2005 103) 104),Z6518,(R u104 (R u103 Z2005 103) 104),(R u104 (R u103 Z2005 103) 104)⟩,⟨(R u117 Z2781 117),Z7239,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z186 1),Z4164,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1203 u32 32),Z5822,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2191,Z6736,Z2191,Z2191⟩,⟨(R u121 Z2943 121),(R Z7431 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4644 u62 62),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u96 Z1439 96),(R Z6028 u64 64),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u78 Z2378 78),(R Z6936 u94 94),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R Z3208 u94 94),(R Z7561 u47 47),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),Z5174,(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨Z1765,Z6286,Z1765,Z1765⟩,⟨Z2662,Z7086,Z2662,Z2662⟩,⟨Z3465,(R Z7759 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3763,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1093,Z5580,Z1093,Z1093⟩,⟨(R u104 (R u103 Z2058 103) 104),(R Z6561 u94 94),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R u117 Z2843 117),(R Z7275 u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z256 78),(R Z4230 u114 114),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1235,Z5843,Z1235,Z1235⟩,⟨Z2233,Z6797,Z2233,Z2233⟩,⟨(R u57 Z3013 57),Z7457,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4690 u114 114),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u26 Z1505 26),(R Z6092 u47 47),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u103 Z2432 103),Z6978,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3263,(R (R Z7631 u47 47) u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u26 Z873 26),(R Z5190 u62 62),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u4 Z1822 4),Z6342,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2690,Z7126,Z2690,Z2690⟩,⟨Z3540,(R Z7791 u47 47),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3823,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1129,Z5690,Z1129,Z1129⟩,⟨(R u57 Z2102 57),Z6622,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u104 Z2897 104),(R Z7319 u64 64),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4416 u62 62),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u26 Z1310 26),(R Z5861 u114 114),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R Z2265 u42 42),(R (R Z6845 u47 47) u94 94),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨Z3083,(R (R Z7487 u47 47) u64 64),Z3083,Z3083⟩⟩,⟨⟨(R u78 Z633 78),Z4726,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u91 Z1597 91),(R Z6158 u47 47),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u104 Z2485 104),Z7005,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3323,(R Z7666 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u91 Z954 91),(R Z5283 u62 62),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1871,(R Z6398 u64 64),Z1871,Z1871⟩,⟨(R u53 Z2724 53),(R Z7172 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3596,(R (R Z7831 u47 47) u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3863,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1165,(R Z5707 u62 62),Z1165,Z1165⟩,⟨(R u106 Z2174 106),Z6694,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z2927 57),(R Z7391 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4510,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1387 91),Z5966,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2318 u47 47),(R Z6907 u94 94),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3100,(R Z7521 u64 64),Z3100,Z3100⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z5113 u62 62),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u96 (R Z1658 u94 94) 96),Z6218,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7036 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3378,(R Z7715 u47 47),Z3378,Z3378⟩⟩,⟨⟨(R u68 Z999 68),Z5523,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1933,(R Z6454 u94 94),Z1933,Z1933⟩,⟨(R u117 Z2743 117),Z7198,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3737,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1059 117),Z5568,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u104 (R u103 Z2011 103) 104),(R Z6532 u64 64),(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R u117 Z2788 117),(R Z7247 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4178,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1212,(R Z5830 u62 62),Z1212,Z1212⟩,⟨(R Z2215 u47 47),Z6750,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2948 57),Z7437,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4654,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1469,Z6042,Z1469,Z1469⟩,⟨(R u78 Z2383 78),(R Z6943 u47 47),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R Z3233 u64 64),(R Z7568 u94 94),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z5178 u114 114),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R Z1790 u39 39),Z6298,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2668,Z7093,Z2668,Z2668⟩,⟨Z3472,(R Z7764 u94 94),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3780,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1105,(R Z5584 u62 62),Z1105,Z1105⟩,⟨(R u104 (R u103 Z2062 103) 104),(R (R Z6568 u64 64) u94 94),(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R u117 Z2847 117),(R Z7286 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4248 u62 62),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5848 u62 62),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2237,(R Z6805 u64 64),Z2237,Z2237⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7465 u47 47),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4710,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1568,Z6102,Z1568,Z1568⟩,⟨(R u103 Z2441 103),Z6983,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨(R u96 Z3300 96),Z7641,(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩,⟨⟨(R (R Z914 u90 90) u114 114),Z5226,(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R u4 Z1834 4),Z6354,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2699,(R Z7133 u94 94),Z2699,Z2699⟩,⟨Z3563,(R Z7796 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3829,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1135,(R Z5694 u114 114),Z1135,Z1135⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6642 u47 47),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u104 Z2902 104),(R Z7342 u64 64),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u68 Z361 68),Z4486,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1372 91),Z5865,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u106 Z2270 106),(R Z6877 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3088,(R Z7500 u64 64),Z3088,Z3088⟩⟩,⟨⟨(R u78 Z679 78),(R Z4732 u62 62),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u96 Z1640 96),(R Z6168 u64 64),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2493,(R Z7015 u64 64),Z2493,Z2493⟩,⟨Z3337,(R Z7682 u47 47),Z3337,Z3337⟩⟩,⟨⟨Z966,(R Z5296 u62 62),Z966,Z966⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z6409 u94 94),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2728 53),Z7183,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3604,(R Z7846 u47 47),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3880,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1174,(R Z5800 u62 62),Z1174,Z1174⟩,⟨(R u106 Z2178 106),(R Z6702 u47 47),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2931 121),Z7400,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4606,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1391 91),Z5982,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2334,Z6913,Z2334,Z2334⟩,⟨Z3104,(R Z7527 u94 94),Z3104,Z3104⟩⟩,⟨⟨(R u15 Z706 15),Z5134,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u65 Z1698 65),(R Z6230 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2585,Z7048,Z2585,Z2585⟩,⟨Z3385,(R Z7727 u47 47),Z3385,Z3385⟩⟩,⟨⟨(R u68 Z1008 68),Z5528,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1946 u40 40),Z6474,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u117 Z2748 117),Z7204,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3743,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1067 117),(R Z5572 u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2016 103),(R Z6541 u94 94),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u53 Z2808 53),(R (R Z7254 u47 47) u94 94),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z218 65),Z4186,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 Z1219 96),(R Z5835 u62 62),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2221,Z6779,Z2221,Z2221⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7444 u94 94),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4666 u62 62),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1473,Z6058,Z1473,Z1473⟩,⟨Z2388,Z6950,Z2388,Z2388⟩,⟨Z3243,Z7586,Z3243,Z3243⟩⟩,⟨⟨(R u1 Z814 1),(R Z5182 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u103 Z1797 103),(R Z6310 u94 94),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2673,Z7107,Z2673,Z2673⟩,⟨Z3500,(R (R Z7768 u64 64) u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3787,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1118,Z5676,Z1118,Z1118⟩,⟨(R u104 Z2070 104),(R Z6590 u47 47),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R (R Z2880 u40 40) u64 64),(R Z7290 u47 47),(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R Z304 u39 39),Z4390,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u26 Z1290 26),(R Z5852 u62 62),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2241,Z6825,Z2241,Z2241⟩,⟨(R u121 Z3039 121),(R Z7473 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z595,(R Z4716 u62 62),Z595,Z595⟩,⟨(R u96 Z1581 96),Z6118,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2467,(R Z6991 u64 64),Z2467,Z2467⟩,⟨(R u96 Z3306 96),(R Z7645 u94 94),(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩,⟨⟨Z924,Z5231,Z924,Z924⟩,⟨(R u68 Z1853 68),(R Z6362 u94 94),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2710,(R Z7142 u47 47),Z2710,Z2710⟩,⟨Z3583,(R Z7814 u64 64),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3837,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1151,Z5698,Z1151,Z1151⟩,⟨(R u121 Z2125 121),(R Z6652 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2914 57),(R Z7353 u94 94),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4496,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u91 Z1376 91),(R Z5869 u62 62),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u106 Z2279 106),(R Z6883 u64 64),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3092,Z7507,Z3092,Z3092⟩⟩,⟨⟨(R u78 Z685 78),(R Z5071 u62 62),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u96 Z1650 96),Z6182,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2499,(R Z7028 u47 47),Z2499,Z2499⟩,⟨Z3353,(R Z7688 u94 94),Z3353,Z3353⟩⟩,⟨⟨(R u4 Z978 4),Z5303,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6430,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2735 53),Z7188,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3633,(R (R Z7850 u47 47) u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3884,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1178,Z5807,Z1178,Z1178⟩,⟨(R u106 Z2182 106),Z6714,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2935 121),(R Z7408 u47 47),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4626 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u26 Z1409 26),Z5994,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2345,Z6917,Z2345,Z2345⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7536 u47 47),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z711 15),(R Z5163 u62 62),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R Z1734 u42 42),(R Z6253 u94 94),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2635,(R Z7067 u64 64),Z2635,Z2635⟩,⟨Z3415,(R Z7733 u94 94),Z3415,Z3415⟩⟩,⟨⟨(R u68 Z1015 68),Z5554,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u104 Z1954 104),(R Z6490 u64 64),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u117 Z2752 117),(R Z7214 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3726,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u53 Z1032 53),(R Z5560 u114 114),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u104 Z1965 104),Z6502,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u53 Z2759 53),(R Z7235 u47 47),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z175,Z4142,Z175,Z175⟩,⟨Z1186,(R Z5816 u62 62),Z1186,Z1186⟩,⟨(R u106 Z2187 106),(R Z6728 u47 47),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 Z2940 121),Z7425,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z4641 u62 62),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z6018 u47 47),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R (R Z2370 u14 14) u42 42),(R Z6931 u64 64),(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨Z3205,(R Z7549 u47 47),Z3205,Z3205⟩⟩,⟨⟨(R u15 Z722 15),(R Z5170 u62 62),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u106 Z1743 106),Z6278,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2658,(R Z7081 u64 64),Z2658,Z2658⟩,⟨Z3424,(R (R Z7745 u47 47) u94 94),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3760,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1087,Z5577,Z1087,Z1087⟩,⟨(R u103 Z2023 103),(R (R Z6557 u47 47) u94 94),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2834 117),Z7263,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z250 u14 14),Z4223,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u96 Z1226 96),(R Z5840 u114 114),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2228,(R Z6790 u47 47),Z2228,Z2228⟩,⟨(R u57 Z3002 57),(R (R Z7452 u64 64) u94 94),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4685 u62 62) u114 114),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1496 u94 94),Z6082,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u78 Z2394 78),(R Z6972 u94 94),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3259,(R Z7615 u47 47),Z3259,Z3259⟩⟩,⟨⟨(R u65 Z854 65),Z5187,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u103 Z1808 103),Z6334,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2683,Z7123,Z2683,Z2683⟩,⟨Z3530,(R Z7788 u47 47),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3805,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1126 u94 94),Z5686,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2083,Z6610,Z2083,Z2083⟩,⟨(R u104 Z2891 104),(R Z7304 u47 47),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z334,(R Z4413 u62 62),Z334,Z334⟩,⟨(R u26 Z1300 26),(R (R Z5858 u62 62) u114 114),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2261,(R Z6839 u94 94),Z2261,Z2261⟩,⟨(R Z3073 u64 64),Z7484,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z618,(R Z4722 u62 62),Z618,Z618⟩,⟨(R u91 Z1590 91),Z6134,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z6999 u94 94),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3317,(R (R Z7651 u64 64) u94 94),Z3317,Z3317⟩⟩,⟨⟨(R Z943 u27 27),(R Z5256 u62 62),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u104 (R u68 Z1862 68) 104),Z6386,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨Z2717,(R Z7167 u47 47),Z2717,Z2717⟩,⟨Z3593,(R Z7827 u47 47),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3860,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1161,Z5704,Z1161,Z1161⟩,⟨(R u106 Z2166 106),(R Z6686 u64 64),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2921 57),(R Z7367 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z4504,(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨(R u91 Z1384 91),Z5954,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2293,Z6903,Z2293,Z2293⟩,⟨Z3097,Z7513,Z3097,Z3097⟩⟩,⟨⟨(R u78 Z696 78),Z5110,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u96 (R Z1655 u94 94) 96),Z6202,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7033 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3373,(R Z7702 u47 47),Z3373,Z3373⟩⟩,⟨⟨(R u4 Z987 4),(R Z5310 u62 62),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1924,(R Z6448 u64 64),Z1924,Z1924⟩,⟨(R u117 Z2740 117),Z7193,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3732,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1053 117),(R Z5564 u62 62),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u104 (R u103 Z2007 103) 104),(R Z6524 u47 47),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u117 Z2782 117),Z7243,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4166 u114 114),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1207 u32 32),(R (R Z5826 u62 62) u114 114),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2198,(R Z6738 u94 94),Z2198,Z2198⟩,⟨(R u121 Z2944 121),(R Z7433 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z535 91),Z4647,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1447,Z6030,Z1447,Z1447⟩,⟨(R u106 Z2379 106),Z6937,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R Z3209 u94 94),(R Z7563 u64 64),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z758,Z5175,Z758,Z758⟩,⟨(R Z1787 u39 39),(R Z6290 u64 64),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2665,Z7087,Z2665,Z2665⟩,⟨Z3469,(R (R Z7760 u47 47) u94 94),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3775,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1098,Z5581,Z1098,Z1098⟩,⟨(R u104 (R u103 Z2059 103) 104),(R Z6562 u94 94),(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7277 u64 64),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u78 Z262 78),Z4238,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5844,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2234,Z6799,Z2234,Z2234⟩,⟨(R u121 Z3026 121),(R Z7458 u47 47),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4702 u62 62),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R (R Z1524 u14 14) u32 32) u62 62),Z6094,(R (R (R Z1524 u14 14) u32 32) u62 62),(R (R (R Z1524 u14 14) u32 32) u62 62)⟩,⟨(R u103 Z2435 103),(R Z6979 u47 47),(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨(R u96 Z3294 96),(R Z7632 u64 64),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨(R u26 Z882 26),Z5191,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u4 Z1827 4),(R Z6346 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2691,(R Z7127 u64 64),Z2691,Z2691⟩,⟨Z3546,(R Z7793 u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3826,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1131,(R Z5691 u62 62),Z1131,Z1131⟩,⟨(R Z2105 u42 42),(R Z6626 u64 64),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u104 Z2899 104),(R Z7329 u47 47),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u4 Z345 4),Z4419,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u26 Z1313 26),(R (R Z5862 u62 62) u114 114),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R Z2266 u42 42),(R (R Z6847 u64 64) u94 94),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3084,(R Z7488 u64 64),Z3084,Z3084⟩⟩,⟨⟨(R u78 Z634 78),(R Z4729 u62 62),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u96 Z1637 96),(R Z6160 u47 47),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2486,(R Z7006 u47 47),Z2486,Z2486⟩,⟨Z3325,(R Z7672 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z956,(R Z5290 u62 62),Z956,Z956⟩,⟨(R u53 Z1877 53),(R Z6400 u64 64),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2725 53),Z7173,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3601,(R Z7832 u64 64),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3866,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1166,(R Z5794 u62 62),Z1166,Z1166⟩,⟨(R u106 Z2175 106),(R Z6697 u64 64),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2928 57),(R Z7392 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4594,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1388 91),Z5970,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2319 u47 47),Z6908,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3101,(R Z7522 u94 94),Z3101,Z3101⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z5114,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u1 Z1663 1),(R Z6222 u47 47),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,Z7038,Z2576,Z2576⟩,⟨Z3380,(R Z7717 u64 64),Z3380,Z3380⟩⟩,⟨⟨(R u68 Z1002 68),Z5525,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1942,(R Z6456 u94 94),Z1942,Z1942⟩,⟨(R u117 Z2744 117),(R Z7199 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3738,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1062 117),Z5569,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u104 (R u103 Z2012 103) 104),(R Z6533 u94 94),(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨(R u117 Z2789 117),(R Z7248 u94 94),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4179,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1213 96),Z5832,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2216,Z6755,Z2216,Z2216⟩,⟨(R u57 (R u26 Z2950 26) 57),Z7439,(R u57 (R u26 Z2950 26) 57),(R u57 (R u26 Z2950 26) 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4656,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1470,Z6046,Z1470,Z1470⟩,⟨(R u78 Z2384 78),Z6944,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7576,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z5179 u114 114),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R Z1791 u39 39),Z6302,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2669,(R Z7094 u64 64),Z2669,Z2669⟩,⟨Z3488,(R (R Z7765 u64 64) u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3782,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1108,Z5585,Z1108,Z1108⟩,⟨(R u104 (R u103 Z2064 103) 104),Z6574,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7287 u47 47),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u78 Z274 78),Z4250,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5849,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2238,(R Z6819 u94 94),Z2238,Z2238⟩,⟨(R u121 Z3036 121),(R Z7467 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4711,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u15 Z1569 15),Z6106,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u103 Z2444 103),Z6987,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨(R u96 Z3303 96),(R Z7642 u64 64),(R u96 Z3303 96),(R u96 Z3303 96)⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),Z5228,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u4 Z1838 4),Z6358,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2700,(R (R Z7134 u47 47) u94 94),Z2700,Z2700⟩,⟨Z3566,(R Z7809 u47 47),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3830,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1137,(R Z5695 u114 114),Z1137,Z1137⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6644 u47 47),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u104 Z2904 104),(R Z7343 u94 94),(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4490 u114 114),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u91 Z1373 91),(R Z5866 u62 62),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u106 Z2271 106),(R Z6878 u47 47),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3089,Z7501,Z3089,Z3089⟩⟩,⟨⟨(R u78 Z680 78),(R Z5067 u114 114),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u96 Z1641 96),Z6170,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u104 Z2494 104),Z7018,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3341,(R Z7684 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z970,(R Z5300 u114 114),Z970,Z970⟩,⟨(R u117 Z1903 117),Z6414,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2729 53),(R Z7185 u47 47),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3613,(R (R Z7847 u47 47) u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3881,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1175,Z5801,Z1175,Z1175⟩,⟨(R u106 Z2179 106),(R (R Z6706 u47 47) u64 64),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 Z2932 121),(R Z7401 u94 94),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4610,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1392 91),Z5986,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2336,(R Z6914 u47 47),Z2336,Z2336⟩,⟨Z3105,(R (R Z7528 u47 47) u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u15 Z707 15),Z5135,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u65 Z1700 65),(R Z6232 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,(R Z7050 u47 47),Z2613,Z2613⟩,⟨Z3388,(R Z7729 u64 64),Z3388,Z3388⟩⟩,⟨⟨(R u68 Z1010 68),Z5529,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1948 u40 40),Z6478,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u117 Z2749 117),(R Z7205 u94 94),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3749,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1069 117),(R Z5573 u114 114),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2018 103),(R Z6542 u94 94),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2810 53),(R (R Z7256 u64 64) u94 94),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4206,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1221,Z5836,Z1221,Z1221⟩,⟨Z2222,Z6781,Z2222,Z2222⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7448 u94 94),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4668 u62 62),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1485,(R Z6061 u94 94),Z1485,Z1485⟩,⟨(R u78 Z2390 78),Z6954,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3244,(R Z7587 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u65 Z840 65),Z5183,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1799,Z6314,Z1799,Z1799⟩,⟨Z2677,(R Z7108 u94 94),Z2677,Z2677⟩,⟨Z3501,(R Z7773 u47 47),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3789,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1121,Z5677,Z1121,Z1121⟩,⟨(R u104 Z2072 104),(R Z6592 u47 47),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R Z2881 u64 64),(R (R Z7291 u47 47) u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z310,Z4391,Z310,Z310⟩,⟨(R u26 Z1293 26),(R Z5853 u114 114),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2242,(R Z6826 u47 47),Z2242,Z2242⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7480 u47 47),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z599,Z4717,Z599,Z599⟩,⟨(R u96 Z1583 96),Z6122,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R (R (R Z2475 u40 40) u47 47) u64 64),(R Z6992 u94 94),(R (R (R Z2475 u40 40) u47 47) u64 64),(R (R (R Z2475 u40 40) u47 47) u64 64)⟩,⟨(R u96 Z3308 96),(R Z7647 u94 94),(R u96 Z3308 96),(R u96 Z3308 96)⟩⟩,⟨⟨(R Z938 u27 27),Z5232,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1854 68),Z6366,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2713 u114 114),(R Z7144 u64 64),(R Z2713 u114 114),(R Z2713 u114 114)⟩,⟨Z3585,(R (R Z7816 u47 47) u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3840,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1153,Z5699,Z1153,Z1153⟩,⟨(R u121 Z2126 121),Z6674,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2916 57),(R (R Z7359 u47 47) u94 94),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4498,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1377 91),Z5870,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u106 Z2280 106),(R Z6898 u47 47),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3093,(R Z7509 u47 47),Z3093,Z3093⟩⟩,⟨⟨(R u78 Z687 78),Z5103,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u96 Z1651 96),Z6190,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2503,Z7029,Z2503,Z2503⟩,⟨Z3355,(R Z7693 u94 94),Z3355,Z3355⟩⟩,⟨⟨(R u4 Z980 4),(R Z5305 u62 62),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6434,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2736 53),Z7189,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3635,(R Z7851 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3885,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1179,(R Z5809 u62 62),Z1179,Z1179⟩,⟨(R u106 Z2183 106),Z6716,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2936 121),(R Z7410 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z436,Z4630,Z436,Z436⟩,⟨(R u26 Z1410 26),Z5998,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2346,Z6921,Z2346,Z2346⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7537,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u15 Z713 15),Z5164,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R Z1736 u42 42),Z6262,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2639,Z7068,Z2639,Z2639⟩,⟨Z3417,(R Z7736 u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u68 Z1016 68),Z5555,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u104 Z1961 104),(R Z6492 u64 64),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2753,(R Z7226 u64 64),Z2753,Z2753⟩,Z3719⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30291 ok30291)
