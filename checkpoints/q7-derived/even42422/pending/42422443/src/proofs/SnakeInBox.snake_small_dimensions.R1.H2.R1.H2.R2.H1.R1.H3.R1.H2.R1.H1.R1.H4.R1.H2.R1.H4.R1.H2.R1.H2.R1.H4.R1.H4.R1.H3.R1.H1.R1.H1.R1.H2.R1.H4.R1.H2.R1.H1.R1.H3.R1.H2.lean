import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s35914 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539287) (lf 57349) (lf 57349)) (node (lf 11745419399) (lf 900814493138354220) (lf 11745419399) (lf 11745419399)) (node (lf 125907571875973) (lf 630578719991365640) (lf 125907571875973) (lf 125907571875973)) (node (lf 8255283307) (lf 120957285662756) (lf 8255283307) (lf 8255283307))) (node (node (lf 9740205152083657170948) (lf 126456924602470) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1062952877965025444) (lf 6420241643651337650206) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 13893165199) (lf 8191237149027105013768) (lf 13893165199) (lf 13893165199)) (node (lf 9224480056518695862450) (lf 7231970438291049119770) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5838675991) (lf 900827139132686376) (lf 5838675991) (lf 5838675991)) (node (lf 9002857885867424759972) (lf 1112473779482869768) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6241869851) (lf 8191093036038052151308) (lf 6241869851) (lf 6241869851)) (node (lf 115457138711704186634616894) (lf 9445804912619148918820) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 105014032031887) (lf 1144024265844047944) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557187741) (lf 15839158380) (lf 106115557187741) (lf 106115557187741)) (node (lf 141302345490653) (lf 9445426598155821203470) (lf 141302345490653) (lf 141302345490653)) (node (lf 3293467) (lf 999920069864292432) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1204359) (lf 3260781) (lf 1204359) (lf 1204359)) (node (lf 97318121824393) (lf 1008911879311720512) (lf 97318121824393) (lf 97318121824393)) (node (lf 8486466157489772093634) (lf 8707502788712033533960) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8523735147) (lf 12617121852) (lf 8523735147) (lf 8523735147))) (node (node (lf 1155211) (lf 1026904287253135384) (lf 1155211) (lf 1155211)) (node (lf 131403384938639) (lf 8486276985408123666472) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327672045637) (lf 8781641045777941495816) (lf 64327672045637) (lf 64327672045637)) (node (lf 974951) (lf 999883785980477466) (lf 974951) (lf 974951))) (node (node (lf 12416393353) (lf 1144021519279570988) (lf 12416393353) (lf 12416393353)) (node (lf 1368215) (lf 1153057303420731400) (lf 1368215) (lf 1368215)) (node (lf 53332555817045) (lf 9445579719443640451084) (lf 53332555817045) (lf 53332555817045)) (node (lf 70927023808609) (lf 8707854091473201627184) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 4362313753) (lf 1035953271707844708) (lf 4362313753) (lf 4362313753)) (node (lf 4362592315) (lf 98418102501424) (lf 4362592315) (lf 4362592315)) (node (lf 59930162274341) (lf 8781442890692871716878) (lf 59930162274341) (lf 59930162274341)) (node (lf 3309867) (lf 8781713150650979549278) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630814725) (lf 3416479) (lf 4630814725) (lf 4630814725)) (node (lf 1342130966965370924) (lf 6346391615862070296604) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 13490512069) (lf 6493947543058389352456) (lf 13490512069) (lf 13490512069)) (node (lf 7449976913) (lf 129755660517446) (lf 7449976913) (lf 7449976913))) (node (node (lf 1171471) (lf 900805696709787676) (lf 1171471) (lf 1171471)) (node (lf 97318524526761) (lf 7379508371979579588652) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430134423) (lf 8190993956846249820172) (lf 14430134423) (lf 14430134423)) (node (lf 2056411) (lf 8781442902787499622436) (lf 2056411) (lf 2056411))) (node (node (lf 8043618171440365453450) (lf 1035926879670681652) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953526441) (lf 1112510063635562508) (lf 12953526441) (lf 12953526441)) (node (lf 69825364418591) (lf 1062926485121794060) (lf 69825364418591) (lf 69825364418591)) (node (lf 17248821441) (lf 8707755023276515573828) (lf 17248821441) (lf 17248821441))) (node (node (lf 55528357437477) (lf 837755302262030364) (lf 55528357437477) (lf 55528357437477)) (node (lf 1581121) (lf 1153029268759904324) (lf 1581121) (lf 1581121)) (node (lf 7449927751) (lf 8191246159524894654478) (lf 7449927751) (lf 7449927751)) (lf 3309885))) (node (node (node (lf 9597689991) (lf 95667176431662) (lf 9597689991) (lf 9597689991)) (node (lf 33538393350157) (lf 6862999529118679597084) (lf 33538393350157) (lf 33538393350157)) (node (lf 1794187) (lf 8781388844198808289288) (lf 1794187) (lf 1794187)) (node (lf 13577380159482921353264) (lf 140753327095916) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 97316511015049) (lf 878304192522305566) (lf 97316511015049) (lf 97316511015049)) (node (lf 434227) (lf 9150593972437638709312) (lf 434227) (lf 434227)) (node (lf 15101239449) (lf 6051225687487578062860) (lf 15101239449) (lf 15101239449)) (node (lf 17248919773) (lf 8781541981979301953572) (lf 17248919773) (lf 17248919773))) (node (node (lf 121508719730829) (lf 1008911878976176192) (lf 121508719730829) (lf 121508719730829)) (node (lf 9224227824150620029082) (lf 12013748250) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9371954918371161194654) (lf 103363622961166) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3195149) (lf 9445804930211334963268) (lf 3195149) (lf 3195149))) (node (node (lf 125905424130181) (lf 1008893187614048286) (lf 125905424130181) (lf 125905424130181)) (node (lf 1153027620231151792) (lf 135805524607056) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 843817) (lf 90170288537626) (lf 843817) (lf 843817)) (lf 3342663)))) (node (node (node (node (lf 286727) (lf 3277149) (lf 286727) (lf 286727)) (node (lf 1384489) (lf 900815592649981998) (lf 1384489) (lf 1384489)) (node (lf 8412670170696942895236) (lf 8781280757807751200776) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040960235) (lf 140748495257636) (lf 16040960235) (lf 16040960235))) (node (node (lf 110510650499205) (lf 139651064135806) (lf 110510650499205) (lf 110510650499205)) (node (lf 1433647) (lf 7895981169550786134046) (lf 1433647) (lf 1433647)) (node (lf 6510223433) (lf 891787498379329544) (lf 6510223433) (lf 6510223433)) (node (lf 7852433461) (lf 9445579727140221845530) (lf 7852433461) (lf 7852433461))) (node (node (lf 10268893319) (lf 1035935127954047016) (lf 10268893319) (lf 10268893319)) (node (lf 93696104730989123072213014) (lf 882803942382665736) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6107586587) (lf 7231916387398939181068) (lf 6107586587) (lf 6107586587)) (node (lf 141304358887647) (lf 8191237171017337569328) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 855771350710796430) (lf 1026937272601968724) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12685107373) (lf 15972884590) (lf 12685107373) (lf 12685107373)) (node (lf 106993846205060452603936802) (lf 7305649321597894688782) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3277089) (lf 1062971565098647632) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335435) (lf 3285391) (lf 1335435) (lf 1335435)) (node (lf 101716705222793) (lf 1008916277358231624) (lf 101716705222793) (lf 101716705222793)) (node (lf 8486466157489704943750) (lf 90169080578056) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 110621361574202983892762670) (lf 130854501072956) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 147336437276676) (lf 878288799225069596) (lf 147336437276676) (lf 147336437276676)) (node (lf 1071953480082833550) (lf 8265006128515753967656) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 121510330785989) (lf 8781713103371979554824) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023655) (lf 8191345245313766752282) (lf 2023655) (lf 2023655))) (node (node (lf 10404368998033204142098) (lf 1026916381881040942) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1515577) (lf 1112467182681440268) (lf 1515577) (lf 1515577)) (node (lf 1567305453124878364) (lf 8191237151226128269324) (lf 1567305453124878364) (lf 1567305453124878364)) (node (lf 70927023611969) (lf 7305793462074738245692) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1297089471254331416) (lf 1117019160754192486) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 8523341871) (lf 891816092325429308) (lf 8523341871) (lf 8523341871)) (node (lf 134706081079493) (lf 8191201123528620867598) (lf 134706081079493) (lf 134706081079493)) (lf 3178801))) (node (node (node (lf 11074117765) (lf 3441023) (lf 11074117765) (lf 11074117765)) (node (lf 3288703013) (lf 6862945485923151052828) (lf 3288703013) (lf 3288703013)) (node (lf 110514207752328) (lf 8191047997842755108872) (lf 110514207752328) (lf 110514207752328)) (node (lf 909361) (lf 14898937936) (lf 909361) (lf 909361))) (node (node (lf 1216014783430770703) (lf 1026906486276390940) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 97318524493969) (lf 8412616112101741101100) (lf 97318524493969) (lf 97318524493969)) (node (lf 9076798001593970114710) (lf 84671790792716) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114816699) (lf 9445579732637779984420) (lf 17114816699) (lf 17114816699))) (node (node (lf 4093878299) (lf 900827140340645946) (lf 4093878299) (lf 4093878299)) (node (lf 16711622825) (lf 1071955127001006092) (lf 16711622825) (lf 16711622825)) (node (lf 105785658223678075989245982) (lf 8707854071681992327180) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3227907) (lf 999906875724660804) (lf 3227907) (lf 3227907))) (node (node (lf 88255274414894044227608610) (lf 963856091828633628) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 70922862567473) (lf 1112511167039520838) (lf 70922862567473) (lf 70922862567473)) (node (lf 127008828350631) (lf 990869989521752078) (lf 127008828350631) (lf 127008828350631)) (lf 3473729))) (node (node (node (lf 10134610055) (lf 107214867136570) (lf 10134610055) (lf 10134610055)) (node (lf 59927477723149) (lf 7084387479601361141788) (lf 59927477723149) (lf 59927477723149)) (node (lf 5436465223) (lf 792708306576998408) (lf 5436465223) (lf 5436465223)) (node (lf 2056437) (lf 7231862351899992031258) (lf 2056437) (lf 2056437))) (node (node (lf 792713258540826760) (lf 900827138461597726) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1482931) (lf 8486511190180933402696) (lf 1482931) (lf 1482931)) (node (lf 16711950489) (lf 7305604284502109274124) (lf 16711950489) (lf 16711950489)) (node (lf 16443613373) (lf 1062939679261327396) (lf 16443613373) (lf 16443613373))) (node (node (lf 990895282651873420) (lf 1116998270033264704) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 35738222026805) (lf 12617932860) (lf 35738222026805) (lf 35738222026805)) (node (lf 1843297) (lf 120955809267726) (lf 1843297) (lf 1843297)) (node (lf 3326221) (lf 1071965570347958342) (lf 3326221) (lf 3326221))) (node (node (lf 8412526040113757855906) (lf 810740301567524904) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 581699) (lf 1153057309057876060) (lf 581699) (lf 581699)) (node (lf 827465) (lf 108861986488346) (lf 827465) (lf 827465)) (lf 3260747)))) (node (node (node (node (lf 548899) (lf 3277151) (lf 548899) (lf 548899)) (node (lf 31338833158153) (lf 837768496401563700) (lf 31338833158153) (lf 31338833158153)) (node (lf 98530627489893313900199942) (lf 6051171642093026263048) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16846282987) (lf 11811815472) (lf 16846282987) (lf 16846282987))) (node (node (lf 110512261177481) (lf 878300893584719896) (lf 110512261177481) (lf 110512261177481)) (node (lf 4228243471) (lf 6862999530218191224862) (lf 4228243471) (lf 4228243471)) (node (lf 14698586323) (lf 8781541966586139164680) (lf 14698586323) (lf 14698586323)) (node (lf 2007269) (lf 8191237158922709663770) (lf 2007269) (lf 2007269))) (node (node (lf 10671546503) (lf 878300894926897196) (lf 10671546503) (lf 10671546503)) (node (lf 1515671) (lf 135798813491208) (lf 1515671) (lf 1515671)) (node (lf 14832853147) (lf 8191147079233580695564) (lf 14832853147) (lf 14832853147)) (node (lf 140204578824383) (lf 8117459201921619902512) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 999903581552427150) (lf 1144031962425442390) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 106115557073053) (lf 98416626106394) (lf 106115557073053) (lf 106115557073053)) (node (lf 15504007331) (lf 8707601871202370748430) (lf 15504007331) (lf 15504007331)) (node (lf 3227941) (lf 1153051255569743952) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (node (lf 828759099802173576) (lf 1008923973939626070) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 40136939708425) (lf 108860778528776) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203773452463) (lf 120959433146436) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 95117487743109) (lf 878296495806578716) (lf 95117487743109) (lf 95117487743109)) (node (lf 1450033) (lf 9150485872852442087464) (lf 1450033) (lf 1450033)) (node (lf 134705007206597) (lf 5682236762817187397644) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712114361) (lf 8781713113267584204826) (lf 16712114361) (lf 16712114361))) (node (node (lf 87421711769747) (lf 878307492533633076) (lf 87421711769747) (lf 87421711769747)) (node (lf 8120639541) (lf 1112485874379390988) (lf 8120639541) (lf 8120639541)) (node (lf 15101305045) (lf 891789697402585100) (lf 15101305045) (lf 15101305045)) (node (lf 8657838145) (lf 8781541995173441486908) (lf 8657838145) (lf 8657838145))) (node (node (lf 303139) (lf 1144050657881211000) (lf 303139) (lf 303139)) (node (lf 17114341567) (lf 1112497972765573188) (lf 17114341567) (lf 17114341567)) (node (lf 1099008066820260036) (lf 882783597659455502) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3424565))) (node (node (node (lf 1105927) (lf 85771571781660) (lf 1105927) (lf 1105927)) (node (lf 4094009381) (lf 8486258964412544385052) (lf 4094009381) (lf 4094009381)) (node (lf 1486246157188972610) (lf 6493992579054663139336) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1056877) (lf 122060555403356) (lf 1056877) (lf 1056877))) (node (node (lf 96217938927759) (lf 1144021518205829148) (lf 96217938927759) (lf 96217938927759)) (node (lf 106114751766673) (lf 9371909854331165917228) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101255881) (lf 107761535320076) (lf 15101255881) (lf 15101255881)) (node (lf 17249034461) (lf 8191237164420267802660) (lf 17249034461) (lf 17249034461))) (node (node (lf 51131384569883) (lf 1026922978950807610) (lf 51131384569883) (lf 51131384569883)) (node (lf 4094124059) (lf 12013649934) (lf 4094124059) (lf 4094124059)) (node (lf 140202833862863) (lf 8781650055176219508748) (lf 140202833862863) (lf 140202833862863)) (node (lf 3547567) (lf 8191345268403510935620) (lf 3547567) (lf 3547567))) (node (node (lf 88255274414894044227608580) (lf 1116978479159509020) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 106115691421873) (lf 1153057307581481030) (lf 106115691421873) (lf 106115691421873)) (node (lf 1108012517094375590) (lf 8707854072781503954958) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3195205))) (node (node (node (lf 13356032135) (lf 109964250185800) (lf 13356032135) (lf 13356032135)) (node (lf 103915728511117) (lf 8265006121918684200988) (lf 103915728511117) (lf 103915728511117)) (node (lf 6375989319) (lf 8781442887394336833544) (lf 6375989319) (lf 6375989319)) (node (lf 2056439) (lf 8191093043734633545754) (lf 2056439) (lf 2056439))) (node (node (lf 1204243) (lf 1026907585788018718) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 9150620998433449492552) (lf 1482805) (lf 1482805)) (node (lf 1117015867253227672) (lf 8707556834106585333772) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 1153058959936815292) (lf 8707854084876131860516) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 2080595983) (lf 963880280748900424) (lf 2080595983) (lf 2080595983)) (node (lf 33539064504349) (lf 655411) (lf 33539064504349) (lf 33539064504349)) (node (lf 70925010329681) (lf 140747018862606) (lf 70925010329681) (lf 70925010329681)) (node (lf 3260687) (lf 8781641079862801956934) (lf 3260687) (lf 3260687))) (node (node (lf 8412526040113757855876) (lf 1008898685172187176) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1728707) (lf 1153057310265835630) (lf 1728707) (lf 1728707)) (node (lf 6778593321) (lf 129752707727386) (lf 6778593321) (lf 6778593321)) (lf 3244369)))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 1204357) (lf 1204357)) (node (lf 3825541129) (lf 864793392700719162) (lf 3825541129) (lf 3825541129)) (node (lf 127007486189767) (lf 7305550239107557474312) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906726117) (lf 130853695766576) (lf 15906726117) (lf 15906726117))) (node (node (lf 7379454313395251101828) (lf 900827138058944536) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 131403519221927) (lf 6862963506918730334248) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698569875) (lf 1062924286098538504) (lf 14698569875) (lf 14698569875)) (node (lf 16443547829) (lf 8117459189826991996954) (lf 16443547829) (lf 16443547829))) (node (node (lf 1677910025) (lf 1008913530458210348) (lf 1677910025) (lf 1677910025)) (node (lf 1466519) (lf 1062947927477813256) (lf 1466519) (lf 1466519)) (node (lf 14698569883) (lf 7305757406889440149516) (lf 14698569883) (lf 14698569883)) (node (lf 9445881521099733975230) (lf 990888681219424304) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 6509813789) (lf 1144037459983581280) (lf 6509813789) (lf 6509813789)) (node (lf 12685058221) (lf 98417297195044) (lf 12685058221) (lf 12685058221)) (node (lf 6778806341) (lf 7305703364793423233038) (lf 6778806341) (lf 6778806341)) (node (lf 3424553) (lf 9445732885811436437596) (lf 3424553) (lf 3424553)))) (node (node (node (lf 2483101701) (lf 3449251) (lf 2483101701) (lf 2483101701)) (node (lf 7181131821) (lf 1117015862554853472) (lf 7181131821) (lf 7181131821)) (node (lf 5436416069) (lf 129751499767816) (lf 5436416069) (lf 5436416069)) (node (lf 1144045712696787118) (lf 140750642741316) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 702640716170477700) (lf 837755301926486044) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3288703017) (lf 9150620980841263448104) (lf 3288703017) (lf 3288703017)) (node (lf 12618104422856248672278) (lf 7231763265011608305676) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8523833403) (lf 792723699739787300) (lf 8523833403) (lf 8523833403))) (node (node (lf 120409073901723) (lf 1008905281906409524) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953526453) (lf 1112497969007476748) (lf 12953526453) (lf 12953526453)) (node (lf 1826911) (lf 8781541968785162420236) (lf 1826911) (lf 1826911)) (node (lf 141304358969537) (lf 8707863105269526151228) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 15235080355) (lf 756690508969213980) (lf 15235080355) (lf 15235080355)) (node (lf 12819226783) (lf 1112511166905303108) (lf 12819226783) (lf 12819226783)) (node (lf 9003074083391570215076) (lf 8781532962685419290638) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3522871))) (node (node (node (lf 4764803079) (lf 92368641548328) (lf 4764803079) (lf 4764803079)) (node (lf 7315365933) (lf 7084324429206577840156) (lf 7315365933) (lf 7315365933)) (node (lf 1695883) (lf 738665111048454152) (lf 1695883) (lf 1695883)) (node (lf 1056849) (lf 129757271130206) (lf 1056849) (lf 1056849))) (node (node (lf 7600842271574581174410) (lf 783713205909569566) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 797232803100295312) (lf 8486403092794760036404) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14430052505) (lf 122055186694156) (lf 14430052505) (lf 14430052505)) (node (lf 16846135485) (lf 891802891542118436) (lf 16846135485) (lf 16846135485))) (node (node (lf 51131384569869) (lf 900827140743299136) (lf 51131384569869) (lf 51131384569869)) (node (lf 105016045559963) (lf 999897533097164814) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202699612319) (lf 9445804899425009385484) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227913) (lf 8707863109667572662340) (lf 3227913) (lf 3227913))) (node (node (lf 125906229436579) (lf 783713206245113886) (lf 125906229436579) (lf 125906229436579)) (node (lf 141300197695665) (lf 135804450734160) (lf 141300197695665) (lf 141300197695665)) (node (lf 8121016421) (lf 8781650056275731136526) (lf 8121016421) (lf 8121016421)) (lf 3342661))) (node (node (node (lf 9740205143286557491204) (lf 123158389719136) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 130304812884133) (lf 9150485866255372320796) (lf 130304812884133) (lf 130304812884133)) (node (lf 6375989263) (lf 8781496930589865377800) (lf 6375989263) (lf 6375989263)) (node (lf 2056403) (lf 7305703371390492999706) (lf 2056403) (lf 2056403))) (node (node (lf 14161207443) (lf 878296496611885096) (lf 14161207443) (lf 14161207443)) (node (lf 11363716797751741530148) (lf 806222407751811080) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1794139) (lf 7231862344203410636812) (lf 1794139) (lf 1794139)) (node (lf 1153055660864929980) (lf 8781650068370359042084) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 6375596047) (lf 1035937874786959432) (lf 6375596047) (lf 6375596047)) (node (lf 35738221912093) (lf 14765416540) (lf 35738221912093) (lf 35738221912093)) (node (lf 6510321745) (lf 7231817309306648477710) (lf 6510321745) (lf 6510321745)) (node (lf 3162395) (lf 9445732873716808532038) (lf 3162395) (lf 3162395))) (node (node (lf 88859811084653856798556166) (lf 783720902826508332) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11953940565910847266882) (lf 6493884492663606050824) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 8120770601) (lf 103365099356196) (lf 8120770601) (lf 8120770601)) (lf 3391829))))) (node (node (node (node (node (lf 155653) (lf 3178845) (lf 155653) (lf 155653)) (node (lf 15503581351) (lf 1008900884195442732) (lf 15503581351) (lf 15503581351)) (node (lf 1026937276696404162) (lf 8117197971152999383048) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 893035) (lf 122056797306916) (lf 893035) (lf 893035))) (node (node (lf 92918464454791) (lf 136349106659448) (lf 92918464454791) (lf 92918464454791)) (node (lf 1062946280693858444) (lf 6862963501421172195358) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040845519) (lf 8707745983091911983112) (lf 16040845519) (lf 16040845519)) (node (lf 8121131093) (lf 7305757414586021543962) (lf 8121131093) (lf 8121131093))) (node (node (lf 5838725143) (lf 1008898684836642856) (lf 5838725143) (lf 5838725143)) (node (lf 1098981675520925874) (lf 1112479277041090568) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 6376087635) (lf 8707601870102859120652) (lf 6376087635) (lf 6376087635)) (node (lf 115457138711701987074490430) (lf 7305793455477668479024) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 122606218076303) (lf 1144024269602144328) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953559227) (lf 16577822828) (lf 12953559227) (lf 12953559227)) (node (lf 17248821471) (lf 6493992582353198022670) (lf 17248821471) (lf 17248821471)) (node (lf 3326235) (lf 1062970465587003472) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1335431) (lf 3309933) (lf 1335431) (lf 1335431)) (node (lf 101716705222821) (lf 1026926277821235264) (lf 101716705222821) (lf 101716705222821)) (node (lf 7896134315035445444742) (lf 8781289765007005958152) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449927727) (lf 120958896275516) (lf 7449927727) (lf 7449927727))) (node (node (lf 1171595) (lf 1035911486507892760) (lf 1171595) (lf 1171595)) (node (lf 131404458745999) (lf 7379508369780556333096) (lf 131404458745999) (lf 131404458745999)) (node (lf 1531287651155091538) (lf 9445723832432693313544) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 974935) (lf 1062934181703188506) (lf 974935) (lf 974935))) (node (node (lf 101165338640520) (lf 878307492130979886) (lf 101165338640520) (lf 101165338640520)) (node (lf 2023591) (lf 639588116323221516) (lf 2023591) (lf 2023591)) (node (lf 12839366271999406669852) (lf 7305793435686459179020) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70927023808577) (lf 8781641067768174051376) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 6509797401) (lf 1117018061242564708) (lf 6509797401) (lf 6509797401)) (node (lf 8523358271) (lf 135801497845808) (lf 8523358271) (lf 8523358271)) (node (lf 130307497681093) (lf 7231970431693979353102) (lf 130307497681093) (lf 130307497681093)) (node (lf 3326251) (lf 9445804944504986124382) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9463472261) (lf 3359103) (lf 9463472261) (lf 9463472261)) (node (lf 1342130966965354530) (lf 6862900449926877265948) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 110514274869385) (lf 7231817306008113594376) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449976881) (lf 130855172161606) (lf 7449976881) (lf 7449976881))) (node (node (lf 1215997190170861574) (lf 963877533110681628) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 106114751783085) (lf 7084387488397454164012) (lf 106114751783085) (lf 106114751783085)) (node (lf 14967038151) (lf 8707502790911056789516) (lf 14967038151) (lf 14967038151)) (node (lf 2056379) (lf 7231970443788607258660) (lf 2056379) (lf 2056379))) (node (node (lf 8043618172539877081226) (lf 864793392365174842) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953526425) (lf 1112511163147206668) (lf 12953526425) (lf 12953526425)) (node (lf 105784551419033653416149022) (lf 1071933684510752780) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 1157564758855778496) (lf 8781541999571487998020) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 55528894308389) (lf 864776900026302492) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362592305) (lf 108863664291910) (lf 4362592305) (lf 4362592305)) (node (lf 61029808136231) (lf 8707754993589701623822) (lf 61029808136231) (lf 61029808136231)) (lf 3350935))) (node (node (node (lf 10134560903) (lf 95667175841838) (lf 10134560903) (lf 10134560903)) (node (lf 33538124849165) (lf 7084360458003596869660) (lf 33538124849165) (lf 33538124849165)) (node (lf 1925259) (lf 9445471630853560107016) (lf 1925259) (lf 1925259)) (node (lf 1007733) (lf 140753461313646) (lf 1007733) (lf 1007733))) (node (node (lf 97316510998665) (lf 864777999202385950) (lf 97316510998665) (lf 97316510998665)) (node (lf 483379) (lf 9371954901322555981888) (lf 483379) (lf 483379)) (node (lf 16711852233) (lf 6493947545257412608012) (lf 16711852233) (lf 16711852233)) (node (lf 17248919741) (lf 9445624768634053771300) (lf 17248919741) (lf 17248919741))) (node (node (lf 103364630364300) (lf 1008913531800387648) (lf 103364630364300) (lf 103364630364300)) (node (lf 1126003273486450842) (lf 12013830180) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9371954918371161129118) (lf 107761669537806) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3244301) (lf 990900775847329862) (lf 3244301) (lf 3244301))) (node (node (lf 125906229502117) (lf 1144001176435408926) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231119024) (lf 135805658841168) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8121016361) (lf 96767358402586) (lf 8121016361) (lf 8121016361)) (lf 3162443)))) (node (node (node (node (lf 548871) (lf 3342685) (lf 548871) (lf 548871)) (node (lf 2751782921) (lf 1008901983707070510) (lf 2751782921) (lf 2751782921)) (node (lf 1026937276495052932) (lf 9445363544462503018504) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906726115) (lf 103365904662576) (lf 15906726115) (lf 15906726115))) (node (node (lf 110512261111941) (lf 878287699444989976) (lf 110512261111941) (lf 110512261111941)) (node (lf 3288719375) (lf 8264916051025648255006) (lf 3288719375) (lf 3288719375)) (node (lf 1513262256791076936) (lf 8117459179931387346952) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2040053) (lf 7305793443383040573466) (lf 2040053) (lf 2040053))) (node (node (lf 14429659287) (lf 1116985075893731368) (lf 14429659287) (lf 14429659287)) (node (lf 1515699) (lf 891811141637423112) (lf 1515699) (lf 1515699)) (node (lf 14967087323) (lf 7305703363693911605260) (lf 14967087323) (lf 14967087323)) (node (lf 141304358887615) (lf 8707746005082144538672) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 999886538786652302) (lf 1008923973604081750) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12685107357) (lf 16577839214) (lf 12685107357) (lf 12685107357)) (node (lf 15504023779) (lf 738668409583337486) (lf 15504023779) (lf 15504023779)) (node (lf 3326241) (lf 1071978764487606352) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1597579) (lf 3457393) (lf 1597579) (lf 1597579)) (node (lf 828759099802173604) (lf 1026930675867746376) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1646665) (lf 96766150443016) (lf 1646665) (lf 1646665)) (node (lf 140203773485287) (lf 140750105870396) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 147337511018500) (lf 756690508633669660) (lf 147337511018500) (lf 147337511018500)) (node (lf 1071961176731410574) (lf 8265042157312772997160) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14832804037) (lf 9445795890026731372552) (lf 14832804037) (lf 14832804037)) (node (lf 2023639) (lf 8707854079378573721626) (lf 2023639) (lf 2023639))) (node (node (lf 10404369013426501156891) (lf 1116999921649516590) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4362543157) (lf 12013633548) (lf 4362543157) (lf 4362543157)) (node (lf 15101305051) (lf 8707745985290935238668) (lf 15101305051) (lf 15101305051)) (node (lf 8658034785) (lf 8117450201319434911804) (lf 8658034785) (lf 8658034785))) (node (node (lf 10625756967207314882584) (lf 1117019164512288870) (lf 10625756967207314882584) (lf 10625756967207314882584)) (node (lf 12953575611) (lf 1112510066856788028) (lf 12953575611) (lf 12953575611)) (node (lf 134706081079461) (lf 8781496933888400261134) (lf 134706081079461) (lf 134706081079461)) (lf 3309873))) (node (node (node (lf 13221601413) (lf 125353654517827) (lf 13221601413) (lf 13221601413)) (node (lf 4094042157) (lf 7084306414808068325404) (lf 4094042157) (lf 4094042157)) (node (lf 745551) (lf 8707556831907562078216) (lf 745551) (lf 745551)) (node (lf 8657952849) (lf 15838576720) (lf 8657952849) (lf 8657952849))) (node (node (lf 9961593105864873598982) (lf 1026927927893983260) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 106114751783057) (lf 8486403088396713525292) (lf 106114751783057) (lf 106114751783057)) (node (lf 15101255893) (lf 90169349013516) (lf 15101255893) (lf 15101255893)) (node (lf 16846250171) (lf 7305793448880598712356) (lf 16846250171) (lf 16846250171))) (node (node (lf 6241361947) (lf 963872584167505978) (lf 6241361947) (lf 6241361947)) (node (lf 16711622809) (lf 1112519959240359948) (lf 16711622809) (lf 16711622809)) (node (lf 123710025195735) (lf 8781641047976964751372) (lf 123710025195735) (lf 123710025195735)) (node (lf 3252619) (lf 1062957271447371844) (lf 3252619) (lf 3252619))) (node (node (lf 88255274378863047984037892) (lf 1008892088102420508) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8657575997) (lf 1112518863621029958) (lf 8657575997) (lf 8657575997)) (node (lf 131407143297191) (lf 999877188910710798) (lf 131407143297191) (lf 131407143297191)) (lf 3522881))) (node (node (node (lf 11208351879) (lf 105562781081664) (lf 11208351879) (lf 11208351879)) (node (lf 103915728511141) (lf 7379535384781250838556) (lf 103915728511141) (lf 103915728511141)) (node (lf 6376005711) (lf 8117360100739585015816) (lf 6376005711) (lf 6376005711)) (node (lf 2007267) (lf 7305649328194964455450) (lf 2007267) (lf 2007267))) (node (node (lf 96766755192972) (lf 954849991749959710) (lf 96766755192972) (lf 96766755192972)) (node (lf 1532083) (lf 9150593976835685220424) (lf 1532083) (lf 1532083)) (node (lf 16711753881) (lf 693631313797922828) (lf 16711753881) (lf 16711753881)) (node (lf 16443482301) (lf 1071946878650286116) (lf 16443482301) (lf 16443482301))) (node (node (lf 990895282651873420) (lf 1116999922857476160) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 35738222026797) (lf 16577429564) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332690051153) (lf 122055320911886) (lf 53332690051153) (lf 53332690051153)) (node (lf 3162383) (lf 1153030364848586822) (lf 3162383) (lf 3162383))) (node (node (lf 8412490009117514285188) (lf 837761899331797032) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 811075) (lf 1112519964743286878) (lf 811075) (lf 811075)) (node (lf 827433) (lf 10335420442) (lf 827433) (lf 827433)) (lf 3342667)))) (node (node (node (node (lf 9518817198302440767492) (lf 3318163) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3825541157) (lf 864790094165835828) (lf 3825541157) (lf 3825541157)) (node (lf 98531217785703672605851654) (lf 6493893499862860808200) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1126030764565946594) (lf 120958090969136) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 110512261243017) (lf 878304192119652376) (lf 110512261243017) (lf 110512261243017)) (node (lf 7449468943) (lf 7379535385880762466334) (lf 7449468943) (lf 7449468943)) (node (lf 14295916691) (lf 9445624753240890982408) (lf 14295916691) (lf 14295916691)) (node (lf 2007253) (lf 8707745992987516633114) (lf 2007253) (lf 2007253))) (node (node (lf 14429708439) (lf 878304193461829676) (lf 14429708439) (lf 14429708439)) (node (lf 2023609) (lf 990890333439754248) (lf 2023609) (lf 2023609)) (node (lf 14967070931) (lf 8707655913298387664908) (lf 14967070931) (lf 14967070931)) (node (lf 140203773386943) (lf 8191246178216592326704) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8191210140077751713934) (lf 1026943869671735392) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559213) (lf 135800021450778) (lf 12953559213) (lf 12953559213)) (node (lf 15772442787) (lf 8781388847497343172622) (lf 15772442787) (lf 15772442787)) (node (lf 3309861) (lf 1153052355081388112) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7158066364012550996100) (lf 3375481) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 828759099802157192) (lf 1144031962760986710) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 5436416071) (lf 9127460872) (lf 5436416071) (lf 5436416071)) (node (lf 1144045712696983758) (lf 122058944790596) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 95118293082253) (lf 878297595318222876) (lf 95118293082253) (lf 95118293082253)) (node (lf 35737416622125) (lf 9371954888128416448552) (lf 35737416622125) (lf 35737416622125)) (node (lf 1098999269653364932) (lf 6051171644292049518604) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17249018041) (lf 9445795899922336022554) (lf 17249018041) (lf 17249018041))) (node (node (lf 102815008792731) (lf 900818890849321012) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362543129) (lf 846775145632071692) (lf 4362543129) (lf 4362543129)) (node (lf 15101304989) (lf 8117459182130410602508) (lf 15101304989) (lf 15101304989)) (node (lf 17249067257) (lf 8191345264005464424508) (lf 17249067257) (lf 17249067257))) (node (node (lf 811043) (lf 702645114417414168) (lf 811043) (lf 811043)) (node (lf 12819325103) (lf 107764152664132) (lf 12819325103) (lf 12819325103)) (node (lf 1099008066820260004) (lf 8117450176030667472910) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3359031))) (node (node (node (lf 1006706695) (lf 107212853870620) (lf 1006706695) (lf 1006706695)) (node (lf 3020201997) (lf 9150341751067296202780) (lf 3020201997) (lf 3020201997)) (node (lf 1695939) (lf 6936714436824497684488) (lf 1695939) (lf 1695939)) (node (lf 893009) (lf 129757136912476) (lf 893009) (lf 893009))) (node (node (lf 6420178585566483398790) (lf 756691608145297438) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 106114751733905) (lf 9371954890327439704108) (lf 106114751733905) (lf 106114751733905)) (node (lf 16711950551) (lf 108861046964236) (lf 16711950551) (lf 16711950551)) (node (lf 17249034429) (lf 8707745998485074772004) (lf 17249034429) (lf 17249034429))) (node (node (lf 4093878285) (lf 1116999922454822970) (lf 4093878285) (lf 4093878285)) (node (lf 4228341787) (lf 806234502782550030) (lf 4228341787) (lf 4228341787)) (node (lf 123710025097375) (lf 9445732841830971326476) (lf 123710025097375) (lf 123710025097375)) (node (lf 3383707) (lf 8707854102468317904964) (lf 3383707) (lf 3383707))) (node (node (lf 95119098552483) (lf 1144000076923781148) (lf 95119098552483) (lf 95119098552483)) (node (lf 141300197744817) (lf 120952453726259) (lf 141300197744817) (lf 141300197744817)) (node (lf 1108016365720617126) (lf 8781641049076476379150) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3227973))) (node (node (node (lf 7305658333200028598407) (lf 116561319952468) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304812916909) (lf 9150449837458353291292) (lf 130304812916909) (lf 130304812916909)) (node (lf 7449731143) (lf 7231970428395444469768) (lf 7449731143) (lf 7449731143)) (node (lf 2023651) (lf 8707601877799440515098) (lf 2023651) (lf 2023651))) (node (node (lf 1812127763) (lf 1035914785042776094) (lf 1812127763) (lf 1812127763)) (node (lf 33538930286629) (lf 9372063005305799114848) (lf 33538930286629) (lf 33538930286629)) (node (lf 1117010369560772760) (lf 9445426597056309575692) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 1153058959936684220) (lf 8781641061171104284708) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 6375596059) (lf 1008916277022687304) (lf 6375596059) (lf 6375596059)) (node (lf 33539064438813) (lf 1466448) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510338129) (lf 6051225688587089690638) (lf 6510338129) (lf 6510338129)) (node (lf 3326223) (lf 9445723866517553774662) (lf 3326223) (lf 3326223))) (node (node (lf 3154452519) (lf 1026913083681701928) (lf 3154452519) (lf 3154452519)) (node (lf 1859779) (lf 5239505895649074839560) (lf 1859779) (lf 1859779)) (node (lf 991305) (lf 130852219371546) (lf 991305) (lf 991305)) (lf 3260753)))) (node (node (node (node (lf 1335429) (lf 3178861) (lf 1335429) (lf 1335429)) (node (lf 89462576903014139050622984) (lf 900822189719748666) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 127008023060679) (lf 639585919246123016) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676909) (lf 140749300564016) (lf 15906676909) (lf 15906676909))) (node (node (lf 7379454317793297612932) (lf 954846693215076376) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 105015240155279) (lf 7084324435803647606824) (lf 105015240155279) (lf 105015240155279)) (node (lf 8043744303020015894674) (lf 1152996279988125704) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443416757) (lf 8707755000186771390490) (lf 16443416757) (lf 16443416757))) (node (node (lf 3825410057) (lf 1026915282369413164) (lf 3825410057) (lf 3825410057)) (node (lf 1564839) (lf 1112518859460280328) (lf 1564839) (lf 1564839)) (node (lf 16846119067) (lf 8117414146134136815628) (lf 16846119067) (lf 16846119067)) (node (lf 9408965512754617893054) (lf 999895880608383024) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 4362330137) (lf 1144037459110920259) (lf 4362330137) (lf 4362330137)) (node (lf 12685058205) (lf 1112510065246175268) (lf 12685058205) (lf 12685058205)) (node (lf 7315693637) (lf 792711605111881742) (lf 7315693637) (lf 7315693637)) (node (lf 3162411) (lf 8781713149551467921500) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630585349) (lf 3539321) (lf 4630585349) (lf 4630585349)) (node (lf 7181131823) (lf 1144037460319125600) (lf 7181131823) (lf 7181131823)) (node (lf 44535120437257) (lf 130851011411976) (lf 44535120437257) (lf 44535120437257)) (node (lf 1144045712428351662) (lf 13288210502) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 774698310208405636) (lf 878304192388087836) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4362477613) (lf 7084333445201925619756) (lf 4362477613) (lf 4362477613)) (node (lf 12618104419007622332438) (lf 7305550241306580729868) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8255266875) (lf 8117360116132747804708) (lf 8255266875) (lf 8255266875))) (node (node (lf 6862900449933387776138) (lf 1008913530995081268) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12416622761) (lf 98415686582284) (lf 12416622761) (lf 12416622761)) (node (lf 69825498701911) (lf 9445624755439914237964) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304358772929) (lf 891820483728162884) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1017911383462019235) (lf 774704907478728732) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 17114325167) (lf 1062957276212330564) (lf 17114325167) (lf 17114325167)) (node (lf 1099008066820014244) (lf 9445615749340171108366) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3359035))) (node (node (node (lf 1543626759) (lf 107213659177000) (lf 1543626759) (lf 1543626759)) (node (lf 7315234829) (lf 7379472334386467536924) (lf 7315234829) (lf 7315234829)) (node (lf 1794243) (lf 8117306057544056471560) (lf 1794243) (lf 1794243)) (node (lf 1056817) (lf 130856782774366) (lf 1056817) (lf 1056817))) (node (node (lf 7600842271574514024582) (lf 878300893987373086) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 864788446912544912) (lf 8265042167208377647162) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16711868569) (lf 129751768203276) (lf 16711868569) (lf 16711868569)) (node (lf 17248985325) (lf 8117459195324550135844) (lf 17248985325) (lf 17248985325))) (node (node (lf 103914386186381) (lf 954868683447631936) (lf 103914386186381) (lf 103914386186381)) (node (lf 138001394393243) (lf 1112518859862933518) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202699579551) (lf 84671925010446) (lf 140202699579551) (lf 140202699579551)) (node (lf 3260681) (lf 8781650085962545086532) (lf 3260681) (lf 3260681))) (node (node (lf 99517413531813) (lf 837756401773658142) (lf 99517413531813) (lf 99517413531813)) (node (lf 869299194305118384) (lf 122057803939920) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6913040425) (lf 8781713106670514438158) (lf 6913040425) (lf 6913040425)) (lf 3162439))) (node (node (node (lf 9740205152082650513412) (lf 125353990381668) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 130303739076749) (lf 9150593952646429409308) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731087) (lf 7305793433487435923464) (lf 7449731087) (lf 7449731087)) (node (lf 2056371) (lf 792718202181648410) (lf 2056371) (lf 2056371))) (node (node (lf 14161240211) (lf 878300894658461736) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447589) (lf 12013600776) (lf 103916265447589) (lf 103916265447589)) (node (lf 6376104027) (lf 7305649320498383061004) (lf 6376104027) (lf 6376104027)) (node (lf 2089087) (lf 9445732855025110859812) (lf 2089087) (lf 2089087))) (node (node (lf 52228882915343) (lf 1035937878545055816) (lf 52228882915343) (lf 52228882915343)) (node (lf 33538661785629) (lf 16577691740) (lf 33538661785629) (lf 33538661785629)) (node (lf 8657838173) (lf 7305604285601620901902) (lf 8657838173) (lf 8657838173)) (node (lf 3195163) (lf 8781713137456840015942) (lf 3195163) (lf 3195163))) (node (node (lf 11745435815) (lf 810742500590780460) (lf 11745435815) (lf 11745435815)) (node (lf 11953868501719538221060) (lf 6936606350433440595976) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13282196221107966115880) (lf 107763145932836) (lf 13282196221107966115880) (lf 13282196221107966115880)) (lf 3359063))))) (node (node (node (node (node (lf 286725) (lf 3195229) (lf 286725) (lf 286725)) (node (lf 15503515783) (lf 1116987275252531244) (lf 15503515783) (lf 15503515783)) (node (lf 954873085387358340) (lf 8190984947447971807240) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 909419) (lf 129753378816036) (lf 909419) (lf 909419))) (node (node (lf 110510650499207) (lf 136352529252472) (lf 110510650499207) (lf 110510650499207)) (node (lf 1062952877965025420) (lf 7084324430306089467934) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14966972559) (lf 8781532959386884407304) (lf 14966972559) (lf 14966972559)) (node (lf 8121131061) (lf 8117414153830718210074) (lf 8121131061) (lf 8121131061))) (node (node (lf 10268893331) (lf 1026913083346157608) (lf 10268893331) (lf 10268893331)) (node (lf 1098979476296319140) (lf 1112485874110955528) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8255168603) (lf 8781388846397831544844) (lf 8255168603) (lf 8255168603)) (node (lf 141304358985967) (lf 882802289357127728) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 122606218043535) (lf 963886877818667092) (lf 122606218043535) (lf 122606218043535)) (node (lf 12685107381) (lf 15972810803) (lf 12685107381) (lf 12685107381)) (node (lf 17248821469) (lf 6936714440123032567822) (lf 17248821469) (lf 17248821469)) (node (lf 3178785) (lf 1071977664975962192) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597575) (lf 3342701) (lf 1597575) (lf 1597575)) (node (lf 97318121808009) (lf 1116998270368809024) (lf 97318121808009) (lf 97318121808009)) (node (lf 8486430125394151096454) (lf 9445372551661757775880) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8523735087) (lf 122058407919676) (lf 8523735087) (lf 8523735087))) (node (node (lf 1269899) (lf 1116976279800709144) (lf 1269899) (lf 1269899)) (node (lf 855780697969049742) (lf 7379535391378320605224) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14832804051) (lf 8707863076682223829000) (lf 14832804051) (lf 14832804051)) (node (lf 2040055) (lf 1071941381092147226) (lf 2040055) (lf 2040055))) (node (node (lf 1269787) (lf 900827139535339566) (lf 1269787) (lf 1269787)) (node (lf 2023575) (lf 806222408020246540) (lf 2023575) (lf 2023575)) (node (lf 1567305453124927516) (lf 882782498147827724) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 8658083937) (lf 8781650074967428808752) (lf 8658083937) (lf 8658083937))) (node (node (lf 6510092317) (lf 1117018065000661092) (lf 6510092317) (lf 6510092317)) (node (lf 4228341807) (lf 1112510066051481648) (lf 4228341807) (lf 4228341807)) (node (lf 130307497681061) (lf 7305757407988951777294) (lf 130307497681061) (lf 130307497681061)) (node (lf 3359023) (lf 9445804952201567518828) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11074084997) (lf 3383707) (lf 11074084997) (lf 11074084997)) (node (lf 1342130966965370914) (lf 8264852999531353325596) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 13490512009) (lf 7305604282303086018568) (lf 13490512009) (lf 13490512009)) (node (lf 1056879) (lf 140750776959046) (lf 1056879) (lf 1056879))) (node (node (lf 1216014782356905990) (lf 1008892087766876188) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 97318524526737) (lf 7379535393577343860780) (lf 97318524526737) (lf 97318524526737)) (node (lf 14967038103) (lf 8781289767206029213708) (lf 14967038103) (lf 14967038103)) (node (lf 17114816747) (lf 7305757420083579682852) (lf 17114816747) (lf 17114816747))) (node (node (lf 1286173) (lf 878307492936286266) (lf 1286173) (lf 1286173)) (node (lf 16711688377) (lf 1062947927746248716) (lf 16711688377) (lf 16711688377)) (node (lf 105785658228184424664186910) (lf 1152998479011381260) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 3162371) (lf 9445624786226239815748) (lf 3162371) (lf 3162371))) (node (node (lf 55528894341157) (lf 900805697045331996) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362575929) (lf 135802974240838) (lf 4362575929) (lf 4362575929)) (node (lf 131407143526599) (lf 8781541969884674048014) (lf 131407143526599) (lf 131407143526599)) (lf 3375425))) (node (node (node (lf 11208302727) (lf 107214061830190) (lf 11208302727) (lf 11208302727)) (node (lf 59927477723173) (lf 7379508363183486566428) (lf 59927477723173) (lf 59927477723173)) (node (lf 1053962173398139018) (lf 7231916385199915925512) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 111830139851395718072385586) (lf 6493992588950267789338) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 792713258540826760) (lf 878307491057238046) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 417827) (lf 9372062987713613070400) (lf 417827) (lf 417827)) (node (lf 16711950537) (lf 6936669403027247153164) (lf 16711950537) (lf 16711950537)) (node (lf 17248788669) (lf 990882084149657636) (lf 17248788669) (lf 17248788669))) (node (node (lf 120956816408716) (lf 1026926277485690944) (lf 120956816408716) (lf 120956816408716)) (node (lf 1126004372998078618) (lf 12013928496) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9371954918370892693662) (lf 108861181181966) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3260685) (lf 999907975236288582) (lf 3260685) (lf 3260685))) (node (node (lf 125906229436549) (lf 774711504548495400) (lf 125906229436549) (lf 125906229436549)) (node (lf 1153027620096901296) (lf 140749501890640) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 6912811049) (lf 103364428267546) (lf 6912811049) (lf 6912811049)) (lf 3195211)))) (node (node (node (node (lf 286739) (lf 3162463) (lf 286739) (lf 286739)) (node (lf 26940786647049) (lf 1116988374764159022) (lf 26940786647049) (lf 26940786647049)) (node (lf 1630279) (lf 78074452492296) (lf 1630279) (lf 1630279)) (node (lf 16846266603) (lf 107763951239216) (lf 16846266603) (lf 16846266603))) (node (node (lf 92919001391241) (lf 878296495538143256) (lf 92919001391241) (lf 92919001391241)) (node (lf 7449485359) (lf 9371720695450234617886) (lf 7449485359) (lf 7449485359)) (node (lf 5839167571) (lf 8191246156226359771144) (lf 5839167571) (lf 5839167571)) (node (lf 16712114405) (lf 882790194729222170) (lf 16712114405) (lf 16712114405))) (node (node (lf 10671546515) (lf 1116999921246863400) (lf 10671546515) (lf 10671546515)) (node (lf 1564857) (lf 1112497968739041288) (lf 1564857) (lf 1564857)) (node (lf 14832853203) (lf 792710505600253964) (lf 14832853203) (lf 14832853203)) (node (lf 141304358756543) (lf 8781532981377116962864) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 999903581552459926) (lf 1026938372113596502) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115557138605) (lf 17181335680) (lf 106115557138605) (lf 106115557138605)) (node (lf 15772459235) (lf 8117306060842591354894) (lf 15772459235) (lf 15772459235)) (node (lf 3178789) (lf 1153043558988234832) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 792726454291169416) (lf 1035937875122503752) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 44535120453701) (lf 103363220307976) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411994799) (lf 108864805060676) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 147337511141389) (lf 878294296783290396) (lf 147337511141389) (lf 147337511141389)) (node (lf 8781505959783715618958) (lf 8412616109902717845544) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16443482325) (lf 9445804897225986129928) (lf 16443482325) (lf 16443482325)) (node (lf 2039929) (lf 9445723842328297963546) (lf 2039929) (lf 2039929))) (node (node (lf 10404369013426366930962) (lf 878304193998700596) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 3825639465) (lf 16577036300) (lf 3825639465) (lf 3825639465)) (node (lf 14832853205) (lf 8781532961585907662860) (lf 14832853205) (lf 14832853205)) (node (lf 8658034753) (lf 8117459208518689669180) (lf 8658034753) (lf 8658034753))) (node (node (lf 1297089473536049180) (lf 1144040762276560998) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 12953575599) (lf 999902483382517820) (lf 12953575599) (lf 12953575599)) (node (lf 130307497435301) (lf 9445579720543152078862) (lf 130307497435301) (lf 130307497435301)) (lf 3375413))) (node (node (node (lf 13221798021) (lf 83572548526104) (lf 13221798021) (lf 13221798021)) (node (lf 3288702989) (lf 7379454319987958022172) (lf 3288702989) (lf 3288702989)) (node (lf 876623) (lf 8781343808202534502408) (lf 876623) (lf 876623)) (node (lf 8657952817) (lf 15972810832) (lf 8657952817) (lf 8657952817))) (node (node (lf 87420906365063) (lf 1116978478823964700) (lf 87420906365063) (lf 87420906365063)) (node (lf 106114751766697) (lf 9150485875051465343020) (lf 106114751766697) (lf 106114751766697)) (node (lf 16711868629) (lf 96766418878476) (lf 16711868629) (lf 16711868629)) (node (lf 16846119099) (lf 882795692287361060) (lf 16846119099) (lf 16846119099))) (node (node (lf 33537051025421) (lf 1008908580441292858) (lf 33537051025421) (lf 33537051025421)) (node (lf 9150449853405299277976) (lf 1153019920293822476) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202833862875) (lf 9445723834631716569100) (lf 140202833862875) (lf 140202833862875)) (node (lf 3318163) (lf 1071964470836330564) (lf 3318163) (lf 3318163))) (node (node (lf 88255274414891845003001860) (lf 1026906486611935260) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8657575985) (lf 1112519963132674118) (lf 8657575985) (lf 8657575985)) (node (lf 1108016365720846534) (lf 1152999578523009038) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3547567))) (node (node (node (lf 13355835527) (lf 107215269789760) (lf 13355835527) (lf 13355835527)) (node (lf 97318390243469) (lf 8264979100320919928860) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449747535) (lf 8191147077034557440008) (lf 7449747535) (lf 7449747535)) (node (lf 2007251) (lf 738675006653104154) (lf 2007251) (lf 2007251))) (node (node (lf 96766755192968) (lf 963857191004717086) (lf 96766755192968) (lf 96766755192968)) (node (lf 1466531) (lf 8486529204579442917448) (lf 1466531) (lf 1466531)) (node (lf 1117015867253227720) (lf 8117261023746805940236) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 15906611389) (lf 1153011673150914596) (lf 15906611389) (lf 15906611389))) (node (node (lf 120958896808076) (lf 1144019867797536832) (lf 120958896808076) (lf 120958896808076)) (node (lf 35738222026781) (lf 13154803780) (lf 35738222026781) (lf 35738222026781)) (node (lf 70925010329693) (lf 129751902421006) (lf 70925010329693) (lf 70925010329693)) (node (lf 3211535) (lf 8191345269503022563398) (lf 3211535) (lf 3211535))) (node (node (lf 8412526037914533249156) (lf 864783497096069160) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1614019) (lf 1071986465699643500) (lf 1614019) (lf 1614019)) (node (lf 8121000009) (lf 120956614574106) (lf 8121000009) (lf 8121000009)) (lf 3178833)))) (node (node (node (node (lf 1106053) (lf 3342687) (lf 1106053) (lf 1106053)) (node (lf 2751766537) (lf 900818891184865332) (lf 2751766537) (lf 2751766537)) (node (lf 98531217821732469624815622) (lf 6936615357632695353352) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941613) (lf 122057602613296) (lf 1941613) (lf 1941613))) (node (node (lf 6198790635083801870468) (lf 864774700667502616) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 91277957943850287122137102) (lf 8264979101420431556638) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14698602707) (lf 990866690986868744) (lf 14698602707) (lf 14698602707)) (node (lf 2007221) (lf 9445615755937240875034) (lf 2007221) (lf 2007221))) (node (node (lf 14429642887) (lf 878307491996762156) (lf 14429642887) (lf 14429642887)) (node (lf 1564851) (lf 1112510063367127048) (lf 1564851) (lf 1564851)) (node (lf 16846151899) (lf 8781442889593360089100) (lf 16846151899) (lf 16846151899)) (node (lf 9445881521099734106334) (lf 8707755012281399296048) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 2080612377) (lf 1117015862219309152) (lf 2080612377) (lf 2080612377)) (node (lf 12953559197) (lf 1112485875990003748) (lf 12953559197) (lf 12953559197)) (node (lf 8634112179769926238370) (lf 9445471634152094990350) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3326245) (lf 8707863122861712195676) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1089541) (lf 3408249) (lf 1089541) (lf 1089541)) (node (lf 3959808045) (lf 1026943870007279712) (lf 3959808045) (lf 3959808045)) (node (lf 44535120453641) (lf 120955406614536) (lf 44535120453641) (lf 44535120453641)) (node (lf 1144045712696983726) (lf 129755526299716) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 95118293049477) (lf 810733704162213916) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719401) (lf 8486529186987256873000) (lf 3288719401) (lf 3288719401)) (node (lf 1761367) (lf 6493893502061884063756) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284664) (lf 7231916400593078714404) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 120407194837147) (lf 900827139937992756) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120705081) (lf 1112492471449255948) (lf 8120705081) (lf 8120705081)) (node (lf 14832803997) (lf 8191246158425383026700) (lf 14832803997) (lf 14832803997)) (node (lf 17249067233) (lf 8707854098070271393852) (lf 17249067233) (lf 17249067233))) (node (node (lf 11208532131) (lf 1026904287588679704) (lf 11208532131) (lf 11208532131)) (node (lf 12819325087) (lf 135802840023108) (lf 12819325087) (lf 12819325087)) (node (lf 1062975421309026468) (lf 8191237152325639897102) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3408183))) (node (node (node (lf 1543577607) (lf 86871083409438) (lf 1543577607) (lf 1543577607)) (node (lf 7315234853) (lf 6641602571436743295004) (lf 7315234853) (lf 7315234853)) (node (lf 1794255) (lf 7231862342004387381256) (lf 1794255) (lf 1794255)) (node (lf 892977) (lf 130856648556636) (lf 892977) (lf 892977))) (node (node (lf 7600770206283894702214) (lf 774706006654812190) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7084346957107568115856) (lf 9372062976718496792620) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 15101255833) (lf 9395896332) (lf 15101255833) (lf 15101255833)) (node (lf 16846266589) (lf 8781532974780047196196) (lf 16846266589) (lf 16846266589))) (node (node (lf 6241361933) (lf 1144021520219095098) (lf 6241361933) (lf 6241361933)) (node (lf 8254873627) (lf 98415820800014) (lf 8254873627) (lf 8254873627)) (node (lf 140202833862815) (lf 8781713105571002810380) (lf 140202833862815) (lf 140202833862815)) (node (lf 3178761) (lf 8781641078763290329156) (lf 3178761) (lf 3178761))) (node (node (lf 99517145063587) (lf 756691608480841758) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115557171377) (lf 120958292295760) (lf 106115557171377) (lf 106115557171377)) (node (lf 9076870067985174806694) (lf 9445723835731228196878) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3260741))) (node (node (node (lf 1122313) (lf 117660831580246) (lf 1122313) (lf 1122313)) (node (lf 130304007577741) (lf 8412616103305648078876) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302181903) (lf 7305757404690416893960) (lf 5302181903) (lf 5302181903)) (node (lf 2023603) (lf 9445471640749164757018) (lf 2023603) (lf 2023603))) (node (node (lf 5570256915) (lf 1116979578335592478) (lf 5570256915) (lf 5570256915)) (node (lf 93091568025198314593337380) (lf 9150621013826612281444) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1117015867253129368) (lf 6493992581253686394892) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 1153058959399813308) (lf 9445723847825856102436) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 2080563215) (lf 1008916280780783688) (lf 2080563215) (lf 2080563215)) (node (lf 35738221977645) (lf 974928) (lf 35738221977645) (lf 35738221977645)) (node (lf 8657838175) (lf 6493947546356924235790) (lf 8657838175) (lf 8657838175)) (node (lf 3375385) (lf 8707863110767084290118) (lf 3375385) (lf 3375385))) (node (node (lf 6912548903) (lf 1035920282936459304) (lf 6912548903) (lf 6912548903)) (node (lf 1613893) (lf 76974940848136) (lf 1613893) (lf 1613893)) (node (lf 991273) (lf 140747824168986) (lf 991273) (lf 991273)) (lf 3293521)))) (node (node (node (node (lf 1597573) (lf 3195245) (lf 1597573) (lf 1597573)) (node (lf 97318121824421) (lf 1008908580776837178) (lf 97318121824421) (lf 97318121824421)) (node (lf 127007083520135) (lf 8117206978352254140424) (lf 127007083520135) (lf 127007083520135)) (node (lf 130307833233580) (lf 107764756545596) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 7379454317793767399558) (lf 963853892469833752) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 131404458762415) (lf 7379472340983537303592) (lf 131404458762415) (lf 131404458762415)) (node (lf 1744981) (lf 8191345235418162102280) (lf 1744981) (lf 1744981)) (node (lf 991351) (lf 9445624763136495632410) (lf 991351) (lf 991351))) (node (node (lf 1261038683667218440) (lf 1026927928967725100) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1564823) (lf 1071955126732570632) (lf 1564823) (lf 1564823)) (node (lf 9224371956933029675162) (lf 8707709956493916209164) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105473) (lf 1062946276331094064) (lf 2105473) (lf 2105473))) (node (node (lf 6509813785) (lf 1144037463741677664) (lf 6509813785) (lf 6509813785)) (node (lf 12684992669) (lf 1112519960850972708) (lf 12684992669) (lf 12684992669)) (node (lf 7315693605) (lf 8117360104038119899150) (lf 7315693605) (lf 7315693605)) (node (lf 3195179) (lf 9445795936206219739228) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483134469) (lf 3187075) (lf 2483134469) (lf 2483134469)) (node (lf 1342104577880981538) (lf 1117018061578109028) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 4899512329) (lf 140746616209416) (lf 4899512329) (lf 4899512329)) (node (lf 9372022478413690945710) (lf 120959567364166) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 774704907479523466) (lf 864776899690758172) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 4362477609) (lf 6862999537914772619308) (lf 4362477609) (lf 4362477609)) (node (lf 14967038163) (lf 639588118269378572) (lf 14967038163) (lf 14967038163)) (node (lf 2089211) (lf 8191147092427720228900) (lf 2089211) (lf 2089211))) (node (node (lf 8043492070650799079562) (lf 1026919680415924276) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12416622745) (lf 135799081926668) (lf 12416622745) (lf 12416622745)) (node (lf 53332690001951) (lf 990868890010124300) (lf 53332690001951) (lf 53332690001951)) (node (lf 17249018081) (lf 8117459212916736180292) (lf 17249018081) (lf 17249018081))) (node (node (lf 1351717) (lf 783712106733486108) (lf 1351717) (lf 1351717)) (node (lf 17114325151) (lf 1071964475467087940) (lf 17114325151) (lf 17114325151)) (node (lf 1892455) (lf 891790796914212878) (lf 1892455) (lf 1892455)) (lf 3391803))) (node (node (node (lf 2617368583) (lf 94567664803884) (lf 2617368583) (lf 2617368583)) (node (lf 33538393350181) (lf 8264916049926136627228) (lf 33538393350181) (lf 33538393350181)) (node (lf 1925315) (lf 8191093033839028895752) (lf 1925315) (lf 1925315)) (node (lf 663601) (lf 140752387571806) (lf 663601) (lf 663601))) (node (node (lf 79724190736521) (lf 837756401438113822) (lf 79724190736521) (lf 79724190736521)) (node (lf 864788446912512144) (lf 8412616119798322495546) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 15101239497) (lf 130851279847436) (lf 15101239497) (lf 15101239497)) (node (lf 17248985309) (lf 8191246171619522560036) (lf 17248985309) (lf 17248985309))) (node (node (lf 121506572230797) (lf 963875882702389312) (lf 121506572230797) (lf 121506572230797)) (node (lf 855787295844221082) (lf 1071955127135223822) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9371954918371161194702) (lf 90169483231246) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3326217) (lf 9445732872617296904260) (lf 3326217) (lf 3326217))) (node (node (lf 95119098552453) (lf 864777999537930270) (lf 95119098552453) (lf 95119098552453)) (node (lf 9445602264933595545776) (lf 135804584968272) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 991335) (lf 9445795893325266255886) (lf 991335) (lf 991335)) (lf 3211591))) (node (node (node (lf 79791760605869319544422404) (lf 125357412974692) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 130304812884109) (lf 9150611967044938924060) (lf 130304812884109) (lf 130304812884109)) (node (lf 14966972615) (lf 882780299124572168) (lf 14966972615) (lf 14966972615)) (node (lf 1859795) (lf 8117360110635189665818) (lf 1859795) (lf 1859795))) (node (node (lf 945853788618670227) (lf 864783496760524840) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 134702859460773) (lf 9127780360) (lf 134702859460773) (lf 134702859460773)) (node (lf 6241869907) (lf 738667310071709708) (lf 6241869907) (lf 6241869907)) (node (lf 70927023726687) (lf 8781713118765142343716) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 52231030431771) (lf 1117002668079775816) (lf 52231030431771) (lf 52231030431771)) (node (lf 11658630518499585654812) (lf 14899634270) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 8657838161) (lf 693632413309550606) (lf 8657838161) (lf 8657838161)) (node (lf 3244315) (lf 9445795924111591833670) (lf 3244315) (lf 3244315))) (node (node (lf 15503532199) (lf 837764098355052588) (lf 15503532199) (lf 15503532199)) (node (lf 11953940559313576148996) (lf 7231754255613330292744) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925227) (lf 108862657576996) (lf 1925227) (lf 1925227)) (lf 3408215))))) (node (node (node (node (node (lf 155655) (lf 3244381) (lf 155655) (lf 155655)) (node (lf 8486285992611741450374) (lf 864786795630952494) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1026930679425286276) (lf 8707493781512778776584) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 876643) (lf 130852890460196) (lf 876643) (lf 876643))) (node (node (lf 110512261111943) (lf 139647641542782) (lf 110512261111943) (lf 110512261111943)) (node (lf 1062952877763625100) (lf 7379472335485979164702) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16040714383) (lf 9445615746041636225032) (lf 16040714383) (lf 16040714383)) (node (lf 7852564565) (lf 8707709964190497603610) (lf 7852564565) (lf 7852564565))) (node (node (lf 10671562903) (lf 1026927928699289640) (lf 10671562903) (lf 10671562903)) (node (lf 1098981675319574692) (lf 846775145363636232) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6376087579) (lf 9445471633052583362572) (lf 6376087579) (lf 6376087579)) (node (lf 141304358985919) (lf 8117450194722365145136) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 122608365592719) (lf 1008922874092453972) (lf 122608365592719) (lf 122608365592719)) (node (lf 103916399599773) (lf 15973376110) (lf 103916399599773) (lf 103916399599773)) (node (lf 140752589668572) (lf 7231862345302922264590) (lf 140752589668572) (lf 140752589668572)) (node (lf 3211553) (lf 1153042459476590672) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1204363) (lf 3211631) (lf 1204363) (lf 1204363)) (node (lf 101716168319113) (lf 1144019868133081152) (lf 101716168319113) (lf 101716168319113)) (node (lf 8486466154191170060422) (lf 84671522357256) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 69826438291503) (lf 129754989428796) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1155085) (lf 1143997877564981272) (lf 1155085) (lf 1155085)) (node (lf 1071961176731410598) (lf 7379562412976084877352) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14295916741) (lf 9445732839631948070920) (lf 14295916741) (lf 14295916741)) (node (lf 2089207) (lf 1153006175592775706) (lf 2089207) (lf 2089207))) (node (node (lf 10404224882845128286226) (lf 963865987097739310) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 9076653869361316282518) (lf 639588120886624268) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1567303803656110108) (lf 8117450174931155845132) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 8658083905) (lf 8781713125362212110384) (lf 8658083905) (lf 8658083905))) (node (node (lf 6510092313) (lf 1144039659006836836) (lf 6510092313) (lf 6510092313)) (node (lf 8523341883) (lf 882808893070671932) (lf 8523341883) (lf 8523341883)) (node (lf 125909316706469) (lf 8117414147233648443406) (lf 125909316706469) (lf 125909316706469)) (lf 3440943))) (node (node (node (lf 13221568645) (lf 3408255) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 6346436651858344083484) (lf 1417261) (lf 1417261)) (node (lf 13490495625) (lf 693629114774667272) (lf 13490495625) (lf 13490495625)) (node (lf 909393) (lf 14764703824) (lf 909393) (lf 909393))) (node (node (lf 1216014783430647814) (lf 1008913529384468508) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 106114751783081) (lf 7379562415175108132908) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430036119) (lf 9445372553860781031436) (lf 14430036119) (lf 14430036119)) (node (lf 17114816731) (lf 8117414159328276348964) (lf 17114816731) (lf 17114816731))) (node (node (lf 1946378253) (lf 900822189384204346) (lf 1946378253) (lf 1946378253)) (node (lf 12416524441) (lf 1112518859728715788) (lf 12416524441) (lf 12416524441)) (node (lf 105785658228184424664121374) (lf 8191345237617185357836) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195139) (lf 990899676335702084) (lf 3195139) (lf 3195139))) (node (node (lf 88253503491431971867082756) (lf 954848892573876252) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362575921) (lf 1112510067527876678) (lf 4362575921) (lf 4362575921)) (node (lf 131407143526567) (lf 9445624756539425865742) (lf 131407143526567) (lf 131407143526567)) (lf 3440961))) (node (node (node (lf 13355786375) (lf 107214464483380) (lf 13355786375) (lf 13355786375)) (node (lf 59926403915789) (lf 8264952078723155656732) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695823) (lf 7305703361494888349704) (lf 1695823) (lf 1695823)) (node (lf 2023669) (lf 6936714446720102334490) (lf 2023669) (lf 2023669))) (node (node (lf 79724123619464) (lf 900806796221415454) (lf 79724123619464) (lf 79724123619464)) (node (lf 417811) (lf 8412724213885960978504) (lf 417811) (lf 417811)) (node (lf 15101141145) (lf 7231817308207136849932) (lf 15101141145) (lf 15101141145)) (node (lf 16443613405) (lf 999889283538616356) (lf 16443613405) (lf 16443613405))) (node (node (lf 120958896808090) (lf 1035935129564659776) (lf 120958896808090) (lf 120958896808090)) (node (lf 1548349) (lf 16577331248) (lf 1548349) (lf 1548349)) (node (lf 9371950412022486253726) (lf 9530114062) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3293453) (lf 1062958370958999622) (lf 3293453) (lf 3293453))) (node (node (lf 6641602578041397330052) (lf 783718703803252776) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 565315) (lf 1112519964609069148) (lf 565315) (lf 565315)) (node (lf 991333) (lf 107762474844186) (lf 991333) (lf 991333)) (lf 3244363)))) (node (node (node (node (lf 548883) (lf 3211615) (lf 548883) (lf 548883)) (node (lf 3288670245) (lf 1144009972528431150) (lf 3288670245) (lf 3288670245)) (node (lf 98531217821735768226848834) (lf 5682236760618164142088) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040943843) (lf 108863462883376) (lf 16040943843) (lf 16040943843))) (node (node (lf 110511187435657) (lf 810731505138958360) (lf 110511187435657) (lf 110511187435657)) (node (lf 61026184060943) (lf 8264925058224903012382) (lf 61026184060943) (lf 61026184060943)) (node (lf 14430150867) (lf 8707754990291166740488) (lf 14430150867) (lf 14430150867)) (node (lf 16712114357) (lf 8117450182627737239578) (lf 16712114357) (lf 16712114357))) (node (node (lf 14429642899) (lf 1144006673658003496) (lf 14429642899) (lf 14429642899)) (node (lf 1515687) (lf 98415418146824) (lf 1515687) (lf 1515687)) (node (lf 16846135515) (lf 8117360102938608271372) (lf 16846135515) (lf 16846135515)) (node (lf 140204578824415) (lf 891809488611885104) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 999903581552459918) (lf 1035945571368353878) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953559221) (lf 882803943590625306) (lf 12953559221) (lf 12953559221)) (node (lf 15772475619) (lf 8191093037137563779086) (lf 15772475619) (lf 15772475619)) (node (lf 3195173) (lf 1071986461069115472) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597587) (lf 3391859) (lf 1597587) (lf 1597587)) (node (lf 828755251310133384) (lf 1117002668415320136) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 4899528773) (lf 107761266884616) (lf 4899528773) (lf 4899528773)) (node (lf 140203773452495) (lf 13153992772) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1206988891270258692) (lf 774704907143184412) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1071961176664227982) (lf 8486403086197690269736) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443416773) (lf 78074720927756) (lf 16443416773) (lf 16443416773)) (node (lf 13872528070710259515448) (lf 8707863086577828479002) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10404369013426501148690) (lf 864790093830291508) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 3825639449) (lf 1112479277309526028) (lf 3825639449) (lf 3825639449)) (node (lf 14832853149) (lf 9445615748240659480588) (lf 14832853149) (lf 14832853149)) (node (lf 70926620958785) (lf 8707755018878469062716) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 1297089473536032792) (lf 1144050654123114616) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 12953575583) (lf 891820490371940420) (lf 12953575583) (lf 12953575583)) (node (lf 134705543946405) (lf 7305793436785970806798) (lf 134705543946405) (lf 134705543946405)) (lf 3391797))) (node (node (node (lf 882795696314450053) (lf 107212585435160) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 7315267629) (lf 8412471988117571960860) (lf 7315267629) (lf 7315267629)) (node (lf 876635) (lf 9445426594857286320136) (lf 876635) (lf 876635)) (node (lf 7449747505) (lf 17180917840) (lf 7449747505) (lf 7449747505))) (node (node (lf 96216999387271) (lf 1144000076588236828) (lf 96216999387271) (lf 96216999387271)) (node (lf 97318390276241) (lf 8265105209906579554348) (lf 97318390276241) (lf 97318390276241)) (node (lf 14430150809) (lf 103363488743436) (lf 14430150809) (lf 14430150809)) (node (lf 17249034477) (lf 8117450188125295378468) (lf 17249034477) (lf 17249034477))) (node (node (lf 51129237069837) (lf 1008913531397734458) (lf 51129237069837) (lf 51129237069837)) (node (lf 1531963) (lf 1153057303689166860) (lf 1531963) (lf 1531963)) (node (lf 123710025195679) (lf 8707863078881247084556) (lf 123710025195679) (lf 123710025195679)) (node (lf 3416479) (lf 1153029265336959044) (lf 3416479) (lf 3416479))) (node (node (lf 88255274414894044026257412) (lf 1035913685866692636) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 96718788228421268288241712) (lf 1153030368271532102) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1108016365720846502) (lf 8191345238716696985614) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3178821))) (node (node (node (lf 13355901063) (lf 109960827592776) (lf 13355901063) (lf 13355901063)) (node (lf 130304007577765) (lf 7379562406379015110684) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465167) (lf 8707655911099364409352) (lf 5436465167) (lf 5436465167)) (node (lf 2007219) (lf 8117306067439661121562) (lf 2007219) (lf 2007219))) (node (node (lf 96766755176584) (lf 1008893187278503966) (lf 96766755176584) (lf 96766755176584)) (node (lf 1466515) (lf 9150611991234194735176) (lf 1466515) (lf 1466515)) (node (lf 1008923978503880856) (lf 8191048000041778364428) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 1153058959936815324) (lf 8191345250811324891172) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 1302559) (lf 1144021520621748288) (lf 1302559) (lf 1302559)) (node (lf 33539064504365) (lf 13289021510) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510338141) (lf 130851414065166) (lf 6510338141) (lf 6510338141)) (node (lf 3244303) (lf 8707854103567829532742) (lf 3244303) (lf 3244303))) (node (node (lf 8412526040113556504708) (lf 900812294115098664) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630403) (lf 1112519965682810988) (lf 1630403) (lf 1630403)) (node (lf 8120999977) (lf 122056126218266) (lf 8120999977) (lf 8120999977)) (lf 3211601)))) (node (node (node (node (lf 1138821) (lf 3309923) (lf 1138821) (lf 1138821)) (node (lf 3288670217) (lf 1008905282241953844) (lf 3288670217) (lf 3288670217)) (node (lf 98531217821735768159698950) (lf 7231763262812585050120) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1639370194860933164) (lf 129754184122416) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 7379382255801213173892) (lf 878307490654584856) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318524477583) (lf 6641602578033813061672) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430134419) (lf 999873890375827464) (lf 14430134419) (lf 14430134419)) (node (lf 16443547861) (lf 891797393983979546) (lf 16443547861) (lf 16443547861))) (node (node (lf 1253401) (lf 900827139401121836) (lf 1253401) (lf 1253401)) (node (lf 1466535) (lf 999897532694511624) (lf 1466535) (lf 1466535)) (node (lf 14967070875) (lf 7231970430594467725324) (lf 14967070875) (lf 14967070875)) (node (lf 9445881521099734106302) (lf 8781541988576371720240) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 4362330141) (lf 1117015865977405536) (lf 4362330141) (lf 4362330141)) (node (lf 103915996946589) (lf 1112497970618089508) (lf 103915996946589) (lf 103915996946589)) (node (lf 1876069) (lf 7231916388498450808846) (lf 1876069) (lf 1876069)) (node (lf 3227943) (lf 8781650099156684619868) (lf 3227943) (lf 3227943)))) (node (node (node (lf 872488965) (lf 3424633) (lf 872488965) (lf 872488965)) (node (lf 7181033517) (lf 1035951069262037088) (lf 7181033517) (lf 7181033517)) (node (lf 4899528713) (lf 122054918258696) (lf 4899528713) (lf 4899528713)) (node (lf 1076488969238724782) (lf 130855037943876) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 6346382602072256233604) (lf 878300893853155356) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4362477615) (lf 9150611973642008690728) (lf 4362477615) (lf 4362477615)) (node (lf 12618104422856248672326) (lf 6936615359831718608908) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2056315) (lf 7305703376888051138596) (lf 2056315) (lf 2056315))) (node (node (lf 120407194820755) (lf 963869285632622644) (lf 120407194820755) (lf 120407194820755)) (node (lf 8120639513) (lf 891811141905858572) (lf 8120639513) (lf 8120639513)) (node (lf 1008927827197329564) (lf 8707754992490189996044) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 17249067201) (lf 8781641074365243818044) (lf 17249067201) (lf 17249067201))) (node (node (lf 15235063971) (lf 711654512695427100) (lf 15235063971) (lf 15235063971)) (node (lf 17114325179) (lf 999906881429028932) (lf 17114325179) (lf 17114325179)) (node (lf 1099004218327990436) (lf 8707745986390446866446) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3424567))) (node (node (node (lf 2617319431) (lf 107212988088350) (lf 2617319431) (lf 2617319431)) (node (lf 4094009357) (lf 6862963500321660567580) (lf 4094009357) (lf 4094009357)) (node (lf 1925327) (lf 7305649318299359805448) (lf 1925327) (lf 1925327)) (node (lf 7315529777) (lf 140752253354076) (lf 7315529777) (lf 7315529777))) (node (node (lf 7600842263877932630150) (lf 878296495940796446) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 864788446912544936) (lf 7084387492795500675124) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16711868617) (lf 120955675049996) (lf 16711868617) (lf 16711868617)) (node (lf 16846266557) (lf 9445615761434799013924) (lf 16846266557) (lf 16846266557))) (node (node (lf 6241624093) (lf 900825487919087680) (lf 6241624093) (lf 6241624093)) (node (lf 94905178124558541550665754) (lf 990890333842407438) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202699612375) (lf 9445795892225754628108) (lf 140202699612375) (lf 140202699612375)) (node (lf 3211529) (lf 9445723865418042146884) (lf 3211529) (lf 3211529))) (node (node (lf 125905424130211) (lf 774706006990356510) (lf 125905424130211) (lf 125905424130211)) (node (lf 141300197728433) (lf 120954265763920) (lf 141300197728433) (lf 141300197728433)) (node (lf 843877) (lf 8707863079980758712334) (lf 843877) (lf 843877)) (lf 3293509))) (node (node (node (lf 40134926082057) (lf 123154967126112) (lf 40134926082057) (lf 40134926082057)) (node (lf 103915460010125) (lf 8486403079600620503068) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449862223) (lf 8117414143935113560072) (lf 7449862223) (lf 7449862223)) (node (lf 2056419) (lf 7231916395095520575514) (lf 2056419) (lf 2056419))) (node (node (lf 10403111059) (lf 1144001176099864606) (lf 10403111059) (lf 10403111059)) (node (lf 11363716799950966136882) (lf 806221308240166920) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1117015867118911640) (lf 6936714439023520940044) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 1126034063100707004) (lf 8707863092075386617892) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 4228112399) (lf 1026930675532202056) (lf 4228112399) (lf 4228112399)) (node (lf 35738221977629) (lf 2023504) (lf 35738221977629) (lf 35738221977629)) (node (lf 70925010313297) (lf 6936669404126758780942) (lf 70925010313297) (lf 70925010313297)) (node (lf 3408153) (lf 8781650087062056714310) (lf 3408153) (lf 3408153))) (node (node (lf 6912598055) (lf 1116985076229275688) (lf 6912598055) (lf 6912598055)) (node (lf 55531042054213) (lf 6051162634893771505672) (lf 55531042054213) (lf 55531042054213)) (node (lf 598057) (lf 96768029491236) (lf 598057) (lf 598057)) (lf 3342673)))) (node (node (node (node (lf 1138823) (lf 3244397) (lf 1138823) (lf 1138823)) (node (lf 92919941079177) (lf 900825488254632000) (lf 92919941079177) (lf 92919941079177)) (node (lf 127008023109831) (lf 8190993954647226564616) (lf 127008023109831) (lf 127008023109831)) (node (lf 1957999) (lf 108864268189756) (lf 1957999) (lf 1957999))) (node (node (lf 7379454317793767399556) (lf 1008889888743620632) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 131403519221903) (lf 8264916056523206393896) (lf 131403519221903) (lf 131403519221903)) (node (lf 51132995625029) (lf 8707854069482969071624) (lf 51132995625029) (lf 51132995625029)) (node (lf 1040503) (lf 990876586591518746) (lf 1040503) (lf 1040503))) (node (node (lf 10268893321) (lf 1116999921515298860) (lf 10268893321) (lf 10268893321)) (node (lf 2023615) (lf 1153019920025387016) (lf 2023615) (lf 2023615)) (node (lf 1810525) (lf 8781496932788888633356) (lf 1810525) (lf 1810525)) (node (lf 8658083961) (lf 8191345257408394657840) (lf 8658083961) (lf 8658083961))) (node (node (lf 6510092319) (lf 1035953267949748324) (lf 6510092319) (lf 6510092319)) (node (lf 7084401006900703232156) (lf 1112497971423395888) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 6778560549) (lf 8191147080333092323342) (lf 6778560549) (lf 6778560549)) (node (lf 3260715) (lf 9445804943405474496604) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630618117) (lf 3219847) (lf 4630618117) (lf 4630618117)) (node (lf 1342130966160048162) (lf 1144050654458658936) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 5436416009) (lf 6051225685288554807304) (lf 5436416009) (lf 5436416009)) (node (lf 909421) (lf 122059079008326) (lf 909421) (lf 909421))) (node (node (lf 774704907278172292) (lf 878307490923020316) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11215908654132681343016) (lf 7084360466799689891884) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14430134471) (lf 8117206980551277395980) (lf 14430134471) (lf 14430134471)) (node (lf 2056427) (lf 8707655926492527198244) (lf 2056427) (lf 2056427))) (node (node (lf 8043618172539944263818) (lf 1026927929504596020) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16711622837) (lf 990890333708189708) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701855) (lf 999876089399083020) (lf 69825498701855) (lf 69825498701855)) (node (lf 17249018049) (lf 8191246189211708604484) (lf 17249018049) (lf 17249018049))) (node (node (lf 29140078370853) (lf 810733704497758236) (lf 29140078370853) (lf 29140078370853)) (node (lf 9371810785588751483038) (lf 1112519962998456388) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 6913024071) (lf 8117459183229922230286) (lf 6913024071) (lf 6913024071)) (lf 3277117))) (node (node (node (lf 4764852231) (lf 107213927612460) (lf 4764852231) (lf 4764852231)) (node (lf 26941055082509) (lf 7084333436405832597532) (lf 26941055082509) (lf 26941055082509)) (node (lf 1925339) (lf 8707601867903835865096) (lf 1925339) (lf 1925339)) (node (lf 8657707057) (lf 130857722298476) (lf 8657707057) (lf 8657707057))) (node (node (lf 97316511015053) (lf 837756396606275614) (lf 97316511015053) (lf 97316511015053)) (node (lf 864788446778294416) (lf 8486403096093294919738) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 16711950549) (lf 140746884644876) (lf 16711950549) (lf 16711950549)) (node (lf 17248985277) (lf 8707755005684329529380) (lf 17248985277) (lf 17248985277))) (node (node (lf 121508719730843) (lf 963877535526600768) (lf 121508719730843) (lf 121508719730843)) (node (lf 1126004373065261234) (lf 1153057303823384590) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8265145767599913156766) (lf 96766553096206) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3178765) (lf 9445795923012080205892) (lf 3178765) (lf 3178765))) (node (node (lf 125906229469349) (lf 963857191340261406) (lf 125906229469349) (lf 125906229469349)) (node (lf 1153027620231151800) (lf 129754385449040) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 843849) (lf 9445804900524521013262) (lf 843849) (lf 843849)) (lf 3227975))) (node (node (node (lf 9740205152083657170950) (lf 126453502009446) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 846773498580074636) (lf 9150620974244193681436) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040714439) (lf 8117450172732132589576) (lf 16040714439) (lf 16040714439)) (node (lf 1859763) (lf 8191147086930162090010) (lf 1859763) (lf 1859763))) (node (node (lf 2080579607) (lf 900812293779554344) (lf 2080579607) (lf 2080579607)) (node (lf 846777897163571364) (lf 806229004821676040) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 8255152219) (lf 8117306059743079727116) (lf 8255152219) (lf 8255152219)) (node (lf 115457138711704186634747966) (lf 9445795905419894161444) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 87421577519247) (lf 1117002671837872200) (lf 87421577519247) (lf 87421577519247)) (node (lf 11658617006051033448476) (lf 16577708126) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 15101321437) (lf 8707556835206096961550) (lf 15101321437) (lf 15101321437)) (node (lf 3277083) (lf 9445804931310846591046) (lf 3277083) (lf 3277083))) (node (node (lf 15503515811) (lf 864785696119324716) (lf 15503515811) (lf 15503515811)) (node (lf 11953940565910645915652) (lf 7305541231908302716936) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449976939) (lf 11006509092) (lf 7449976939) (lf 7449976939)) (lf 3424599))))))
set_option maxRecDepth 524288 in
private def p35914 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc3c35a42f98d4a1a3c19f86b485571a94416890b00ee12d4352846108b20294051830b061a0c441a2834b05f213942718329065a256c44a868902021ddc4a182ab0e9e25b2155c6a3074e0aaa3bbc0a511e50cb625a8311061a0c2c351832d0202069c4c386890f5e1ddc361894c8eef1a2435187768f5f02941b2894d0eef0e841554753a04e1dd2196c46108b202940518752865301dc25a846105f2138c272834b068a0c44186890b065a1a9422c80a501461ecc1948753913e1ca4453874f8d7a40e438c4329861a0cb4194810105c21a8c052848d0d1204743ba87770ea61d3c3fd87af0ff23efc17b84a306ce0da42b6901b12991ece351895b12c222542468689020204743ba87770ea61d3c3fd87f91f7e15b425147ad834e264a17cc34b068a242c17c84df0f5a17dc3d9489b8b1617423d9c957034e25ca3d6c7ad11290be603b801f002e0d2c04d890b05f21eca447c8410f5d1ece05180a1207d0be600b802b080a0be23ccc6c90e310ca6188830d014a028c0cd818911d50be625a8459003e00ac211904d208621ba155c32d05c208541058fd705f107d63a987b3061101de352890b08b200ac00f80170d161ad41a5807709be134c2728405113a108c4b8809b209901de352868b0d6a0d2c1a2807709ae0aaa03bc6a50d161ad40fa834b068a242c00f8017013601dc266895d0e62262a07fc8390f3101de35286b506960c4418680a5014600ac00b84ef080a223c44f897301fe01dc617832911dd223e35286b5069613bc00b802b080a1a9435a834b068a0c4418680a501461cc444a895701fe01dc44788e286530ca40c9488f832630bc194c4c3209507d61a2834b03ea133426f82ab92ba22740d3898a83eb0aac1a5834503ea226c4c2895b09a6069c4c342ab867e0d2c1a2888f125e24dc26981a7127107d600b834b068a242c00f81f5128e0aac26b84d301362bf403b89570e6225ca155c311061a0294051895d0336062447641f5868a0c3c186890b014607d4155895d12960ca40f98927055e18c439389908557242c1a284d7055617dc4ab42ab802e007c1a584d70136134c48581f5128e0c44187830d0d4a116405280a300560aac33b85d11032064c0d38973207a23ba0fac1f506960c4418680a5014626040c988a28557134c4a382ab034e1c9c4cc42ab861a0c2c00b801f0696135c04d84d3067e1ac4352890b00521c6425e86810b1607b439882aa928f0d2c1a28895113a134c3d6c731113d07d60fa87ad0652251c4a5c30d061602944a588f38d860d92451c01f002e228c4c788f309ae026c4bc903d80ee40f24c0c017069600ac00f89811146263c26b84c3013610144bc904d80ee30bc825c42f186126060fa87ad0652251c188830d0616118422c80a50146252c1b286c90312159a4a3c30d0616029426b84d30bca25cc4a3872906ca1b244c047ad868a257426b85e512ad0ca634482e106520e841b483090f661d4c3d682f69217242c00f80172096240c27484e510b2026c821504b8d4a1cc447e8345105b1a2c35a482b905a20aa820c3b10d7a410438c5049872a05a2823c67b064d411635e8680a087028c05080e6a083118422c80a5014600ac014801f002e157c8038188a07f039c426503d814a028c6068c3702f6309a155c0170056101c44f8987132624e44b983f703860aaa81dc42d161540e60c4855ea06f1af437782730de540d64b48731132940ce0aa8cc8a063051c0a58cd6a05f0bac35386c90d010c061748300860b0ba4182502d84a60954689502b9d7e096c67a5029814602840755027908a1fea812c6bd0e2d0aae03b8c5485530aa418d82aaa04706d410346f98a2204f217fc2e905fd1bd637c86690de9408617586c306c5407e34886f7203b19dc2d9501b85d60d722ddc6930ded16d635481ff0b22173a1f2c5b50cd616ea1f0c3e5061a0f8239dc73b07621c6280cc3d907a60c9a40cc4c308451d363a68818a02f028413d80490175405640f87d390621f4a809c31b07b9404602584068f4f0a5418487a710721eda212c3ef0849403e050804b017540364d789950e5225a2805c26d01754026177810d1f7108ce0fe85d2845b08b41878232a00f041c082855f08c200ca802c0a301ad400e101858b0b9d400605180d501ae026404b811307720d1c7dc4fe5886e3f927ffc83d0f353ff61f3859b00760ff23a5c0ab0ec61d2c3e983fc9ff70ce41ef4ff98eca3fde41488089feb0f9c2d083fc9fe7167410a81ca9fe300e410a807a8f431d343d04fef8c1211927f6c7d70f27204c3c94feb8a261a023cec83f0f393fa63b5878c9f8b3f143ce4fe78a2e11927e1c03d1f8602aa7f2c05900f53f8e302828d047d3f86020820f0b3e072a7efc34704553f761a183e29fb712e433287fd105f210441747db907a1f6a7ecc78f107e1d5a7ebc3090f5a21143d94fd5844a02627e9c79b107a1d7a7e8c05f018d3ef61de86bd1f793f3e0638fcd889a08fa7e5c75f0ed720f43b54fc9907a1de27e3c77b1f8b20fc3b64fc383963f063b1879190621e427dfc48d09713ef635385550e6a1c627ddc4830c753ee635481fd064d3ede1db86c906c13ed624380da9f67075c0f080329f63175c2f58ab89f5f07f42e74fad8992042c27b4fab816605b27d4c06f08513e9e1958369079d07760e981dd0065) (ReplayFast.packedGroup 6 0x20c43ac46278dde40a4313886110fe189c39b84e1128521fe37790290c4e1d04430c93710a9213646a823511b91bbe814896d109a1bbc0cc89710afe21da426c96d0c4e213427083950e6e0f82426c9390c4d1bbe81488508c4f226c377845911ea118c31c884d014a028c44d818b08c21bbc22c88a50aba130c089818906361aac2e98626909b40a44354627a0520294051889b031611843778459114a157426188f51316221c430887f109a189c26c88fd1e2e21bc2178f0c9317069c43b481d907e20722f2c71d0bc9229605280a31136062c2c188a49137226c452c5e51c35226e377846108b2226c2b189429137029405080a301d6250c44d858102c91bbe45287350dde386a452c0a1014603ac4524987814a028c1d7811303112296452886a89c3118405284590146158c2ae84c509c1250e05280a30316250a4c2c4d50acd25c605280a112e2338c4c0c1551cf90d5e171835692e70c441868188926f0294051893692e3051c0a58d0e90872114421494392da0284051894292db0294051896d1cfe05c46cf496d814a028c0b981791ae925a6283817b0251255e3b687d1907e1f4247ac0a5014623d24a1c0eb10a924de1d783e306220622497c75f0151249e7e4875e921702a41fd88f78ed21f0c3ec48f587720a94190818891df1f7c418876e91cf203441e87ec91c7096c467c47500be02b4453cfcb01892296052802b0052005c00f8459014622940c5855b077a06248038877034e2132452c855033e21da3d8c8390f611eee42287ba91470ee4152489b90a2239c42a4895856621823fdc1fd0ba11cee1d689808bcb01dc37783410ff624e444a86a70d7a0ec439d857f07c60b4c2f28850912b01dc37787fb129624e444a80a50146226c2bf818b11461c7c4a188f691470294051818b128623d244dc9390bca2256466871f119d1ece18e81228ea333440a38de68ddf1d443fd8077129625a438f896d0dde1a442f389648ddf3ef447186bd0d4e1bbc18683470e321ecc44a46ef929625a437785f312ad1bbe27388950dde1ece2bf89368ddf1374015802708c2134424d84e70d7a1a9c2318719114e0c5418d86810b161bbc29988ee8ea31fec03b872d11461a9c35e892f1136139c45287b30e320ef43a847b3814a02842bf87b28ddf1af437989270ddd226e353892f121607f444d49278c3a09e481b822a9137242c4be86a708b200ac00f892711ea226c21184d50336229244dc89b0bd2268a485c97d0bbe26a2453c6bd0d4e118c22c890a91471c9c3968077129626ba3fdc0770ff6252c19647fb80ee0d043fd8691113a228c1ca8973130a229c4b849858d22118c22c80a30056007c35386bd07621c6481289810c6e07f42c5889b103211042d886ed0bc926060fd82c7054925ce462872b11991fee45180770726005c1c7802903de0d044b9822b05a61fec416c6a510591fee3fd888292e7118c22c831b064607ec0fe8637204a229c4168971935e1c944ca49618986157a4aec4a50d01256e25984ec929b07145b148a380ee228c4a5c6a5125f0d24416490b8e32251c481c3bb0c6d0cb61969034914701dc48189950e4a228c4d7490380ee229c396872b12c20d041d883de91570c6c1868230914f1cac45348a3a06a0d041d883dd05a6220a35ac6a506921ad244ec6a50d691fee3958876831f24bc3fd407780ee1cac45588a300ee240c0c788a7113a13642fc8972831f01dc455818e860b1a5418248fd8056005c26784d9080922ae05280a1115614cc0b248d3876e242a17bc2e105ed22ae45184e700ee234c47e88aa91a7228c27388d300ed251e35386bd0e29239e0cb886a91a7029405185e50afe062c4a188d30bf2239a4a1c0a50142250c66c81471bdd250e05280a302f205cc6ad47f990821fe2487c72d1179228e03b88a30e3e17d448749398a6624e24a0c2e9071e0ce434a830292730294050904891fb17e446048f38d52226a477c0a50146062c45e8895032a238a451c8a300ee1a9c35e88ef0afe14cc493873b12721cb445e8195112923be03b80a501421cb447788fd128205a44794941872a23ca49bc0a50142059449b49398e5a238a49bc195117924ce073816510a124be4228832924f029405185550315242e05282eb0d920d92479c5e5115523be2fa8076906f20e441b48a380ee1cac45148ed8c620aba475c6910de5229e38f8998914717d4481430785d20c1a3e5c2e906720c0a3d7c1471bc90cb6395818f8e5a258203bc0770f96063c1968533132a229405280a102c60e543d7432d80ee1f2c0c780a5014614cc4ca832d072a25a4806819f11ea041c44fc3bd03110cb60c780a50142058a0c7c077119a1f2c48580a50146063c255832d132a068c0cc81a5114a23d44b4810709c30ebc0c4432d88b200ac00f801709c2137426588a5013625f4211904c831f233423080a5014614dc2bf818b11ea065445284e70659062e0c5831d031d227635390408f9701dc05280a10f6705942f288cc8f5f069c4b447778d2a1bca3a8c19b11e91d3e3a887ca8bcb1d3c05280a10bc91d3e05280a1206240ca2f2d0311bd90cb62fb897c86530ce434d82ab85d20c0a03bc2ab00ee242c19482f912721a9434586b5068a1cc4497432985f212d422c802b003e139421189330bca250419485f112790ca6352868d1136)) (q (ReplayFast.packedGroup 6 0x12413680b6a1a7124c07e50d18886019c04b50cf88824042866c7090ab90d863668360822304340888032a1971dac06250c98efe1dc406250c781963f1411f50c580964232861c1b1047d3f9e2418fe6a1830a2406350bf8d2e16ca85ec49d081542ee0338032a173130c21050b78c061e5a85ad09507f91e8e3d1823ea167019404a47a38f461faa858c04b017142be2f485eb00f542b6149823ea15713ec3f550a9836a00ca853c5010255429622785248b4f169c2d78680a1471a342c585b2a13f3f24280909f02510c261848848a1433f24280812d213f003c3a3509d8b820bd284dc045044a0252836c037015141ae02980c4a0930a7c06c504388fe108a81cc0530526031a805c053018d4006240806d01b53efe36483b706bd3eb60bd89691f4f001c0624afd844208a41934845890201b406a4841818e002411f483f8ed620f61458fd090730a2c063483180c2400240cc6ab1f59205e243906a90270924816470388fa2062380c0a120150fee1f383fa87ff0f9c1ff43f987ce0fe21fec3e707f912de35184b689731a8c25c46af8d463efa34ec69d0d5d12ee35184ba8d3f1a7c38046ff8d3e1c0a20bc69f0dfd10561f48416881f0fa4207441387d2105217ac3e908250b8617082f488230fa4208480d87423e9a3f4c2eb20711f963f290488fcf121483647e588d2410a3e1c48315f90c2641c83088f471f0c3d147958f861e523c1c7c30f051dce3e187728f2f20fc3cb4013907e004a3c7c83f0f1d1ef642087bc8f4b21143d24589902616223e0c8130f8107e641881f88e9320c43a447df90621f7a3a3c83d0e8d1d1641e87448fc720f44064589902e1622228c7e908a11ede3f384508f2f1f9422847478fc61142184c7b7061107e63cb81f880271d1c00947498e92004a3a2c7450025426605280a303153f4623a8fd0a127011c20347fb8d521fea812c6a720491be605286f8a0071aa480142338d5208ca09fc0a5027d04ee052813a828302940a04143814a050a7fec43d1ff910a61f7842888430fbc21040d38146034a7dac0a31f69036e05180da9f530fbc7d447158d4e1c521b2c2eb06c90d8e17583628e371a9c38d47178d4e1c5a09ec0a50279126e1f8849a817b028405e40bf814202fa05bc0a1016d10161f6840481fb0bbc07e45d18d5217422eac6a90ba9173635485cc9f5f1aa47d745cf8d52173a2e9c6a90ba5109e1f7842688470fbc211459587e61652201c3ed0805102e1f6840a88130fb4204440787da101a0ddc2ed0375036605180d881ab028c06a40bb814202ea05cc0a10171132635584c893230fb484940d7890e035a33ac675132101de38e8076a0230fb48084829893a14da408c8291021425e2228096a12b1f443ab5093809a12c42d7840aa12311fc232507f8a1e41fa3a5c3e70e95258623e8960a0470a5c811508f852e0c9a846c3ed0956102a845c48721130a7c31b5087808e0fb4255844708091d2e12d874a80cb018c032508584b602aa032c065064d1d863f7883f0ec225c23aec7c30eb9027e3f790770151027604e8015013d420e34886f0905f0fb4255804d08091ed602c898a8f3f160c3a146658612199441787b483e3112c3cf41e983e2006c0f440d7814601ac15080d6a10305fc193507f8a1a1a0283ec02f01f6413a824d04908e211cc7c5505982d226ea404c15320b11e063d087808f9b28142fa89e48f730c243e687b88ef720fc3bd475b8eb62022836c0a30a2e060c8364ce5a0fa33940a58d1aa0fb051c0aa8e84a0f7085c03f50798eae41de41f8760a0eb0fc4232507387da01342035071806e418a7dbc2eb1f6d41be40488290fa941b609e802101a9415636387188ef300dc3bc479ba0aa1e6a835c70b054618e21b0c2eb076a0d82676c1530292055c6765069944e28843908a24a0cf15ec2925065891e1a02831c2171fc9418608383b90311417e0a481571d3d41761a88ea6a0b7054c0ab8d3ca0b305246755057829237aa3adc8290eb51d2e01f859b0e95020640287ee80ff0204000807ea0ab20f43e747ff90721ffa1afc2eb06bd414e03080dd20094036384900ca0a3018402180dd01311e2e3e1878a92db20fc3bd896ca09f1194826c6110c1e1a02803c3c703591e7e80383510f3e1dfc095504b87da011c2238406a093410c7b484771ec9410e236846b1eed41060c18162a07f00bc232503d8e1218e281cc6c306bd40de232903587e61a02819c56d0a49401e2269006a0633ffc40d47bf90521efa3b4c7c30ed140a625585368f1320a43c44805907e2012806c5830ac5401e1a882409faf142c2b14d7580c203ba57ec50b0e1216042b149af8142018406e80d4935300dc05549998d561a9c2b349958d561a9c2ae4991862e19fc2e7477981521d7c3b0883d107e1de43ab8129000e01ea4c7c57d1f31262e01b807a92e3096c056477f90521dfa4b6c3510255250e261855c92731b4c36f8680926f019c221842492170a9431e48fd85de0bb401947ab90261eaa47ac03f1215208e0138019017d159640988228ac3159422a856091bb115c22f855e8f331a9c1db87988e331a9c38c48d9869208c2181c2e9067a0c0a1aec2eb06b923560d88fc28fd71fac22848a58fa21fba44dc03f110f02ac43fc48b10c31da43e187f686bb0ed41ae484d909a23623acc07b0ddf) (q (ReplayFast.packedGroup 6 0x403c7138f3301be382a799c04b048e02fc710846907da3ccc0ae8de51ac2485e0b880c49e673cdc6d381670c1245ec7f38f32904b15e424547958f2a209290ac75d0fed347e2008e0b1bf23884329844900962da45b5922d1c4d158638485609a3b485417a4401889210ac7109217006a0134200923317f633dc0d88d191a3a085402c8469245245aa68ecd1900b2091c12a8d1d21e2347c84e87e10eba45aa919cc2d24723b141299232a473455491bc2531bf14886234922091ab094c46a5235842a48c61298fc2a42f485c224842b199e38849188c2d2467455470f523184a62da45b58e0b1c4e48b46fc522f8fd2050a916c5ad04de102c915d0ed0c3948a63ab87550f1e1f6c0e585d705e9487e3b3875f0f261f6c17a85e10bae072a8aac469006e455490f52278fbe1fc289dc609053e121c06b913b0c39487e02c87570fba487a912c0810a51488e242855ea44301648c780a8a43f0bd490ec5e10f69486e43080aaa43314043cb52178ca6388290ac5db1fc91ea63b587a8a42711e40bc80c8a09f0fbc8274ff580821e6c7fa4fed836201042cf8fe11fda0ff2908c0210135483e28b8190a41b182431c520b807611d4218906b12ae0ff2904c1b10395480e10a9202a40f0ff43eb87d90f261d740e5800900f5481606f90d4a33b0a248ce5141a282150a901c0390b3a45ac7eccfd9039548062cb9010a3ff3fb40e543a5874a1e9a8fec20905b144f6239913ca3f71d7403d51f9a11e47de0c280d4a3eb162c34051dd8ef61e748ee8128a3e7145428991c2a3e3159c2688562a3df017c23a80c4a3db1f447fe51eb898e108a8f4c9af0772414a8f3c543096a108a827c47f209d479614780c8a3c7180c11f516f828245bc09e51e1888a20c28ecd1d907f520c62408067084a20c421151df80ce0fbc2228702a3bb003411f51db82ba02e28ecd06f21cd475e1478fd10ede1f7c84e51d585263f428e9c50b0986473c23291d18b1e10a28e7c4c30b9e10a28d0d1a10df11b2629b86930d7e1a02315c50b098615fc214862b0ab90ede36483b70e2d47362428183135d472e07191c984ea02ea0d5c3c10355461e0bc856f230d471e28d85192385471630790ea8d970fb405080df0306145c06a80d908ca008414d86cb0285470e2d185a90d01412606f9048a3831d543ed909ca37f439c8bd8773101546f60b8906aa37712ac2208404a37307fc2c881baa36f13e429151a5808e0fb484984050b4643b48d290ea823f048408f8326a06f142c2bf8537095a129436a9153206d46d634885b2a36711dc3a3508f81aa423c80251b189361a028d7c2a105460c9a8d6c06101c2426a8d5c57f0a6d46a60c28187064d423e1dc908ea34f011403080e11fa9439e2b790e6a34b146c23251a389f211928d0c18108ca0504365c6cb06bd467e3ab907720d946760b780daa3371d8c3e98ffc83b307640195199842a01fa8cbc1730a0e04a2840c4c7064d2006302823e8ffb121c06a47f980d201ac19347b98302420225cd15308c9128e24684b909461fe43fe44fd8f72200425c86af09fa148a864c50102e243240945195804607b28c9d04d1fcd464608d87b91001463e01b875f0ec61f6c377918d85ea17847f2518b9f8a03228b3c3ef22cd46260bc81a8a30f45ec0d491858f121dc28c1c76b22f54606022809701360894075517f8bee3f0a8bec071064d45ee23c8179018945e61da835ea2ef12f424d517580be11d40b8814722e703147e580a8a2e318247f3c0a51fcd45be1da87e8a2db16b488f516b842a3f928abc05300f13f3e8ab80a886ab0a2c0d88fce86a70d4c1aa8664a2d309ec02480bea2cf1824848516584be02aa8b1c47902f603228b0c25f22bf083c46a440f88e61704207515d807e097c8adc59f22b302ac8abc8f707f9455683b80aaa2a718343058680a25b00fc145912d1fa1454634d8300a29f13e4293514d83ce07ac2d582aaa2970bd414485bd0c6d452612990ad8c0a06c48565147849a18144d487690fd5451683f86810c1a11922f6c5ed14a5450e2cb83fca2831e5c407513f87da119289ec6050f2d437623990dca27723cc31b5139897e126a89bc43d224d446e23c911aa26b00b40f550738b5a41ca899c4750b820a4c898c2f511de3f42897c9a920f2262a896c76d20ee44ae12680aaa25300247e15127806e085487090951315448e2d585a52245449628c8680a0eb1b9c36a907f20ea1a02891d07f0a6e1b544ae512187661fa2838d11d20e1447e304826f0c39447683c89a8a23705ec062483f907e1d7a846c04d0b5a423288cc487135d445e203840508ca168c2d484910a2a1a0288ac42f2215434602390d0a227002417a51118db61a02420c7670ebe1e843b58840a21f110c2d69092a21b3f4c7f1510b8b3e0ff2884c29d0c71441e41e876d20ee02b2882c70521d5440e13a900ea2031d7c05750ff809a16b420550fda1d6100a87dc7430d7a1c6a87cc3b70d921c6a877d0ef07f943de2c585ce9f9b3f3480550f58e661bca81cc47b20714276239909ca1e7115c30e50f18c121872877c5970c3943b6306860b21d7129c2578680a1d3140409650e789f6148a872c769015143762cf842f21b9438e3ed87cea1c3167c21e83fca1bf07041fe50dd87fa17043e790db8fb60bd286cc4450131435e34986f2a1ab) (ReplayFast.packedGroup 6 0x12413b533b8d0241341f99266a47f14041a8933b001a48fa13bc277017d4d963688680a6c703bc9395361867a0bfa9afc16f264942e623e90b8a61f130c987535d80be42729adc29f01be49ca850c3510c0a42829acc501267502060408524a6af0a7c939535584a602ba9a9c05b02ea03129a8c68f0605432e8658078a50b0a7c942534f802a02da98fc037263d4d3601185b5084945ae01c916aa697019c21253498b1617329a3c8150ee603129a2c7670f4245229a1c7ef20ee47029a0c50102e204aa99fc03d2383094c0554fe580b210dc8e08fe4a67b1e84121533b86a20544096412982ba4bda061c171035a1e1c3c2877b0ed60324061844b000e04a299cc157200d4cde10f81b503cd4cd67fc80aca66716ac2d28680a4af11a492b4409808e1022998c17915794cbe243806d0b8a1092996c03b0fde1fb43f887d10fb61bbc68e83fca07f029428d835b207d4cae23a8410a6531824933905508c9452e02f876b0fb6452c06342fd83d607a40db82fd0d014c9e13e80bca64b14040a58128a647055c990c56f09f6149298fc153015d48fe7e48fff025608f40b7923ea63b00ec21d83faa55b00fc1fd51e789f61f8c3b5856f22f605e402891e688231f6c3b5805f0822031425a92aca24f10f40299126a637016417a4829828a20a21d2c3a51c994aa60aa90e58a4a4394405470387de11043814b8b924e02a25c4c06d0d5f0fbc38143a58d5e33741d286530cb2397c73182570dc638a2357c4691c8611bc6b7806d08d61abc2338b89200a2e1c5c584c30852080c80186530cba473c72f8e190cfa19ac13a9240971311bc6b780df0cba38621d2c3a5263630ea5c2d2a901590e962348e4308de35bc03683ef08d61abc226803701561d9c3b187a10dde1f4c381842b088238dc1fe8b851712197485785eb0012015402b807f023608fc1d28242a63711a4721846b23be1aba98cc6530c7e3932357ce4908da396a081c1030d5d4c5e198869ca2fb01bc8be525382ba494a98ac32104614c4e046834702454c467d6875ea61f142c23e855ca61b05347d6530b8096102a922d24500f1206640c84eca61301642188078a60f0b3c14253058b3e3f3a90dc48b048e486a981c7f309154c061d7818d06220f7a848c3ef21214bfe0a3928aa5fb1b9c97086591c954bee036848108454be61a183dea07f40fc0a052f7808602e297ac44108054bce21d848aa32b00548ca47b386861ecc1ef52f19ffe08f2977c2d107c145e60a0917902794bb63b187d321c3010487052eb805a07b2509c36b14254ba623a8410a5cf11bc24552e582f641aa971c263015d4b8637386dd1cc14b7e2ec8a2ca5bb14cc51452bd8d061a7256bcad71b0e166c6c84ad78b3e16746db4a5982c202fa52bc5a7009a102a1b9c37906f60dcc56b4a5594ae2afc52a836914b12afe52b836d06e22afa558d2bd156217745574abd80a6432c03d4a9382f60d445494a5794ae2af41bb8ac2820b04240828032a5b70ff496cc8a509154b5e21d803b00f14b5601f80aaa5a711bc06352d1887210fc58452bfa5624afc63e4fad9f921dac23c8faca59f1dfc3f947918f221df27e7c03f1f9d4b360878032a597171421452c9821a00ca963c05301854b1623780c8a587017c23a80caa58317147d452bf887a10dc79d52b1887210cc21f8c7a95cf2b9c2f58aaa955b4ac455652bd8bea17845784ab98bbe17cc2fb8ab8a577117c22a92b98d521a9c31952b780a601ea95ac06f08494ace22d8461063201cc47e4fc7a2c625a67e38968a56317cc2fb85e9156d4abe032809a955b2ab42f585f515dd2ab655885e71559229e02988a6a55b05bc2af52ab9f4e04a2954cff90a454a9e2638fb8a54b13ec2358796899b133421152a380be0bd2950c3b9054d4a7e28584c321994a4683b876b252202a294ec03f248d3f7e04b809903f63f7a8e5c04323954a6e0b082710179104602f8410a533011c2218830a52f41bc293529587f641bc2915293885a2092948c00101894a3e3018242a51b0164208528b807e02a2944c015004214440ae81410df202fc1da83890fd14a1e04b8099020e2bf2942c4872009414e2439052a507111404d84db08454a0617c81e6a4ff080c2e7527d8a2e04fa35fc6bf0d82119293dc3a9082d49e600a802303dd49de216848aa4eb1ae41ab527380da1204802527180ce108c26a8096a4df0e6c181526d8d2a0c0a935d26b15622abc2ec8aaca4d749ac2f785e315d949ae57885db15dd49a635e8718a06713ec81952678a1649962418464a4c700f4930c2670155497e00080a89f771c247dd525d84da02fa04fc155013e209292dc3bd0e351c060248700a4b323742ae83bd0e2d495e02c803b07ce1d5c3ee87ef00f2104424581190ae6068c05488f50ec6128c3e9868707f9495622f861ca4a7144429b525188be14da927c069203149362c090cca4974924430c8611049492601b924782aa02a2922d2150915490e1a785110281433624190cca197432c3aa5241a2a6187291fc28901b148f60b787c2a477183430584b109521a027e5cfcb207148e686587eca46715e40b8846f1a3e122a914c7730fed3cce28087470fd9347e3f6876b20d5100670f8c2d1c4211a422484010856016468f8039042a45ac3aa86ef0ed61f6c3f8909d0362194c4129229048e)))) (q (q (ReplayFast.packedGroup 6 0x4a4a8fec067250547ee01b9220a3af111493850dd808243728e7c47d239d18ae23e862a8d9712143654ab982964d02558cab91561455618b92b2a22b10dc8aa4589808244521f5c3eb0b110b8619882e0a343011499b519b88ea4a8a8c1c47f259545de23f92c0a153144c8bb5049890e412284ec485030e0eec06d5097871e4e4a830c04b080940d634a926e9fab18141214fd38e8a1d5403d4fc1855607a2764c42f21393a2645283fc9b5b1d9c302933c9b5313ec2a148e791ce151a3a4c7490edd348621c8d1f82aa4a2c83b87ef09c1240e481863299db01149c74ce58b163eba4d3c75f253920a69568829251523d61f388f49347038c380499f809602fa4c9c4432125263602c92d6931311a421a931a930f09f405d49778b3e25962178fce92a3017c8eb493d808a3f52494c11f0135246e0339096920b11f423248f18b3e27ca476c52b08c92326235856b091522862f5919e8c7711ac31d487b80a645ea425c1b10b3e48d2423c3f12069210e01d825b233602aa41bc019003a4682415c0df25091f2605591830ebd1f1e03687028f7b0a248fe47bb886a096c8aa47b18b8228b23d6c3e909f611c43a347a5a3061fb237fc52308d63fdc98146d3887e122a35cc47923cd1a7e023844308090d862378d1f104904e609c83608cc747fc1fe4661841a09240298039096e01ea31dc573091518d602584ab080914260bc84790ade13ec9a344e188de209225bc7550ed61d5c3ce8354879f47ec3ec43a789f646ca1ccc43321390e5e21b909c86af0184070928486530e2489042b388fa120c2e6423b8c76115c31a421b87de01c4854419399da339207fc0a501fe1c740c983672042254410d891b06d60dbc4b2893d0e7e08ec194926d134621244c488a1106e0a5619b92bc8437064c1b380ff0e3a086c4b2873f134608ec42488370bea24149bb9317127908ee052819306ce408428489508437064c1b380a5204225441b4893d24da22843d680a503260d9c810895106da4e64464419381fe1c74051821b12ca08ec0c989a711a61ccc4a889a305660cd43e388370d3a1a142fa85dd127a24144cf839903fa246c11a8929077623b20c9c0ff04761b4c10d8965014a064c4a8838b06ca23241da82948327086c4b283a301fe08ec38e80a501460acc35c87c50f76210c93a869f082e14e430f8357125205cc47883b9270a064a1abc6b901fe1c7410d8965074608ec15987c51086189420b423b8476086c4b282b1072e1f1442187c7106e02948108951074203fc38e93970dba16144c98357134e1ccc4d183350d3a1a142fa893d120a0cec155435781fe1c7434f85390a7e4264478421b81fe028c3a087371326269c1ab8951074e086c284898709c2211c47887bd0a7e49d40b88da8843703fc05080a307ae086a1abc0a507064082159c3a106ae264c1e781a5096e2324494839d0566246a1e7c0ff0e3a0e844068357127a264c1cd81a511910e5e052902112a203fc38e83a1079e0d5c19a833313460e5c450450981fe1c743a08737130e264c4d388f1074e4dfa25bc1a7033e228483088f0872f264c2758977091238821abc0ff06ae1c7405080a3079e0ac410d4357866a0ccc4d184e9114103fe2f280fe852b065c47840ff81fe08ee05080a3043703ac43d40ffa736246c07f826f10f60b3c9ce930681ff4e6c48d80ff043625949c8893d06ce4e6c48d93772739086e9cd821b123503fe9cd891b01fe259410dc2d110f503fe07f83a107464e5207fd39b1236028407f893d043623241cb8d211d9200f40d88fc08437086c07f893d2736246c0508399028e348210dc0ff2736246c05280a11d1239d46798273007a06c475981cf0f261d9c93040ff85624e6c48d832b079e1f1c3e287b10f7603fc9c3895106ae198c17b40ff81fe028466f40ff828e03fa0f9cfd323c503fe158832b079e1f2441587c50f4a210c3e387ff01fe4e6c48d80a310f60b3c1628905125207cc2fa89a3043608ec6d6829504e618fc6ee421b806e00f410d423b8526212c057875f0fb63eb437f89a711a625449c5823b0cc211bc2f085f70e8e4a8c4bb850909ae12dc4c6539d920a17d417c89a2a737091c231861d1cc2028412d8cdea7230da49c85399873a14cc9cbc0a5014205a4464836d19c94e564a888d3134d0b8634282e0a7270ce417f5391a70e2542830c0a50146418298bc685262d4e3e11281eaa71b14cc37a538b8c06096c05587670aca185a983c029002e4c1c13581eea60f0284014801703de4c1c0f6538988de229e453906ca70f02941c490208483210c20b412d9ffe3f24120823d089e0034096518b88f6462c8564fc181563f040e74987814a028c0c5846108b2261c3a087370ab94e1619082ae8d3f1ae434f519f806e014c8cf807aa70710dc99553818b2e3f3a9bfc6b90a7e1a7a9bec3af07bd3f363af876b0ece1e847e6537b867e0aaa487c33f0d1e0c023dfc47522950dfe0a68351015e0dfc3df8764919b243c46653798e3218ca9bbc33b03b60bfa9bac00b018d441e126910690ef21e443b8032a6e71a3435a5347a68e150a1a3c347064d0e461c883e0a6e30554056536f808a0bec11381e6a6db058413b536b82ba02fa7f1c1b11fc5459601e9164a6cb1b749b253698dd61a02293c2f70d12149a9b3c06d00654b9623c92e484ef) (ReplayFast.packedGroup 6 0x1d2ca5288a11871529e32c8e2aa94b1d2c6b654a38a162582a46c223043a0c9a797cf2f29353ce64dc85db139d3cbe2eb919b04ae1d2c797863b1e713e9e0b88fa726493cd60a981551e693b7e31d85d723363b7a450d48d11423f3a1c0c381028552860a98df8a93f11a493b523784ae48daa43c257290d527612b8e2aa937095c7105499a922392aa4bc14f1f594e769ce8c9d0ae2328a157c323055d490613986e9248152562be889aa92711b46ec543b8c0a50eaa48c03f28853b7e77b91df1dbd523e0b893249e73477c79c548d88de00fca30948925e54eb62bd93aca917094c77454898332068c865548784a6314aa42c56909151ef695b87bd2015520e4648d8e95672acc3938aa8a90305e48f7446388c64ceaa3fc32728e60b74a3ec3b10c7151ee0a98e20a29711d4241914aa8e70a64a39543b807e50eaa3cc3d705bd51de17482ed03cd51d6242818301a951ce14e8326a8e33f44311919aa8df055461a546d82aa3802a0bc2e9282d408e036821d0b96408aa35c5832199510e05590770fde1d7c3b5846f288641ac0ce92e6a8d305140a0546784d6057c89a86f8a8cb1f6c3af528f86a24a3c0068126a8c70f5c16b546188de1fbc3f687f120ee1dac377906d20d606548ab545f8a2e160c4b0545d820e048a394c6fb20d21c8c3948a38a8b710f42178c92a8b31474232479b8f3620029c3c26b270d515e2d09014a8ab0c141cf5453887a326aa28c26b05ad513e34c8302a89b019c21350cb80a6432aa25c6a7047551261c28140a88f120c2085445a4d218e2a21c9a920f2455a8acc59722b1510635286a70e8550fe12d89a8a87b0d4485346298df618a2a1dc47b28730a4c420c841015550de8928142a86b053c8cf5433853a1c2c11d543185124b1a096c351029a04b488046298b7a18a24aed0770fa220a2256c4ad12b950be0aa906687d7051c0b993cc836706cc1f5542da74e2f1aa15c35102594a0e01f859b250550a6724940f1bd549e61d583830fd10bc61789278a84f10c43da542588e24e2aa11c2171fc9507e3dc90009717051c5c5941ea2bf097c2cf915e8ccb0fcc0db80328a07140c33245618b061582a10c5110285507e0a39196a83b1a442dc541b8fb62622a0cc6531c2d505e19c83268cc7167c33154158ec61f4c9ef541388d63e82a08c57311354a860368481084a49cc10192a0a81f11dc9c5540d896a05bc6d44f338c0a3ccaa05d0b70fb95026146860503621e8aa03c94103d9347602c803b1a39501639b9024a7f30eb41ee53d3842a482280ac3fd202a185a3c3c14927a61e1c3bd93f888e717fc23987469fb7128424f8fdaa80746cc70a54018c763c7a9ffc4fb216d4cee36886dd267548fe0a8923ea7fb172c21453fb82924fe61a89376a7ef1d5c3e890e0a7eb06dc2ca462b87de18aa9f9c4bd21994fc61a7837ca7df01b42618428a7db1fbc3e893de8c5718ac93353d7a7d64fb47084ff59fea4f5a9f6c65527d6392a7f6c2491fd94fae32993dca7d31e748f153e785d20bb40f653e588d211ac78953e380064c929f0c46d08d23dea3cfc7090f3d4f7e020910a9e4f191c79353dd8cba385a689c65d1a254f6e113821f064d4f6631d8d10a7a705cc9e953d78c06095486153d5805a079a9e9c149200d4f461519000a74f12049d353cf887210bc5e25337890a060c99b8142a77b10e49de45238a02148a3cac60324121e5430b45238296148a066c02102ba1be406680b8830f0a8c0c38fb4a79b0f342ba81aca797200c99153c98afe142c0b08536a78f03dc0a153c5822e13ca140c15b05014f0e0b985070a85450627d856f22814a8642292a124e54f061d783daa77f10bc21e8c88a77b10bc69853bb8af64ee61e581aca76f028c030804511f94ed614d80d9075e0b6a9d9c14702aa37b20ecc1e503b144d600c9134a7630ba417681ee8f5f054c3d753af8b3e37fa7fccff9015d47de03491f69733094c5cc53ad8a02053c29253ab8b3e3baa9d4c1831f6a00840a1487187de112443853a78d521aac0368428a74b054c71153a3829a309a6d6c03f029a0d446d680aea743022c04e539f88da11ac7cb539d8ad615dc65345558aaa156c278539b8b3e49d60d8866290631aa4214408b81c249cc14d884509020d5c03082291062022c21284230cea044c7dc483184520384939829b052e211424083ef06ae018405188fd10624b2421486a90b6a49d2400c1b11001439e0aa90e6a7331b847d1539788d24cb602c932ca72b121414f860920794e4e744863aa723094c6ff538f88d64e2e2838746a36713ec30291b29d930164764538784464c0a9c2d1ad024247e29bfc50109f63a828fcc48500c203848fc53778a0e05cc09543f78a4a14a422583f709154d1e17782eb02814d0623683a4931f15cc4c7533d8ae2122a99bc02101a9449628d912491ef00fc1fe88f722554cc67fb844b0a494c1e34a82aaa6070bec0f452d78d320c02965c6690cee16da964c6ab02260c9a960c6e324d14ace37e8ad2a5470b6416d8341045d4a4e80c82d6a50710bc1fe527580c2028c57e808b259149c634885b6a4df1fbc83b929ca4c31eb43f6523587fa229645288c8a44305547e746638082198a1bfc25706fd42860a890a0a193052c86444b7849212da8c5c29323152afe23c933086e70dcc55f51ff88d2)) (q (ReplayFast.packedGroup 6 0x49a5c0cb8317020c9a045cb9906ae39343298b9901160d5c72f4b998c7e2e625efc48523ed2e6604586471c952dae1f9845d24e2187251bc04528ed1e6e323879a8f5f094468c479b8c8a35122f1c6470bc5022e8e5808b19aa022c1ab91cb0ce3191c66e45e38cb235622edc6ab09e1022e2ed91ad01162e6414d8297241e1d2c1ab85e30c8e2f7c5f0811e8bc72fb45f7811e8bb7022c5cc8289241e1d2c1ab94a9007e1e6c05587630fa64f7c7ea4121828e37c2045cb9905360a5c04580e106ae1ebc12385db235a011411294770ce2048479a84e709d6411c08f93a10bc615e42be8be88bc727c451c85e3146d19c637681218bb608943d78247008a51dc5cc91ad05360a5c907811f0242199c15581e90b2e3f3c0a98b6a8bb71ebc9c891131e722e6414b8357011611142e987af048e0a6c90780a700c203848ac848523ee03540c1816527663f3c4e785db137208a4163867106ca51528acc6e30fca00fc4c7848b0fde094c83b946d0151444e3768f39a46e1ebe04580a700c203843d791ad008a089413794771e72121406a8183270a139c4ca850b24e93ce63d7822504de0114a3b8b99235a0a6c14b808b241e0384273811f0242199c79c86ed1e6a4eac5bb4f39807e0aac8ac81e88f5f01840709113090a03540c187af04e61bb49b447af97320a5c1ab808b088a174c889806101c2121406a8183241e00fc05387af02c602bc3b187d307fa26ec1608f38a2272e64144808b241e0d5c88984450fca4e6401f86ed1c9a2abc05787670f4220046ff53ab931e280a889cb990512022c9078357088a1f948899399807e02ac44d87630af215cc9cc87d32821444e01f947b015e1d9c3af87630f421f6c3e983fd27be4eac302823f1db217048895399913615cc2be864727314da60539275a76605944dd4f3584e651e25ccd20f06ae2e649b49275044a50a479a526fa4de47faa14c74b14114da65cc806101c24014242920f24ea08949b453a582aa4e929b4c247007e4e4487992370b2e1bb47e7939302aa394293acb99048e038416c4b9981c20184802848508ce483c3a5936901c22e64112826f05b13f563238efc973303840309005090a119c907874b06ae2e64104927526d2226c2bc85730afa3f543238fa29fab1b847284b9980c20384802848508aa119c90783571732048404a80191faa00fc055889b0ec615cc2be82dd0fa60f641fe859f1df52e6607082d901c2483c030900508ce12145cc80d304e650a4a3d803f015e1d8c3e993af07f950a601f80ab11361d8c2bc85730fa60b741d783df0dc250469ef8eeea7cf0ebc083818c97331d2c9b44a098c8e397a3d8c6470c471964780408b86ae469c50493e701c2483c8d3862301160d5c1198b991dd61ec476c4b9984a62822311ca090c460a6c14b91a7241e03841ab809d07ea2e649f3c25324d7191c70350478d52411a5cccb9924d52826311920f01c2282401f93e7015549ae08f86a90cce19cc35285b724d54e865bb8b73023d28261608a008f373e3c774879b2741188e0709273234e483c1ab94110466188c51682531c0e17046fe462381c249cc1ab9411046608240309005090a119c8d3920f007e49d450480ab113628b43b185730c461f4c9ef8ef8a4eb37fc9d79274a8230384a0880e100c2026400c9005090a115423391a7241e00fc1ab8fd50156226c3b185730fa64f7c7014fd5807e0f9c6ff8e4d27be06c430287d70f9e1f64a1487a10ed23f54057834f28d1504612382d8a7cf1d8c3e983fd274717ac4f753a1a7be3ba29b4ce4b28223962907d36905360a5c2178439085601840708357241e38ea9b4c42f087203849398e3aa41f4e9c24093a1084a411e33a811e8db31b649b44f3584b6522a4c7c579131d3cbe0a38de8955f055472346718ce2411a450c8a120362952450c7e90281118e9d18c2c889f1db43b787d10dde0d6e85783fc8257049c095800d089e090a17ecf2f294a483c17e874b007e029c05587630fa60ff41ad8e4b1e6a05b4a4c8445295d0d6e17e94a51e5e1d2c01f80ab0ec61f4c1fe859728761d7c3b588a1008a08949f3835b08c63e3c7b3847500be45d48bd8ea31f1214442bf944688c700fc05587630fa60ff483b87ef0ebe1f6c3b5846f25ce196431d85d70ad2466ca558bcb1efa3dd428584830e121f0c866816f097a032414484630c710d6e3a582fd241e5294797803f01561d8c3e983fd114208941ad80a700ce1114a4c9181088a011401f80ab0ec61f4c1fe85970bd6175c5568aaf23fa11fc81a85b503d952be01f87630fa60ff43af87db1a3e175c8cd8f6ea95b175c8cd54aba8763dea743c14702a63a1aa4cc9c514b60b3ca33c5eb1499483ea3394a4a2b705547294f2f85fa1d2ca52949918713b7e9078140914300fc8ad803f1dd202ac3af876320ee1f6c3e987ef1dbe0ff217ec03f1142529417e8fcf01521d7c83b87db0fde3cbca33c74b28ce394c68f8e4aa8cf1d2c725874b0cb210463728e6085fb1d2c17e835b82a6389a17ec74b028e05141238df102aa394c1298e051c9614443a58b81170600fc23782fd0b2e0ff49c986470f9e396472f91df090615fc2088e4085fb0894022851128ce33b49c39135036a05041ad83b505fa4b24252c4a5093552a61298e0491431d2c4508e4aa89307a489a94489143) (q (ReplayFast.packedGroup 6 0x2be451b8aff02ba2c4c27087ed0ed645ec062938f162d28de57c83170632012c05083ed11fa01cc0288171018a1dac3f684e123762c4a43fcb512396012c05083ed11fa014443f906b237a45ec0b782eb05de2df49c28b6090ff0c5c18c804b01420fb447e80730ed61fb42708b791093012c8dd47bd806e11bc3af87630ed61bbc3de482981561d8c3e986bb88724f7a33fc225146d18865b286210d7619fc414806d0e062df2414c829087e503c414cb6f288e2cac234861301160bac9258b7d170e2de414f84ab0afe142c29b93a9028a058c43f86e50afa2e3233fc6bb0c422d94045867f10922db45b78829162e2bdc3a5926f16322a3c5894829965649bc5be8b790a1620a2424c849161210d45d74849887640ea33fc08b25a219fc5be8b2b1092022c57d8b790af2055494e924b26621d92424c8490ca62eea33fcb7d0cfe1ffa414c43b0a3e11a492b90770fa24e5c414856924ed2a3e045946516164e54234842d0dda2c7c583857d04ae226a33fc50b014601b433f831722ce473a424c06d0cfe0c5c8e793950cb22f0235dcb6501be188435d9285002a2d948e487ff862e0c5418583190ca62e0235dc0df05d61aec99b8b7c8d7719fc18b831506321aec0c693c500da473a35dc0df282118865b28315063214e49d0818d28aa4eac18a83190a72063404580a305da0bbc5b0862115ee1aeca328b1d07de01b401a80328d77051c28381730ae611ac045829f090e400458583e90d7618e437d8547101e41dc3bd8797015a08e49bb46bb87d217f4304942516321d7c4b846218a0e05cc2b9846b0a7219ec18a8417167e188459b861316920a7c24386bb0e320fa431c823b0c1216f45a2940b13111aee1758585152a2a3c1a8823516662a2c139865316891886800829f169218fc5a2864b0dc22d3220bc50702e615cc23580370c422e2c0a3800f01ea03cc836875f0eca41dc7e487e327161e243f793772786151c35d81ad0c760e843938417086a21243ff84ba963b15cc58e862115ed51960458b1d0c262c2a9d5c08b15f60c6418a8539031a4eaca2ac0df2092504642293c5970e184c5b753ab811615cc23593ab0fde203c31d842b086a4f140b98b60a75741dca088b2aa74311ac5b2808b27422de49d588c90fde1fb483b94111656037ca2a91c9002a012c9428b6d07ce46cc5c35455900a5194a2a8b6ca8cb13ec18b831506160c641f390b717015156858815b26462da2a23c08b15f550a614f84870c1218daa07c08b281d50469248afaa757022c9d5540f88662c2a9e2cda9096a4bec5b753a181164d1c0a2815d27424eae21f8afaa74315cc235887f95f62cac43f906ca1770bb417783ef21754e660ae9346a60b10ec98253378a2e4cda9c8c06122b14e3e0b793858a2e050a044c085011223f250eca1d142e0da4510535984fa02fa9a3c511268d36b601f8257015e36b43af800d1f924d628cbc147232d4da60a38e80a687165c30b529980da12049d3821d04464a620d4c7850351465e7e4940f001e465a99fc1570a514a668d48fe4a51f0b148005287809a46ea93ac58f0b9d49c60d48da90fc61e1292cc4bf0949488e3dc83270536036a907d01921f508ce11993490b6a07aa828d051104947e612890c2a3ef12d49e251a7807610c4055907724ad2e76138900e8c27191c5ce80df234e37fc31f86132206392a8d6c42b0c69469e5ce90e381be1c0286ed0e3072d2e763238b9d19a9129607d84a4973b191c0458b9d18653b260c180da973b191c206808b173a4efc3a58e4b1d921f7483b90dd25161bb4a3d50dd955e4a2a5cec647173a4374717908d0c7e392a86ec6471c8e0e5ca32924888af115c2bf84bd24b1428628b81832445419e07d90a8a08f1fc42454b9d973a191c6ff439780b20e5a7f2c0db059203525cec6730c8e2e725f3d0a90db12f361a78142906f419c7274613906e184c5cec08b186520de0458c7d0ce700e410a8fe48ccf10bc3a5461380b24372122c00d04890f1605191db0a22057441b435781561d8c377916a81a71a54183408b8116469c22391ad0c8e034a184c3c50611034e04591a7088e411a045c0d30c260d5c0458bbf0cce2d2c5f193a7179a11a42198b9d267e41dc3f78825210e2f9a333c0d30ce6199c85046138c8e184a850d1cb0b66412a309cb7701a7022c03083570146184c0699159177903863298f7a81a7034c30991ad06ae038494c8e429e6b1da440a40d39e6a47dc309835701a6337279ac61306ae381c8fb861300c203841ab90a11cb647e4187830d1e69428601e861306ae393421990a0a3ef184c8d6c08b06ae38da850d3430c75184e30980a300c242848acc3ed008e23f2850c08b16d9414685087ec8c43141c0b9814708ee2e2c054800f0ebe1f8c9c786210a8d273e01e92e28c27273c06991588443163430986690b65034e070900f04e242c40308447210e41440b3822904420b043dc80d2a2b3273c8e5808b0c7e191c7a55113873e1bb40b249cf8c8e33540709113253238ec88985c122b2038403080d32532011c1ab8447210e101c9438aaf269206040b289cea2b30384030829705363cd602384471e69444e3239047811638ba79cc5e90bee482279ac11f012d247648881c312393b0e12b82531d852fbe01e8dfa97db10e42178ed897d309649474b998f02) (ReplayFast.packedGroup 6 0x26a711c1551c452a3e0268a8e963b2c748f04b6b87da2daa92cc3e92849480621c93bea27b0fa489e4fe384923f8a5f7c5a52401129628684a48c0f146492c4353807e2fba0d9c6070365033600a80cc85c70b8c1a951d388fa474a92bd26f24ad1b2622f86c8a72308549cd538f8dde1f4c1ad525f8d8a11927f4c42f05f912de41e8fe9096d479e8f385090ebe497a9c5c43f24954e163b58a66a6cf145c0c18b52a3f710d48fd534780a60a4c969523982e211bc029923925e544c602f8709090618e431982890b7a44c299dc4790ed61d1c005917a88e70fa423953319e721382996c75f0ec61f6c3e9919b0bae0ff2968c4391c414a4658b80dd202d2e3e3f78b8f0fd949f60b88a44a0df0ff48378524a4ef17844c45201836e2db62e28b6ca34f2d5c8d344b7896e0834124842b2402482292ec0df27ad44ee942806d2275437e01d86ef0fa6437c95b4fd980723f6495b524fa50a035c927524588d210d4922523b84f61872919c90305494796319890320a90f361e68e2aa35717848cd51a588f6479283dc43d20f5445e12d9438a22711a4869c431265942fe4ff82bd13c9429647792e8a13f008c00d8098a07b0ee4156503b858e0d049fc47a985161ea441c462d8c5a080c93a500da1ce05548df880b00021da49234fa782ba09d44cf4d75a616186c4cf4d1da38640422d9c50b095646aa2c6c0472126101434b858d0b652f062c590ea97770fb400a801f222d2ede28b8b52975b05b493e49058a2e02941f78904975309f452c4b8f8ef61dac7d34b8da47644fa5c3c0a523492e063b687dd28e11f9e0ad87e696fb160428590cd097a4cea5b7c703002a46ea579c1830ac52b96289851508be120c384861d0c661b6c8fa4ae3932642fc34f4ae1807634741fe4a69829e41b213bc15b04ed16460ff85910ba1299e0b891ee94c702b43b387650aca3fdc530d0a50c2d2956124940886e729541b98a6714c20dac5314a6786ea0dbc534437b86f6299a084c10915c62b843938af295c71c943988ae482131cb4395871f15c5041e083810901a929b63948a3a86f70dbc1bd8a6c96db182c2ca44cd89c613325b4c10d0262434a5b2d3e90ed92d8e217895096c30fb49334551a00a0ee406a454d8aa215342324b5d81da403a5acc14f01511dfe01b84350efe091ca214b57886a11a49254b53890640325a8c497021e03f25a4c04924b927b64f682b713cd2d160448bb2967f01b4240842490033f1440044b7841a12da59bc317061608c41764b33842a4ada595c46f20152c963ed919a963f120c81e44b780a612dc95b42ed85da0ba4024827b03cd2c7605182ed05de0fbc9b34b198c12499a115c22b01292c5e04593d69627094c8974b0980a612dc5434a8f862e0c2c5478b0904de08c2585c24915392c2617682e90b5a07b23ffc31706160bb43ff4b0780a6031c57fc76f0dde2a1a55cc053150f10fc7f84a8381464e42521c4871f6a35d406c47a98f520afa520c43b2921275e1e3891490cb0adc43247ff85d208c40f340898cba02243ff48df88720bf218cc0a1063121fe05083ed009623f2426c7ef25221fb23dec42d05f91dfe053846f00ea00dc21a80e728c21ef4245948920d91d6e12d867f806e10fca214621a01e1146858827102cd0c6602190ba847311bc0b8906b0eda20142bc814b0a021492092d0b70ed902263108b65062a0c643ad887f024a06240448b2502e208e4376812505d62ccc1a8814902c6290a11cc17108de04941758b3f0af2052c11c845106a22ccc1398165148111465418a4304e605a211cc50102e20bac11c8ab911be1dfc3b88451046e032211cc501029605c411c909f10061492044cb51028e0c5418c8125031211bc0b88aff0112091c13980ad0ebe1dac7e48fad23de0314003812706a22eb48ef8ba8811319fc0b8846f028e049417582e9160e1d7c3b2876b1f921e2406480c50512001c4268127046a235c4eb8a4101122a1c0b19113078212240d64b07815200f45b14aff828e05c49c48315063204940c482eb05d2039c4ed8351160e09cc88989d707820f5c11a8b1f0afa030a57dc76b1f923e9a43fc75b0c4221fa57cc12309e12bde149860504ae210254ac25728752a46137867e90ff21fc17582ef16562d445b0846f014a4d1c288814502be050c5b4816f04ae02b43af876b23de03245b7829322ce2e1a43fc87f08562cac5bc815508722db48398b63007a094c054894d8ece1e4c79c487f929a2d445958b7908de13840aa87ef0fda41dc3b580a9015a000401a803d048e031443f8b63151f0bb417485ad03dd25365a88b2b1a3e2de23adc62116ca09d48e5875b151e2bec54a894d16f24e645b0494d952a2bdc18a8319024a062454a803b05da0bac1748b5116f211bc0b891bd0dda2af43b68b6904121f441a881e707fa2a0c4a68a9095ef0c5418c82eb00922d445bc8b630dda2da4128939903122d840b88a36952b2a545b0923316a12a5617582ef16a20d840b781790286145c5be4a8f8eb60fd48e592d0946f0d44541475ba3962bec21f875b16d921fe17582ef02de05c40bc8b8f270a2eda3add1cb04ea02841f6804b133e23f40a2805110fe112c237846d08d62be45ae8b5922da18245a9926716ae3fc42bc875b0a4921fe02580a107da23f40288275133e472c17582ef10fe))))) (q (q (q (ReplayFast.packedGroup 6 0x55c66755238e12433426b8742aa4300f413180aaa95716442e883f30065204e0209500849f093ca5588131a0553c62b584fb08d60a7c24394f10a8e05bc06d805105ea489c46454f1902253c2a8fc609090e4ae4423907f1fdd547622285c52695546e35586a908415466188830d0321545e30c8464aa2b47cca0455138a324ccaa88c339068207b2a87c449122d543636786db108d542e2e08966aa131b5c3748846aa0f10ec903c03b240d466621f919895c311bc3ed8ae0aa0b11a421a8824aa07056c138899ea0df18742cb906eaa03167c90454ff84de0b5a914c46f018a48a427054fd900a1492a7dc275017d49de28b813c80f700ec02c927700f553e622394f787da16347f354f588661e9237fc56b09f61bfaa79cff729e31fcc46453a1890e413484451e389061f3c9d094ea908317fc237825b052621040028001299a478a16ed48d05b94e3e81c876f006e014c21e938ea9df151c14486fb0c7153b61368fc490030a4c96990df100153ae21687cf0fa64cac3f88569293d53a624a9332a1bf10ec02990df0ede4b4aa73c551031942d601d90b5256d01c603885cb084953967f7850f0a1a470c862462181c6188249ec067088a24f29c8c43b27210d5e01e8356a9c740e44778396a84f49dca1353b58dae1a02341d00500d20b649da948c8a8326e415e89c2831f1a0c2a0818f0d3953861a2889ca6f70ec482a52cd87361dda347c68f26f50d76099835c822b045496647538202123425d87530239537e1c5901aa9bb45a429a90fea9b710c498d54d9842a2afaa6bc5e7145d1fae2ff847b0fd5535612c85938c06164aa69c293007a094c420539b84a64e6a5e1cb3b06322f0aa68c4fb0ad643924a1c5831285508e2ee8978a23b094c88e8ff0a29302245b95041a62202aa7e2c0df201d36a68a48fc520710e6602f8398941f00dca114a0da082036a505c56f1b511c865058a0d0e42283aa67c089178553367e292d2974302245d054cb85124b4a53cc55b077a044c38c8679099112e62d484b894a7532c52985f714f1532e2fa85f31499532666a865919bd531e12d8e52a98b10142db54c387621c62a60ceeb04a6350aa5fc1551ca952f6a5a8cd095174ecc5458cd6a9771b1c7f5527d829649f295fc14b1bcd480690092bea97352e47a94a8b82963322127c24f151502de02180b6a973167476754b785f22ab2a5ac1551c6152ce0778b1701d552c623e84489e43194c79054af8ca631ba230c46108b600caa55c24d151551365a880fd092613b24c2c9850b0d505e32e8d0e9d572fe410a8cf495df395c0a78cde94fb124c2594a75938e1a0c4e84a4f949e179c52945f98bd629f22f8ca4f0bee29d22f6caef0bf217c42f645f994fa17e45274af18ae63d1a577caef14e92bb65788aec95eb18549eb4a3395ea389a4f1c9e302ae389a4f1ce2702923aaa4f0c1b70d01277e4ef815702923a3a4efcf2b02963a023fec9e10ffa278c29d89de8ffb14f429f8a32854f0a943fe82a6a7fb095c0964201875a0804a0b511780e211fc9fe4e87836a07aa57ace8715e92b6e1a88ada947711ec2ff91169463202471045418a82040a4f0ca3b146215044f05421a89a108c23f85b49f630fb42d84a7f8436173a528ca7f0bea17745284a7f94a6178453f4edf875e2d2c0c44af18bae17a42f38af0956f165c2f38ab6975705b4a10816295eb05246784aef949a17bc53c4aed95da177c2f98af495db2bbc2ee8aec96973b7c09d4ab7921a17ac4d24ab5956a3ec455b8af496832d1c31f8b4a94c709a45314b3597562d040ab8b34975705540a98baaa9530eac1af503d83f6034481e41a982e23eb40d45461806e5182a52c61108c9526600087a4a923155c319548b8842108c2c582050d0243dc28d8611212151c60c19000a3cf11e48f354698ee621ea899c05f085e44ca3e4c03f0f91519623a92e9226212d422f90cca8b30574288827528af208c8b754558086037405d544782f246921a3c48700c2035c04b80990aa2041c1a3544388de1f3c3e9876b0fb61fc48f792e90a7a122aa1dc6c50e292eee23e870308822eec0389275217148961f391b29fdf028c2438fee913f15e4912882480df01bc44f470d8e1a0ee42b141d18a660e5437a41c983a200140e45439a8723aec10b8c5aa873083c10a8c6aa5874b0c7e2823ca03b19a480e4a618cfa19dc28e481d900a207453053d380724f4a818c6030362185c81882428b270104a2b41bb806206ec33e86770b26516255bc5e1156d2ad62fa85dd0bce2ad2a12c369047950560bd8abc896f00e425b44b987da47cc25c541188de2e3c270540f8af20204270540ba3de48a4a4f54098c12120c89f53f984a63ce29fbc0dd16394fa623c815523cd4f2e0a38fad0ebe4bfa239c4fb08e64f2a9e2c05f0f494efe28b8960a48b016492253aba09a2d829d4d32b2743117c3df430580f225743ab41db8676076c18250a7a65a02a2816d415139d40ae1518fb48f03429c3c0823c95272a4c7154ad3a7ee4ada568c2e906760c9a567c3af03212a363998946951740b48154a8995122b3c545854115a52a265688a890a762a32568c53d0a7e2b42672c0670886011c8688099099e3394a2647a58f4a18ea8a2c3ed0b4645127e9c3e900b210d47e9539981da405a9cbc0dd25ed4786023844300ce) (ReplayFast.packedGroup 6 0x1744a9684871c620ff43e787db1586262471e49578c6608ec233848308fe121c14492b11c620ff43e787d90ed61f6c3ae89571587307464594431939255e03d900b1b7d1ede085862f008a00d42d686190b2e2b0c3db8ae70c6608ec233847f090e0a249008dc91e8e32541fe895720152b9e3db8ac30216011401a85ad0b2e16f43548bd51e8e325420f843d07fa3e043e787db15aa3d8c238931a95ab005c30c953721221b0499947b79586042c022801d006a005c00a85ad0c32165c56a86af1e8e32547c28f8107ce10f41fe84770f9e1f4c3b590390c0a37243db848123452b562cb8f47192a3e147b192010a612b0e2d68a9b1c5d2a866b283971add2a6e0228049006a165c6198cd5087a0ff43ec876924912a5e24186328a6343741fe44ed802a006425f849b08aa108a20fc6a9003a005c2d286190566119435f82af8a264cca096c5152665042e096853103c20abc55886a90daa011400e80170b4a1864348914920fe119425684f709da042c20f85d1061e048a4fcd3330ea312b485442af8a620abc09686d50dc201140f080490b4a16b4352882d06160c3c1a59333095a13bc25f85d10ea1177e2fb85df15411e66786828b1b711d4690080e7145a17844f745318daa1b8400c852b0a621d44352882d09a60c2c24d93328ea307840968533055e1bb40228049003216b452980e70f3228c43a884390f3727bc2fa8a2e8f3314cc29586ed22dd0abe096801d002e1864157846511da452429685a50d2253a483f871b8d4a13b2157c12d0daa07842d2848709024d248a482af095a103e3528ab0855f121c24093490b5a04b40229201090a115436a86e103c2012400c8ab10d4a20b4999830f0936134c29b8ae7028a0abc2078d450c8e3562207c40f0cb234fa207c6450ae2350a157c0452702103c1578c871e8a47ec7a7440f9e9232048fd8f3e855f19142b88f4c855b38ac1308e1a825b011400e8017003216942d686190d2245243cc812d151a119447682ac825b012402280e702590ab6a74907f0a5a0c941898af8825b186c30c85ad002e01148a486d50dc21bb40f080190e3611540968947055e14c4268849b26660c4c18f832307be0b7c15642af8c3216b400b80450e3611544a385a5025a119c00c85970092452421586d50dc200d41579333095a448c24d8145096a12fc390840f1f9e3d143228f42881f0a2420787dd0fc21f443b983fd0f36402c643864519091e6e6dd86451b71103e207928d25d2308a390c79b19b90abe18f82ae8e371a4430c85ad002e00740229149002a169423294e920fe20c4224412d8dda04b430d81e105b2382c37081e50032115438d853322de0f8481083728e3718642d68017008a11544a3812d0dc2186c0f082d91c3601243768e0b003245243cc862f0e36095c50187250e562b5238dccb51a2a0a4c390412d8032186c30c85ad002e0074024804522921e6437086ed0c5e0784158812d0a22119454680e913f245bc29983e102121c6c7154a8d890211224fcc9f90c3216b400b8045025a14444a382b10032186c02491490f3210ac36a86e10dda18bc0f080350b4a0ab4191830f266612b41ee84a5215213440848e2b151a302c6a98cc7042e2afa546c261217d27e62d68045025a452436a831f2666181c224471b8e3652c4605412d856200648a487990dc21bb4810812c8f331b542d286910d4a138c999907f09ae126a096c3e102591c6e13082b593ca0ad44fc412d8dda186c30c85ad002e012402281e50dc218bc0f08035025a38ac32f8e20825b0dcc2978533128e092c084812d0e36085c54b836915351c6e54c82bd158504b66568c0b189e0a34096462fa29218bc21586bd0d4e079402281e10092007401a8017002a16942d686190c361a442cb9333151a1c6c4a384f90a32333c82a937b20fe1e641de83bb20561bcc1cf814503c2186c16b842b008a16b49328cc9185e3834a58c21713d933260228049006a165c7e783fd0f9e1dac5fa8caf19b24b946645265808a01240744ccf8dc61b8439b816b03263edc1b98e25199e3cac68b925b8ade4392667c1931f9e333a87cc2df0a82382a4a3d09108911c6e35e86a700920064a9d894724b61c6c87c86e30dc250dca9a816b03262942546c6a7297652c4232462fa2922a3435e86a703c2169430c86910c5e4cca546c6bd0b4a18643488a8d0e261c248a49264951b18640f085a50d222a34558953b8e6620b41869024951b1a9c00e80170cea0acca5d84648c5f1af43178a8d128e1c6ca9a8ab08c5f012400e80172a6e54ec37186e10e662ac431784650a3205ac0c98a52aa771af4932831b061a17444168ab0aa730c6c2e88902aa6f005c00a847f084612548b35265a4d2007400b86a70e2e52ec93254e98d561b04a7454ffaa2a101a2e9d45129fe1bda2c7c5d10ba6163c38984830c712b9e57388f32a5116c62db826f0b6154d618d870b0b9d03fe07f85e90bce25f29bec97326f9549635e868b0e661bc2a6fc6c30ded427e12d8e4a813b089c022809d213e0cf40f34e239c46549468d4af38a2e121457943b58e7e5382099c133076a537a1c3c38706b954ce1a082cd07b90e3619c838d07b554c68be84288ff31fe406d552f86720e341ee53c192e64f02a96c633040618e2a95c5ad0c3954a655585e115d1549e2238cb8aa4b)) (q (ReplayFast.packedGroup 6 0x91c059814106860bfc45f8149128e3acc74a85931ce90bfe1b68369116e0bfc4b9833d1152066c4454343805e116c0a083ed07de251445d8149034a065c74e8e9528163602069c343122625141ba80d312590d0e00e80bf0f664d841d58343070e1e521a1d38d06851ece3d9891506de24c23d9c36b06d224423cac8d706d623921d5c89706d622321a1c19d0336258a0e8ce2b01c6007497780bf06860eac0e887b30f2a0dbc46b8919033a22323cac8e1129e067444943ab803a02fc0e890971276236c3d9819d11210d0e00e937d26d61bd2166c65d1c360b0c00e80bb04e238ac1668ad310da4df48ed86f4859b197470d801d017609c471580b9011211741f98031004a114c01783ef10ae0eac434898510da0b3437a81d110ee15cc0ce884f25f20d0c18e831f06360ec4a3f85d51fae1e544404b798bea22124c2c19b06d22de21d5c65d1c36007405d827101723efc1d5898510d92de6427936110cd0eae00e80bb04e20eac3f4498590ae116c018801d004a114c017819f033621dc427853313092b4e00e80b906ba21a41b48867070f1bd417f815d12e50b0e00e802508a6037c06a9005017602e438082c3070e09c443688691c560da4069886692171aa418f83230d4e242a54dc7bf0fd9255e22e845312ad2a36216803f214d29de3f792e694bb1efc5c08f6092af4ae45f8494787da0fbc71c842d1c8921c61f683ef240221c23dbc6ef20c51e567bc85c11f451c4624280a30a2a529233dc2550f2918be10a843d15a5186657e92928ba712ac97a4541814a14448b344df8fa61fc4a4f441f821645e220cc47100be05e4062837ba30a401a177d3732501079603381e1888a460209cc7112419042e17780fb2665039618782ab234101ee07284df0d9e1b8c03d810b008a078402485a50d2204e4272874116fe05b407780e70ba6294209cc0e500f60114024801d002e16b430c813908ca2a3407340e58c36042c07284df0dc6078402481e505be2dfc0b685411999079626f86e3021601240b685a500f6005c30c801d09be1d0409c84650b5a01144a381e50e7e042c37181e100920064528916f0325079620c85cc8273186c30c85ad021601ec21580e52292137c36786e303ca01140248035002a006422a84f929d2112420f84290d524ccc3178ccf02d6408409c8cd720de33542b58cd8827334946948d271a2e15ac1bd8a5c81cb137c371807b0216079402281e10092007400b80150b5a186430d80e5151a119433d87b701aa154409c8b7f02da2a6c1ed831106260c2c20f862f03191ede33d8045009203ba33dc0170c3200742d6804500f60394546846509f229dc26f86cf0dc6042c0f08049006a00542d2861b0d2219ec224914916fe4e9c99994e921ca124421485690f6e174e2e9829f24fd1ede39f83d305960f64278945d0ff119ee371900522760b7c93f8b7f02da1cfc52840e596f219ec26f86e3021601140f080490b5a186c5bf816d01ca255c4dc82df0bea1cfc4e840e581ca38743db8e0c96f319ec02285ad185d19ee33d8a7789be1b3c371807b0856042c02480190b5a165c5bd8b791c624ccc6678fce92af011402480e68f6f085c13089e48cf701ec215895689bf16b426f8e390b5a1964717462f8d82544a26fc04909be53222a9c46b2679137e085841f09be152e4c78e471c9e15b4724441f8b5a011403d91490892005423e84c3083e10a226fc07b0856165c08591491f9e137c557807b0856165c01a83fd0fa61fc4323848b0cb223241d2862f1cb9137e03d842b0b2e00d408583fd0fa61fc48a48e470c8e122c32c846b1f3e18bc7cc42b38cb2386a03dc10b03c2012400e8017002a169430c87b700f6388c26f830b062e20b455882b311e611942a5842289bf154c36b81e10f6e01ec20780192666107c55884df2151154e02481e102161edc03d8e23081e011400e8017003216942d686910de619ec35f86c3083e11f42a994372402064c0b58a770bc22932711c6e30e7a294a667c145032614648b74a5382da294c5bfce2315ab054c0ab8cd695370dcc87c407b80f6042c2d68e2f1536391a4abc5972441080ea9688f30c6501ee3db810b0b0e1a4430d81e10f6e165c2d680350092011403d8957087e2dfc04487410e7a2ac410182d701dd080e2d2927f04062b544794b7f93de196432e85f5145e1cf41da82df1c35255e61784391e9901ee3db85690216011401a85ad0b2e01ec64e8c7f08d610e496d407b821616b4718843f01121edc2b4810b006a165c1fe87cf0fb21f4c3ed875d0fe201ec979846b273e2b547b647b78f6e01142d68089199e2b54958862f12ae00d42cb8b7f185e3d361fe87d30fe2232461b4b7f8f6e02246678ad50c5e255c0f085ad16fe10fc719856b119254a43f685bd283638b2207c6a9081d2b5600b861921224aec56a4b7f887e022431780350b2e0ff43e787d90fa61f6c3ae87f111922a5c71f8b7f15a92a5e21f807a8c5f18bc30c841f152d333e3db8957009200d400a85ad0b2e333c21f86471c6e0ff43e787d90fa61f6c3ae87f111923d346a886af00f634e27a6c43f1192509c72d86af1c85333e3db80451993191c61d49578f6e042c4ab8af98c8e3952573c6471ee12b0e3238ca092af1edc044810b0c5e011401a85a50b5a18642cb89570b7a1aa420f8ad52562) (q (ReplayFast.packedGroup 6 0x2e9a06dc0d307e60fb41f7865901b636c40459429089248043fd888d92fe128e2fa890081b70fb41f780d307062d1432c8f3b08a6117495c847500be036c3e4820281b7114c1f68b4507e6117495c802b20ea0fbc79d8e210c3a447c123827509463b3469287fb036200f406d8aad139e10ac90f47c988ba0fcc015845320ea1af4475438381a611741f684530f920e0c391d2b9177d0e0e1f683ef17621a9c35283250d52116c229802f0b8226ac4d687230dfa259c5dc8383072a26643098ede907f047c84d47c987da2d14a8447958af615f47a3468792421c7c48f45318a621c9c39689b08a6325bc38f896a855b1cb44cb41199ff2149206dc45b07da00bc0a280db22de3cac0a78e8081b7116c1f6802f028a05640a6916f1d1d034e34382ad01a61f24605803b0232355c5a78b4d07de516c3ca80db08ba0fc4229861d16d6165c99986bd040614c46ac47c9823239848a487c907de0ab4a2d80db122e00fc3ca845d0c3a165c1fe87cf0fb620fc1cb8647193520fe4ab95092939046615683ef023220fca2d874a907f1e5415680db07da321c21b883f0f92245a41fc25b02311f261f683ef055a1122161c17922e50ab61f782c301a634ec3e482ad17a22f3c41f95091ef920fe3e486551c351f261f782c30f923df43298f6a8f930fbc06982c31a760fb47a28453179e0fcc22e8bd1005641d47b9808b1b8e34847b542c381a60b0c66f46d98eda1dec3ce8be887130d4409542c387da0b0c71c42ad855a0e22161c6d91c56054c72780db08ba10b47e785970c3a2c5c17e82c31c351b660698cdf07da38e4727842d24de395c3768b171cc20bf432b8e1a8713386c06d8e2b07c2275a08cc0d319bd036e0698cdf01b60e7406d811908b600bc1c48140823304643ca86d9048e1a1c96a90770fde036c75391a723fe313c41f8eac8233051c3ca86d90d0e036c06987c91cae223444880ef0232393a448c39d10a5223636c80db107f1bb458b47c9a4de393a3cac3ef1c891b6606d83f307e20fbc3ca8bcf17a21f2436c8f728f930fbc3ca8dc71ed6091c34392d520ee1fbc21c84e08f2b1a1c06d879504e63fa23cace1b048e1a1c96a87630fa6036c3ca87c904f216246ca47c99c361e54123868725aa1d8c3e992831bb91e561238687107e4b52343c3ed1c710e1e1f983ed0d0e24242f585f513420e1c4d5468d80be1f22343c3f307da17742f085d7121a0e1c48345b18bba164e2f0890c89471174229863713560b041d5c5f512110e1e34685b086bb4c7c1a1d0790f690cf60fe85d481b7034c1f683ef1c9e022406d83431a763d146e3835d1a3e1d2c19e435d87de0fb421c8f448687393c06d80d3048e0b0c70d8e2b07da0d0c6978dbb02a602b43af907708660fb422e845314b90d0e0698343198e0d743298d5686bb10b40698b4f0112091c22e83f30056114c1378d0720ea35348ff87ef0fda1e743df90ad1ab10d0e044845d07e600ac229815324de1ef45468dd516be41d206dce4f01b638ac0a982cd0233091c056875f0fb611741f6845307de022c08c8f45190e184c4c48f610b7a422208cc0ad0ec61f4c1f7803f28b60ff43a580ad20ee1fbc3b28ff7023215e41fb411981120cf48d38b2102310cf622e83f30056114c1f78bd11efa41d47b9411988ba0fcc0158453195641d465140db81a6393c22e83ed004a114c1f78d2f1a7611a421682ff0116184c6058d5900764a1414f92ef01b6422431c85bd14f226243ee87e10fbe1f443ae87f1263a0ff44c6949f104a18ec3438119034e128c4af42ff9c9e0b3632e8e1a858738ac06982b1078e0f84075886c81a7034c72742398d360c1a0cbc9070bea2692069c3ed1c72197470d801d01a6472406f8d710cba386c06991cb07de516c2378239192600ec0cb87cf0fb21f4c3b5875d0fe241ac8ab819d25e508e632e8e1b01a6472c11c8197007630f211cc3ef28b6017c3d2845b08a61f3c3ec87d329d61dac3ae87f1194e47bca4f819d1319065e32e8e1b01a6472c13a83ef28b6117487740d387da38e432e8e1b01a61c0407182c307de516c0cb82391ae213843f787ed0fe21f443778e4515c230f20cbc1970cba386c069870101c609b45a482c302ba0b343298ddc859b0b343298caa859b0fbca2d83f307da00c400e82cd0b2e07bc0f5868f0ff6112457642cd80760ff43e78df5270a391211cc6531f39065e32e8e1b01a61c0407182c307da0fbc9b682770472516c72b8df5282235c2069c0d31cc2095470440d387da197470d82c3059a038c00e80d304e2296405f815b032e08e66438dbb1eae08e474a419787da0fbca2d950e81a7197470d82cd01c60b0c1f6801d07de38ac0698197017e0bfc7a28f5f190e3b5c6dd843500b209943d289171eba116c2298fbf06ba47c217fce2b05fe094412c8efe85ff0fbc32e8e1b059a038ca2d819707da543a0e8c4d10acd065e06982cd0cba386c22e83ed08a60fbc12382c501663efc31c8197116623443128f7f1ec23c047d2842d0b25065e123865d1c360b3416282d101a63efc0e880e305860fb41f78947034206940cb82ff1e8a321c76b8dbb08d200e486542ff85fe164c7be940b1bb90bfe771940b1b290746229845d0c720fb4491896f128e18947b08f010b263e92069ce2b059a197470d82c308b60fb401781d101a6) (ReplayFast.packedGroup 6 0x1cc40698733031e13aa0dec19b12ea0ba417083b10e6e06f418583e285c3260c0cd89750e4a034c39f888d0e4a034c39f82e085d304cc16582d1124a245c93c8235129106f639b84eb01a61a2c395897e833706f40cd82e192fe0fcc1f785dd0ff625ea0dec4a312fe066e39e80d311ae260c39383b512b1063e1f983ef0cde1a44298869c8267063c0698133067a21b40de872d1f7a221442b84e90336213a0dec18f01a60cf443687271111063e0de85dd031d06f6099873d1109063e09987350b622202099c33d10da00c400e8025005e21dc4c281bd05c214d443983f307e2034c36e86d105d2219c195837706d221a41758133205e1a0442b88890d561a9443a818f11090dde0de86d10dba1b9429f42e1837a116c42985370d260b8406986e50da20ba443383770a7f452429f432986ea244a174c1bd0da21b7437283f307e20ba43408313260d0c0635285da83b71af434590f4837b06f41808031005e00740128877067a21b405d80b90e62034ca20832910ce40d40ed889086530cf4436873101a6007405d80b9073a0ca434c868b0d290ca600e80bb01720e7419483690cae388234ac33d10da0fcc1f891491c161a041b486c310d10c0619e886d003a06f405d80b9073a0ac438091c90d2a243c37a95250d16219c38e888929be1bdc1d188690d6e09020dec33d07e60fc40de82b110da1a54352868b05c2034c399888922920e8c340950d12721adc36188690482219c19f83010d5a0b7c35381e310f91ab611288708d4f17ac42d4695806200bc00e802510ee0cf443682b1110a1cbc069869910ce0ba434a84eb0e851a6619e886d110a1cbc98b883b0e9e067c406885710d204cc0d2885284830da44068e211c4e1f1432082408caf195c71380892a190ca6434832910c90e861d183a112a90cd634c89630e5625aa0dec1bd05c3261443c42ad9152236a0dec33d07e60fc406981bd28820a168a48938837b06f44d283f307e20a1417586c3123e1a02142d149050a267415682bb10bd0ab6705885f06d621a2142c33d01a65104a868284837b0ab40de80d2855b1ab439582ac837b265c19e89570d4e40d443c886d0e3a0cd40cf887310ce4af442b88350266223c434836905c206f40b6839d0dc6254a4d2c68b134a221443c80d3067a1cbc43649a5932e1b7c0b649a187e60fc449c89090d01267619e886c855b0cf41568962932f0cf4018801d004a00bc4368853034a21da4c2c33d0e6221b229fc031005e0074012887708b60fcc1f8845309d61a0444489950a7e38924b7c313063e0f6a484c45b005e1b0c368890892cf1c9438f8996923f1a9444249098282064a448c09510e11a9e34983ed07e214d4259469d87e60fc41d581970d5216c434890448b9b1c7c395899c8b630fcc1f789850b990cf62d886bd0d4e0cf410483f307e2452434086910d16065a2d8c5b101a6222438f83b5110916c619e873f16f114fe2d8853e867b216c34e891f067a222444088910e7e25ba448c0d30e3e252c442469d90b62614448869d06821cdc1f1469d88ba0fcc22983ef058e259a2dcc2571c1516c629c853b0d3a21d20f1c1e30b710eae2d883aa838b07142d889088a7f14fc42b498588ba0074015802508a600bc1f7952d295618ca298c7fb0a6116e61f983ed0b7114c629885d70bba26924b7c5dd11090a3614682931b350cf61f983ef0679259e3fd863692bf0c4498a469d87e20fbc08984c8866f0cdc34e495780620074012802f10da21dc0d3884e92a7093c42f42ef85de0262490c179241507162fa81c488af143422b490d924224324a7c43124ad22a62b488a8928f00ec984493f80ce5082365d5030d9524ee01f83fc926311fca8e492b8afe528a491c2c9207924865488a8e876b1a2c1da407188fe01c248fc3b1280922861b388a0889f10fc227491d88ea44c248cc56f24e124567e4923e922318ac8e9477f885e4cb233cc0c10efd115e33c8456921b01349164907888e2e1a47dc14d1b5923e60ab93ba91cb0fcc1f787fa838b0fcc1f785b10ba226aa0dfc1bf120e23ec0e288f891c310bc21c8e3a915322a4392896e91b722a44b148d78d160b0616084ea91531cc4393899c8d331cc415645b98d3216e244bc3f31f61224e1c78ffa9123117422987c9875a51f23ccc01d01720b4405f46b1875a0a9206dc0db01a60fb432886591e95065e55b8196838338841a88e8c837f24740df81c1127d1a1e3cc8293051a365a2c9c30f202514c64d585e713410eae1d589aa81b7034c06d83ed0cb6196478244eb8d4e1af4423438387da0fbc048844885df13ac04a40db8706036c29883ef07e6173422e82ef0c3a164c2eb83870bba252c4d2459388ba0e0c06d853105de18741f983ef0b9a26841c385e7129626aa298c3ef07e6173406983ed06160c545d38baf177a0f7c1e5950a85df034c06d861b16d614c41c183f126661f24177453187da19145df42ef8c362dac2988031003a0bba298c0d301b6186c36183ef07e6173434385310d62164c2ee89b08b271c7c2c98953058e08d449546b193561c7c4d645938e3e164a06dc0db08a6117495c83f307de0b04416830f0d62174442386bd0c650b06185866f1139036e229845d25720e0c1f680db0b7a18dc84486331f7e17842ee85d7134a24344a982c10e76247c4b587c906d6)))) (q (q (ReplayFast.packedGroup 6 0x36e2434cef30c9e3aea433c4392215219613594788803100458f485f80be00f421984690362094c90f80aa90b7120c54d47118d7e14722a7c54f0ab21d0a00ec01d0e21215e00e951690a700744764111803a044208ac01d0229041600e8104909f00747f74847803a45c22a6c01d0a9920ee00e8b1883b300740ec480d803a4eda3e2c01d26511ece00e88fc8d7f007435f4799803a499a3c0c01d12211d3e00e91928e8b00747f3473f803a3eca232c01d08c9077600e81dc806700740194739888e41ca173c01d0d7e0b9a392c94123410e0628b838124ed1c8e3ec876904a64b5238dd25522dd1b3612890ac8d6f022c3de46ad8b7a436a353d3df0cc61f3c2f08b248d3b165c87987be8d37064c82c4699a52e0fe234bc96922351a56145865786a2141c0bd91630eda1dec3ce8657025d0eae13d85ad07551a1e7d687ec8cdf182448e4657801a08f2312c35103621e022edc42b093a1bfa115c01d29c9035e00e8129090e47a403080432232035c05090171632063418881070455175600e91191fde04d497b45cd8d9a0d8a2d8c4fb0ad614922c0c78d1ffe090a2b1c499266515762de908a8a7f016428587c30b0243340b784b5018a23bc946453d8d52512a29bc27114b114d61299114870709441c145318a7a4a32294d22b261513ae01c862e89d3404426e930a894716f437d94f088bb1c24101445ba3521fe2229c50b16fa120c4ca4409a5fa1bc2200c45f16a50fce14f80df05b10fc6285924c87df0854a8343ed8dc2386a1d5d30b093a267c0a285288747162484a916a8743007487880a3053e121ca148fef2a2a1afc47991c306420c3c18d851903890e4e90a88c8870f056429243838526533485643458cda147219ec0e713750b9e0f581e9036e1a6c34042e585ca0b9c3a2433b877618c4812433583fa23ca194c50702f6152440788150ef61dcc097800722350bae0bd8479029e45ca174c0a50a36413a170c495092e459c53f42c18d2e419215ec6471e490ab624e8408850b017c23a90c9000645d2102c33b03be4b5a0ffc01d03fe081401942419562400c5564235803a415492f8718840f2ab44798ab0838b06343fc41bf828e26020cdc4332355036e22192fa803b071400e80db07da2d14a8681bf0c8e066a0f1c70b0c71071600e83ed1c6a194c00e83ed1c5d06fe00e845d07da114c391419b803a0fb45da41978d0e3f420c7c0370267055416140d38d561c6a05fc6531e8100c6234949f244e0bd2017d2250fd900ae1d883450e720f7a012c1fb0c6d00760cb802b004a007415680d2803b0094015944109d200ac0cb8025057a063c1c9868b017e00bc44b85b10266024400e803103d602cc0998387296500be0158197004a0af4103818f02660e4c048802f017e066c48781e3037e07120f1c235026507160a2813303c6071411ac0b3050d081e17586c30679078e09983ef1d8a388458b8d85151a197467b80e31c1500be012802b28820fcc1f88284804b009405f839502660b4c1a093d707c20ba41ed4025817e0e548a4802507c225bca8693d6804b00ac0cb802501a60ed41704025826645240c783ed07de0e0c1ec83d308a6065c09982cb0056116c0188025005e158c2ae92c90b62081a017c3ef031e0fb4160873f08ba04cc165927908a6065c31c80bf031e116c1f9802f07de039c0f18143159e0c8412041e38e7e0e540b486d10dba0e8c42340bf8056065c0c7842b0266117422d8453005e128c19480bf057a45240f1879905960b441eb863922de49e411a8909032628cc36e874b1682211a11ac8b1116608d445d42418baa0eaa0f1c4a327ad02fe8a480be834f0ac49eb40bf86521a94251845b07e60fc4017833d12721b0c3688141017e278c329832a817f069c05f8329067a1b0c35b83f10d4a0fcc49c873f0e3a128c0cb88d1117e22ec1d093d7056209b4120890f116d069e05f833d0d861adc1f886a506520fcc49c873f0d161c742518197026652cc4d082b1059e234445f88bb115a0e8412088b703c617ac46540bf867a1b0c1f886a506520fcc49c873f0d16128c015818f026600741f780bf2966268415888c7116222fc45d836b0802069c047888a865300ac0cb818f0266116c00e80d305c20ab4352868b0652452442384e3017e14dc19a88d10e4a231a251c02b032e128c27580d3076a0ab2275c6a509d34524a8644a38056065c099845d08b6114c15e82e101a61b8437191492a1a1aac4ca92b912de1e641658b351166234446388c30c4a14ec5f543a38266024435483aa8057063c1f683ef0892063c099809109ca00ac34e439387da0fbc224438381c611221bbcde31c160544709433d8d4a1a2c423432987264bba160c08b089107163d98945065224b20cdc3f307da50720cbc18f02660e0c160802b0336065a015c01d0056009401783ef062e52ac0e242c18d161ccc160418f831e0fbc470433588ba114c545903f16fd0cae82f8e20862b056c9ac42e9863e0c54a8642e192ce17344d842bd866a1d0c06941bd89f629520cdc69109d5063e0de8959033625d4099845d08a6063c17082bd056e240449288e50c66248c0cf88e885c3066c4ba81bd12b21cc4069818f0e861a2c4c183a328820fcc1f891492a1a24e434086b70d8625241208935034e4d4444c418fa29206f44ac819b12ea) (ReplayFast.packedGroup 6 0x20ec549c6e1194d2a3e1d1827508a22a3c7e28a930dc219646b84a93a11a472c533876f0dde19643708c3d22d63822547c3a3239611445478a93159e438c06f86131c0e4a6c71b8c3b12de38a2567c6471add2a4e13a91cb014221e441d90f11ac630346b5859712112a3e1d191cb081a112422880a114ce1dbc37787df073219645478e37152e30ea547c0c110761b84376818b20422a4c72e43a38cba385c32e83a308a253740448df7210e2d9c615916b0ce61d5470c876b0456299c6af43a38cba385c1d18acf202e037432e84510142357c02f87a50c8e2a3a567c65d08a202844eb4ab78c8e3c32550c6471b412a6e2cf939293af38346fb80410c8e167c70c939313ad0e8e32e83a31c2d29763238c70874711441d1936d0cba382c0a480a11c1a30ac01d835114ba191c9bb8a8f9c32275e41d8e148747197470683a3185525be128859f12dd0d9e1588367078e0f8455349bb8a5e213a4c4c24b02551146040898908a219743108e12935719bc4d544518ca602046f6865d01122624040845116f6394c70982750b5a14a2228c0811312197461a8e011c2645ac22889d70ea926c682684649357196472b4989810226ac71849558cb23d5a489c65d1e0d020604089130ca637c2489c9b11226114423488250fde02041f48501282242dc6b6445181be11447e24913810226ac48986531d25244e2808469104a1fbc1f489ba810326c44d58469239609d40408de71f8a20943f6876b0fb6262402c86471ab62a3c48987a512a9262613a8fc50c2a02248e580a1181e2c0402f87a507322624626951521e12a3e6138de1032a356a040c9b104ea11a42808a8f133e05140404a9195423032547c501135611a495f80818af202044124a7f8ca63c2a53cc6531e4d297602c84690efa1bbc3ef918c936326c44d584690cba38340bb9418936326c452e865d1abe4e5ca2a816704fa506252ec469104a1fc4377865d1bee45ac61549bba16e38d24d5c9ab137629746f68a791ad2037c80b86531ca529e6533876f0ca61bbc3ef8a97132d29764dd89a0946719746ce49e18c1207dc241846507361ba428989e103dd275e3b58a671ad126ee4d58469104a434c4dd89d70ca628365069291239635b2506d0e31819275ea0889a3184d26ee4d58469104a434c4d8865d18564a446af49b188d220943f6876b28223f441458de2935726ac4d889bb1ad2191c3298e5510f2394a4ddc9b1135624d432e86591b3a386c3718167272e24924d8c9ab1bda299c3b687d10b1238024d6c65d1d7526ae23488250fde434c3e885891bc230a4a0880431aba2c5c06e8987134b059c05c49a18cba384a1d1c3a31bed267622489ee933343c48f191428d2f017c34b49979ca6472c61a49899892472c7574749907a06c43a4498582e2299c1a888e50ed904ae0b88351029204aa4c1cf0d10763c224c0c65f195925fe3298ef112de327a4bdc059150e1d5c3c7897584a24f4a4b7c059150e1d5c3c793d285c70b8c874496b8cba3ad48b58c6492b308544ac4969950e3bca4b3c03912c705c410a8abc92b306c47ec49578cba3c2a4aac60922da1efc2418e9092a7191c7cd8ef10b12510c8f18f9490271624a2186470cba162478f91e31e45066e2c487d70f9e1e4c3ed819b102525263278d6e928b11a441290d3187124d632e8f2088bb120c22e4925881a02241fa8449014211a4492891f21a6197432386590c763c8c7058ba51e3e386c3048487109e211c0fb870915ca39f41b1820306a209ec56e859f1d7524b633781f70de524960769017045a50e44f748d791ae363a491d2611191247e32e8c6a83ef120c0fb49178a2a1192489cd6f14ce37ca488c4851d91243e1de920c84030a2452140638046018c10081e69117145ca3546a1907a385a0fbc5150c2211920bbd16920e6222c87f41039c6e15e402f842d23fe00c4a0587a50fde1fb4350817502ee1f443b587db1fa24ba40fb81031875242601d93929203022c65048fd864a0c7c0c4899891df121c05184ab0a1615fc5b090290c1e46d42058019002a2f9c50648ed8afe157a474c0a310762c5a45bc8b718a922c64588c8291cb1dec3ce812a91c3038c97b48db819a20aa46bd4d51c49114e02f842d0f4a3bdc28584830afe4cac3f6949f0afa114c77f40d781ba035a468c0431751232e30993d6918f15cc3c343cd879a386c1e58e0a91870284285848508c922fe2be85731f4520762be85731df50996132815710390a0604593970502515205bc0e3016d22ee04591cd1e1122de6c3808b1d6922ce152823a816f09c40ad80b6916336dc0458f0a915b2c5c6c844fd853a047a172c3f50b360f942248a2a8423540c0ad80ed21610656a8287ed0ed63f443ed898903ee1a8421a8469251a1fc437787ef100a0d840ba817700be1e942bc83e900724adc8ab82e50422065427e48a9853e14f244cc49d0a45225e24192bb1329224661086131951040e1f4803b248a4c7417291910205223600c921091170514444c49d0856227a442c42d23fe010474448738c12220465f88730f4a1fb46a3949f0cde15f46a64881a85216f4018857d0ae635349ca8d4690fb120c35f886c90f309d406f913a90eb184c72a487380be1e943df84831a8d0f361e383cc90e3010c06e80611fbe414a436c48325723fac2324197832e)) (q (ReplayFast.packedGroup 6 0x66c0bb808108d2191c8698acf0c76037c06694751cb5114e08187130d4205dc47086471876191c01d862f1c0d040e219819b0ca605dc04088db0206114c3768d6c88a7040c04081770d4210cc0cd88db0e26194c47094591c4e36444b78c2082071c4c04086a10866066c288865302ee2384229914900be1e9443a85370dda00d4081862f0b12329424194ea90eb1a842198713033605dc04088e108a6194c8a49459020601043178c388e2702040bb84530ca610cc0cd87130dda38d2389d4591c691a86040815d0a5310cc0cd445382ee0204025845304da4dac8d6819a88a702040bb804b0a6e10cc0cd851102ba3e9c862901d0ca611468148585081105de2198176832b191c70c41778cba02040cd815d27d645a405089d727d6066c040815d095635d2081c0810142114c76940818102194c0bb8075132e05dc040819502064f5c13d94551465040e0408b2508661144081805f0102211c32e87a51e3d05de219865308a202040ca81771ca6405c29480df1ad114a602f87a516322be20bbc43308a202040ca804902ee040c18a8925122505de0ca8081011224d413d85ad16f614a2081c935010306540248103010209b407180ba810310cc3298103032a11a404092910af220943f787ed0ed61f6c0bb8d6d1abe45a40a28949108e35ac27d94fc82ef52049ae86a1107a38544238e18820705dc0ca84690e26194c2bc8433091602043f6876b0fb621d44a290d3141a52049ae8c37108e040a43ac87521c6358a43ac43308d215e424587ed0fb61daca40935d020638d44238e328e2705dc23485790866122c13b90d3050109de32e8e0c82ef065413b89a302ed0eae253849a84ef194c0ca8177086602042198469081a15e424587ed0fb653b413b8d6d22da2a4213bc43308d215e424587ed0fb61dac3f788050112520402f80c525d24d740b784b5075609dc0508b831cbe396428b81f70e8a120c46e856709d23efc2d380fb028505de329817703290e8e32e8c6e85031974615417788d219740bb8e16832b10cc0ca42658e2618e20cac19504ca0e8c14091cb011621a63298dd085030e8c1408265032a10346b480df10d2112445d887910e922ee1f28a2b0b3e52e2434c0df00963f148e4824712fe167472946cb8c8e3c8a1d1c26513410a0613281951b1a0a043098ef310f2194c7784281935a09960ca819b08d20a0436582b1074615e441287ef0fe21f44377858922d609940458613190a21e432988b084cb305c8e580b715ae36dc1328da287471b2c140819508d220946ae808b07451b2e1408195033611a43658869104a1fbc3e8858912a2037432e93d71176175427d913d1e19254623488250fde1f442c488ad8cba365a434c6cb08d220943f787f10fa21bbc2c4896a8d97066c3658653115a357406e85d524d51b2e2348825074730a48698dfa85030654329886905020e8c8e5808b1ad90e8e234819b104a1fc4377916b0fde201402583a329f647240a280df15ba211c9908c1e8747066c0508c2111221b2c06f9049090e3294858813508ca17f449142818ca606540cd846907d20e8c41287ed050225448e680dd0baa1974a018e1892a319746af4281850235b21d1c8690ca602240258195033611a441287f10dde45ac6068c39062a1974705815714ba2c14423884f18da146428d83a30dfd21a6329804b032a065c6ae80df23923812409c65d1d7d14fe32e8c508747470c85e41978cba37da0cac19b0ca60e8c0ca819712a6204c5a0853e902721a44098f0712a23d524a9c653074606540cb805f0336211c3d28e50832f254c7a941958c8e065c0ca81032396397a0cac19708d220943f687db233616f43b58fd105121fbc3e8805f0c8e1e940cd897b032a16244ab8847239632024abcf5904761c2432c8f5e832f11a441287ed0ed61fbc3e886470182255c7038589032d255e23488250fda1dac3f787d100be191c3d2819b12f616244ab8847107a3c224bdc05f0f4a0e640cd43a38ca60e8c4bd8b01166a2d0672a8673132d2cd61d18b01164b191c32e8f229643191c7cd4b018746066c9e28b011633211c7284b018ca60e8c7294a8f8cba3c7a4bdc3a31c0114fe02f87a50c8e3bbc4238ef28747194c02f819b08d220943d286470746065429f897b1cbe472c61d497b874606544bd91cb108e30da4bdcc3929f2396229fc7ed0ed63f44323853f0516386229fc7ed0ed63f441458e17108e38521d1c6470733381c70288471c05066e32983990336191c6f9419b873237c429f83a303360e6422880a11076423488f85971bde24246f3453f83360e6429f8de10ce637ca29fc3991be20e8c0cd839908a209d487886ed0b2e37844bd8de483370e641d1819b0a7e472c0458d7e8a7f312c60788790c2631320cdc3a308a20e64050805f03361c040718c4b0f4a191c624883b1899066e1d1853f23960e642288e730086038c05d8247033626168438e348a7f11441cc8c4b0dc2196462743a38cba378c1ccc65307310b9630a82e487332a3c1d18451073230e402180e30116238429b80bb1ada0514713824713090e661cc8d6d21c6037c3098e052536397c8b58e2720921d5c0a4825106a205bc472439988d2299c3b6876f0ef61bbc3ef916b073219647028e5f1cc24db429f8e2727f63962570c65918492b763238c2295a7) (q (ReplayFast.packedGroup 6 0x22429a8081110a25ac4bd8b47198634ac6a7829f11de54146a4497b92d6221437f819b22d611a421987550fb64c6c2de853501021824a148cc1090618cc384896f8cb2331a4b5c8850dfe066c8b587570fa2438421984690eaa1f6c94684b5263616f437787f10ca6022401c82150a6a0204464855312d62d1c6618d2b1a92355c243829f095608ec31b870508be183c0d88fd325c203c48d8496ba85232fc3708cc6910b194c29a8081110a344a4a4c6591aad2216229819b00ea08b437f82150a6a0204077865910b222142b9865d1a1e20ec68848bb9aa620ec6a648858cba27c468785851c351bfe040819b0ce614d43298d5509bf114c32c8d4b0dc23562229c19b22d61bbc3f895048337114c29a84330102137c0cd8bf30c8e302437f8c050cde252237fc08109be14d40cd88bb17e5066e29a808109be114c0cd8c05110a184c60493951291066e26f819b08a610cc44286ff09471824243829f2852128c31c46ff886623243f784fb0a6a020437f488589be020429a891c8dff44f460444df8336114c37f84df110a25ac3048047011214d42198081088e412c20285a30cb213843f6876b0fb61efc7e8919b09060a242de8b431aa6441411d48858c8e14d442dc08119b9137e37f819b08a614d4219808108d22214304896b12de137c245885b1a5125be2bc819a92d71bfc45dc05f29e9221632385350102221469646ff8336147c22980890a6a10cc0408469117625ac1fa80470dfe25bc0458b292a4e3304a7f884715160594460496f808e02242238405093a15e424587ef100a25ec427896f236d25ee5948cc129fe03ac43746ff808e111c202849d0dfe32bc4b7c51f0112121c5458b2d120d25ae0cd8535010225ac0458cb9110b167c442496b833614d4040857909be255e32e8d08917714d404088bb0c8e21824a9d1c30805137e26f85888337066c29a808108a6300c4a8c6e112931964605494580822a6a48ec65d17f1217e3238c08833714d40408cd70cb2191c42f84530a6a02040cd858919ba1b84294419b88a6217c32c86470a6a02040cd908700be14d421980811a5e19bc3d28d2890bf14d4040885f011632ba42fc0890a6a10cc04088bb0cba19646878b31196a386c42f80a316fa01042cf93931a2122ee29a88b78102191c32e8d1488a714d404084530ca6301c29a8081116e022c661805f0c8e355421984690cb2355c2709229171e1e940b78cf1176e353a45bc0810a6a344a430cc0901163312389c7c307e205bc25a90a523dd114e9eb85350102194c6038d4901161c4c66186470b12114c6aa419b9a96066c696485f9a1e421c6844713980e421c69546b798c2022c6c9462384c61c8a29ac62316ae14d21ccc3991bc114d631191fb0a6a1adc38986591dea1b8c0a98ec68e2747ec37694a08d6f14d43298e048c4714d4311865318be1adc32c8c630dc6521a35bc5350c46194c62f86b7086611a432c8c630dc6314c0ac862790c202b2311c6270116188c02384470d6e14d432384330cb21c4c202849d1c0e357470486e30cde37e470181590dfd1c4e32c86530116111c219858d1dfa364477f805f123a1e9477b46b78a6a1adc62d86530cb2317c3708c628d6f14d431190871c01189e29a81968c4722dc937885f0c4614d432986b70c4e10cc389805f0cb23bd433787a51ddd22de42f82b10c4614d421988b700be194c35b8659128a3b5a42fc6270a6a252442f824d117516e612685b890bf252429a885e9293189c29a843308d2252432e889b0af23aea4a4c5350cba3ad2313c6590a6a189c32986b70dc238224a2c66f0f4a3b4235bced30d6e317a313c62712031964409485f849a3ad2409c65d07d9189e29a86531025188e29a8647086611a476a803f0c46027c77946238a6a191c3298efd0dc2188a29ac5350c4d1c8e37086a18dda38aa313c85f0e461a8431384330ca6022401e864708d2103404f8901124a307464f8b150742091c44386590ae624d66519395193924960458d68920324046e948e184a6221a391c85f0e4522c63718e248e471a84313803d086611a404f8723011631fc2cf946f1f9d1c8e2348433007a027c6d987230b111a8631384690866197401e809f1c25189e42f86a1210e189c219803d0c8e11a4458892504c624d40518945015241dc3f786590c762b4c4704945828e309c288884f0dda31e249ac6ed18292496219803d08d202ac3af86590fb6237405188e110760a7ca148487109e48342de850f0dc20bd438c8051077a40aa470d0870dc232b246ed08711b71b8461248b1a10e194c6108ca904a6028c3298b1b011200f4443865919562df42b98ca48d43094c313803d0866194c32384690156221c3b186590fa6162442f82b1116215cc3508c17190a321c9ca8c808d43022c3708dba8c4f194c31390870cba19641f68c6e8c4f191c129803d086611a4443865d0ae6189c9eb86a1130522ee9378eba9123120c9d445318ed61f6c29891ee90eb00648b747139b1a022c62d46a1885a11a437686e11c16386c13194948a5310b4040944323c6354a229c42d0102510c8f18d4e855b1bec906419ba10e30220bbd077248d040e3048b1e819b165c1564081810205dc066804904da4dac29440cd82ee1a8447086530206114c066889104ea02f406f8adc819b114c08187130866) (ReplayFast.packedGroup 6 0xe0466443a38ca6066c1d1803122da14aa1d1c381050108de2dc80ac8063194c04083a300b210d4234918f074602048368237006202040a98e1c846f08dc0188e34846f1bb411b41a38c8e38da018c6530746189c04081a320ee4b5421983a3086a02043e8893b0b2e41dc96a824700b208dc92a895d0ad2175c01846278eae1f7454b41a38c4e068c04082370dda1ef44658e5e834702041d181a30fa2253a0d1c081046e1bb43de83a310be051421a8469255a1274327949f0ad2494484585bd26361f843ae81a28c9f444c1d14627846e1bb49eb43a387460e041f683a3046e0e04370842d8cb2321a1f6c65319050e8e04083ed018210b43de83810ca60e8a216c3ed046e0e0437086270c8e30ec040842d033609bc01f8381223e26642cb865910e6329a313c901046d0fb61f68081085a1d2c295c38118710fb611b83ed0a561b841c086470cb232b2295c6e70dc21b5404483810336447c2d2951f15c10fb611b83810a56189c1f68c708c4f1b841c0864f130114ae11b842d0dc21bb41c0840d0cba304c7058e1b0146213c41d85110a5611246368c41204215c456d42378d5a08dc42d8679010108de35680c10702020411b8c7f007e189c3de877f0cb24b5465182570dc631da313c081070244b463542378d5a0e044428237190610341c0920107022214040862710823212313c381110a02040aa846904b6180c05689230ebe41dc3138c80846f0e04356840d24020e0444282370cdf191c6424237870222142348609046e122c4648577190219bc64342378702221404081550fde1fb483b876b0f7e02b47e88483046e1eb464046ad912238c40408b5711220e042068c7f0d5a320c900808108d220940aa87608d5b0e044488c7f182e216c2069201070202042348613013e209464280010fda1ab4a1448918102224442f88b7085a1d2c8ad48b791222214040885f2226527c2be93a50dc6395a0d1c1a313192246442885b01020e0460e88910fde41dca37928a91230e0421680810e96327ca4f86130ae615f449a8ca0911b19747054885a4de020242fd1fb01010e0632983808e47129c20243ed8c9e192c1f643818c8e0204442808b01121c8c3de898501020224442872322b60e04843885e8c4f1fbca4288908867095c71343818866022444287230702389c04084690c4e394a1c0c885011602243918d6d0866017c04087a50336221442f80890e4611a47298e59050a15e441292291be21fb43fb816f0ed61e2c7e8844705120e0242fc081110a022c04487230f7a38d21c0c22528a20f041c081af022e2232391c19b0e7222dc42f872301021bb4492c1531c5122de42f8723297e0202391c8b70102054c32c8722916f02040aa892500be52d421687a51356394242fc85f011602046b78a8d1c6d217e0cd88b70dc2447c2cb897b0daa10cc0408a8d00be066c3d2885f1c6525ee045808108663f3c45dc6591b7522de45b8081151a38c43048433117525be085913491770204546805f09c21e943f6914b1c65189e12b8626916f022c6b4808124de358a442c88527ba1ce40cd488590b624049eb42b38cba0aca439d4431275080699c83c702de080415f485b8cba383432e808124de384a389c7510d010206323808110b514a63d28d4e8947194c66d40818ca6128c0408cda89471c4c02f84a30a3e02240cd808108661964439916d223e1b842cb86d5169e34bc99985290f4a0fe445d8d53093a009c85448738cb219741f684a290bf1694304848310764ae401389f88e27128c044819b010222dc88f86e10b56169436a951f12dd128e25180810ce1128e040887310be10cc251805f010221cc3d287130ca6353a389c433094611a441287ed0fb6466c2de876b1fa20a244398fbb01021c4a439c081110a505c44284a300be10cc0cd808122da21cc6934885886611a441287ed0946017c3d28609010222143df48818a2e5022339c6090c65128e0408caf0946020433988610102217c04080590866066c32e8d0f110245b4693485f8ca63522339c0810c8e33741f484690102066c25195050fde1034339843300ea15e486987ed0fb64c6c42f8cd927fe336a42fc5bd285203bc42f88ef12ad217e514844921fe16b42718a350bb228e2339c469086654143f687db263616f40408673116e0a7c7dd87138ca62522339c469086654143f687db263616f404094290e25128e04084a30ce62fcc040885f010225ec3298c0692f702044b5c65d0cb22fe49ca8c0a922f191c6624673810232bc32e808b01023332251c08109463014660808b0cba3442251c6530102128c6018cbf0116505a251c0810946330c603808b1a25128e0408673086622dc2518cae916f02043894673886602042348673104a21863238d4a8ce71fb404083e9116e2184309867291df41cc26e90fe8e27197466646ff8cba32d2339d1b3197d182e00c92ea8a6b183448b45318c164fd20cdc0810a6a066c66544df8cb2341a0ffc1ff2955114e32e8cf4833714d421980810336194c33986ff0a62114c26f8d551a9e3524389894889bf14c40cd916b0eaa1dac37f8fd1051211a421987db263616f429a808109be182431b88858906336226fc19b0ce614d404084de8a63066c8b587550dfe11a421986ef0fe214c424546ff8dfe066c8b587570fa2438437787f10ca6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34fa2e3c5c70b120204018871928f638bc018842f0d3a3f3c13793ae8e3300c41398e2f0d3b1824018842f155e4a2c7e7869d0ebd171e2c491490102103411b92010b8d1a6627d86988b8f1c640188cd5014209d487885970d2224b42e38e2e8e3300c438c8e2f006237fc2758c328e3309cc304803119aa028436b90f11c5e165c2d585a510da171e7248921186508de01891cb19a9020611b8615010200c42e38e210b1245b43d488390062362c38c8c1a90731ea411b858922da185404080310b8e38840ac9149081a0e8412380ad0ec61bbc6ff916b18650716243829f0c124ae4a1480a32a2a11a42dc88f306420c3c0e247a98b1200c40458d668e33098c1ab45c7846e4524018840d0b1209cc1d08d668b13072410044b7806236c44bb8d8a86a7167c91042378c2a020401882371c42056425b835301521d8c3e98e2f0b1237fa25bc615010200c411b8e2102b2072410080a7081a09bc6b38e2f011610bc12b816d0892296a11bc1c90c2a020410080311ace38bc0458c3300b208dc89b8dfe846f18540408031081a359c717808b285210bc01f8aaf089230cc2de80a911ea3f3c02c875f0ec612742cb87db0dde1b8c9c38413128e20b48fb4201806238420e4c1c90062391a0e4c23710721c6410080310392171c25b8c328c9f03b44c345c7806237fa0e4c05f08ea00c482585970c9e37fc10785c71c4220f43b6878f0f3a072414581b1284a1ea22e3c0310dc6171a41cc2010f761c6402f8475006220e43b6907722ca37fa38cc237040203041588719202e1ce4076471984020ac43dd823721fe41cc06080310e7223bc27180e911ee41cc215803104f21b8c1269071140a280c64d872f0e3123de7108159220d08de10082370f7600c48968e2e846f00c411b842f1c5d08de11b80311c5e3fb46ff4237840200c447b8f47085e00c413d86090c3a16ac05085a517aa21f47c09169028a017c8bd81790ee21e249e682371f0d23de13d86090c3a16942d59169028a0284100805f08ea00c447b842f176621f441c8f490ee215bc0bc878908324f3471086e31e9d23de1008031126a08de3718e21078e2242100c201085608dc8398922846f080421788f6840308dc1008923924618540408031049a41c461949238c2a0204018840d008e111c82584050b2e129c4918609090e213c54192b904061b1c8f991c70a3908de30a80810c1200c41008739086654ac1238e470062388487f849d05620564838823718361d944278ff7229d08060188e470062359c49a86150102093410088f7806238ba100c6090c2a0204053803125aa23dc3b387650bd61eac3c486e31c420ac40188201078e15bc15f8289163e392249ac0310b8f196c72742e7890e028c2d686090d7e43fc253804d21d6171c173443592be22ac21a4923a2c2362a465c65b1e9d0f260188eed0792224245bd2cb10b522461258718910b14740dd8499006521ce21990d721fd217e304951522aa119242dca610a3a19b42db48378dc645323deca6108c91cd639a92688ec3083c02f847510721db43b7878f0fbe48242f494ac8e33017c23a88390f521dbc3ef91aa8cf348cc31b46638b7241521a2c6bf068a1bca040c0810ec1176632d8dcc88d302948e38464810302040188e4a87033c143318eb886db4ef47f6431783da164455a40818cf202043dd836d070211a42068317109e1f841168031042e176498590110856138c55a85bd186601643138fab149e37fc8b587550fb60bd42388e49108e0caa313c9f30bce27da2ecc40d0c360c5a10bc21718d2083c62c4317890e182495c884f133e403c30e8167238e0c5c43f88f3019e18da234c27b0c4d0e061b68609090e028c018840d04fa1b8c95c861d040616e435f871916e654521b6c84f0c12121c018840d0bb2388423487e10892480411683810f7a20dc10b881713de3eac526832b0a360d7c552836d06e22a9c1c68aa2906f08b4051861b0d7e1bcc3458aac88d3213c30484870146405c13d80dd0c3a2cdc2d586bf08d21bca3dec7bd18d11f8624389af272e04d40b346b5837600cc24c80fc8bb300c4206827d0dc651542249201070201248b487e115921ba41cd81e903de1ad42c88acd0bb22b2a3f0c27d28aa2cdc3718609090e028c20692b9040616e43568234870308b454e821707021ef663e8fed18b11eee0188cd4842f085c10a8eb88eff085c75546ad909e007415743a1a8521aa41d0408181021ab43b0c0311acd1ab60188e4b0cf300c443c8cd48c9f00c43274081810219e21e7c03b079e0ff233cc0311c22193e1248dfe8103020412380311c96189e304952a8b8f257c45581b70b2a171c21acad103dd02060408031086a359a2dcc31b11e6240a21ac03119aa4f5c03a8247090e028c0188b370c12119427c8469086a3c64295c65b1f0d10d601884351c2111a630491690d9e1b8c95c861d266614640b34435a2d205140188e2f0076418c3ab8805106d02060188d670062091c1c084350102326432d86e319350e8e1d18d9a886b091c1c083a3849638821c0cc6928aa3432040d29119a900c604083810f7610d40188a08833719647d240318062066c84683a315f110d632e83a3070200c4040819b086a394c88a86591cc2095c3728e26886b45b48468e128867182413c952a874702045ab83818746) (ReplayFast.packedGroup 6 0x4aa3d7c75f1f921d9c3d08e9902563cb23d4c6591a751e463c88cfb04ae3b123c8c2530f5d1e1e304909108fe1b3c3bec8850a3a125488b47498e9220a23b0c43911351d2613194a68e33154c68346f98ec61f4c433469d8cba342a34bc83b1e7d1a56479823a8d1b05ac0c988508bb311ac2378dc0896f08940228063107d107e02384470e451066304848315ca1192114c03f27f90816114820522a2102a20ac06501f200ca1f5c27926050e8e35f877686db49549174201892a1472040c511109d004e009820110f20284018860901021bb43cc94591c42359c01887190eda1dec72493fb1bd508060098031081a1824100836d074632f4051829f090e483404086e10f8a16e488f43a38062004c100916d06da349459e9149081a182404093bd0dda1b8488f8e211a8a16942d586d50bca41fc3cc8d3f07961a740bc85750f0a06b40a2841f14610db61b68031002608048b6911f0b2e51ec4b28e2e840308041b6c6ed01010806040803104023352168c5752771080610080a50c12144442787990062526ca3d82d11b1600f425b80af0ec61bbc8b5908718350b4601882d10ebe098405742d180be00c43b5917b1c91080604080311c4208046758e6d04c600f40098609101202bc3af87630dde0b446be808b22d6311a168c7db0ed611d402f871923de3f44241850b02de0a2431b85bd082a12d4476420184020202162d2d5015e00f476642018c1208043cc8483006238840098cd5029a526c0b1885106da22bc45a82c505a2483445e88d306d222e2130c03d1bfd08060188e211012004c8a4840d02c6080414f8487011648347db8261038b0a7c243920d109e028c0e286e1046a14b41de840b002a3ed2130ce21089248041a88a6a840300c46b3803119aa00c4710814d2936392434b8fad00064402009c0310c12004c10080a122d209ec024814501024dac52c87990dc238841308e7b1d423a9c4dd8575083235f2130c01304020204a6e826085db012480b80a105da2cdc04187b284c3004c10091690102012413d8a590dc20f8401883cd1c421824050879926d609844dd8dcb03160e8c0b98a8484c300c4708803104c210bc448420184021eea009c013010107263958a72802700c400981c90a22213c6b3436d8dce0c1a0e4c0311c2200c46ff86090402004c0e487bb01421e64018840d1ace213c287868d1c420d8c2ec836d041a2f6c5ee8ea104560d4411683ea8d1b2ea413e804b045a085c900844916150db620680310392080400987bb1ace17641068e2104ba1a345c98b910456415c116920108920db452680b315391a3620680310392080400987bb1ace38842ec803927f61edc3be45d9909e143c1b18e2116222c3c623822b06a208b410b83eba4020f262248aa486db08b410b87be8393004c10080310c12072405080430f322ea406b8d8b1b96421c710824b1afa36c40d893fb0f223f820e4c031081a33f41b690871a49004e01880131c21070607680bc802703041008031081a07044238013045a085c0e4815d01da42c43df41c98062085c67e8d3f180200e421b8abe802700c484387bb0086057418a86e11c42092c0098031081a3b345f683c8802700c400980411c5d004e02f83e9039247bc3b681b10516004c96180f12485072602f83e902de1be40788748838303040188609038208b410b81c90f3202840748858839300c40e08217045a03040c580ed13aa05e40e441c1840200c4304908703821e640508cfd1a4a09241f541c1840200c40e08ea11a7e010c38c8ba90eda38843bd879d13110706018817923de1dc43c481c10dc2175412e8e6d1dda05249e641c18402421c0e088d1006233f41f58d24838300c40bc91ef0eda1dec8438e210bb23a340e0814926ed176601883eb0d2a39b21f5c0410ec109867a48e8d1e9e15d43c342018f5202041008031210e38ba100c83d07d6020410080310dda3884130868d0dc2176241ec3eb0102080401886ed1c42098496a875f0ed620f40188e2102a6029c075808110da1c646e5486d8c121e640b18850907b211c41e43eb8102080401880a7109e144443686ed1c4228c4945875f0eca3f243c486e107d6196c75343eba6ee0fac82e486d8f520204100803111d21b8442fc65b1f1920f68968dca9073249c9fd47a980621ea470847e1828e37aa3dfd20113391ea60188c33010200c483882610bab1bb471045c7a2f63d222c4c7e305590b0e3048d6719aa028c243804301ba11944c387e0855b121c0b780d1055a151a11bc0dd0ba9020601880811c8d072623a8031192e3a847738039086e258a040c237006202042e381c9040245b42c482c31bfe30cc6f58215086e50d22c4c5c70392020411b820122da452401882c3276637fc01e80a90ebe1dac7e88289008e1824018840d050a1c645c9848302061efc31b8ea70856424ca7f833500ed0b0e2e381c9010208dc100916d00be11d401888471bfe2abc724803d058508de2e391490102162411b916d006220e46ff8cd5009609d44cf90f102ce168c3d486d7085610dc2028b1121d51ea6018840d01822ddc66a87a90142012c241885e907345b402f8031108e335402594fb028a20e42158437080a325c24e91be907300c46ff87a99866392401c94d88e33017c018917b14ce3a8234ec05f00621dac3df917b0906)) (q (ReplayFast.packedGroup 6 0x1b0e34b91df083e03f434b847f0d8633f46c58ee7007e213492346c381fa359c07e86c302aa3352361c41f0b3e010407e869708fe1b0c9238fcf0ebe10ac35c8e488d8703f466a441f81fa1a5c20f8319103a38ba20fc0fd0d2e231420f8d251b623b347a3847f1181107e3619149083d1b0e34b869f00ce110c8218169040b133c07e8e210d2e11fc221951b00ce410c4c985a30d3e011c86891e101d6081416782d322920dcc36182c0918b03f434b847f0c1217dc76686090d2e11fc2fb80fd1a4a3d1c6d888c1807a491c42688ada3be3d22426c8c50ebd17de052806722b217dc89f40fd8d2e03f442688ad239619748ef84391b0625146cf48ad8d2e22b42a080fd014220ec0218ba9109a182484884f92396197421c846f1c16230473f8ebd02e205249ef87cf0ed63f2495548c1887218ec3f787ed0fa24f7c73281491f5922b6426869701fa472c45691df0cba10e44608439282213849f68e6491a3111482148ad909a03f48e588470cba22b2462c4450d7122b621c88ad11833c7c4a28eba915b10e427087ef0fa24f7c6fb484d8d2e03f48e5884d1182421c45648c1a396022440e88ac909b03f44269087239609da426c69701fa02840218067109a20248ef8609212211fc35f877c909b1a5c07e8089103a1824050909109f2472c03388c513be477c42688c111a23a44a088f5091a31fdc3c587ed02f215cc7d681ad1d020f1c73b48c58d2e03f4044881d0c12028484884f92396019c42388c5109b10ac82184b5109a150c40788050cba382c9918f06918b03f48e586970112207442388c10fda1f8c30480a1212213e40338445208612d4426854388de05e42b9854291831384489484d8cba3c2240ec60901424244021847f0bee207423f84432a3653fa40ec60901424244021847f00ce110c343d04300e2131c35a45f79326110ca8d91c681fb1a5c07e86870bee20743768541109922f623585730c764f0c21584b52085213621c884d1ae623446bb484d8872051c7e786e10b3e19646ca481d8bee1a1c34b91df118117de34b91df01fa1bb445e86870d2e03f42a088c51b0e35e46da8da311a600f423585731716098c3b3800d110e1e4c2f485f703951a1e34b91df0d0e23a434b80fd0a821bb421c846f0e9223b40b88147109a1b8440e92e691db11bc7338e7102a605e4426863a8e9300fc37087488d0f1a5c8ef869701fa150447486ed087223b46808ce119ee18ec0a4868691db10e4020859f272619643708d5291d31a5c8ef88e889631a5c23f85410a1623f434f8993096212a42d186d50d0123a607e86ed0d2e03f445e8541118a23a44698e69028e3b0c05648e98ebe196447681471f5a23a2476c5410dc23a52474c6e11eb9234e01e952126d202a2462d08701f922f607e81e3a10e334207ec69723be03f40f188c5007e234c6c688bd1b9d234e01f929d0ec641dc3e987ef0872219ca4148c583c603f4460ccb311823302457c041091103f634b91df03c603f465c8d871b6636d430cc03d08d6186207ec089083e03f20f1c69723be078c45788c508de10e44698eef02f218eca36884c91a710e401f859f27263942468c1532059231667f8d471183010445ec59f117310e49c948af83c61a5c690847f088a10e427087ef0fda1f4435c93df1a01078e0448697115e107c8ef81e31ea2349c76788b9297a00f40bc846f22e600242f485f7246122e6693803d0ae611bc47041e388de11fc0338445208612d426381e302aa479c768803d0c33491c04f87670f264fe20f1c067208612d423f951b00e211bc04486091a5205e450588150cb21dcc32e8d2f258a3424144827303c61862457c69723be22ba45ac289241922be23788af19ae03f47958f511d9e098c0a981790ae600f444391730bd217dc89440fd8d2e111423f951b00e202244838b7f01fa00a40dd48af81121a5c23f80670af222d422290432a3612d4457815523ce3b4434f8907099605b40c5927d1ce122be4578cf8916b11bc34b847f116a055401e80a9013e1d7c21586b91c4a098c41f48b58af2022434b847f00ce111482188af1a2e34a40ab86b910064c82457c4452a361a7c48384cb16fe05b40c5927d148a05e4677441f883e1a5a452c1b104a6221c2f4917e883f11fc222951b083d226e2448e2491231be4a9044898872229443340fd80ce111482184bf098e11fca8d8089008e1a7c48384cb01fa00cc221808908fe182495c889102d2230424488c4912311a44c94885a9324e4a440c57d0ae63de234bc69710db004c71d47b78cba3ada34bc0130d2e1eda414c65d1e251a5e0098e3b002635948a491cb00261a5c3768829172e33ec76d841f1a423b2a414c46f2292004c414803d0dda094c41f80ab178e1d8c20f87d310ce3cf2414c6ed2292472c0098b391a6615e420f8d23277a010496c8866883f412c20f87af8dae470a34bc697002637f234bc6970026472c3c88829007a02ac3b3875f0ec61e847e487d310ce20fc3d790871d1604ac794483f807a02ac3b3879308de3ce404f46978026472c3c88013105200f405587670ec641dc3c987d30fde219c79c80a509c218ec41e90870d2d20f60528f6d11023cf2414c0132396334a404c04306291f163e28eb704963b123e2c2510492382a3ddc65d1e211ede32e8e0e8f671d9c3af87a11f92) (q (ReplayFast.packedGroup 6 0x122406e80d701fa255a1ebc0ef0b0e27c217bc0d701ba016c06d80fd045a0bda1d0c0ef065f11044f742f781fa19642bc82150cba344470d80ef0b0627c207ec215087e00e4051847f0c120a7ca1480fd200218e42de816f07420f5c870859f0cb21f5c3ea87d9240e0f3c3c9874d0f121d7400481cd0bf646641978685262e20d4447857905ee055c1ba81ac87af34a438486591a5d0e8689f855919b1036e06b805b01b625ac60240db81ba035c02d891d09f615ac23593a700da11fc0448609053e50a494290010c72171415688110fe6232432c842b0872302c97d8bfd0e0a12fc875895281af0e841eb86ff042a10fc01c846f00a64adc06b865d05661d5406d8d1087af016c48e83a181ba0e8420f84b107fe10ec01c847f0c124ae404482150c5e167c6609207079e091c0288659198e2b941288cb707ae160ca9186ae896332e40df8d2900a610fc7f886590eaa34bc3b594cb0205107e1d080dd08fe182495c808907fe10fc20f801f1981107e10a803908fe182495c808908de014c95b86590eaa1dac0638289083e007c6a9441f820633621ffc3a1087e0e8446487f10dde00e410a92b7195d007e3818441002a007ca7f43a180b62fd21c9c46f0ed61f8ca7792c4840b11fc30492b904e61b5c87891c30b4616a425384ed2989037606e80131c79073e044843f24360e8206ec1cf00b60374102865d0026383a1a9c65d18cd0ca62bb8352840b0ca4102803d00260ffc425839287ff02242bc835287273cfc9ca86591e890d4e24380a30026182489f83a109f209cc87281591c3d0ca607e8204846f19646494205802630c20e7c01301ba016c5ff869d002634cc07e8d35272a1ea207ec4fb0ad611ac14f80d7087e014446492851f6a16243f640dd80b6004c06e81cf00b6004c06e80fd007a08140098d65042a10fc109c053162508160098c4518322d642378afb0ebd03f607e8013040a10e41a942059916449c6df40fd81fa004c41e8847191a370410a843f233e19640ac88b11ef103f600980fd039f322c6df8053042a10fc897865904c63dcc3718f2c837f014c06b40fd802603f421f8c3081fb15ac235803d11c1037665d8d3317fe014c2378a8701ae1d543d48d3501b71dac860810281af2a1c21f839280b7004c02d808b01fa036c11b804301ae4e5ca2a80dd048e09f471081bf163a3b620dfd053051244640b7814501ba010c58e8e970c4a3d8a06dc0fd1bfe06fc109915f01b6016c84380fd01163c1432d86e11e9d036e0df821301b603f48af8dfe837f03f466a40db81fa37fc0e7821304be00f410281bf01fa2a2c05787651fee0ca48ef80da86530ca472340db80b606fc9d380fd090e028c5ed8f491326036c34f85a30d7e0b02194d0e7093a1a7c717421381fa016c0458e10840b073c0df80fd00b6121c30485f71e8e3b3430484870bee22b430484870bee022c782825f007a078e0aa80af0eca3fdc99041cf80b606fc9d380fd090e028c59d8d250d3e264c25386bf238506fe43680fd80b603f432e808b1bed03f602d808b002603f411b804301ae4e5ca2a911901ba051413e816f10e210ac0df8fed0116382c04593df0f9e3f2458e8f11287a39e20dfc65d01ba010c58e808b10e2111c78140fd80b6022c05180fd03c600f40e78213007a167c21c8fcf272606fc0a3883b1cfd073e32e820500b603f403084452086131c03884871262477c9d380890146182483a80610116121c0518609039e011c35a913e8587539c06a4291885623220f1c20523be078c02d820501fa10e49ef865d0fa61fc43e787e300c2022c67188bd1a21078e10291df00b603f4102829103c6335a148c65d0a3e022c24380a30c12342434f913f09221c42109c6f922c90816009805b0cba022c70740fd80b6004c07e821323be020404580410872219c3ec87691fda0812109c0fd00b6020402088670fb21f4c3b487f10cba10e40459401248e10e404593d8840b3c4494e8d0a81fb211c02d808b090e182407e85f7010219740e7cf091e0e186468440fd80261974044808b090e3c0c5cf890680b71a5c02d854101fa02848b3804308fe019c222934b20862d448dc846081fb1a5c02d80fd039e15043f08cd4839f1a5c8ef81cf0d2e016c2a080fd040a39b467e8d8b27963b9a102c69700b6150407e82050baa35f46e58cbd1072273a102c05b0dda1a5c07e805b039e38842a0847f00ce111482184b5040a4a2ca4d87670ebe1e847e4812b1bd508166758d3f08f20d4412883290cae1bec45a41cf839e1a5c02d854101fa1bb451841cf839e081402d80fd16aa12c46d8420580b61bb434b805b0a8203f403382130d3e110c82181630409084e7108e8d1a4a3b0c3d982c4839f016c07e81cf210e3b320e7c69700b6150407e90871b623a346928f49007a3eb43af935483674bc43c6405b80b603f4723405b8d2e477c0d986970c12016c050909108fe019c2229043092a1c420d9c0fd00b6202471088470d2e472c053847f088a392416181790ade1ae43c293391c21016e20f80fd0d2e1b0c6e48ee51a7a2abc8ef805b02f23e0202dcf8108f2167c0208bd317ae11fc033860925163f3c8b987670ebe1d8c215800900ba016c3c9876b0fc61f4c9a5904301920ffc2de84b50512094c31c8fc3039e1bec10986890a920a440d985050a05) (ReplayFast.packedGroup 6 0x154c3708d94838b04bc04480db0a82361c7348b2b25ca0a241098ed0825f022406d86ed087e150423f860907ea04bc12390f10dce165c2db893b1f9e162c3e786370ed60a245958d73029a3612097c08901b610fc4d48a410ec641dc3e987ef12761b842cb8d950332154c6c7405780b6015c009812f186106ce23f860920e9063e41d8199004e0712097c05700b604bc4a880d682fb03bc161412f889604bc01e80d700ae022402d86ed031e06cca43817d08d61bb42a080ab110e1d7c2b881cb050223742318fac85031b8462741cb982e310c9868c72836711fc30492b90a8220ec0cc8213004e0a240d981c58b52168c36a871283670ab4621417d8cb22a4a097c0d700ae022402d80db0501015e02b8013038a334a02bc43f036611ac06b8541038a00e402d81cb0742015c11680e90efe27bc220841e80af0e840d980d7038a1bb4158846b0a8200e430f82150dc211342a987ef0fe21dec3c7879d0dde4adc5438b27164632dc6588009000e015402b850706a204bc0be8251038e08f417987a6889b331ca0a8cf2883f32e4a0a8ce68743035c9d38089109e143c286841f01ae07140e5808901b6255a0e5c1c501ae11340d980d70112036c87087d30fe2154c40941b3887e0e840e280d7007202243768215036611bc0298039256e1d543b580c70512084c66c41b38a82330465b8cb10332084c0d8825106a2165c14481b30395113601c86ed042a43842cf87d7216a1e4c65b82512a010e860e280d70112028c9d3884f01b620ec287850d1a220e8420f8d28874310fc7f641c5887e0e8406b8013038a11ac01c86ed0f2215cc44341c58742035c02d8013038a08b425880e9042a216422644b18026028c226c83b1051071642583a10072035c04480130dda1e444d487630dde071410a92b71ac910b601c8b331b810716051883b038a3cfa1d0c0d70742240220fd1c30ba50e8604480db087e063c10a83a100a644bc32c86228743085412983a10cb2165c37085d31b750e86894912e842720ec013847f0c124ae490686370e1e17143738712833320ec014802708fe182495c86e70daa2db438940c580a603140b7892a831f1bb43a440db88fe182495c80a32852171483a40d780b6035c61480d701b6063c0cc8eef074236320ccc0d701b626b406b80db1736004c76d80890332007c767419981ae036c0c78d8d00a633fc01b80131db611fc02d86090331063e06b80db19fe063c21f863b0fde41dca36906c831f035c06d89ad01b6035c77793950cb23bd206dc0d701b6063c65983a104250fde21f832e8743014c194c43f0f49084e0098cfb1a0232cc59780890426007c67c421380a600ec22792d30512040c26f418f81ae036c0098cfb087e063c2b584fb08a6073e23f829f200248340b786fb0a05063e06b80db08a634049ca84de8267014c0c740db8026036c06b87b701ae004c06d81cf1b1211bc0298037042604cc76e42138c121d147358a690ebe1dac59582890206082632c8ee2839f036c01b80d700260824765821308d615ac0e7421381ae004c76580891dba4e541948ee2841300dc21d820904263b72104d3951dc615dc92381550eca41dc7e78ff70fde0fda06dc0d701b608241d083ff88d64e2a1d0c65d074202245ca801f1d69082606d847f006e035c044805b07fe107c235856b087e232444387ef0fda1fc412390770ed61bbc534842d16564adc144820901ce0b62216c6092572361c6b9846921e1107e06b80db085a10fc1ff847f0c124ae4044841f003e361a216c0d707fe363c21f841f88de492a1ffc47f053e4004906816f0df610fc1ff856b09f6140a1ffc0dd1c050e8632e8ebc842711ac9254199889e2cac14486370b962904123841e81b710ec01b857907fd035e02d80db01ae30d206ec47f0859035e06b843f042a084c06b8199089a197410a843f01b6037402d84b1045a0e8478344b181ae0664226843f01b603746b4847f0c12028c14f9001241a05bc37d84b1227e13e42b9850388d6239c24544b188d600f457888e0889b10fc01e8a9a8333035c01e844d08de014c21f8215150e467c55e86ef0fe20664973444d81ae036c06e805b089a10fc10a822d151e12c46ce80e922ba27bc2208db28963085421f80d701b6037404493a70cba4e6c00f8f06889b212c10a843f08fe182495c8089089a12c400f8db2896311fc30480a3053e4e54800920d0ab244fc4aa444d88fe182495c80891b9e3d44051829f285244fc800920d0b8a13e40b783bd046a1b8c9d287791d52110407e442d853e213c80085592419036e06b842d01b5112e01e8253129a02aa216c253107d0ab69fe8c7281b70ab406d805b1819107e07392a287ff055404f81778896439206dc0d701ba016c1ff80db0ad6107a06dc4fb0ad611ac01e80db02ee203a1ffc0d701ba016c15683ff0af2107e9b1828904a600f405587670f261e84861844d1e72221a1ffc0a308fe182420f857907fd107e14f900108fe4834051803d0c124e542ac855b227e491c97d876308561f4c9ef842c87ff00f492381550ec61f4c4338c81227e13e487242ad8af20ab406b42f782b24392156c43f02aa0ab4225924a855b00f487240d781ae335a07ec4690a3643f206dc06d053e4a14156900081af036c06b80dd00b610fc10a80fd045a0e8406d82f70072)))) (q (q (ReplayFast.packedGroup 6 0x104102818f08fe182495c80a122ce06e43048057028a02848b380410112006a0c7c47f0c124ae402b80a122ce146c28b80410112016c0e3861d0b2e1a44475822d224a162c48186370c660a240ed87370426072c0c783ef21be369c12e8d9c842701b499782a1230613642638327060e0d320e3c041048e071c2cb83ef04ed071e0e3805708fe182495c80a122ce010404481b98372084c892425f942e27c40e18a34837311fc2e28595037219e20e3c0570142459c02080890c12071c30d801b8036084e36d82b2803711fc95c851b0de6449440b85c50b2a1fa431b802d003604ec06880b8838f02cc09a88448083015c02d81c7011208f4050847f0c124ae413a91670d7e187434886f30832010442d80a122ce022423f8609257209d435f861d0d221bcc20c851d0922084a020c1450c3a13e40448469185e18742cb804104be22e464e425f8af210e483741c780ae022411e8145038d08f6050847f0c124ae413a91670d7e187434886f3083221e4a7d899f1046005442d869108fe4ae4892858b2306240c3f48b4b022604ea0e3c0570142459c044847f0c124ae413a86bf0c3a1a44379841910f2071c0e5822f8a3a124445b8213888241820e5c6092572022423491250b1618dc14481cb08de2c1a0e5cdb31b6a10fca7985b0838f0224050847f0c124ae413a91670d7e187434886f308320fd442d860904ea18742cb803908760ff43e7876b0fae1e4c04480a108fe4ae48b386bf0d221bcc20c8879224a162c31b8289031e2cac4ba8da6831f00e421d83fd0faa3fdc2d8862f1ad5035e23f829f01ba400490683bd24d1015e02b8dff00ae004c06b8e3a829f44948b340db93f627f41b489fe81af035c02b8cd481af035c37680db00ae388406b854108fe016c30491492572053c0c781c704c600f410a8c1b188e325c0a69040838f015c06b8541029e37ac7108263007a053405787670f2648240ccc5970ba5053e8a480d701b6015c71082630a82066402d8c7d1d1a36c40a681b1058a1d7c7e68fad0512084c7a440db80ae388413180d700b6036c10b805b01b608b413f805b01de036e8a480da81af015c66a805b01ae08b402b8217038e072c074823d057e08bc64a8c69029e311a117c03d045e372478c825f03620a2c7e680aa845f00f4140825f13521d9c3af87a10ed608bc074814f829e26e412f82ac845f08bc6be42ad873a2792140cba11746366c73d805305d60a0211ec1c70c1211fc02d80d7045a015c10b81cb01d2216489f823d161e2c44156423d838e016c06b822d00ae085c0e582bf04a600f405587630dde016c074860908fe216489f803d00ae4ae411e865b0dc62f94156c46913e6189c2eb868b055a27d215fc0d700b6072c11680e900ae085c129827f84fe279211ecba11b360bcc21592b68397094c02d80d7045a015c10b823d057e072c78c86e30a55072e02b8e9f1e321824710865b03963e1a15fc05717aa08140e3423d847a071c02d80d7045a015c10b82bf06aa1f1c1d086e30ade0f5a1d0c6e310bd0d5673d814f007a02ac3b28ff706aa3c6c37190331c350d565d093a7003d0afe02b8e2102b209fc0b58a468503007c78d423d80b6035c427822d00ae085c077884502aa04d44dc41c780b6035c02b821703323c1463e825f13521d9c3af87a10ed6071c6d8822f80a60d520e3c05700b631f4782825f13521d9c3d087930f5600f49b1828911960afc0d881c7047a0da43718e208397205c1a8827f20362a6206bc05719aa066402b805b01ae31f41298c950396306c01e847f0c124ae48a480ab045e007c64b422f8ebe32541179497188d08be8a4820588820bca0e5c03d109e037427c8c9702aa496a06bc25300ae066423f86092572452406b801f1c5d035e02b819901ae00f405581cb042a452402d80e7050210ac03882f3040a05ac5bf89b9045e0d242f989d085e711fc30492b9014a11a489f8407080600543498425055b17148924281807a02ac3b186ef042a4adc6b341cb8ebe1dac6d880530b8d035e23f86092572452402b80a328520a7c2e29001241a05bc1de86fb039610ac97d84b50ab6044c0c682811e8e4dc479a80d6850303f489f40d79e8e035c7a441cb80ae11fc14f920d20020ef4a1485c500da4a1405180dd042a00f405587630eca1bbc7fb8ff100123f0c2cb92c10c124ae48a48e2102a6072c89f823521e21b6c1678733224a05a452741cb9e8e4c847a441c5808206c4a8083510b01066602b8cd51096016c02b8c32825f23e41e5816f179a0df206bc4fb0ade151202bc01300ae04bc06b86590dc23b8a097c057025e114c02d8057025e2fdc21f8b2f01ae022406d8cb300a606643b587ed036633e40c78d010dc21c620d9c03b089d066602d8057025e2fdc04480d701b632cc029854119c2446c9698d010512084a097c0d700ae016c097853f0a82016c61f8b0301121bb406d8c53182205340cc8c55031e521c62e93110159066602d808901b630442a08c3f0dda314c0a6843925163f3c3af85971f5a066462e412f80ae035c480847f0112182437692b9025e071412386e121e21b9c36a8ec3031e168c8e181b320fe12a40138017298a126c20d890326f1071623f86092572022406d89a90ebe41dc3b587ef038a063c0e58b2b051218dc2e281b3002e46ea0e5c43f1b1e) (ReplayFast.packedGroup 6 0x16c62b8057087e065c6c480530f6e02240df87a51db9065e43c87b682a3015c0448151037e08d20a8c05b02a2006c0cb8c1118ba015c29f8c5b0ad602848b384f908fe0224304823d028a16c440181790725065e0a8801b00b6015c43c853e82a3015c050916709f211fc00d80890c1205440cb90f1133e05141068ec717363bbc2348e6f041e3634972817b12da1db2107ceef1d8e21e44638eba841b05440cb843f041a015c4cf81450142459c27c801b0af214947fb87f309c218ec6c7420d80ae05440cb899f08fe43c40448609274e11a40b341978036015c13a81968377471c867415180ae006c0cb843f0142459c27c808910f209d411e90f1028a165c05a8ecf12123bba05ad40f1ab9006e00d86e3056602d402b8089003609f40a886090142120c02d801321e206ec10186e910fa4804224854d0b1618dc71e857914520b24a94418f8c12028424184650dd221f42e29491230502d602d8057003605440448205031e02d404486090142120c23284f90dc621e4374887d0b8a18dc31982890aae10a4210801500a210aca7d8145041a1964651420d8af2149440188070ed61f4c96993df182d063e044801b02a2063c102c05704fa06ee30480a10906119428990f1257212e20c7c05702a2006c37182b30c12028424184650a2607dc371827d011221e487892b90b2e1ba434085c50c6e18cc144855723061084028842b042a2a1c1e787550ed64b4c45d415180361b8c02d8013031e054411b418f8026054471e815100ae006c371827d00b6004c0c785870af206ec1168e0f041a092454f41bb84fa267c0a28879087e176441287ef0fe2201437785b10859063e0a8803900ae006c371805b0026480422481bb045a063c10685870af22aaa0ddc27d10f243c42cb8e3f121236bc0bc836083731104036804b062a02840dd916682a3015c00d8089008302848b3847f0dc609f430486d721e24ae48f286e90b8a16dc89286810096124413f841d20c1006e020801b0112015c02d801302a2322c0dc81bf06a506e6009805b00ae0d4c64681b9183107066228c7504a2408451b41b984ea43c42b584fb161a022430488af18f6267c0a281790a4a19644018c930fc63eb41c986cf0a86311422a91c3096a03ec1d5415180ae004c02d801b0082054442380a103ee02240df828b111a08b49008449038206e4102820d04ba2a72102c0390c5e3c0a0dcc24706c606e20e0cdaf1b32167c106825d2a0d06fe30480a1090607dc13a92b904250546020801b00ae016c0098151037e3c445848dbe837f07045ae8247045a17642bc80ed040a165c0df93d2840b13a4985823904bd070601c9201031e19847f68dae82a3004c00d804102a23db46df8039087e53620a8c05704ea43c4009801b008205442cb85d90af225d40dfc7930fea1b4a0a8cf2d1b4a06fc712404180ae213c02088470b9a004c00d88790f8a016c0e08c8b18ea31141a8815118ce08b410782c48383070402b884f0082211c2e68013003621e43e2805b037319740dc41c18036004c70f41b985d63c42020c04100ae21e4243801b00b6004c3048205191632346338b0d18ea070404481b8840b015c43c801b00b6004c10282bf05e63a6478888c71ed90bce42782bf0b9a21e43e2865d05d739e40a88351045a0854162ca4913d602cc54c42bf90f22232102c0410026006c02b8879090e182432e8089173e3c447058f13037311a40ab930b0bb64042020c0130036015c43c805b008206e46468c6718ea07064638c448373004c00d805710f200e432e818f9e223c0c2448f128083004c00d805710f2016c1a980390036015c427851b002621e43e2805b0c1208b490084490082063c10683c706ce2a744f78aa7102e02cc1c694a9149a2a8c1b88aa4831f4e4478140419e5a226c794401b8082006c05ac0890469006e00d804100ae016c05a828b058902d60448205058902c6036818e8037015c03680a122ce06e400d804b0381006e02d804100360afc0dc805700b60104116801b016202d20c7cb3f09a210a205ad39d07c2161c0c740b18142459c45b85cd045a01b43c39255016a1b6c058830713d627a44dc8371185906e69d3847f0112015c30481b9058b016c00d804105890afea1c820f057d0b1648f865d057f31944578c6c838f059c05e401b80ae010400d8089038e0aca109c41904250ab608188a30ac10a868b381c1888206ee23f86868037016c02b8041003606ec0e0828b8096070e07689a4838306ec00d804100ae02848b3847f00b603b40b3822d116e0d1436d83070386085447889de837707043e381c100ae02848b3801b00da012c13f847f0d8e1824a9681bb0d6a0454140c44125f509fe23f877c84ef0f841e68a4a8383016c0208057003608b404482350142459c23f88b70382495405a86bf204202c428e866d092a0c1c97d842b038608544f589e906e20ddc7f68e1c838726fc4e681c3137108d60e582b2842723ac30e41cb80ae071e050847f0c121c2433985c50db621f20e0c06d0142459c23f8787068906e623490ce831f0f34554401b8372015c044801b008208140c7814500b6186c0e041b980361a4402b806d00b60104050916708fe182495c8089003608b428b91250b164cbc8c189030c6e18cc26c84c7046a135c8d783070e6e0d3200dc0570112)) (q (ReplayFast.packedGroup 6 0x70e0e1822b04ba09f40498b7f02da2714145c5e9139909f60e180670036011412e90d88457097400d827d0385036e11580da84ff535c51541c384ba00ac23f860916fe05b48a489cd038622ac01283490bce274213ec0451235097612e824900ce023c82184db011a05b45bf85ec84bb0974015824901d6019c048904308fe4d2c00d82270c12203407b92a684ef125424884f084bf2d44019425d80360924022806704b903de23f80f727a10976222809a849300ac077423d839e514c7a74239830240aa11bc6ab106108d623f93a7121508be3679110845708ac1b78a12845728441ba8a1884272234710420f944a1c7c51341e58c4e17d42f58a3c83c354b41528638838727342f589b8804b257c012823081ef0ef41dc8638804b3ee4012402b82da016c07b802a80b711fc14e805b121e400207bcb7f003603dc033808b03c2006c07b822503731a3c02b40f7803609bc9838941044602d616f82d700830a7c073402b96fe0104710847f0c124ae48a4801b04de070c2d5802b01ca047c00d808b03c900ae5bf80411c42452400d826f08fe06e414f802b200248347df837301ee02d41ef40f786220f640c6905501ee05020e1d149003609bc23f81c303d24084112837303720b4c9ab420da2fa10ac03890812085082603d88eb0d7e054601481e680af293c2fa85f8808305448ef8151003608142d58057008245245f7860901ce1a3443e4151803608142d5805708fe010402d8609257209bc0a8914901ca047c0f241e1a89e07820a8c18b02d2064c00d80e702a226dc0dc8e2502f23582102d11f0035016e00d826f00b6065c11280e680af211c02b42018986159a0e1c26f0e36070c07b41cb83963f3c71c41cf887e10e464341cb9aa634bc6a68c0b007648d209cc22322fa1cfa07bc609257209bc00c802d01ee03ec0f381ef2666088ca4694730271015e020801b02da015c0e1944f02a2079407341c384de1c6c98382232269054613785ab03be1f2c16f405782da2dfc0a8804108fe182495c9149003609bc5f781b9008a089402b41b9803609bc073833d00b626fc1b787e91381065e14e819682f7280450a836f0fd2286a0a8c041003645b40a8817b02da06e493681e48373006c022822508fe182495c914904de2fbc02bd1a103d2079c2d5802d224a04f4a8c844500ad065e90683b105ad05ee60a8bfb18e6348463b41519c4a15cc020801300ea10fc0738b7f02da27144e5858709a2137427284e70e3a27244e389d114ea26cc2468337020220cc81384ba80b70a7490683b105b5015e23f86092572015c14e890e80af4b248be90428083006c137847f053e400490683bd1f7e01040b4802b031a016c1888113260e4bec21581510116389402b8c768057006c23f829f241a40041de826f22924a64387939505ae4be401590d70aa9016e020801b04de05a423f829f241a3efc80083bd031a0c4402d930702a30dcc98080b58e6e0dca02dc29f200211fc90683bd031a044c97d842b1c4a015c68d84171d09015e2b584fb039d010600d847f053e483480083bd204609bc30492b92292060c3dc822305ae0f64934401b8036004c71d80570082452405a404180b6006c619801b1bfe015c0a8801b00b601040bd864f0096065c02b804102a2016c0bd864f002a070c050916708fe10ac82184950d5e1c420bdc05702a201b40bd887f040a06e20bdc057003601048a4815103861b8c13e805b042e08b4050916708fe072c0bd842b0d7e080497d41cba74e015c050916708fe07dc28993ef0b8a1ba434041c380ae054402d804102b64c9c076815100ae006c02083150096452405091670a2e1b8c13e805b042e08b49d3817b08564cbc0ddc6e9224905ee2c38e1104922a7c7f687951e9d054600d8dff00ae05ec02d8151009606ec02081c283832a745538375154506ee0bd804102a201b402b887f0036016c10b822d0376072c0b3832b04ed06ee036805700960284150417b808205ec0a891490c1211fc02b890b014206ec8b34151803601040a88e20832f065c78286611b61065e2758fed1b35054600d805b02a105ee02b80a122ce146428d801b1c42016c020806d274e054443f84411a39054610b8151087a38ba0a8c1b104a20e047f68e2e8083006c6ff8057229221e400d8151008208140bd84eb1c5d054602b9149014211fc13a86bf21e2459c0df822f00ae45240df801b10f209d4878869108fe182495c80a122ce44948e385c50c6e18cc0ed817b00a60a240a88479018e1dbc37781970856109400a91c905922ac20cbc0531fe105ee00d8d6682a300e46e5862f1e91006e0a880131bfa006c376815100ae006c02d801302f60d4c009815100ae028400d883b032e00e402d817b042a197421f8f13157e36620cbc05b0026015c00d815102f6085421f865d00ae213c00d80810b9a016c11681510112004c5cf8e0b1cf208ac1a883c882f7028441d887928b209d40c58197191a311460c817b0381065e01c82151c7e359421f8abe831f18ec96793fa82a3015c00d8089016b02848b3847f1076182495c86e120ea17148f2401b8026006c0a880b50dc6082205ac1510dc6006c02d80b50cb2318a05ac1970036015c0a8843f0142459c27c80890082063c00a9359028a02d4700419780ae0544371887905650546009801b02a2) (q (ReplayFast.packedGroup 6 0x6424d42cb8e4a047a04ec045044e075c20a93da8133011404c809d00c90afe6858fcf1e050aee5bf816d14a10ad621582af823e1acc95742ab8892039c3cd410780c203542a880a3008a0c4419281070222074c85942779e1e15c4789425d8cb609267878d0b1e064f943b042358cba0972117c22f046908f601981cf14fa13ca11ace0b049a3462106c1bb0cb60832117c24b04ae342a10dc6b1047508361598f0e839f125c09641cb89c643fa0e4c42b20e648020e1cb3917622f145e3802b179106ee1668f6a832f006c1378299059612da0bdce211a323cb47128f29007e4b4491a40dd82f60372096c115099103767108d191e5a3894794802b807e48d200bc02b0dc2006c01580dd002e1bb41f0401788fe182413786ed223e4ae43e486e10b560f7c111801681bb452401586e101ba00ac00d8bef08fe18240cb812d20ea028c05080eb079a21aa0cbc6ed00550376015801b08fe182488f92b901b905463e481e0802f2fbc185833920fe459c00b8150825b11fc30492b881bb006c2d58bef08fe18248a486d520ea41fc99984ad004e44e2020c279276227848b4402b88fe00ac096804100ce092400d8279008a11fc9d88bef097e03720b2ca210e5a28e2096c04123be006c020802b0dc611fc304812d02ca089411387c907c50596304847f025a1f2400d802b04f201040229477029f11fc0338237088a01c4494412d803600ac37185870082019c022812d044a075c36b81c30146009c050909901d621dc42a819f10d504b60158041003609e4022947708fe019c11b8445208612fc36b93328083006c01582790c12010430e40dd8c124ae437493b480830374020801b005645240cb802b008203740b2801b2292053c07482790dc616ac5f78609025a227443e821b037621aa096c14f04f21b8c3048313061e0c3417d812d2122005c014885d10d60a940f3889511b206ee70d872d1105065e2d5827917de11fc304802510fa0e3c03d815082cb006c02482ed0c9e053e9d386ac825b144c096413986820faa06ec0410036452406e847f0c124ae4050916703ee0abc88f40dd8056010437186092292006c5f78847223e03742d5887d0bca0b6c499404180561b8c2c3804081af11fc038951b0555010606b8041003600ac13c86e308fe18248a4814f0dae0e3ca61813903d1053e00d802b01ae452402082790dc62fbc23f86090b56538436b807b071e530c95c87c9004a079c319868103c200a4170884f09223f74278413986820b1206bc041003600ac3718bef08fe18248b686d7223e0f441ea91492572530c2cb85ab072a0ed41068587029e18e48b482cb1516072c4e8872b1395010601586e30b0e010401586e30272035c17f4139803600ac5f78609014a459c11a91490375035e00d802b04f2182406b861c81ef03a4834872914da1cbc51f40d78082006c01582790dc611fc30486d700f61ffc95c85e52666459c24c849523ca035c03680f70e7e076496083650c720e7c13c8165202e03440e48ab3032e197c15c8138832f0acc70841399512392206bc01b00f609e4304864f01ae20b418692c103c1035e074820f24d218c445582b5057e0aea020c02b0dc6161c00d802b0dc6035c8b68041014245a48b3814509f204e411e822f1c9e395c2928ff70fe64b9c4648d6a8273006c8a4847f0c124ae488f802b0dae4ccc02080a122ce124424a84f922d2051480b82790dc645b409c847f021249a418e8197262609da09cc82d069613bc2158139039315f42ba8e48827319646198e471c5e00ec837404180362fbc23f86092572452488f85ab029e00ac371830702720b6c304847f0036447c95c9149008104e600d911f0b2e00ac371916d039e0c1c00d914908fe182495c911f0056010636b9333065a459c24c804080b70724175404188fe182495c9149003609e402d813900810c1e00d911f005609e4371937300810bce07481e483931cc40e442eb94f61cb453842db95de37d2162c8ab12be08c47dc81fb0c790afe15f856d0aee3c6a15fcf1f0ae23c6215ac9ed05720ad215dca390bea27c2155d17d23d60c9a020d45100820b7a150c05303664b92015c01b054216ac015916917de11fc30491492572053c0b342a18056006c13d90f084fb2b1c5608369158908be4c78e4e841326fc4e889b3138e27241988752805711fc00d8209008a00ac11780671236136c124c445084508be015820916fe05b422289d10be627120e1c47f00ce08dc02290bb0066158c8b3409b81f608ba015c47f0412019c11b801b038600ac30480eb0146203407b824900e2047c04d4249888a082204dc47f00ce08dc022809b2086075c08a93da841305b410441cb8396393a0e7ce4f039e072a115c2b913dd086e43582bb10b9082623f86092572006c0e185ab00562fbc13e8249229208ac15087cb004a1f2400c807b076a215c43e8209029e1afc0f3821b0e6e1d0499980230c72124424a82a727ce13c200cc01927a90a8601582490036452413e847f0c124ae40e185ab17de0a84155830d029e1fa415f42a1849208ac00d914908fe182495c81c30b562fbc1508857029e1732150c02b04fa0a8215fc1930d36084c4e0836b13850096455834100490a861b9821284fb186c0e1414f814a053a107c20f0e5a1c9c51f425da0b63882115c0a50d19) (ReplayFast.packedGroup 6 0x7bc879838f0f920f7204ac0630036004c00b801d0056020402283b521e209e42c98ab5062e174433b877680c7004c00d8017299e007401580810b2e0b840c880630682070c36b83dc80c7004c00b94cf003a0b84934802b0b2e064430d801b0102011416580eb0e4a02544798063047502061da94cf039211240748a2f00ee28ac2f787bf0682257c4558fb925bd01de2248337066a1e6a015c01d00361824137802b044a016c87981e90f92224a02dc01b044a0114137801d0026005ca67859705c249a444981e70b2208ec0cb8bb1279e0ce2015c01b04de007400b8609089200ac87980810f920b1ca22402b803a005c17092690056010619a82c7047500ae00b801d003607241da82aa803b006c00e8049005609ec02d80a11076120c29a9169259a07a4423911f00ee5154118804080ef016c00e86090906028441d801b009200ac8b48847223e242c020c04102cd007602d801b00ee03dc051801d107621ca07bc0770036423400d807700b6120c00b916d0c1221cc33b86bd2a72078203bc05b0056004c00b801b00ee20ec88f85e5037501de02d802b0026005ca67801b0212011403b80a302ca03dc10f822700c2061c0b280a3008a120c30492b927b646a422d8bdf01222bb42c887fb0c62045433586770ace1bcc13c925481ef120c55a83170b2207ac13c83a280ef042407b805b0906005c00d860900ee087c0be82790cf209763fd866b0cee1bca03bc01b0026005c015805b090603dc084804521e206ec03b820f84f218241d18306821303dc015801700361124107810884630c4c1918230841f006c00b802b00b605940e481fd81de09fa0b2c82d12961a2c1f5801d0de5042622481c901d20a844a5827e81ef00ac00b801b04de03dc1128ced03d2164417c8ab481ef016c24186092572006c1378013002e533c07b829f285202d40fe858f0446116a07bc017003600ac1378449039202044a580e704fd0206a5b81e880b700ac00d86092476006c040908d0036020483990ff22da004c00b805b1296042413c90d70d7a1b0442780f7037602441074109803602048b6805b0056004c00b81090e72121c00d916d0026005ca67860911560b9c93483130589042682580f7929622ac70788ef24d203dc32e8f6a8103004c00b805b129600ac00d86090102447c0b280a3090e214c08481ba82cb00ac00d911f0026005c02d817d048e06ec0b2856904b905960dd894b02ca196c13b417d805643c2040c58704fa016c0098017010206ec4a5810982fa042211ec083012208f213ec05b0026005c04085871296152c13e41efa1e618240f785910cf108160e4844901d209fa040c01700b6006c11284490056252c57687fb0cfa19ac25985871031016e102802b0026005c00d860924760c7405184870102016c0dd817d2a5a18cc2e8866b0cee1bcc429810882fb49a41de83bb1485016e91d82790dda1b5c92a81e90376161c96694491516016a040c4870146182400d923b002e0be4416868b0c164654188830d07d649a435f86330de607fc040804502f90c76304801b005648ec18e8205002e0a8407581e5008a0be441691950696025218ec2050056006c30490ff063a0cb60518487109e1afc2968872863b48ec87f907309c6412c17942a18392112416d4205840a00ae0098017299e006c30485a50b5a16ac015848310fa028c150894b066a18dc0fd8679044a0724224942312f90a8600d8013002e533c03d861b0c1216942d5802b10fa00a40f382f90906080c38792b92666009c423832d05421d4437942a18dda0e6c54588cd1c8909f60b281ba841b08bc13e821283871824934809d08b2080a0c8cbb1279e070a04ec09d266500ae0098017005608320b2c0eb02c9042e47988b280e71824243884f0cc6080a015c013002e533c00d861b0b5a165c30480732396022c11282d705be0a7414c926911e6080c22a8459021610ac042808f063a1fa4150802b0daa0ce4999819109a214cc2528a5114623cbc69a8d19031e33a219ccbb1178a2f2459c803f272506462d284ad2666448c27884c1092e06445d5402b8b0e04247b58f791e8a34ec0158f72854316b403d861b0b56165ca6786a505f20a8436a816d06e605ea18ec013002e533c30d801b00e6089416f82d7053a0a6430492690406115408580850b5a10ac22c91cb00f616ac2cb86ed0dae161c0e182a102123912150c2f909c6135c00c82ea8217186c112808b239601eca67840f023e460401181e705f2081a039c017003607242d684490542252c19a8345285201cc299916901ce0cda039c017003607242d684490542252c19a83450daa50a410e860906720c7418f85b900e6116439f810b28990d162c3854b15d2177457542a1803616b400b84490392004c30d8609016a0b5c1f9829d053249a4479820308aa0d143f4820705f220b400c81c12a32050c7128c751c42369479482a11d050d1637685870a9654a219cc017066a49a411d82c9066f28bc2ee8a2c838309f40e085e115be0dbc56c433180c2061c09cc3e102720f8a195c5ab0b4a0caa196c609014221f2195c60910f90c5618782068617005ca14833501690c1e8ca860b03da07fc0da867885ff045427a42fb812a0bb67d58b7f00ad0bae33291b085c30c6c1d883ad0d290b6e07493a314550b3604e868f09ae))))) (q (q (q (ReplayFast.packedGroup 6 0x8bc109807b01021d7c056869c81031dac969942b1af501ee6988f3b04523a5a039c01b003a00a4371802b008a01cc177868f232901de4148f6480e7182400d80292476009c075405b8be217a4a33402b8026005c00e87330e7a182400d80292476009c37186e1039200ac24388172a5a18cc90687e90b221744109868f0c1607b401a804d109e112402d8af302d6064c5358a6506d229ba02dc44914c2016c09a80d116fe271202dc13b028a38ec3dd8e3f29a21a72015c1c90542072c16d4029804e004c00b94cf003a1b8c370801b0052028480b916900560cd403b80732732020c02d873e80e745a480b80a10c12121c31b805b019e1cfa02dc5a50136059a015c0290c12005c00e801b00f6186c2d686e30dc200ac2439455040611240ed80728057006c0149169202e028400b801d0026533c03d861b0b4a009c36786db0dc61b849cc802b00e6021403b933302ce016c28c809b0e161d0c26884dd05d5016e00d8013002e533c00e86cf0dc2009c304845d0052405c8b4814500ee4ccc37186db0c3601ec0509399005601cc042802d011e16b421585a50b2e03940b3805b0a32026c23387e9054a07640a1823b069a3ef496484f1093a0204046c7bb1ec5020644f8f650d323cea03bcb9f0cba2f12016c5a501ca1742015c01b0026005ca67801d0d9e1a94999802d002e182400e8013299e1ccc1018455003645a403d861b0dc61b84015831b11e608ec1dc83b30d1e00640a1816680571a94157868f234100a63048017003a004ca67861b003616b401386cf0dc600a40ef802b0146121c40b92b90fd202740e48449041900ae00b8029066a006c0ef8609003a117400994cf0c3616b42cb80270d9e1b8c370819102f600ac020821f00b6116404e870b04760ecc07580da80b7182433c40418b5a0724074807680571b3c999833503be075c304845d00f6186c39e8733040608ec22c81fb11b202741d980db011a020c048873f039e124c27740298c12005c00e8013299e186c00d85a5004e1b3c36d86e30dc200a401580a3090e205c427806125721fa48929333042605a424c81d906e500ae3048017003a117400994cf0c36006c2d68597004e1b3c37186e103224ccc015802d045e03ac3e6402d80f6186c304873309c6135c359820308aa126c01688368057005c00e801b0dc601ec30d80730026005c00e80270dc600a430d802b00820c6c479822f153a178456540418c361a3c3f4820c8057004c00b94cf003a1b8400d85ad0c12117401385970dc6064430d802b01d60262015c31b11e608bc2ef40298c12005c00e845d0036004c03d861b0b5a165c01386e30dc21124014848700e61ccc101402988920724074809502f6287c1158379057d009e00b801d0dc6006c8b6826f004e01248e58449005201cc1da802a8053006c8b68017004e472c22490170026533c00e86e10dc606fc304923b009202840eb8335059250cc29e823b291a076c39a80288057004c00b80272396006c8b694cf003a1b8437181bf0392182491d8449009209bc16b8073053a0a6439e88f30fd254a4015868f038100ae71285731c41009e00d826f003a1b6c37180270e6e0f6401590f3241a0b1c7e0402b803a009c00980170e6e0ed400d826f22da1b8c304859700f61174020808100e610ac19c801d0026005ca6787370082006c03d83d907a609bc0cb823b0b2220da013c01b004e447a014c10505fd009e00d826f003a005c304845d004e022c18540278036004c00b94cf00f6165c137916d003a1b3c37186e10c12009c11282d7053a0a643f488f3032205ec999802905761ccc271820308aa1164166402991e6081c34782b50381009e00d8013002e165c137916d003a1b8c37081c90892009c0ef83352866039c06e4027803609bc05a401d802e006c00e83b5004e405c8b4839507c245b48e5911f05a61124170831507bd009e00d802721fe0cb400d8027211a005c00d8027003a45b443984330cee1af42c985d10435009e0098017299e007400d80290dda009c01583e0804f00a4376801d0036016c07b883b004e120c0098017299e1b5400d86090b4a4ae44fc405b80521bb400e801b00b603de88f83e0812b072422480e91401016e00b80290daa0074a6186ed05c2016c2c9810a80b7005c01486d5003a530c00d807b0c361bb41da804100b602062248073840e0c3c0da914c805300740098017299e006c01480a3005601cc19583310036004c00b94cf0052028c039832b003a00ac24383b50c12018e224806280e7006c0098017299e0074014802b00e6121c30487c90271018e0128aac8057121c051860904de0a7c3e492b911261a0c31c82d324d20cac0f44029803a004c00b94cf003600ac0318081008a025407b80950906011430487c921e254bc107802903d9025624186090c360b84101832b0e1e00a4475936f07c50206009801700c600ac24194cf003a0ed400d8609039211240748a2f10de0cac51585ef004a27ba031c02b090600740098017299e006c304826f0f924ae40318045044a065c44986370b22079a031c02b0026005ca67801d076a006c0e4844900c62ab4169827e80c718242d285ab10fa25f42fa85dd11fe0cd44bc402b8026005c00d801d005602040228063012a03de10f834101ee09e481d95330762097411d40f78c12) (ReplayFast.packedGroup 6 0x16e2208b3f090201b48008fe5052e05b45bf90f700b5074e87b92750c39072e0c6831b0b9d072619081130852173c93a87bc82d71104391401f8882007a07cd15308d1009e0b5802701f207240e5844119ba04ee59f806d0146012ca7680df20c202e48dc813b1089073e06f910283971f1c1ff8e5a839303e40e3c0311c8503e60b580270ca6004c0e1806d1056071c0e4829f01f107263e38d4e81f310fc2bc846b0c761fb43f1844101f1071e0e18013053e49240e387c71cb1071e2b5846b0ebe41dc3f187ef052203e20e1c031037d009e013816a803f11f4a8d801e837705f477040dd84d20372013c02701ce194c0dd81c308de4e2c66e41c388de4e2c009857900a600c469b8441087e1e945148d4f0b0625220ddcd6f0af200c40d680131986492483b87ef0026110421f8659119228a46ee85831bad009e01386530af206ec2379411237a10ac3b69061100a22620e0c44120c2404405090b903ee2f02013d1490ca6009c6f980131be1009e01880271c8606fe0098e40804f06ec0138053087e13843d287f10dde2a1c2208e5f20e60e62013c01300a610fc27087a50fe21bbc5438e05004e39620ddcd6f002635b20d6cdc50026370a013c44108fa130c80890612a3616bc2538026832f120403684c709860b0a0c9c275038d06469ab927325324fbc2da900303d5061e01e9345238105f621f911c82f705ec337416b8c8e05aa0bdc01307d905ae71b8165802605663298e3481672aec52f80b3140d05460ab856f02f20deca23413f806234ca09dcb690065045623581148273108c9a6825e82674d0c205412d88be0194826411f806234e208ac46f292504468dd8f14821f00c402591bb1c1d043625a81088217010c9fb410980ce234202ec4790ade13ec991805d100617fc99d405d82f213ec99181571006202c3b587e326761e2c8bd93530192151c30081ad00ba49ec1d48308820f42bc30b41058d52109a081c437251903fe23c813281f34beca06900081ef019c249848f127e00ca072d2fb265e12fc49c40dd82b24cd41c340db8c5a10a206ac4fb02aa15bc5c240cf806e4aa205ac7070e8502c61748067099e2d4439f91e0813b174c8018b3e81371bdc2dd85af081502664c98ce50d3d025612b8388812711ec8de40919c92192c72d408fa51e2112046c17910f6461416840858cb219140424087a44a269a042c0131c99020ea1d87150d8e1192040c053070501ee21f888680ef22bc6a54073827a04fc1c2801880cb160c9f94063890e0a8c1324061a74e507a022c43b1211010623e8942805b1aac160402b890202c2014c5a50a61009e052948a804b00dc182401f803e2eea00ec6a31fb5006e12a9030802f17647b284791b79004e0098017299e006c304801d004e00a439b802b009a16b401684870c661ce42c88025280d00b600d802b0b5a412c30480290026005ca67801d003600ac01387370b5a48ec1da82f30682257c455873b1f7208ea015c02b003a005c0148737004e1b8c00d8609090e205c10186330b2200b4022951107b500b600b801d0026533c01487370c12121c10183b5004e018a015c01b0026005c00e86e1004e00a41da87410056182491d8205008a1cdc36d802d0682054439d8459090643cc11d807703a61fec33e812d12b6024404387fd03ba0ebc804402d8036009c304923b00520ed4039402b8036005c00e86e3004e00a41da873700560b8430d86db07b600b418788b280574e64020402980520204825801d00f61e7c040801d0c12019424392b9003600ac10f8013002e533c40b811f27b6018405186e3005248ec013822f00f6011436d86e10426020c04880d5020e05fc088810d24aa05a40ea88a08107028c1a38aed0b2208f2032c0290102412c00e807b0f3e004c00b801d0dc6182400d80292476009c117807b00560204032856904921b84371822700ea03ac041827f0126134426e9307046a05b410440658026005c00e86e1004e1b8c109808d00ee01ec3a18fbf01020074a20802b0036089c0098017299e01ec3a1870b00ca4f6c014821f008a1b8c08f808f01224c1c042408f81fe13d4576810f03fd01ee00d802b0102087c02280270026005ca67801d0db61b8430486a50e7a1ccc39c807b0146121c40b8061241a18cc9ed811f03fe164407c8115022212cc2778091054d01ee00d8013002e00743718029010200ac39c87330e7a087c02286092476009c370808f0906040c15681e10c660a2438685910a2e2d440c9846100a201ea047c0130036005c00e86e3004e00a4304923b0e661cf4370808f00ee03ac0b68b7f13a627144e5853b09ae2722047c01d0dc2009c304801b005248ec37180eb010502162b78a1c810705b45bf828a810300ac304801b003a00a491d80270026005ca6786cf0dc61b841188081010a43fc47790eb0e864fd43188e0f01de020a042c017005618240138013299e007400d8029247602040e4844903f9020e0b68b7f13860adc4de40819156257c399834911b23ee40fd823a805700a401580810106006c00e8609002e1b8c91d86db0dc201840228ab5062e16440f5830305f5020e304801b005248ec013802b01de0792040c01b004e00a4304923b005601ce07581e4805700a400b801d0dc6006c30487330056011403984870c66164434781ec80f7)) (q (ReplayFast.packedGroup 6 0xa7c800942d090e06149f785cb2352130c32c8f9d0b06433480c86b30a9d04460dd80e9804e19c457c80e908760e9492540e9887611b4925407b840e4bcc3f7907722b64a2a01ac7ed25e5009e01a80e918ca01ec025802718d600c48dd8c6680f700d4074820d006a03a4088803118ce3194013807b18d5044608880e9006a0832088c03501d200c46338c65004e31ac6389287006a03a4609846f17f2077462840e9806a03a40ff80e9006a2ada074c03501d204e4088817a827303a401a817d02c9043e0eb813881d300d40bd80e904124a1c0098653087e3afc116824f050608542208a9c81d305ec0748035040a01ee03d936281d300d4074810f02f5044600980310096194c088417d806221240cb40e9806a05ac0bd8035006203a40be8d99250e00c46cc8d83045a10fc10a832e82fb05ec01a803102fa013457a91bb031105f601a80e903be014c323817d1d81077e01880351a163aac11683f68313423478a417b806a009c0b280131e41059601380350d9502fe0c48164813b09448c54035806a05ec01a81fb006a009c04e804b237602fc561409d806a07bc8a48027006a30d40ef81e1041e028c24093a70139083e0f08c230c96236a0f0c4410ba620bc0f08b3f0b1646d20f0c1e11845077e8a48035004e30d42378653043611048dd84ab0ba620bc00a84ed01a6083c0ef8ca88437301c0acc6e10bc502fe0098653193d00d605f803502b1068e050879903ee15fc30784ad24a50566009821a806b02fc0098035004e068c0ac422996ca031a0d1c04b0ca646ec0098e52833705240b886d9242d02fe01a819b017e068c0e7821b8ca6074e0188e40833700d401380bf0336068e0188e2c8337068c018821b0336431411480310c6a10ac23786471ef642340e94229809614dc7d3851102ba11445a4901c83a737a44b38dfc834700c471e40bf806a009c05f81a283130574288860708fa130c2bf8905251226548e886c882cb028423e84c30a1623f4495810508ca25cc1de953103120c8493a40bf809646ec57c4035806a059401a80bf0062004c01381d303ab194c72041d38026110499786531ca6174c41791b4817f074c01880350026009c0ea80bf0026194c7a98db700a610fca3087a50cb24b9c7ac8f5f0ad24a7a0eac1d3006200d4009802703aa08a411586531b8508ae0188037002611bc029875b087e518497386590f4a52247be8f75247a4e22114c1d5002611fc22085d3237620bc00a84250b8a46d2113c6531ad9075600988690026531c33f41d3837600d20e5c653010106ee00984a2806b00d40d141058afe4c3a01ac027006a016c01881050c8e04fe37086591efd0416018864701c102060188d3680b700c45734035806a028c013914909024e9c02d8653013a46ec22085d3095601ec0268b3f2146400487b830f28ba13dc2c2808081fb11b4a09409da37611042e984ab09da16a48a2407b8882027202dd1490ca61f1c9d3886116424e7c240806d0146110459f92fb098e12fc101913f00b603f40eb85c90806488c26684cb061a483c2a5843f006e221c12381d280b7028c2408441274e4bec25f8203227e131c59f81d514c2072c02d4035804e00d4082807b0062066a03dc0530062194c03d86471ef642340dd407b8062014c69c8d37211a4d1c57f8cfa806b009c01a8b6f00f64524323801f1f3501ee03d8b6f0c82374a03dcb6f00f6210472a407ba29204fc5b7807a827f2dbc00f8d48806b009c01a813f043700c43208e42827f00c409f819b8c8e371209fc13f020a014c19480311eea3ddc8468da91db904fe0188cd2820b04fc0188f711b7e04144208f6e820b04fc0188bc71b7e3dc46d4890d1db500d601391490ca600d203dc6411a9500d601a807b0dda1b9404040d38d560412040c647033501ee59086e30c8e19647cf4035810212ac8dd84410ba600d402684ed00f6389c06982270ec61bbc10d8ab91fa9034e3238d5480f7045406985690b0a529c2f187b104c601ea113d5211c09086e3238dda8427191c077c6591bbd020608a80810426389a040c44120e6020410f80ef00a6086c4d487630dde191c4b4421f8c8e374a10dc86104c6191c77942139f3635246e8803715ed034e25580d3041f1b548e142078ae63e52040cd1b197e352c0408cfe81df191c79b402781de009c103820d802652ba103c02714ba03be0778027040e082600980310ca63c52103c0ef004e081601881978c8e3c5a077c02701de065c0ffc01314fd065e0778027156d03be01381ff01de05ae00993d681df05ac240806d0146110497d819701de012c09c416b94f208140258481274e4524220816b01f24042102c0ef08824a82101c60d21da254a0ffc02703fe004ca0c41ff804e2a840138a7900a6452421f87a5003e0af20fdc1ff006207ea0ffc0310c8e32420fdc0130ca6323a013c02703de07ea0fed0770ef64f8c92341fb804e33220f7c653002630e20f3d073111243fa06bc44101ad0796237803d114907863208c2083bf317c0eec60529a5076e2ff829304aa06c43d1800b218d07663b5829326ea46ca0ebd51b01f104ee220813a83932114240806d01460722013c647004d075622092fb098e2cfc3e38481014609cc0ea8441167e400414b81d28393072416141d5831a0c6c2e7927514c244fa07cc5a901f1) (q (ReplayFast.packedGroup 6 0x1be26380bc80b700948a4808b009e004c023805b00de02643298d49168e330c237808108fe477c0848d4f096a131c27d854302f22054284877300164b1432c91410512355c2fe86390e1602f657e814e8103013c009802500de02640e5406f80b60094045804f002601bc11289a30ca635247138cc302ae020423791df021247846a784b5022e05e448c406f80b60094027801300de111c80f901080df016c012808b009e004c22386531a92389c6818cc30102094423f91df0212353c25a85090d7200043c687ed2661016e8438024809f00948438031004a013c02d808b0c8e022202dc06f009e016a04cc0e3173901be323806f0c2a013c04c8031035902660278031013234e42bc80bd03ca3b8205ec031013234e40aa846f03cd026601880252396022632e8f1680df191c027803101c1013e0448025008e02f402780250886424c2d485a30d3e0264037808900ce034c02380eb014203dc34086cf056502f69eb806f817a036c012806f021e443c08986471f2e3bcc090c57303c9044e012808b043d043e06d8653164102f606d8025017a218206dc06f0ca6036c3238025011601d4087869f221e127408986b71bb2094c06a41138af240340f28ef8821f376c7d0900d020b127434f40db804a19c405ec44301c64044672906080df477c01240658a260192027c44125f612fc03684810146043c20340258ca6009461c8647002630ec012c65d004901161a8817111ca1db490b8009000e2e641214027848a049a012c02528320094013403583062414017c48500da130c06d9000804f004c0ca4025804e10ec1fa9149005e009401a80df009e01bc0098275017a00c437080451102112496e40458a16230c242804480df009c017802500de00d207ec51102ba21d48ed406f809e037c871803108760b94720404f81be4a6c051806d090249cc4228551078a01bc13a80bd009e06340898fa90c5a14bc232406f81be49cc144935b21c610ec32381771cbd013e06f9273052e01b40518780806b00940178027229200d40278013017e1b8432388bf01fa196403740fd80264bcc3f780e9a0ee1bb4492928a818b41dc94581530d4102fe009815880df11b42358fa2809f004c051850b090a119437080458afe1b9c22b899522a500d601881d52292009c0178025006a10ec3298cdb1cb2105c022863b0b2e1fbc83b928b02a6389c6f8859f1c0a4e1c0278e5f053e408c030404f9c4e192c2084035804a028c0179149006200d43298bcb0c8e19647bd8b7d1ef900d601a8025090a00bc013843b22924e9c329804f0c8e15fc08284c312560ef485081211f9e165c72f829f20461c24387845b270e1022027c653005e191c6aa81050e12252201ac03103aa009c1fa804f004a1214051802f00da194c66d864727de46e40198035053e40040c18b5107e201bc32c8efe80df0484982403590963bf2012c06f004a004c567402580de00d4012802708760fd4062827104da03a405f40c5804e00bc012803500de0314024936d26d610ec6b58d61031e356a074cad7008903166b68d6b02f6357205fc8d71bad01be01a8025005e009c21d805300de09d43d280bf0dc2012472e936b0afa48e46f740bf8026380c0748e5a80df00d4013805308761e943298e58806b00bc012914900de00d400980310c8e02fc6e2406fa292009c0178025006a09d400980bf018a1b8403740c58dda142c0ae945680df00c46f48e450afa48e201ac031229200bc012850b014200d42bf80c5090626540d181d50afe142c4b0862b00de0412062c031017e390a01ac0312292187c32980bf1c81009601780270876009401a82fd0026031407e86470c761fbc83b928b02a61bb46d540fd8026191c6ec40c58876014c37087a50026191c32c8fa2806b00d432980c4806b0094013843b00a6194c29480130c8e1e946a84025805e009c21d803505fa004c37082130876142c1fa846f00a606cc835816f01ce15fc49580250892067451440358ca600d4062ccc30026245a03dc21504a2071201ac653005e009c0188647006a014c23781b3018900d669c8013010100be03d81390ca600bc9ad81c2805f194c018807b0272009c21d9149006a2be401787e5104a1fb40e392251c7d00be57c8035005e03f4236846b1cb503f613a80df017a21140b79273052e01b42408551274e02841f381c902b605fc09a84650bfa49d459f842909ae1344907857925e61fbc3fb92a50f16389447c8e5c805f2be401a843b01fa397c412802f1cb100d601880df08762be401a817d02ca064c7138f7b27c2414474d417d8062037c1f387e7038e4d046f48f33104900d624280df02fa037c9398297274e2be424280350c8e4fbc87b927f0cfa490472f403581be21140b79273051201b4a3a84850326278c71386471dfa3ac412889150af207c401a417d809209b40c8417b8b4201120bbcff51c0d05962428183266e448406c41398272004c11381390026009c21d846f00a6194c0d9906b25a605bc144816508021e9472c41658cb2398209ccacf004e04e4323805308761e9472d4139804e2be4018843b0c8e50441b08e431be605bca2f86591cc5044610e8e8681d3014c400407b804e00ec21d914901d2044403d857902aa05dc925407b8026194c09c807b08d63e5209cc653002610ec17e80311ede) (ReplayFast.packedGroup 6 0x7607b866703a9001600293d680370f344ee4005808600140ea80f700ee10bc13b4005803606440ea80e321aa0514136822507ce010c0c280f7032a11d4301859b085e016c04b820504b2185c80a881b103e20840028fff0fb61d1c3e98789047e4ba48cd84ff07f20a242df801d0a420b540ba81010355025e071822510ca095202dc60301ee11d40c48225229213ec3cb87dd0ca2466c0c785bd28660b6402d82de803707540c880e3134604a494d807702b208142d083510035010e0c981d50086042425f84b51262477c222847f00ce08dc8a481a327d206549b2825480df1944058404383264f5c0ea8109098e11fc222934b00e224c40338237081a08bc0c8804301c601bc8eb809709b602d412a429188f20724301817922810a3612a81d4851702843cc40bf8b36167405f42558ca2063a0d8c1b104aa480a141c0a50a22119213fc71108c909f630181da808b092c02242798b3a09549e9427784aa06c435342758d7e026a132c2710409098e01b917484c306c403b40cd94c6033499f424582e20912114c47b052628ec12d8005000208a20f9c2931476096c00281f326e1097e102821b25c5097628c851b26664952127c15b0409076e90c876d242d00e62ce8039042a19ea072d3a701c9076623d81da829b11ec0ec409b809a026a04ac14d012900b618c802c825f055c0974249890a116a02fc05f00a630c2123c2a913b109160bc8134842f0edc5d641498642173c95a404582920112012c025042d090e0128260847b00949bf4235804a0a32118c025213d08be0128bc2845700945574227804a28c210fc02529810876012949a84370094a3d4213804a3e3a107c025162108360128b92841300945f04207804a2f62102c0251c4107fe0128d4283f700946a041f1804a35120f7c02517c5079e0128c9883cb009477441e1804a3d9a0efc0251f1107760128f9083ab009472541d3804a3c720e5c0251e0907260128d3c838f00947c141c5804a3e1a0e1c0251f0106fe0128d3e837700947c641b3804a3d2a0d7c0251c5d06b60128b74834700947244197804a39320cac0251c8d064e0128c328323009466a418f804a393a0c4c02516ed06160128b7082fb0094708417b804a3e2a0bbc0251f0905960128f9282bb00947464159804a37aa0a7c0251d4504fe0128ea4827300947364135804a3a82093c0251d3d04860128ea6823f00946234115804a3a5a089c0251cf5043e0128f68820b00947b240f7804a38ea077c025191103ae0128ed881d3009469840e1804a3d8a06dc0251e1d03560128bc481a700947b540c5804a31a205fc0251d9902f60128ee681630094776409f804a3162044c0251dc901de0128dfe809f009467e403f804a3baa01ec025167900c66b380258c8e00c4012808b0cba013a018c0770c8e00c405e80130c2a00f40128db9007e10e40448dd324de027c0d691df022902263238031017a004c37080ee809f02f40098e18806301dc0538647009e030405e8013004a00c403391df088a460408b80b10112034ca5f928b0eca1e248c48e5a811302f401880b1004a477c32380130dc222fc21c808914ed02c632380bd002602c2018c0770062191c05e8013007a3d0c21c8d1f027e3dc2044c0770c8e02f400980e880ef19743238025017a004c03b91cb1c3101de32380bd00263372027c65d017a022403b804f0c8e004c76080d51e4902260278647006200948ef80bd0026022203bc04f0c8e02f4009803d0cba3c32027c04f00ee348405f40778c8e02f400980bf018a01dc7798f9701ab10e406a4077817a031404280bf009e191c23780db087201da06dc0bd00261b8445f40c5809e02fc01f8647006202f4009802523be3b847b886ed11223cc205fc04f0c8e00c405e8013007a00947a18ed523be04847ad4077817a122c3f786e10189013e01280bd2396191c009803d1a5a34140278d5100ee009405e91cb017d013e01280bd2396191c009804e81a702f400985790ae63e5a05ec65d0ca6385c01280bd162e237c06980250ca6128c071893d03a503562cf888481a7009458b86531ada02f4329802508de00c40ea80d301c21f4c2b98439208d034e05e86530d76381205ec653007a38d205ad0192a6a1d0a058c03d1c6d020636f812c80b70a6425b404fa3be047a01ec03d02d6013a016c47f126e1714033844301a6410c02380a1202241842d780f7016200b201ec04f00260094045914900b6029c32980db16b600c46e1844300ce01c405a8e27007a08941359181010219646ee403d809e004c32980250116036c02d80311b8602f46c8803d248e1d9c83b87930fde477c6eb93f9119102d6012804f0026036c045865300b600c46e180670886410c23f80bd0af205545ad80a72292011c06a82252302045c12b93710eca1e240d783c10796377403784bf23fa13544c980b50b4d0356012804f0026036c045865300b600c46e180bd1b22098c8ef8dd7020a035206dc02501b6110c02d8067009e410c05e847f02aa12d48f38653002603868ef8e5881b700c432981bf009d02f602780bd004a036c11291e100ce110c82184cf0d3d036e0278013004a02f422190870b1a194c012804f0026019c22180d3208611fc8a480470cb23e74037870b221102f60188025009e194c00990871edd020601284fd28c5)))) (q (q (ReplayFast.packedGroup 6 0x14c14980c70eda00ec3b786ef0fa210f41ad401f8036000c08391492396019c00f81ef041e538c06a402581da405c012822d13cd041e07381058c9205f2033c90d0036452400f800300ce08140cb80f70c0a0a4c8ea876d0f3a47e403b4067800603dc0cb85c123aa1dbc3ef9149233610ac8309011094e1eba00dc1910003039c0008193020a1dbc3ef81070002064c033819501ce006c5b7938f035d019e00080670325041e1cb80f6820b00040c9903901cd035e23e820080cf039c7e592488003000c0cb8001030e01da000c105032a041c08280a70182019c22291df2302068c115811701ae00048c3410781ee05540f991d503aa1db439c9077251606ba082c105210e06bc54a80ff8dda081200dc1a30036064c01b80e710f61db483b80ff020b08a40ea40ff81fe06bc25590ff0dda097c03b40ffa5161bb410d401b80360652073c003032d035e923814d0ebd033608f91df026902b62cb8fc0812f129c833408d8426184c0f0408183f618fc0ff406583fe184c074405f82f6184c082404b84ae094402740478c92065a004c0090eb1010e06f929a8023093401b847709f6451c89580112219005e1ab80f6800b180c08340038026075432a817d0096029c0028017002603040238003040a089c021805f00ca02040a781e702e249243b3875f0f423f2404a4081814e147c0b4822701ce21441028013090609a404b4065a3be03da02fc04b002e011c0018205014e089c0218013050a053c1349371119e05bc06b4043800a004c040800504d202b43b3875f0f423f24021812b0119010e002876b0086120c5338127023e15fc28593828087477c84380e114ce049a001c01303aa005c025804700be03fc066800302e20562001c05f229205640fe876d0006160c03288970dbe24e40968043163e13148bb8289258e03ba001c003031d03360aa828511c6047c0b780cd249103fe00b91df01fe03da001c50102aa15eca1790e51006000c7e4948e81ff012c00b804700be0554471816f12e2035e14280cd8ebe1dac7e88289080202d6328812080bf0014009805f0103053c0e3908716de079c13181e080bf0204002805f11c606545b780f6811b049c5b78114810300148a4848302de05c410681270afe142c3e1855f0dd6048425e85e52755017e0a281470b66049a023c04b000a005c009851700be02041028047011a02d40f381e124921c0c26187670eca008444587c10f12077412b812e816b012c02f8005002e02041028269008e055428f80a7018205b405280130906025e19e8275050d023602580a7002e011c040820500be055428f8517002611d404681e72492229c3b3816f0f822eb45a9834f03ba0f2c12b837c811b012c00b8081040a017c0aa851f0a2e004c13488cf02de2d4c37a4047800a005c8a491df011a0354023408d800a111c00b8081040a012c02f8013229202341048046811b055428f80a704d24dc446787670eca05bc3e08ff7175a0d3c1be819f01990206025805f002e004c0ea80052292025c0408313063e035c06a4081a2920954040808c812f055428b80130462233c0b78b5304a9017e025801700be45240ca820502a6145c0528483000a15fc5b784ab03ee2654833874f14ae1a441218257080602bc215875f265603da02fc017000a065428b857f02be40a2025c04b012e0644002851f0c42004c8a4801703aa06240ac81c100be04a407b4097800a005c0608097032208440c480050e8a183c10280a503ee004c8a490eb20c2419c985842b14ae165c05081e703ca09444ac40a180ee00e40c94097800a111c0098017012e268ca7b4097802e00148a4803d008d02360b0888a808f111c02380a50e8a10140fb91c480bb004c32881fa809745240ca8013002e120c002857f0a1612ac4ca819101420a2c9e4930b03ee183c841869100ca1a0200bc0170345006e07f8192802f005c00d8013032600dc43d876d20ee08c4055401b802e006c0d18005008e111c806849d0809006e00290870329005e00d80170322001402e844120c2127402581a310f61db440281950ade148c0ac405d802607540d18195012e0fa407b404b80ea004c00280c1042208140ca81a3005b055c04681d5035a061402e4017802e064c00980051262012c0168ae28097042425a801b002606fc0fd81c90a12002c14840178326006c02580168133052c0ac404b82d6001422390110026268c04c901e802f03a41f48017037e006c0e484fb002602d40fd401b800a006c22086350321006e0029087002603040c8804b0356062c122819b01da049400d936d0da208141b189db06a205620cdc0050326012c29b801302b207541028053002e066a0d5c4ab210e012c862936b0422494c8ed86910b0a03b4378826d203905d623c9469020105862628042802f030423a801682530fa423a827c824b08b401289d4821b3ff40fd410187ce42aa05ad0b702f211e43b6880f23de282c08680e8800b004c002405b84de0972002c1af000a0752020c84303210016002805b1ffa10f43e7876b0fb619440c785830e12519407b84c30082158422f816f28622c7a04bc4fb08f2049443d401b818203b406080b923b602ec0b0824503160e4400d405b800a068c8f6876d10f50016002819280871c2424186392a5a51cc80c86b30f3d00160d780050086) (ReplayFast.packedGroup 6 0xc448680cb018e4524005848108820a0459f84c7097e080c07c861d227e100c047851b21d606042e480c48017000402f80cd005e002c0ff810f043e0d5c01f400b800200bc30980e901d600dc9248605042a1d7c3b188d5074e1bbc00590ae819b00040bb861301c1032e00080c70b061f1c06486e300fd032698c808c817f000401781af01be02fc064843d145503264e68a23034a068451a84e71369031e00380a18142438c00040a18002022c05081d4806300040188613115207ba046c08d0001031619390190d6643ea061c157086e09a41ae85eb14c502ee01b811881730e2c89040b3a6320752051c0a300010296421802e813b465c497400984ce00dc9318fc300121d8a04cc1430042427203fc18315e63efc5d64079800201e407b407d8a3e027203dc007032101e63e38007005101d60aa800e80cf4e9c2d190030292173c33a9001063611a40c640558c1e1742024c0310c2607ba00dc0850375001e00d800700771b8401d404189024e9c5c6401b802600040e7801a800f001c0ca403b810a063a01ac471020500c69d380d4805f02640c9400fa5da4a2a003c001035e001c0078029014a00c40d184850a2e060c232802f018603da018c031032648943e790e1018e01da018c61f07ce022c0859291239a1f940be8077037a068a014c00f00520412016c51f00cd00a60d7800f0052185428f861f000e022c0c9819100a249243af803500cd00a631f81d4801f001c0d78001032e004c0ea8b170326003c0c8874b086200a407b400f8002004c9eb82b1162e064c0ea935b1056497407b8015001e10c405c94d5049d001e0d780070002065c0098b1703aa4f5c0c982b1005203dc218874b03224974415800f002a535413280ba8053004c58b819327ae07549ad8040800f056430f80070166064a003c51f005a00c40d780c50076140430f800101ee028c240806d087a0fec94a91d90f9e1f640d18fc90ed21d749f792490b6a0644014819d264a03c400380331fe2012403b4029800201f40148076806306bc062803b0c3e147c01684a1093e00040d680f7087a01ec03e8077005206449248fcf0ebe1d8c2cc8fc90dde01fc03c82190416001c02a82e2805310f40368481031200ec03a851f0092438c9eb817d04f600a483d87570eaa1f4403383fd27de473c2cb803080fb10f401d90e1042a3fb43e787d9273605f47e4875d032201f406f800726be211203dc1af018a03dc28f86050a0200b408d80c900ee098403d80ca819306bc000851f005a0324102816711f60644871916927ad032e00084810076187c28f843d21c2167c10a87d70f9e1f543c9874d00ce3fdc0e693ef0a4e16f444785fb106a191414a40c980761404063819124921d8c3e98ffd03aa1b8c0c7857b21c9031e8718104818b0004061c613020903060ad920480d30a7c243928501b2493c034818105b902660008099016502de9fe919d012902ce000808b0035027e2d789b0813b08ac0c8409980262c5a049c191028e0562033c197034648940ca4053827e184c08a405183aa011e07b8013008b184c0cb40319f5e3a1a000c001006100b604c8194804b18fc0bb40018186000200dc04702f9003e0be870100ed0006000801a800702140f84001800207540078195004a000c0cb86e102fa19340c7402581ce00b423d86ed040a5164149809d23aa402c9098171004900b63b6879d0dda019a013c3250626048c180400180ee07540138001001e072437081f1000619140ff4027804e003c0ca4027a2d2051413d804926da4dac102802d02b2000c0cb847b02e246f43b6877b0f3a0d441498605004d00b606080030326268c024827b26da0aa4102936b211a45a40a2802d027e044c0ae8235078e092c05993c1150205e45b18024805b4db400189a3040a065c0be847b0c0a0112014c029036e169411985c9086a07aa00fc5150d8a1192007c0010322014429c802d01ce0564007801e80a300b4073823d0346056404c856f00a2064c04994fd0ed9014601681590346091402980e708f6147c8e5862103aa06bc2ff81010ee61e0ca4780070526032a016c0b7013e0814028805301ce06240d18193018a05e4016809d035e243403b40b7813e0814028805301ce472c07181a303aa13ec0bc847301ee076449e8076813f014c05b8051013e03160738605032605d40d1409f80a6540c0d7400f813e002c23d800f013f14042ff847b03b61fac0038783291d014e0be809f0c2a039c029820502a2007e00f81a2813f014c102809f03a6030e31f80e6813f039c3218151003e077a029c17d0182014c0d3815b101203b4993405380a6007c073817d051e11ec00180c1013208f4122818b234a1dc44088185035a05640d18fc70ade282c006800701ea03cc0d480c306660f0c04f8775023a01d40768246813f46943b7876d051e409c0fa84bb0b8618148ee82b903f1014e0be864301cd003e00790c880a3039c31f801f803e0752012c0cd0229007e00f805301ce00948ef8649039644cc06d4025804a039c149847b0182000c154801b01da031480b8863013e3f8c52a879d09f20142012c0e70526030400182a900ea009400d405381ce006c8e5805303250146302829308f61db441380c723aa032402880ef02de11f426184290c52035a033c6cd0409014e00f847b035e)) (q (ReplayFast.packedGroup 6 0xe00480270056001400140098002005c0048205000a00bc01b801f002606bc0a980a90eca1e2400e816f0306210c0ee82d103bd0076000801f0026005c0d7829f2002007200fc005031e021401e40178002002401c8033000a007c00b89910052121c14186110de1005e0138009040a012c0178191002e01da01cc001008e007e05180010066144401380092292007c02090ff040a00bc0c8923700ee4c7c3b3879303324f4a00fc00109020024019801f000a0a0c30890830ba5007e0198511003d00ce00080a3000a45240048033002600d401c848108820a0425f81d70406100c23284af0a361bca01cc0012292001400480270066004c01a8049007200bc066804300be13ec06740498146000424281830a2e025c5d68465076e01fc0e88202807300042b4854b15e6060c10b4033800200240138005006615a403f854a806700040138009040a001401780330c7e00e40e2816503e20374061829f09f6034ca3881ba80731944019c009040a009c56a8005005e07ec0ee81c7006e00cc05484fb0ece077c3e08038804f001c0048005004e1bd2014c03d0051002600080490012037c415815b04e24d3a004c009000a07c402e80498002452401a8049090201b4030817f00ca001c06f813b02b6030484781d507ca0f5405f4065801200143904061800201240048005108a037c3904049801200a402180070079010e032800080130024009802b800a0a32010c65103a900660c781a320660652004c0190011007e00080a3090246ec2e9913f009a088200cc6ed003e008400080350a2e060c242826b000a45240158567098a010ca46807307160e6c00c81428087000414d83d106b20efa015c0010a2e060c1db809920490096000848527de035c19d9000804300142a58021005e033c27d81a2804307140428024803f000405180052292007c0e2820702ee02240668025090209cc01581af04a6023c3e381c30a96020c959401f8002010c024801f00422bca00fc00101460a6c2428005003e1c5a010c0010092060c28b84850ace1344269800100c200847f2824080c3050c05c813c8093000428b8183122200840a1838b0279010e00080a3000a152c2c38043014e00bc10f86130092181412980b101d6492437e84810ebe020c4cd83a68093094c05e4043800a010c04881ba808713ec002854b005e08ac05d4009801200f63288645042500a6000800500520592004c0050012059201cc00100fa060c1028bad0796095c9f8403580920002019c03705ed00a630980d2804b00940e340098c7e0772002c009000a009e00080df008603f2002c001001216140458033035e12ac0138191000200cc0d780090dba1b448a480050882181c2e991f5167d001601480c90002028c01780370012144401981af0b0a40a40a284ab0dba1b940149149090e4d9c89f821d0bfa413425284b5015e1d9c3af87630aca1f6c377800503c204cc01c804d01d5001602c8035006e00140ef40338002002436e86d1005245240178033007a02049b381bf021a1f3c3ed806101d2181c340904d0b8a422a030c001229200bc238810329b612d42de84a5274100ce014803280b7023431f8667021d013e42181d4806702940ea40298dc20022005c00f03c90026000800b0012060c2c193bf00a100260638191001206bc005802f005200cc0e3807503c900ce1f3802f002600ac924875f0ec61f4c87080bd236600fa015c02f10960222014c001001206bc018800b018e45240178029038e004c02d826f087a0334015900102fe0604a4682d728c60f64102803302a619a40568fce8053031c004802880670d7c4b7816d028100ae000826f2292016c009829b052e00ac2e790030cee1b8c1af8033291a406416f913501a20db2019c00102fe4f1a015c001052e0a6c0368481005610a426380c4805300a4000400b8012031c000800b00520722005c02f108606ba004c0010012031c019800b26ce0644017803704b602ac3b38793009e09e4044404f84b600bc01b80ab0ece1e4c027805584f202f2027c25b005e00dc0f1400980020024005829f0062031c8a4804f00da0a040388239098e018480c948d0d665144529404f818e0644000800b006600249b3802f006e013c0e180e1086e11c4842875f0ec61f6c377921d2635013e0009367005e013c92487651fee127487381a2809f013420240338016004c0ea40098002002c9b38013018e00bc2158441006600240f2821500d10026027825b0011013e01780e9009e016410a805480130004017800913521d7c3ed8215017a022407587ad00b211c417a85fd0ab90026017825b13521d8c37787b501d61674004406983f6071c0f083432491015602a80e90362013a02ac98b20f250fa019c0010016110402a829f090e00c48a48069006601ac1ec822305ad01ae00087b90ff100ce00080a3009a0a7c2439149061e01ac08881b50ff200cc2d7813720f901a600080a3001600c48a48069009a110402a829f090e031c13582cf01360c3c03581b50ff200cc098813701f62dfc04f81b903d9026e000800b0062452403482cf04d601342208013018e032c84586110135032e479859103da1a3c176405580020c6c40b80552865002e059800b229200c404780470001023e000848108820a0425f84cb01f2100a005c0a30002) (q (ReplayFast.packedGroup 5 0x1e2002c0050321000e00080070322002c0ca80030002004c01781a30022065a005c03b000100265078002800b001c000c00127ad000e0be8001800605640008013000a065a000c1d5002e051c0178037015202cc0008009171600343b38793046201dc0178017006e3fca004c02f002e051c01b80a90ece1e4c0058054800302cc00581a3000202cc0178017028e00dc05487651fee1d7c7e487670f42002c8a48173005206bc026860317d2496410280f7088246ec0728018800b000c30f863f002a00140078009029d003e00080a308822cfc0018281097e1f1c24080352292080c03385d304fd00260008017002a00143e3863f005e00dc00481de800b187c01a80170c7e00bc8a480370006001400781df0012053a007c61f006a452400281af003a003c3af801b005a070a00dc6e10035007600b800325fe0562007c1af001e005c0018087024e1b840428120802b000431f8050801f005c0178037001318140a3809c800b002c0d78005016600045c4842b00da103400b802f006e0024007801d01521d9c3af87a11f92000400b8485005e00dc00180790b3e04e404480b701fd003e00b802f006e0ff43ec8769003a02a2004c001171210ac00b80a700064a64004859701263f3a004c00104de49540f4894105be0b5c06889610b060092002c0010016011400081af0016001400b805b005e051c2428015001e002200ac0150eca3fdc3b187d30ebe3f243b387a1002e09bc00f8021040a1bb437180e1275a034a010c001005e005c01b837f05e202da00fc001002e022c01780370b2e48041fe401d8002028c2428017014e000c0a2807d028e40dc0934015a5fe005a005c013002e00bc005804f035d002e00087c701ee000400b80a70006024c0178037002602a43af87db053e005411d85bd0016117c02c8437082612d4a35828c802b004c00a87090042077200ac70904a9002e000829f2116007c00a800b11e60074800401580020a7c011801d1f69002e000829f00624524031801f0492004c0178017006e029c001800b04464e1c0138205044e087400a804d015e3ed40d787670ebe05bc3d08fc9005202540a74029814a005a013c017014e000c0f581ed04d60cfc113816300ad002e000829f163e004c001800b016a053a005c001005e005c009829f163e051c01387c7171206bc215874b0015009e0518013002e029c017802703c2079402c8437226e08540d98b6100d1009e00b825b005e26a43b38793005e09e4037401f8002121414f80630062452418787f9003b0004051848508ca1564000829f0c71005e03d80a103210026000803f0c2603aa002c00100a6) (ReplayFast.packedGroup 0 0xa00bc000800b0026000c0ca81970012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35914 : (runProg 6 (evenMask 217) (s35914,get4 s35914 0) p35914).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h16 h21 h38 h52 h56 h74 h80 h85 h102 h104 h108 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s35914 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3724,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z979 91),(R Z4803 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1754,(R Z6723 u104 104),Z1754,Z1754⟩,⟨(R u37 Z2708 37),(R (R Z7209 u10 10) u74 74),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z167 u8 8),(R Z4032 u8 8),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1143 u85 85),Z5208,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1997 101),Z6843,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2945 121),Z7343,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4276,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1355,Z5968,Z1355,Z1355⟩,⟨(R u37 Z2285 37),Z6954,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3234,Z7566,Z3234,Z3234⟩⟩,⟨⟨Z764,Z4586,Z764,Z764⟩,⟨Z1529,(R (R Z6222 u10 10) u74 74),Z1529,Z1529⟩,⟨Z2464,Z7067,Z2464,Z2464⟩,⟨Z3447,(R Z7803 u104 104),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3814,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1021,(R Z4852 u8 8),Z1021,Z1021⟩,⟨Z1812,Z6745,Z1812,Z1812⟩,⟨(R u56 Z2808 56),(R (R (R Z7240 u10 10) u74 74) u104 104),(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4098,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1193,Z5322,Z1193,Z1193⟩,⟨Z2134,Z6872,Z2134,Z2134⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7372 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u108 Z611 108),Z4368,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1390 91),Z6028,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2330,Z6991,Z2330,Z2330⟩,⟨Z3270,Z7675,Z3270,Z3270⟩⟩,⟨⟨(R u16 Z789 16),Z4676,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u27 Z1554 27),(R Z6462 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2560,Z7116,Z2560,Z2560⟩,⟨Z3524,Z7846,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5058,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u108 Z1846 108),Z6767,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u56 Z2862 56),(R (R Z7262 u10 10) u74 74),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z300,Z4150,Z300,Z300⟩,⟨Z1228,Z5433,Z1228,Z1228⟩,⟨(R u108 Z2200 108),Z6896,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u126 (R u121 Z3137 121) 126),Z7510,(R u126 (R u121 Z3137 121) 126),(R u126 (R u121 Z3137 121) 126)⟩⟩,⟨⟨Z669,Z4450,Z669,Z669⟩,⟨(R u91 Z1425 91),Z6080,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2401,(R Z7013 u104 104),Z2401,Z2401⟩,⟨(R u126 Z3306 126),Z7738,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z896,(R Z4756 u8 8),Z896,Z896⟩,⟨Z1606,Z6566,Z1606,Z1606⟩,⟨(R u52 Z2600 52),Z7140,(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3994 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1109,Z5115,Z1109,Z1109⟩,⟨(R u101 Z1902 101),Z6804,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u56 Z2883 56),(R (R Z7291 u10 10) u74 74),(R u56 Z2883 56),(R u56 Z2883 56)⟩⟩,⟨⟨Z385,Z4208,Z385,Z385⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5735,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2262 108),Z6918,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u126 Z3198 126),Z7537,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z717,Z4526,Z717,Z717⟩,⟨Z1496,(R (R Z6170 u10 10) u74 74),Z1496,Z1496⟩,⟨Z2431,(R (R Z7042 u10 10) u74 74),Z2431,Z2431⟩,⟨Z3373,Z7768,Z3373,Z3373⟩⟩,⟨⟨Z925,(R Z4777 u8 8),Z925,Z925⟩,⟨(R Z1656 u80 80),(R Z6620 u104 104),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u56 (R u52 Z2654 52) 56),(R (R Z7174 u10 10) u74 74),(R u56 (R u52 Z2654 52) 56),(R u56 (R u52 Z2654 52) 56)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3746,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z989,(R Z4816 u8 8),Z989,Z989⟩,⟨Z1762,Z6729,Z1762,Z1762⟩,⟨(R u101 Z2729 101),(R (R Z7214 u10 10) u74 74),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z180,(R Z4048 u8 8),Z180,Z180⟩,⟨Z1148,Z5214,Z1148,Z1148⟩,⟨(R u56 Z2028 56),(R Z6848 u104 104),(R u56 Z2028 56),(R u56 Z2028 56)⟩,⟨(R u57 Z2956 57),Z7352,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4296,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1377 27),Z5990,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2294 37),Z6972,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3245,Z7647,Z3245,Z3245⟩⟩,⟨⟨(R Z771 u80 80),Z4598,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u126 Z1535 126),(R (R Z6227 u10 10) u74 74),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2511,Z7086,Z2511,Z2511⟩,⟨Z3472,(R Z7809 u104 104),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1032,(R Z4861 u8 8),Z1032,Z1032⟩,⟨Z1817,(R (R Z6750 u10 10) u74 74),Z1817,Z1817⟩,⟨Z2832,(R (R Z7246 u10 10) u74 74),Z2832,Z2832⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4124,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1197 u85 85),Z5366,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2148,Z6881,Z2148,Z2148⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7383,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4398,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1394,Z6032,Z1394,Z1394⟩,⟨(R (R Z2355 u38 38) u62 62),Z6996,(R (R Z2355 u38 38) u62 62),(R (R Z2355 u38 38) u62 62)⟩,⟨Z3274,Z7688,Z3274,Z3274⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4698,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u27 Z1571 27),Z6498,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2584,Z7123,Z2584,Z2584⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3883,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 Z1096 21),Z5076,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6774,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u56 (R u52 Z2866 52) 56),(R (R (R Z7267 u10 10) u74 74) u104 104),(R u56 (R u52 Z2866 52) 56),(R u56 (R u52 Z2866 52) 56)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4166,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1233,Z5467,Z1233,Z1233⟩,⟨Z2222,(R (R Z6901 u10 10) u74 74),Z2222,Z2222⟩,⟨(R u121 Z3144 121),Z7521,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u16 Z674 16),Z4476,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u91 Z1429 91),Z6094,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2408,Z7024,Z2408,Z2408⟩,⟨Z3321,(R Z7743 u104 104),Z3321,Z3321⟩⟩,⟨⟨Z905,(R Z4760 u8 8),Z905,Z905⟩,⟨Z1621,Z6584,Z1621,Z1621⟩,⟨Z2636,(R Z7146 u104 104),Z2636,Z2636⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4004 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1115,Z5127,Z1115,Z1115⟩,⟨(R u37 Z1959 37),(R Z6821 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2931 121),Z7310,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z402 u104 104),Z4216,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5769,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2268 108),Z6923,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u126 Z3202 126),(R Z7543 u104 104),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z721 u80 80),Z4542,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1501,(R (R Z6190 u10 10) u74 74),Z1501,Z1501⟩,⟨Z2435,(R (R Z7047 u10 10) u74 74),Z2435,Z2435⟩,⟨Z3380,(R Z7774 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z931,(R Z4786 u8 8),Z931,Z931⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6672,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u56 (R u52 Z2659 52) 56),(R (R Z7179 u10 10) u74 74),(R u56 (R u52 Z2659 52) 56),(R u56 (R u52 Z2659 52) 56)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3754,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1003,(R Z4826 u8 8),Z1003,Z1003⟩,⟨Z1787,Z6734,Z1787,Z1787⟩,⟨(R u101 Z2740 101),(R (R (R Z7230 u10 10) u74 74) u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z186,Z4072,Z186,Z186⟩,⟨(R u21 Z1162 21),Z5235,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u121 Z2096 121),Z6854,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u126 (R u121 Z2977 121) 126),Z7357,(R u126 (R u121 Z2977 121) 126),(R u126 (R u121 Z2977 121) 126)⟩⟩,⟨⟨(R u91 Z555 91),Z4320,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1381 91),(R Z6000 u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2311 101),Z6977,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3252,Z7654,Z3252,Z3252⟩⟩,⟨⟨(R Z775 u80 80),Z4646,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1540,(R Z6262 u104 104),Z1540,Z1540⟩,⟨(R u121 Z2529 121),Z7092,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3491,(R Z7816 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3854,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1040 u116 116),(R Z4876 u8 8),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1822,(R (R Z6755 u10 10) u74 74),Z1822,Z1822⟩,⟨Z2850,(R (R Z7251 u10 10) u74 74),Z2850,Z2850⟩⟩,⟨⟨Z285,Z4132,Z285,Z285⟩,⟨Z1201,Z5379,Z1201,Z1201⟩,⟨Z2160,Z6885,Z2160,Z2160⟩,⟨(R u108 Z3094 108),Z7395,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z645,Z4428,Z645,Z645⟩,⟨(R u27 Z1398 27),Z6056,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u126 Z2367 126),(R Z7001 u104 104),(R u126 Z2367 126),(R u126 Z2367 126)⟩,⟨(R u56 Z3284 56),Z7703,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4728,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1586 91),Z6536,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2588 u116 116),(R Z7129 u104 104),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3566⟩⟩,⟨⟨⟨Z88,(R Z3978 u8 8),Z88,Z88⟩,⟨(R u21 Z1100 21),Z5083,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6794,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u56 (R u52 Z2870 52) 56),(R (R Z7278 u10 10) u74 74),(R u56 (R u52 Z2870 52) 56),(R u56 (R u52 Z2870 52) 56)⟩⟩,⟨⟨Z334,Z4188,Z334,Z334⟩,⟨Z1241,Z5487,Z1241,Z1241⟩,⟨(R u108 Z2254 108),(R (R Z6907 u10 10) u74 74),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u126 Z3187 126),Z7526,(R u126 Z3187 126),(R u126 Z3187 126)⟩⟩,⟨⟨Z681,Z4490,Z681,Z681⟩,⟨(R u21 Z1455 21),(R (R Z6102 u10 10) u74 74),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2416,Z7029,Z2416,Z2416⟩,⟨Z3339,Z7754,Z3339,Z3339⟩⟩,⟨⟨Z909,(R Z4765 u8 8),Z909,Z909⟩,⟨Z1634,Z6600,Z1634,Z1634⟩,⟨(R Z2644 u116 116),Z7160,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4012 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1135,Z5141,Z1135,Z1135⟩,⟨(R u37 Z1969 37),Z6827,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2935 121),Z7315,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z406,Z4230,Z406,Z406⟩,⟨Z1307,Z5780,Z1307,Z1307⟩,⟨(R u108 Z2272 108),Z6929,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u126 Z3206 126),Z7554,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u16 Z726 16),Z4558,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1506,(R (R (R Z6201 u10 10) u74 74) u104 104),Z1506,Z1506⟩,⟨Z2443,(R (R Z7052 u10 10) u74 74),Z2443,Z2443⟩,⟨Z3386,Z7785,Z3386,Z3386⟩⟩,⟨⟨Z935,(R Z4792 u8 8),Z935,Z935⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6712,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2663 52),(R (R Z7185 u10 10) u74 74),(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u52 Z1009 52),(R Z4838 u8 8),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨Z1797,Z6739,Z1797,Z1797⟩,⟨(R u126 Z2784 126),(R (R Z7236 u10 10) u74 74),(R u126 Z2784 126),(R u126 Z2784 126)⟩⟩,⟨⟨Z190,Z4084,Z190,Z190⟩,⟨Z1181,Z5315,Z1181,Z1181⟩,⟨(R u121 Z2109 121),(R Z6860 u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2981 121),Z7364,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u16 Z570 16),Z4344,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u91 Z1385 91),Z6018,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2320 101),Z6983,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3260,(R Z7661 u104 104),Z3260,Z3260⟩⟩,⟨⟨(R u16 Z781 16),Z4670,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u126 Z1544 126),(R Z6370 u104 104),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u52 Z2544 52),Z7109,(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3510,Z7836,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 Z1051 21),(R Z4886 u8 8),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u52 Z1830 52),(R (R Z6761 u10 10) u74 74),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R Z2856 u120 120),(R (R Z7256 u10 10) u74 74),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R Z295 u102 102),Z4142,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u56 Z1214 56),Z5409,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R Z2193 u44 44),Z6891,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z3118 57),(R Z7504 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z660,Z4442,Z660,Z660⟩,⟨(R u91 Z1421 91),Z6068,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2382,Z7007,Z2382,Z2382⟩,⟨Z3297,Z7724,Z3297,Z3297⟩⟩,⟨⟨(R u65 Z872 65),(R Z4752 u8 8),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1596 91),Z6552,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2592,Z7135,Z2592,Z2592⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3986 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 Z1104 21),Z5091,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1897 101),(R Z6798 u104 104),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u56 (R u52 Z2876 52) 56),(R (R Z7284 u10 10) u74 74),(R u56 (R u52 Z2876 52) 56),(R u56 (R u52 Z2876 52) 56)⟩⟩,⟨⟨Z350,Z4198,Z350,Z350⟩,⟨(R Z1250 u120 120),Z5612,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u108 Z2258 108),(R (R Z6912 u10 10) u74 74),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u126 Z3194 126),(R Z7531 u104 104),(R u126 Z3194 126),(R u126 Z3194 126)⟩⟩,⟨⟨Z691,Z4516,Z691,Z691⟩,⟨Z1476,Z6150,Z1476,Z1476⟩,⟨Z2424,Z7036,Z2424,Z2424⟩,⟨Z3353,Z7760,Z3353,Z3353⟩⟩,⟨⟨Z918,(R Z4770 u8 8),Z918,Z918⟩,⟨Z1650,(R Z6608 u104 104),Z1650,Z1650⟩,⟨(R u52 Z2649 52),Z7165,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3641⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4024 u8 8),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1139,Z5154,Z1139,Z1139⟩,⟨(R u37 Z1973 37),Z6837,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2940 121),Z7334,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z447 65),Z4256,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1331 u10 10),Z5958,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2276,Z6949,Z2276,Z2276⟩,⟨(R u126 Z3210 126),Z7559,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u16 Z733 16),Z4570,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1514,(R (R Z6210 u10 10) u74 74),Z1514,Z1514⟩,⟨(R u16 Z2450 16),Z7058,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3441,Z7790,Z3441,Z3441⟩⟩,⟨⟨Z959,(R Z4799 u8 8),Z959,Z959⟩,⟨(R Z1733 u38 38),Z6719,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u52 Z2667 52),(R (R Z7204 u10 10) u74 74),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3742,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z980 91),(R Z4806 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1759 u102 102),Z6725,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7210 u10 10) u74 74),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z173,(R Z4038 u8 8),Z173,Z173⟩,⟨(R Z1144 u85 85),Z5210,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1998 101),Z6845,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2949 57),Z7344,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4286,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1356 u74 74),Z5976,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u37 Z2287 37),Z6956,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3236,Z7643,Z3236,Z3236⟩⟩,⟨⟨Z765,Z4588,Z765,Z765⟩,⟨(R u126 Z1530 126),(R (R Z6224 u10 10) u74 74),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u108 Z2467 108),Z7083,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3449,(R Z7805 u104 104),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3816,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1026,(R Z4853 u8 8),Z1026,Z1026⟩,⟨Z1813,Z6746,Z1813,Z1813⟩,⟨(R u56 Z2813 56),(R (R Z7242 u10 10) u74 74),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4102,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1194,Z5342,Z1194,Z1194⟩,⟨(R (R Z2140 u10 10) u44 44),Z6873,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7374 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4380,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u91 Z1391 91),Z6029,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2351 u38 38),Z6992,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3271,Z7676,Z3271,Z3271⟩⟩,⟨⟨(R u16 Z790 16),Z4682,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u27 Z1560 27),(R Z6464 u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2573,Z7118,Z2573,Z2573⟩,⟨Z3525,Z7848,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3880,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5061,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1848,Z6769,Z1848,Z1848⟩,⟨(R u56 Z2863 56),(R (R Z7263 u10 10) u74 74),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4160,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1229,Z5443,Z1229,Z1229⟩,⟨(R u108 Z2201 108),Z6898,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u126 (R u121 Z3138 121) 126),Z7512,(R u126 (R u121 Z3138 121) 126),(R u126 (R u121 Z3138 121) 126)⟩⟩,⟨⟨Z670,Z4470,Z670,Z670⟩,⟨(R u91 Z1426 91),Z6084,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2404,(R Z7014 u104 104),Z2404,Z2404⟩,⟨(R Z3315 u120 120),Z7739,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z898,(R Z4757 u8 8),Z898,Z898⟩,⟨(R u16 Z1614 16),(R Z6570 u104 104),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2613,Z7142,Z2613,Z2613⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3995 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1112,Z5116,Z1112,Z1112⟩,⟨(R u101 Z1903 101),Z6805,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z2915 57),(R (R Z7292 u10 10) u74 74),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z391,Z4210,Z391,Z391⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5737,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2263 108),Z6920,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u126 Z3199 126),Z7538,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z4528,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R Z1498 u85 85),(R (R Z6178 u10 10) u74 74),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2432,(R (R Z7043 u10 10) u74 74),Z2432,Z2432⟩,⟨Z3375,(R Z7770 u104 104),Z3375,Z3375⟩⟩,⟨⟨Z927,(R Z4783 u8 8),Z927,Z927⟩,⟨(R Z1657 u80 80),(R Z6624 u104 104),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u52 Z2656 52),(R (R Z7176 u10 10) u74 74),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3749,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u52 Z999 52),(R Z4819 u8 8),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R Z1763 u102 102),Z6730,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u101 Z2732 101),(R (R Z7227 u10 10) u74 74),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z183,Z4052,Z183,Z183⟩,⟨(R u21 Z1151 21),Z5215,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6850,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u126 (R u121 Z2973 121) 126),Z7353,(R u126 (R u121 Z2973 121) 126),(R u126 (R u121 Z2973 121) 126)⟩⟩,⟨⟨(R u91 Z548 91),Z4302,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1378 91),Z5994,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2304 101),Z6973,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3246,Z7649,Z3246,Z3246⟩⟩,⟨⟨(R Z772 u80 80),Z4622,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u126 Z1536 126),(R (R Z6228 u10 10) u74 74),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2516 121),(R Z7087 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3475,(R Z7810 u104 104),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3829,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1037 u116 116),(R Z4862 u8 8),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1818,(R (R Z6752 u10 10) u74 74),Z1818,Z1818⟩,⟨Z2843,(R (R Z7247 u10 10) u74 74),Z2843,Z2843⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4126,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R Z1198 u85 85),Z5375,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 Z2154 108),Z6882,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7385,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4412,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1395 27),(R (R Z6034 u10 10) u74 74),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u126 Z2358 126),Z6998,(R u126 Z2358 126),(R u126 Z2358 126)⟩,⟨(R u56 Z3281 56),Z7691,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩,⟨⟨(R u16 Z800 16),Z4700,(R u16 Z800 16),(R u16 Z800 16)⟩,⟨(R u91 Z1580 91),Z6512,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2585,Z7126,Z2585,Z2585⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3951,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 Z1097 21),Z5077,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u37 Z1879 37),Z6776,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u56 Z2867 56),(R (R (R Z7269 u10 10) u74 74) u104 104),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨(R Z326 u5 5),Z4168,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1235,Z5468,Z1235,Z1235⟩,⟨(R u108 Z2250 108),(R (R Z6903 u10 10) u74 74),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z3149 121),Z7522,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u16 Z675 16),Z4482,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u91 Z1430 91),Z6096,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2409,Z7025,Z2409,Z2409⟩,⟨Z3322,(R Z7745 u104 104),Z3322,Z3322⟩⟩,⟨⟨Z906,(R Z4761 u8 8),Z906,Z906⟩,⟨(R u16 Z1622 16),Z6592,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2639,(R Z7147 u104 104),Z2639,Z2639⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4006 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1132,Z5128,Z1132,Z1132⟩,⟨(R u37 Z1960 37),Z6823,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2932 121),Z7311,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4218,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5771,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2269 108),(R Z6924 u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u126 Z3203 126),(R Z7544 u104 104),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z722 u74 74),Z4544,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1502,(R (R Z6192 u10 10) u74 74),Z1502,Z1502⟩,⟨Z2437,(R (R Z7048 u10 10) u74 74),Z2437,Z2437⟩,⟨Z3382,(R Z7775 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z932,(R Z4787 u8 8),Z932,Z932⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6684,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u56 (R u52 Z2660 52) 56),(R (R (R Z7180 u10 10) u74 74) u104 104),(R u56 (R u52 Z2660 52) 56),(R u56 (R u52 Z2660 52) 56)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3756,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u52 Z1004 52),(R Z4827 u8 8),(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨Z1788,Z6736,Z1788,Z1788⟩,⟨(R Z2748 u85 85),(R (R Z7232 u10 10) u74 74),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z187,Z4076,Z187,Z187⟩,⟨(R u21 Z1164 21),Z5248,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u121 Z2100 121),Z6855,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u126 (R u121 Z2978 121) 126),Z7359,(R u126 (R u121 Z2978 121) 126),(R u126 (R u121 Z2978 121) 126)⟩⟩,⟨⟨(R u91 Z557 91),Z4324,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1382 91),Z6006,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2313 101),Z6979,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3257,Z7655,Z3257,Z3257⟩⟩,⟨⟨Z776,Z4650,Z776,Z776⟩,⟨(R u126 Z1541 126),(R Z6264 u104 104),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2532 121),Z7093,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3495,(R Z7817 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3858,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1041 u116 116),(R Z4882 u8 8),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u52 Z1824 52),(R (R (R Z6756 u10 10) u74 74) u104 104),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R Z2853 u120 120),(R (R Z7252 u10 10) u74 74),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z287,Z4136,Z287,Z287⟩,⟨Z1203,Z5402,Z1203,Z1203⟩,⟨(R Z2168 u74 74),Z6887,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u108 Z3097 108),Z7396,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z647,Z4430,Z647,Z647⟩,⟨(R u27 Z1400 27),Z6058,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u126 Z2371 126),Z7003,(R u126 Z2371 126),(R u126 Z2371 126)⟩,⟨(R u126 Z3291 126),Z7718,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4733 u8 8),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u91 Z1590 91),(R Z6538 u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2589 u116 116),Z7131,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3980 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 Z1101 21),Z5085,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z1894 101),Z6795,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u56 (R u52 Z2871 52) 56),(R (R Z7280 u10 10) u74 74),(R u56 (R u52 Z2871 52) 56),(R u56 (R u52 Z2871 52) 56)⟩⟩,⟨⟨Z347,Z4190,Z347,Z347⟩,⟨Z1244,Z5493,Z1244,Z1244⟩,⟨(R u108 Z2255 108),(R (R Z6908 u10 10) u74 74),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u126 Z3188 126),Z7528,(R u126 Z3188 126),(R u126 Z3188 126)⟩⟩,⟨⟨(R u16 Z685 16),Z4504,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u21 Z1461 21),Z6114,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2417,Z7030,Z2417,Z2417⟩,⟨Z3341,Z7756,Z3341,Z3341⟩⟩,⟨⟨Z910,(R Z4767 u8 8),Z910,Z910⟩,⟨Z1641,(R Z6605 u104 104),Z1641,Z1641⟩,⟨(R Z2645 u116 116),Z7161,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3635⟩⟩,⟨⟨⟨Z139,(R Z4016 u8 8),Z139,Z139⟩,⟨Z1136,Z5145,Z1136,Z1136⟩,⟨(R u37 Z1970 37),Z6829,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2936 121),Z7317,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z417 1),Z4234,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1318,Z5851,Z1318,Z1318⟩,⟨(R u108 Z2273 108),Z6931,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u126 Z3207 126),Z7555,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u16 Z728 16),Z4562,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1508,(R (R (R Z6202 u10 10) u74 74) u104 104),Z1508,Z1508⟩,⟨(R u16 Z2444 16),Z7054,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3390,Z7786,Z3390,Z3390⟩⟩,⟨⟨(R u27 Z941 27),(R Z4793 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6713,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u56 (R u52 Z2664 52) 56),(R (R Z7186 u10 10) u74 74),(R u56 (R u52 Z2664 52) 56),(R u56 (R u52 Z2664 52) 56)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3810,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1010,(R Z4839 u8 8),Z1010,Z1010⟩,⟨Z1799,(R Z6740 u104 104),Z1799,Z1799⟩,⟨(R u126 Z2797 126),(R (R Z7237 u10 10) u74 74),(R u126 Z2797 126),(R u126 Z2797 126)⟩⟩,⟨⟨Z191,Z4086,Z191,Z191⟩,⟨Z1182,Z5316,Z1182,Z1182⟩,⟨Z2112,(R Z6862 u104 104),Z2112,Z2112⟩,⟨(R u121 Z2982 121),Z7367,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u16 Z582 16),Z4346,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u91 Z1387 91),Z6020,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2322 101),Z6986,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3263,(R Z7662 u104 104),Z3263,Z3263⟩⟩,⟨⟨(R u16 Z783 16),Z4671,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u126 Z1545 126),Z6380,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u52 Z2553 52),(R Z7110 u104 104),(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3517,Z7840,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3864,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 Z1057 21),(R Z4888 u8 8),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨Z1831,(R (R Z6762 u10 10) u74 74),Z1831,Z1831⟩,⟨(R Z2857 u120 120),(R (R (R Z7257 u10 10) u74 74) u104 104),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R Z296 u102 102),Z4144,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u56 Z1216 56),Z5420,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R Z2194 u44 44),Z6892,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z3123 57),Z7506,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z665,Z4444,Z665,Z665⟩,⟨(R u91 Z1422 91),(R Z6070 u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2388,Z7008,Z2388,Z2388⟩,⟨Z3300,(R Z7733 u104 104),Z3300,Z3300⟩⟩,⟨⟨(R Z878 u85 85),(R Z4753 u8 8),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1597 91),Z6558,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2593 u116 116),Z7136,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3988 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 Z1105 21),Z5092,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1898 101),Z6800,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u56 (R u52 Z2877 52) 56),(R (R Z7285 u10 10) u74 74),(R u56 (R u52 Z2877 52) 56),(R u56 (R u52 Z2877 52) 56)⟩⟩,⟨⟨Z352,Z4204,Z352,Z352⟩,⟨(R Z1251 u120 120),Z5665,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u108 Z2259 108),(R (R Z6914 u10 10) u74 74),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u126 Z3195 126),Z7533,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z705,Z4518,Z705,Z705⟩,⟨Z1483,Z6160,Z1483,Z1483⟩,⟨Z2427,(R (R Z7037 u10 10) u74 74),Z2427,Z2427⟩,⟨Z3355,Z7761,Z3355,Z3355⟩⟩,⟨⟨Z920,(R Z4772 u8 8),Z920,Z920⟩,⟨(R Z1653 u80 80),(R Z6610 u104 104),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u52 Z2651 52),Z7170,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3642⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4026 u8 8),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1140,Z5175,Z1140,Z1140⟩,⟨(R u37 Z1974 37),Z6839,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2941 121),(R Z7335 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4264,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1344,(R (R Z5962 u10 10) u74 74),Z1344,Z1344⟩,⟨(R u37 Z2278 37),Z6950,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3211,Z7560,Z3211,Z3211⟩⟩,⟨⟨Z739,Z4572,Z739,Z739⟩,⟨Z1517,(R (R Z6212 u10 10) u74 74),Z1517,Z1517⟩,⟨(R u16 Z2451 16),Z7059,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3443,Z7794,Z3443,Z3443⟩⟩,⟨⟨(R u91 Z967 91),(R Z4800 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1734 u38 38),Z6720,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u52 Z2671 52),(R (R Z7205 u10 10) u74 74),(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3743,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z982 91),(R Z4810 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1760 u102 102),Z6726,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7212 u10 10) u74 74),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z174,(R Z4040 u8 8),Z174,Z174⟩,⟨(R Z1145 u85 85),Z5211,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1999 101),Z6846,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2950 57),Z7347,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4290,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1357 u74 74),Z5984,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u37 Z2290 37),Z6957,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3239,(R Z7644 u104 104),Z3239,Z3239⟩⟩,⟨⟨Z768,Z4590,Z768,Z768⟩,⟨(R u126 Z1533 126),(R (R Z6225 u10 10) u74 74),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u108 Z2473 108),Z7084,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3469,(R Z7806 u104 104),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3817,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1027,(R Z4856 u8 8),Z1027,Z1027⟩,⟨Z1814,Z6747,Z1814,Z1814⟩,⟨(R u56 Z2815 56),(R (R Z7243 u10 10) u74 74),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4110,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1195 u85 85),Z5353,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2144 108),Z6875,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7375 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z618,Z4384,Z618,Z618⟩,⟨(R u91 Z1392 91),Z6030,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2353 u38 38) u62 62),(R Z6993 u104 104),(R (R Z2353 u38 38) u62 62),(R (R Z2353 u38 38) u62 62)⟩,⟨(R u56 Z3272 56),Z7680,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨(R u16 Z793 16),Z4684,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u27 Z1564 27),Z6472,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2574,Z7119,Z2574,Z2574⟩,⟨Z3536,Z7852,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5066,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u108 Z1853 108),Z6770,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u56 (R u52 Z2864 52) 56),(R (R Z7264 u10 10) u74 74),(R u56 (R u52 Z2864 52) 56),(R u56 (R u52 Z2864 52) 56)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4162,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1230,Z5444,Z1230,Z1230⟩,⟨(R u108 Z2203 108),Z6899,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z3142 121),Z7513,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z671,Z4472,Z671,Z671⟩,⟨(R u91 Z1427 91),Z6090,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2405,(R Z7015 u104 104),Z2405,Z2405⟩,⟨Z3317,Z7740,Z3317,Z3317⟩⟩,⟨⟨Z901,(R Z4758 u8 8),Z901,Z901⟩,⟨(R u16 Z1618 16),(R Z6572 u104 104),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2632,Z7143,Z2632,Z2632⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3996 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1113,Z5117,Z1113,Z1113⟩,⟨(R (R u101 Z1904 101) u102 102),Z6819,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R u57 Z2929 57),Z7308,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z400 u80 80),Z4212,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5751,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2266 108),Z6921,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u126 Z3200 126),(R Z7540 u104 104),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4530,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R Z1499 u85 85),(R (R Z6186 u10 10) u74 74),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2433,(R (R Z7044 u10 10) u74 74),Z2433,Z2433⟩,⟨Z3376,(R Z7771 u104 104),Z3376,Z3376⟩⟩,⟨⟨Z929,(R Z4784 u8 8),Z929,Z929⟩,⟨(R Z1658 u80 80),(R Z6626 u104 104),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u52 Z2657 52),(R (R Z7177 u10 10) u74 74),(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3750,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1001,(R Z4823 u8 8),Z1001,Z1001⟩,⟨Z1765,(R (R Z6731 u10 10) u74 74),Z1765,Z1765⟩,⟨(R u101 Z2734 101),(R (R Z7228 u10 10) u74 74),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z184,Z4064,Z184,Z184⟩,⟨(R u21 Z1152 21),Z5221,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u57 Z2067 57),Z6851,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2974 121),(R Z7354 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4304,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1379 91),Z5996,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2307 101),(R Z6974 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3247,Z7650,Z3247,Z3247⟩⟩,⟨⟨(R Z773 u80 80),Z4626,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1537,(R (R Z6230 u10 10) u74 74),Z1537,Z1537⟩,⟨(R u121 Z2519 121),Z7089,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3488,(R Z7811 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1038 u116 116),(R Z4863 u8 8),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1819,(R (R Z6753 u10 10) u74 74),Z1819,Z1819⟩,⟨Z2845,(R (R Z7248 u10 10) u74 74),Z2845,Z2845⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4128,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1199,Z5376,Z1199,Z1199⟩,⟨(R u108 Z2155 108),Z6883,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z3052,Z7387,Z3052,Z3052⟩⟩,⟨⟨(R Z643 u5 5),Z4424,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1396 27),(R (R Z6036 u10 10) u74 74),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u126 Z2361 126),Z6999,(R u126 Z2361 126),(R u126 Z2361 126)⟩,⟨(R u56 Z3282 56),Z7699,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4708,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u91 Z1584 91),Z6514,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2586,Z7127,Z2586,Z2586⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3974 u8 8),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 Z1098 21),Z5078,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z1880 37),Z6777,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u56 Z2868 56),(R (R (R Z7270 u10 10) u74 74) u104 104),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨Z331,Z4178,Z331,Z331⟩,⟨Z1238,Z5470,Z1238,Z1238⟩,⟨(R u108 Z2252 108),(R (R Z6905 u10 10) u74 74),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z3150 121),(R Z7523 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z679,Z4486,Z679,Z679⟩,⟨Z1446,Z6098,Z1446,Z1446⟩,⟨Z2411,Z7026,Z2411,Z2411⟩,⟨Z3326,(R Z7746 u104 104),Z3326,Z3326⟩⟩,⟨⟨Z907,(R Z4762 u8 8),Z907,Z907⟩,⟨(R u16 Z1626 16),Z6596,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R Z2641 u116 116),(R Z7151 u104 104),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4008 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1133,Z5131,Z1133,Z1133⟩,⟨(R u37 Z1961 37),Z6824,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2933 121),(R Z7312 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4222,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5774,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2270 108),Z6926,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u126 Z3204 126),(R Z7545 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z4550,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z1503,(R (R Z6194 u10 10) u74 74),Z1503,Z1503⟩,⟨Z2438,(R (R Z7050 u10 10) u74 74),Z2438,Z2438⟩,⟨Z3384,Z7782,Z3384,Z3384⟩⟩,⟨⟨Z933,(R Z4788 u8 8),Z933,Z933⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6702,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u52 Z2661 52),(R (R Z7182 u10 10) u74 74),(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3757,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u52 Z1005 52),(R Z4828 u8 8),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1789,Z6737,Z1789,Z1789⟩,⟨Z2753,(R (R Z7233 u10 10) u74 74),Z2753,Z2753⟩⟩,⟨⟨Z188,Z4078,Z188,Z188⟩,⟨Z1173,Z5251,Z1173,Z1173⟩,⟨(R u121 Z2102 121),(R Z6857 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u126 (R u121 Z2979 121) 126),Z7361,(R u126 (R u121 Z2979 121) 126),(R u126 (R u121 Z2979 121) 126)⟩⟩,⟨⟨(R u91 Z558 91),Z4328,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1383 91),Z6008,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2316 101),Z6980,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3258,Z7657,Z3258,Z3258⟩⟩,⟨⟨(R u16 Z778 16),Z4662,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u126 Z1542 126),Z6356,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2537,Z7094,Z2537,Z2537⟩,⟨Z3496,Z7834,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z35,Z3859,Z35,Z35⟩,⟨(R u21 Z1044 21),(R Z4883 u8 8),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1825,(R (R Z6758 u10 10) u74 74),Z1825,Z1825⟩,⟨(R Z2854 u120 120),(R (R Z7254 u10 10) u74 74),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z290,Z4138,Z290,Z290⟩,⟨(R u56 Z1208 56),Z5403,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2170,Z6889,Z2170,Z2170⟩,⟨(R Z3100 u116 116),Z7502,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z648,Z4432,Z648,Z648⟩,⟨(R u27 Z1401 27),Z6060,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u126 Z2374 126),Z7004,(R u126 Z2374 126),(R u126 Z2374 126)⟩,⟨(R u126 Z3293 126),Z7720,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u65 Z859 65),(R Z4745 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1591 91),(R Z6540 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2590 u116 116),Z7132,(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3982 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 Z1102 21),Z5089,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1895 101),Z6796,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u56 (R u52 Z2872 52) 56),(R (R Z7281 u10 10) u74 74),(R u56 (R u52 Z2872 52) 56),(R u56 (R u52 Z2872 52) 56)⟩⟩,⟨⟨Z348,Z4194,Z348,Z348⟩,⟨Z1248,Z5507,Z1248,Z1248⟩,⟨(R u108 Z2256 108),(R (R (R Z6909 u10 10) u74 74) u104 104),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u126 Z3192 126),Z7529,(R u126 Z3192 126),(R u126 Z3192 126)⟩⟩,⟨⟨(R u16 Z686 16),Z4512,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u21 Z1467 21),(R Z6138 u104 104),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2418,Z7034,Z2418,Z2418⟩,⟨Z3351,Z7757,Z3351,Z3351⟩⟩,⟨⟨Z911,(R Z4768 u8 8),Z911,Z911⟩,⟨Z1643,(R Z6606 u104 104),Z1643,Z1643⟩,⟨Z2646,Z7162,Z2646,Z2646⟩,Z3637⟩⟩,⟨⟨⟨Z141,(R Z4020 u8 8),Z141,Z141⟩,⟨Z1137,Z5151,Z1137,Z1137⟩,⟨(R u37 Z1971 37),Z6830,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2938 121),Z7319,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z424 1),Z4242,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1329,Z5854,Z1329,Z1329⟩,⟨(R u108 Z2274 108),Z6947,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u126 Z3208 126),Z7556,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u16 Z729 16),Z4564,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1511,(R (R (R Z6203 u10 10) u74 74) u104 104),Z1511,Z1511⟩,⟨(R u16 Z2445 16),Z7056,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3432,Z7788,Z3432,Z3432⟩⟩,⟨⟨(R u27 Z945 27),(R Z4794 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1712,(R (R Z6714 u10 10) u74 74),Z1712,Z1712⟩,⟨(R u56 (R u52 Z2665 52) 56),(R (R Z7187 u10 10) u74 74),(R u56 (R u52 Z2665 52) 56),(R u56 (R u52 Z2665 52) 56)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3811,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1016,(R Z4842 u8 8),Z1016,Z1016⟩,⟨Z1801,Z6742,Z1801,Z1801⟩,⟨(R (R Z2802 u102 102) u120 120),(R (R Z7238 u10 10) u74 74),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨Z192,Z4090,Z192,Z192⟩,⟨Z1183,Z5317,Z1183,Z1183⟩,⟨Z2117,Z6869,Z2117,Z2117⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7369,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4348,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u91 Z1388 91),Z6022,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2325,Z6989,Z2325,Z2325⟩,⟨Z3264,(R Z7664 u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u16 Z784 16),Z4672,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u126 Z1546 126),Z6396,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u52 Z2554 52),Z7112,(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3519,Z7841,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z4891 u8 8),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u52 Z1834 52),(R (R Z6763 u10 10) u74 74),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2858,(R (R Z7259 u10 10) u74 74),Z2858,Z2858⟩⟩,⟨⟨(R Z297 u102 102),Z4146,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u56 Z1219 56),Z5431,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u108 Z2197 108),(R Z6893 u104 104),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u126 (R u121 Z3132 121) 126),Z7507,(R u126 (R u121 Z3132 121) 126),(R u126 (R u121 Z3132 121) 126)⟩⟩,⟨⟨Z666,Z4446,Z666,Z666⟩,⟨(R u91 Z1423 91),(R Z6072 u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2389,(R Z7010 u104 104),Z2389,Z2389⟩,⟨(R u126 Z3302 126),Z7735,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z883,(R Z4754 u8 8),Z883,Z883⟩,⟨(R u91 Z1598 91),Z6562,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2594,(R Z7137 u104 104),Z2594,Z2594⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3990 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1106,Z5095,Z1106,Z1106⟩,⟨(R u101 Z1899 101),Z6801,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u56 (R u52 Z2878 52) 56),(R (R Z7286 u10 10) u74 74),(R u56 (R u52 Z2878 52) 56),(R u56 (R u52 Z2878 52) 56)⟩⟩,⟨⟨Z380,Z4206,Z380,Z380⟩,⟨(R Z1252 u120 120),Z5666,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u108 Z2260 108),(R (R Z6915 u10 10) u74 74),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u126 Z3196 126),Z7534,(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩,⟨⟨Z706,Z4522,Z706,Z706⟩,⟨(R Z1494 u85 85),Z6162,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2429,(R (R Z7039 u10 10) u74 74),Z2429,Z2429⟩,⟨Z3359,Z7762,Z3359,Z3359⟩⟩,⟨⟨Z921,(R Z4773 u8 8),Z921,Z921⟩,⟨Z1654,(R Z6612 u104 104),Z1654,Z1654⟩,⟨(R u56 (R u52 Z2652 52) 56),Z7171,(R u56 (R u52 Z2652 52) 56),(R u56 (R u52 Z2652 52) 56)⟩,Z3644⟩⟩,⟨⟨⟨Z165,(R Z4028 u8 8),Z165,Z165⟩,⟨Z1141,Z5180,Z1141,Z1141⟩,⟨(R u101 Z1995 101),(R Z6840 u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2942 121),Z7337,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z455 u74 74),Z4270,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1351,(R (R Z5963 u10 10) u74 74),Z1351,Z1351⟩,⟨(R u37 Z2281 37),(R Z6951 u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3219,Z7564,Z3219,Z3219⟩⟩,⟨⟨Z740,Z4578,Z740,Z740⟩,⟨(R Z1524 u62 62),(R (R Z6214 u10 10) u74 74),(R Z1524 u62 62),(R Z1524 u62 62)⟩,⟨(R u16 Z2455 16),(R Z7060 u104 104),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3445,Z7795,Z3445,Z3445⟩⟩,⟨⟨(R u91 Z971 91),(R Z4801 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1735 u38 38),Z6721,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2700,(R (R Z7206 u10 10) u74 74),Z2700,Z2700⟩,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3745,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z985,(R Z4815 u8 8),Z985,Z985⟩,⟨(R Z1761 u102 102),Z6728,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z7213 u10 10) u74 74),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z177,(R Z4046 u8 8),Z177,Z177⟩,⟨(R Z1146 u85 85),Z5212,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z2000 101),Z6847,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2954 57),Z7350,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4292,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1358 u74 74),Z5986,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u37 Z2291 37),Z6958,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3241,Z7646,Z3241,Z3241⟩⟩,⟨⟨Z770,Z4594,Z770,Z770⟩,⟨Z1534,(R (R Z6226 u10 10) u74 74),Z1534,Z1534⟩,⟨(R (R Z2485 u80 80) u104 104),Z7085,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3470,(R Z7807 u104 104),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3820,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1029,(R Z4858 u8 8),Z1029,Z1029⟩,⟨Z1815,(R (R Z6748 u10 10) u74 74),Z1815,Z1815⟩,⟨Z2824,(R (R Z7245 u10 10) u74 74),Z2824,Z2824⟩⟩,⟨⟨Z247,Z4118,Z247,Z247⟩,⟨(R Z1196 u85 85),Z5363,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2145 108),Z6877,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7376 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4390,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1393 91),Z6031,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2354 u38 38) u62 62),Z6995,(R (R Z2354 u38 38) u62 62),(R (R Z2354 u38 38) u62 62)⟩,⟨(R u56 Z3273 56),Z7685,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨(R u16 Z796 16),Z4690,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u27 Z1566 27),Z6494,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2577,Z7122,Z2577,Z2577⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3882,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1095,Z5073,Z1095,Z1095⟩,⟨(R u108 Z1859 108),(R Z6771 u104 104),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u56 (R u52 Z2865 52) 56),(R (R (R Z7266 u10 10) u74 74) u104 104),(R u56 (R u52 Z2865 52) 56),(R u56 (R u52 Z2865 52) 56)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4164,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1232,Z5454,Z1232,Z1232⟩,⟨(R u108 Z2205 108),Z6900,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z3143 121),Z7516,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u16 Z673 16),Z4474,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u91 Z1428 91),Z6092,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2406,Z7022,Z2406,Z2406⟩,⟨Z3319,(R Z7742 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z904,(R Z4759 u8 8),Z904,Z904⟩,⟨(R u16 Z1620 16),Z6580,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2633,Z7144,Z2633,Z2633⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4000 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1114,Z5120,Z1114,Z1114⟩,⟨Z1958,Z6820,Z1958,Z1958⟩,⟨(R u121 Z2930 121),Z7309,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4214,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5768,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2267 108),Z6922,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u126 Z3201 126),(R Z7541 u104 104),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z4536,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z1500,(R (R Z6188 u10 10) u74 74),Z1500,Z1500⟩,⟨Z2434,(R (R (R Z7045 u10 10) u74 74) u104 104),Z2434,Z2434⟩,⟨Z3378,(R Z7773 u104 104),Z3378,Z3378⟩⟩,⟨⟨Z930,(R Z4785 u8 8),Z930,Z930⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6668,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u56 (R u52 Z2658 52) 56),(R (R Z7178 u10 10) u74 74),(R u56 (R u52 Z2658 52) 56),(R u56 (R u52 Z2658 52) 56)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3752,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u52 Z1002 52),(R Z4825 u8 8),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1786,Z6732,Z1786,Z1786⟩,⟨(R u101 Z2738 101),(R (R Z7229 u10 10) u74 74),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z185,Z4070,Z185,Z185⟩,⟨Z1158,Z5228,Z1158,Z1158⟩,⟨(R u121 Z2093 121),Z6853,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2976 121),Z7356,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4310,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1380 91),(R Z5998 u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2310 101),Z6976,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3251,(R Z7652 u104 104),Z3251,Z3251⟩⟩,⟨⟨(R Z774 u80 80),Z4630,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u126 Z1539 126),Z6254,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 Z2525 121),Z7090,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3489,(R Z7815 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3835,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1039 u116 116),(R Z4865 u8 8),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u52 Z1821 52),(R (R Z6754 u10 10) u74 74),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2849,(R (R (R Z7249 u10 10) u74 74) u104 104),Z2849,Z2849⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z4130,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R Z1200 u85 85),Z5377,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2157 108),(R (R Z6884 u10 10) u74 74),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R Z3075 u44 44),Z7389,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R Z644 u5 5),Z4426,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u27 Z1397 27),Z6048,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u126 Z2365 126),Z7000,(R u126 Z2365 126),(R u126 Z2365 126)⟩,⟨Z3283,Z7702,Z3283,Z3283⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4726,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u91 Z1585 91),Z6534,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2587,Z7128,Z2587,Z2587⟩,Z3564⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z3976 u8 8),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u21 Z1099 21),Z5082,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1885 37),Z6778,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u56 Z2869 56),(R (R (R Z7271 u10 10) u74 74) u104 104),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z332,Z4186,Z332,Z332⟩,⟨Z1239,Z5481,Z1239,Z1239⟩,⟨(R u108 Z2253 108),(R (R Z6906 u10 10) u74 74),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u126 Z3186 126),Z7525,(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨Z680,Z4488,Z680,Z680⟩,⟨Z1447,Z6100,Z1447,Z1447⟩,⟨Z2412,Z7028,Z2412,Z2412⟩,⟨Z3331,(R Z7747 u104 104),Z3331,Z3331⟩⟩,⟨⟨Z908,(R Z4763 u8 8),Z908,Z908⟩,⟨Z1628,Z6598,Z1628,Z1628⟩,⟨(R Z2642 u116 116),Z7158,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4010 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1134,Z5138,Z1134,Z1134⟩,⟨(R u37 Z1962 37),Z6826,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2934 121),Z7314,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4226,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5776,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2271 108),Z6927,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u126 Z3205 126),Z7552,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z724,Z4552,Z724,Z724⟩,⟨Z1505,(R (R Z6198 u10 10) u74 74),Z1505,Z1505⟩,⟨(R u16 Z2439 16),(R (R Z7051 u10 10) u74 74),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3385,Z7784,Z3385,Z3385⟩⟩,⟨⟨Z934,(R Z4789 u8 8),Z934,Z934⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6704,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u52 Z2662 52),(R (R Z7183 u10 10) u74 74),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3773,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u52 Z1008 52),(R Z4831 u8 8),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1791,Z6738,Z1791,Z1791⟩,⟨(R (R Z2778 u38 38) u62 62),(R (R Z7235 u10 10) u74 74),(R (R Z2778 u38 38) u62 62),(R (R Z2778 u38 38) u62 62)⟩⟩,⟨⟨Z189,Z4080,Z189,Z189⟩,⟨Z1180,Z5314,Z1180,Z1180⟩,⟨(R u121 Z2106 121),(R Z6858 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2980 121),(R Z7362 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z565,Z4332,Z565,Z565⟩,⟨(R u91 Z1384 91),Z6010,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2317 101),Z6982,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3259,Z7658,Z3259,Z3259⟩⟩,⟨⟨(R u16 Z780 16),Z4664,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1543,Z6368,Z1543,Z1543⟩,⟨Z2541,Z7108,Z2541,Z2541⟩,⟨Z3501,Z7835,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3860,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 Z1046 21),(R Z4884 u8 8),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u52 Z1828 52),(R (R Z6759 u10 10) u74 74),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R Z2855 u120 120),(R (R Z7255 u10 10) u74 74),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z294,Z4140,Z294,Z294⟩,⟨(R u56 Z1210 56),Z5405,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R Z2191 u44 44),Z6890,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨Z3105,Z7503,Z3105,Z3105⟩⟩,⟨⟨Z657,Z4438,Z657,Z657⟩,⟨(R u27 Z1404 27),Z6066,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2377 u102 102),Z7006,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u126 Z3294 126),Z7721,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u65 Z866 65),(R Z4751 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1592 91),Z6550,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2591 u116 116),Z7134,(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3984 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u21 Z1103 21),Z5090,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1896 101),Z6797,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u56 Z2875 56),(R (R Z7282 u10 10) u74 74),(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨Z349,Z4196,Z349,Z349⟩,⟨(R Z1249 u120 120),Z5587,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u108 Z2257 108),(R (R Z6911 u10 10) u74 74),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u126 Z3193 126),Z7530,(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩,⟨⟨(R u16 Z687 16),Z4514,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1470,Z6146,Z1470,Z1470⟩,⟨Z2420,Z7035,Z2420,Z2420⟩,⟨Z3352,Z7758,Z3352,Z3352⟩⟩,⟨⟨Z913,(R Z4769 u8 8),Z913,Z913⟩,⟨Z1647,(R Z6607 u104 104),Z1647,Z1647⟩,⟨(R u56 (R u52 Z2648 52) 56),Z7164,(R u56 (R u52 Z2648 52) 56),(R u56 (R u52 Z2648 52) 56)⟩,Z3639⟩⟩,⟨⟨⟨Z161,(R Z4022 u8 8),Z161,Z161⟩,⟨Z1138,Z5152,Z1138,Z1138⟩,⟨(R u37 Z1972 37),Z6833,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2939 121),Z7333,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4250,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1330 u10 10),Z5954,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u108 Z2275 108),Z6948,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u126 Z3209 126),Z7558,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u16 Z732 16),Z4566,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1512,(R (R (R Z6204 u10 10) u74 74) u104 104),Z1512,Z1512⟩,⟨Z2449,Z7057,Z2449,Z2449⟩,⟨Z3433,Z7789,Z3433,Z3433⟩⟩,⟨⟨(R u27 Z954 27),(R Z4796 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1726,Z6717,Z1726,Z1726⟩,⟨(R u56 (R u52 Z2666 52) 56),(R (R Z7203 u10 10) u74 74),(R u56 (R u52 Z2666 52) 56),(R u56 (R u52 Z2666 52) 56)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3813,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1018,(R Z4849 u8 8),Z1018,Z1018⟩,⟨Z1808,Z6743,Z1808,Z1808⟩,⟨Z2806,(R (R Z7239 u10 10) u74 74),Z2806,Z2806⟩⟩,⟨⟨Z193,Z4094,Z193,Z193⟩,⟨Z1184,Z5320,Z1184,Z1184⟩,⟨Z2122,Z6871,Z2122,Z2122⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7371 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u108 Z600 108),Z4360,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1389 91),Z6026,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2329,Z6990,Z2329,Z2329⟩,⟨(R u56 Z3269 56),Z7673,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨(R u16 Z787 16),Z4674,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1547,Z6460,Z1547,Z1547⟩,⟨(R u52 Z2557 52),Z7113,(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3522,Z7842,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z4902 u8 8),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u52 Z1837 52),Z6765,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u56 (R u52 Z2860 52) 56),(R (R Z7260 u10 10) u74 74),(R u56 (R u52 Z2860 52) 56),(R u56 (R u52 Z2860 52) 56)⟩⟩,⟨⟨(R Z298 u102 102),Z4148,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1222 u8 8),Z5432,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2198 108),Z6895,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u126 (R u121 Z3136 121) 126),Z7509,(R u126 (R u121 Z3136 121) 126),(R u126 (R u121 Z3136 121) 126)⟩⟩,⟨⟨Z668,Z4448,Z668,Z668⟩,⟨(R u91 Z1424 91),Z6078,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2392,(R Z7011 u104 104),Z2392,Z2392⟩,⟨(R u126 Z3303 126),Z7736,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z894,(R Z4755 u8 8),Z894,Z894⟩,⟨Z1603,Z6564,Z1603,Z1603⟩,⟨(R u52 Z2597 52),Z7139,(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3992 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1107,Z5104,Z1107,Z1107⟩,⟨(R u101 Z1901 101),Z6803,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u56 Z2879 56),(R (R Z7290 u10 10) u74 74),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z382,Z4207,Z382,Z382⟩,⟨(R Z1253 u120 120),Z5667,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u108 Z2261 108),(R (R Z6916 u10 10) u74 74),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u126 Z3197 126),Z7536,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z707,Z4524,Z707,Z707⟩,⟨(R Z1495 u85 85),Z6168,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2430,(R (R Z7041 u10 10) u74 74),Z2430,Z2430⟩,⟨Z3372,Z7767,Z3372,Z3372⟩⟩,⟨⟨Z924,(R Z4776 u8 8),Z924,Z924⟩,⟨(R Z1655 u80 80),(R Z6618 u104 104),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u56 (R u52 Z2653 52) 56),Z7172,(R u56 (R u52 Z2653 52) 56),(R u56 (R u52 Z2653 52) 56)⟩,Z3645⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4030 u8 8),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1142 u85 85),Z5184,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1996 101),Z6842,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2943 121),Z7338,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4274,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1354 u74 74),Z5966,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u37 Z2284 37),Z6953,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3233,Z7565,Z3233,Z3233⟩⟩,⟨⟨Z761,Z4580,Z761,Z761⟩,⟨(R Z1525 u62 62),(R (R Z6216 u10 10) u74 74),(R Z1525 u62 62),(R Z1525 u62 62)⟩,⟨(R u108 Z2462 108),Z7065,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3446,Z7796,Z3446,Z3446⟩⟩,⟨⟨(R u91 Z977 91),(R Z4802 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1737 u38 38),Z6722,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u37 Z2703 37),(R (R (R Z7207 u10 10) u74 74) u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3719⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35914 ok35914)
