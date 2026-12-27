import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s38172 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309885) (lf 57349) (lf 57349)) (node (lf 53328528793625) (lf 1008922877850550356) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557138589) (lf 1112477078286237708) (lf 106115557138589) (lf 106115557138589)) (node (lf 1603345245797105732) (lf 130851279847436) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 756688309946753156) (lf 3539303) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1333096279248805896) (lf 94567664648236) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 581699) (lf 846764698862321696) (lf 581699) (lf 581699)) (node (lf 8855513644349823500462) (lf 120956614574106) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161240211) (lf 139651064135806) (lf 14161240211) (lf 14161240211)) (node (lf 131404458745999) (lf 9298023790048298139676) (lf 131404458745999) (lf 131404458745999)) (node (lf 990906280989720716) (lf 13288529990) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 8389615707) (lf 130855037943876) (lf 8389615707) (lf 8389615707))) (node (node (lf 18143888236557) (lf 1135014319756378152) (lf 18143888236557) (lf 18143888236557)) (node (lf 1368215) (lf 131953878171706) (lf 1368215) (lf 1368215)) (node (lf 15034138836) (lf 7231970428395444469768) (lf 15034138836) (lf 15034138836)) (lf 3260681))) (node (node (node (lf 872488965) (lf 3227975) (lf 872488965) (lf 872488965)) (node (lf 123705863954585) (lf 1135030264486920288) (lf 123705863954585) (lf 123705863954585)) (node (lf 4362592303) (lf 9395658764) (lf 4362592303) (lf 4362592303)) (node (lf 16040911047) (lf 87970459942926) (lf 16040911047) (lf 16040911047))) (node (node (lf 918828892453707908) (lf 3473779) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12416524425) (lf 9664659528) (lf 12416524425) (lf 12416524425)) (node (lf 1026937276964839618) (lf 16577200160) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1007735) (lf 107762877497376) (lf 1007735) (lf 1007735))) (node (node (lf 2080563207) (lf 1135014318682636312) (lf 2080563207) (lf 2080563207)) (node (lf 106114751783057) (lf 9371972895929856196636) (lf 106114751783057) (lf 106114751783057)) (node (lf 1513262256791076936) (lf 1071977669606621276) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 8389615677)) (node (node (lf 6241361933) (lf 107214061240366) (lf 6241361933) (lf 6241361933)) (node (lf 12416622745) (lf 1144046260975550548) (lf 12416622745) (lf 12416622745)) (node (lf 16846119067) (lf 8781641045777941495816) (lf 16846119067) (lf 16846119067)) (lf 3227925))) (node (node (node (lf 4764803079) (lf 3260753) (lf 4764803079) (lf 4764803079)) (node (lf 1306097771362959395) (lf 837753103238774808) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 12819226783) (lf 9529876494) (lf 12819226783) (lf 12819226783)) (node (lf 1925227) (lf 8781541969884674048014) (lf 1925227) (lf 1925227))) (node (node (lf 88520417992845) (lf 3441021) (lf 88520417992845) (lf 88520417992845)) (node (lf 11879686285) (lf 1080958478769815576) (lf 11879686285) (lf 11879686285)) (node (lf 8486466157489704943750) (lf 1071955129416925232) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1728691) (lf 7674728336952530599984) (lf 1728691) (lf 1728691))) (node (node (lf 2214797321) (lf 107212853674012) (lf 2214797321) (lf 2214797321)) (node (lf 434227) (lf 6862972514117985091624) (lf 434227) (lf 434227)) (node (lf 102157552558725185994768402) (lf 5682236760618164142088) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 1720444884563640382)) (node (node (lf 8117414157133615939724) (lf 107214464286772) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1548349) (lf 806232303356608520) (lf 1548349) (lf 1548349)) (node (lf 139103322218653) (lf 8117261023746805940236) (lf 139103322218653) (lf 139103322218653)) (lf 3326241))) (node (node (node (lf 40134925950983) (lf 3318163) (lf 40134925950983) (lf 40134925950983)) (node (lf 6912548903) (lf 1134992877669023772) (lf 6912548903) (lf 6912548903)) (node (lf 106115691323553) (lf 1112497969947000858) (lf 106115691323553) (lf 106115691323553)) (node (lf 1957999) (lf 96767358402586) (lf 1957999) (lf 1957999))) (node (node (lf 114909770817673) (lf 107214061830190) (lf 114909770817673) (lf 114909770817673)) (node (lf 11142112670088899641358) (lf 774704902646890524) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1679555) (lf 990899682174271556) (lf 1679555) (lf 1679555)) (node (lf 16443547829) (lf 8117459208518689669180) (lf 16443547829) (lf 16443547829))) (node (node (lf 85232590831888008332066826) (lf 1135014319085289502) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 466983) (lf 864783495485456424) (lf 466983) (lf 466983)) (node (lf 121510330785989) (lf 84671522357256) (lf 121510330785989) (lf 121510330785989)) (lf 139654890127584)) (node (node (lf 105014166282395) (lf 1026927930309902400) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570810909) (lf 1112503466297262088) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101304993) (lf 7305757406889440149516) (lf 15101304993) (lf 15101304993)) (lf 3391797)))) (node (node (node (node (lf 155655) (lf 3440961) (lf 155655) (lf 155655)) (node (lf 53330676293661) (lf 116561319755860) (lf 53330676293661) (lf 53330676293661)) (node (lf 139101174472861) (lf 846775145632071692) (lf 139101174472861) (lf 139101174472861)) (node (lf 2007269) (lf 7231817309306648477710) (lf 2007269) (lf 2007269))) (node (node (lf 1155085) (lf 3260781) (lf 1155085) (lf 1155085)) (node (lf 97318121824393) (lf 1026919680751468596) (lf 97318121824393) (lf 97318121824393)) (node (lf 1630403) (lf 1112496870838009888) (lf 1630403) (lf 1630403)) (node (lf 1974511) (lf 7305703374689027883040) (lf 1974511) (lf 1974511))) (node (node (lf 5704491033) (lf 878297595049787416) (lf 5704491033) (lf 5704491033)) (node (lf 35737416622125) (lf 8412670146501176623132) (lf 35737416622125) (lf 35737416622125)) (node (lf 5436465167) (lf 1071965570952183878) (lf 5436465167) (lf 5436465167)) (node (lf 8255135803) (lf 120959567364166) (lf 8255135803) (lf 8255135803))) (node (node (lf 4093878299) (lf 878307491996762156) (lf 4093878299) (lf 4093878299)) (node (lf 1515577) (lf 9371900854828492554298) (lf 1515577) (lf 1515577)) (node (lf 15034138776) (lf 8781496930589865377800) (lf 15034138776) (lf 15034138776)) (lf 3244301))) (node (node (node (lf 4630618117) (lf 3424585) (lf 4630618117) (lf 4630618117)) (node (lf 106113677893785) (lf 125357412778084) (lf 106113677893785) (lf 106113677893785)) (node (lf 4228341791) (lf 1071955127001006092) (lf 4228341791) (lf 4228341791)) (node (lf 131407143297191) (lf 8117360104038119899150) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9961593105863866925062) (lf 3375481) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12483674284) (lf 1135023663994601556) (lf 12483674284) (lf 12483674284)) (node (lf 8412670172895966150788) (lf 1112519960582537248) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 111830139851395718072385586) (lf 108862389141536) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10268893319) (lf 878297595318222876) (lf 10268893319) (lf 10268893319)) (node (lf 106114751766673) (lf 1134992876326813724) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085556881) (lf 16577839214) (lf 123709085556881) (lf 123709085556881)) (lf 16980599005)) (node (node (lf 103914654638235) (lf 1035935128356700206) (lf 103914654638235) (lf 103914654638235)) (node (lf 864792845361676440) (lf 139654083887224) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 68725718605909) (lf 6493893502061884063756) (lf 68725718605909) (lf 68725718605909)) (lf 3490073))) (node (node (node (lf 4764917767) (lf 3391829) (lf 4764917767) (lf 4764917767)) (node (lf 15369412777) (lf 1134990678645768216) (lf 15369412777) (lf 15369412777)) (node (lf 35738356260913) (lf 1071955127135223822) (lf 35738356260913) (lf 35738356260913)) (node (lf 16040943843) (lf 8781641049076476379150) (lf 16040943843) (lf 16040943843))) (node (node (lf 97316511015049) (lf 3408255) (lf 97316511015049) (lf 97316511015049)) (node (lf 12685025453) (lf 1080950782456741916) (lf 12685025453) (lf 12685025453)) (node (lf 44535120437257) (lf 990895284127760444) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121131109) (lf 7674737344151785357360) (lf 8121131109) (lf 8121131109))) (node (node (lf 10330428900450345598984) (lf 878296495940796446) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1482931) (lf 7084360464600666636328) (lf 1482931) (lf 1482931)) (node (lf 14698602707) (lf 7231763262812585050120) (lf 14698602707) (lf 14698602707)) (lf 140204578824383)) (node (node (lf 18144022454295) (lf 107214866546746) (lf 18144022454295) (lf 18144022454295)) (node (lf 68723839311931) (lf 846775145363636232) (lf 68723839311931) (lf 68723839311931)) (node (lf 9298167940976811344028) (lf 7231844329804901122060) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3375401))) (node (node (node (lf 9740205152082650513412) (lf 3490145) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 15503532199) (lf 86871083253790) (lf 15503532199) (lf 15503532199)) (node (lf 106115557171361) (lf 1112503467505221658) (lf 106115557171361) (lf 106115557171361)) (node (lf 13503516619794991923246) (lf 103364428267546) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7674566190327676371080) (lf 107215269789760) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16040468655) (lf 7822203199355556839452) (lf 16040468655) (lf 16040468655)) (node (lf 1794255) (lf 13154312260) (lf 1794255) (lf 1794255)) (node (lf 1040503) (lf 120958896275516) (lf 1040503) (lf 1040503))) (node (node (lf 102815008792731) (lf 878296496611885096) (lf 102815008792731) (lf 102815008792731)) (node (lf 93696104730989123072213014) (lf 1080980470076440616) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 134705007206597) (lf 7231844327605877866504) (lf 134705007206597) (lf 134705007206597)) (lf 138554573062336)) (node (node (lf 105014032031887) (lf 107215269593152) (lf 105014032031887) (lf 105014032031887)) (node (lf 95509714830349899919622172) (lf 9127223304) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1843409) (lf 7674728317161321299980) (lf 1843409) (lf 1843409)) (lf 3408183)))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 1106053) (lf 1106053)) (node (lf 10625756967207516225564) (lf 131955758227542) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139100905906333) (lf 891789696731340812) (lf 139100905906333) (lf 139100905906333)) (node (lf 61029808365639) (lf 84671925010446) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 9887652997285959254020) (lf 3211631) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11879653513) (lf 954865385248292922) (lf 11879653513) (lf 11879653513)) (node (lf 55531042054213) (lf 936847139521822752) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175194289) (lf 8781442900588476366880) (lf 16175194289) (lf 16175194289))) (node (node (lf 10182981046451145162756) (lf 107212584845336) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 11215908654132681343016) (lf 9371900838335818137628) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14027448519) (lf 13960110160) (lf 14027448519) (lf 14027448519)) (node (lf 16980598971) (lf 8781641085360360095824) (lf 16980598971) (lf 16980598971))) (node (node (lf 51131384569883) (lf 131954482970668) (lf 51131384569883) (lf 51131384569883)) (node (lf 4362543145) (lf 131954280824896) (lf 4362543145) (lf 4362543145)) (node (lf 8255152219) (lf 8781532959386884407304) (lf 8255152219) (lf 8255152219)) (lf 3162383))) (node (node (node (lf 13221568645) (lf 3162443) (lf 13221568645) (lf 13221568645)) (node (lf 123705863905425) (lf 126456924405862) (lf 123705863905425) (lf 123705863905425)) (node (lf 8523341855) (lf 1112477078420455438) (lf 8523341855) (lf 8523341855)) (node (lf 16175128745) (lf 7305757407988951777294) (lf 16175128745) (lf 16175128745))) (node (node (lf 96217938927759) (lf 3473785) (lf 96217938927759) (lf 96217938927759)) (node (lf 15704998062) (lf 125353990226020) (lf 15704998062) (lf 15704998062)) (node (lf 98530627489893313900199942) (lf 936847140595564592) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2007251) (lf 8781587015776552484896) (lf 2007251) (lf 2007251))) (node (node (lf 10671546503) (lf 878307490923020316) (lf 10671546503) (lf 10671546503)) (node (lf 132504104607889) (lf 756691606870229022) (lf 132504104607889) (lf 132504104607889)) (node (lf 1080978823360118928) (lf 6493884492663606050824) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 16980549821)) (node (node (lf 121508719730843) (lf 878304193998700596) (lf 121508719730843) (lf 121508719730843)) (node (lf 11585104750433446281242) (lf 630578718045208584) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 68725987057693) (lf 8117206980551277395980) (lf 68725987057693) (lf 68725987057693)) (lf 3277083))) (node (node (node (lf 13355786375) (lf 3473751) (lf 13355786375) (lf 13355786375)) (node (lf 98967590600836) (lf 783712106733486108) (lf 98967590600836) (lf 98967590600836)) (node (lf 11806208975238779568176) (lf 792718204798894106) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 2056427) (lf 7674566195271317061658) (lf 2056427) (lf 2056427))) (node (node (lf 114910844559503) (lf 107214463729675) (lf 114910844559503) (lf 114910844559503)) (node (lf 1433647) (lf 6862945485923151052828) (lf 1433647) (lf 1433647)) (node (lf 1477224663142137864) (lf 12617441340) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 8389566549) (lf 8117504237917893689392) (lf 8389566549) (lf 8389566549))) (node (node (lf 101715631349897) (lf 878307491057238046) (lf 101715631349897) (lf 101715631349897)) (node (lf 4094107701) (lf 9371756729744811786280) (lf 4094107701) (lf 4094107701)) (node (lf 51132995625029) (lf 8781289765007005958152) (lf 51132995625029) (lf 51132995625029)) (lf 17114833089)) (node (node (lf 34636831121423) (lf 131954483085370) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723570860077) (lf 882780301741817864) (lf 68723570860077) (lf 68723570860077)) (node (lf 1843297) (lf 87970325725196) (lf 1843297) (lf 1843297)) (lf 3522857))) (node (node (node (lf 84122371432581) (lf 3391845) (lf 84122371432581) (lf 84122371432581)) (node (lf 1035923583082487942) (lf 92368640999464) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12953559201) (lf 1112510064575086618) (lf 12953559201) (lf 12953559201)) (node (lf 140203907735783) (lf 107762474844186) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7674638256168252833928) (lf 123158389719136) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 131404458762415) (lf 9371729701549977747484) (lf 131404458762415) (lf 131404458762415)) (node (lf 1925339) (lf 936857586157355078) (lf 1925339) (lf 1925339)) (node (lf 2023655) (lf 8117459212916736180292) (lf 2023655) (lf 2023655))) (node (node (lf 120409073901723) (lf 864783491928686632) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515671) (lf 9372080988917983051816) (lf 1515671) (lf 1515671)) (node (lf 1540295949585793046) (lf 87970057289736) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 3252619)) (node (node (lf 855771900802187406) (lf 117660831105096) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 106115557187741) (lf 1112519958971924488) (lf 106115557187741) (lf 106115557187741)) (node (lf 6913040483) (lf 7674737324360576057356) (lf 6913040483) (lf 6913040483)) (lf 3522871)))) (node (node (node (node (lf 1597575) (lf 3293509) (lf 1597575) (lf 1597575)) (node (lf 106113677910173) (lf 1035951072684589152) (lf 106113677910173) (lf 106113677910173)) (node (lf 9298023808194401632412) (lf 936847138179645452) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 13208400238163494748198) (lf 7231844330904412749838) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 774704907479523460) (lf 3482023) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1384585) (lf 131954281414720) (lf 1384585) (lf 1384585)) (node (lf 11953868501719538221060) (lf 990879886938439712) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16174948529) (lf 103364830920736) (lf 16174948529) (lf 16174948529))) (node (node (lf 1237015) (lf 131951596077067) (lf 1237015) (lf 1237015)) (node (lf 97318524526737) (lf 9298167905236374257692) (lf 97318524526737) (lf 97318524526737)) (node (lf 13893165199) (lf 1112519963803762768) (lf 13893165199) (lf 13893165199)) (lf 16846119099)) (node (node (lf 33537319477261) (lf 1144021519279570988) (lf 33537319477261) (lf 33537319477261)) (node (lf 8120639529) (lf 16107110472) (lf 8120639529) (lf 8120639529)) (node (lf 14832853203) (lf 8117504215927661133832) (lf 14832853203) (lf 14832853203)) (lf 3293455))) (node (node (node (lf 1105927) (lf 3342667) (lf 1105927) (lf 1105927)) (node (lf 8265006124671624773784) (lf 138551552344184) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 17114341567) (lf 1112496869630050318) (lf 17114341567) (lf 17114341567)) (node (lf 131956832239784) (lf 8781532962685419290638) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 927837190414786694) (lf 3219847) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 3288702989) (lf 139654084034686) (lf 3288702989) (lf 3288702989)) (node (lf 1035945575865442498) (lf 11811577904) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 2056419) (lf 7305757426680649449520) (lf 2056419) (lf 2056419))) (node (node (lf 1253401) (lf 1008913529384468508) (lf 1253401) (lf 1253401)) (node (lf 8855301943827497320592) (lf 954849990474891294) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5839167571) (lf 7674476113383164837896) (lf 5839167571) (lf 5839167571)) (lf 2089087)) (node (node (lf 121508719730829) (lf 1008913530995081268) (lf 121508719730829) (lf 121508719730829)) (node (lf 16845873339) (lf 806222407751811080) (lf 16845873339) (lf 16845873339)) (node (lf 12839492372788973043740) (lf 6493947545257412608012) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3522847))) (node (node (node (lf 13355901063) (lf 3178845) (lf 13355901063) (lf 13355901063)) (node (lf 125356406571140) (lf 954848892573876252) (lf 125356406571140) (lf 125356406571140)) (node (lf 11806208974138999439392) (lf 882803943590625306) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 200118230614060) (lf 7231916395095520575514) (lf 200118230614060) (lf 200118230614060))) (node (node (lf 97317584773261) (lf 107212853870620) (lf 97317584773261) (lf 97317584773261)) (node (lf 61027123601455) (lf 756690507358601244) (lf 61027123601455) (lf 61027123601455)) (node (lf 647179) (lf 891820490371940420) (lf 647179) (lf 647179)) (node (lf 16980549861) (lf 7305793462074738245692) (lf 16980549861) (lf 16980549861))) (node (node (lf 828750302635278472) (lf 1026927928028200990) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16443187381) (lf 1080966176425066536) (lf 16443187381) (lf 16443187381)) (node (lf 7852433477) (lf 7231817306008113594376) (lf 7852433477) (lf 7852433477)) (lf 16980517089)) (node (node (lf 10551816850933027127310) (lf 107215269199936) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 68723839311925) (lf 1112497968739041288) (lf 68723839311925) (lf 68723839311925)) (node (lf 193520556703776) (lf 8117360102938608271372) (lf 193520556703776) (lf 193520556703776)) (lf 3244337))) (node (node (node (lf 684626317392527492) (lf 3408231) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1333096279248805926) (lf 810742500590780460) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 12953460897) (lf 792721498770374688) (lf 12953460897) (lf 12953460897)) (node (lf 140203773485287) (lf 8781541976481743814682) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1812127763) (lf 16107307075) (lf 1812127763) (lf 1812127763)) (node (lf 12819226767) (lf 837755300651417628) (lf 12819226767) (lf 12819226767)) (node (lf 14027432077) (lf 990900777659367494) (lf 14027432077) (lf 14027432077)) (node (lf 206716307161144) (lf 114362363281476) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 981886983818403986) (lf 963877533915988008) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1466519) (lf 131953072865326) (lf 1466519) (lf 1466519)) (node (lf 15101255893) (lf 7674638242969750470664) (lf 15101255893) (lf 15101255893)) (lf 3383707)) (node (node (lf 18144022470681) (lf 16107724872) (lf 18144022470681) (lf 18144022470681)) (node (lf 139100906021045) (lf 1112473779751305228) (lf 139100906021045) (lf 139100906021045)) (node (lf 1053968771944571074) (lf 8117504218126684389388) (lf 1053968771944571074) (lf 1053968771944571074)) (lf 3473723))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 155653) (lf 155653)) (node (lf 53330676293663) (lf 1026937276360065108) (lf 53330676293663) (lf 53330676293663)) (node (lf 139101174472885) (lf 792710503654096908) (lf 139101174472885) (lf 139101174472885)) (node (lf 15369789637) (lf 5903651735997144842254) (lf 15369789637) (lf 15369789637))) (node (node (lf 106507) (lf 3178861) (lf 106507) (lf 106507)) (node (lf 11879653543) (lf 131953073455150) (lf 11879653543) (lf 11879653543)) (node (lf 680003) (lf 882793492458659872) (lf 680003) (lf 680003)) (node (lf 9372026984762365821102) (lf 8781641055673546145818) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 945853788618670227) (lf 878287699444989976) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 8781505959783715618958) (lf 954848888547246108) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1695823) (lf 16577511494) (lf 1695823) (lf 1695823)) (node (lf 8389615675) (lf 8117504250012521594950) (lf 8389615675) (lf 8389615675))) (node (node (lf 33537319477275) (lf 878297596391964716) (lf 33537319477275) (lf 33537319477275)) (node (lf 2023591) (lf 1080980471284400186) (lf 2023591) (lf 2023591)) (node (lf 123159665344664) (lf 7305757404690416893960) (lf 123159665344664) (lf 123159665344664)) (lf 3326217))) (node (node (node (lf 73733) (lf 3342663) (lf 73733) (lf 73733)) (node (lf 106113677910161) (lf 1144037463741677664) (lf 106113677910161) (lf 106113677910161)) (node (lf 4362592287) (lf 12013633548) (lf 4362592287) (lf 4362592287)) (node (lf 16040911015) (lf 8781370833098833657870) (lf 16040911015) (lf 16040911015))) (node (node (lf 1171471) (lf 3506547) (lf 1171471) (lf 1171471)) (node (lf 12550791341) (lf 138548129792072) (lf 12550791341) (lf 12550791341)) (node (lf 954875284410613892) (lf 1071944679626792992) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1007715) (lf 8781532972581023940640) (lf 1007715) (lf 1007715))) (node (node (lf 5838725143) (lf 1144021517937393688) (lf 5838725143) (lf 5838725143)) (node (lf 132503030849681) (lf 131951865298972) (lf 132503030849681) (lf 132503030849681)) (node (lf 184723389923400) (lf 15972810803) (lf 184723389923400) (lf 184723389923400)) (lf 8389566557)) (node (node (lf 6241624093) (lf 954870335063883822) (lf 6241624093) (lf 6241624093)) (node (lf 12953526441) (lf 1135023662652391508) (lf 12953526441) (lf 12953526441)) (node (lf 1810525) (lf 130851011411976) (lf 1810525) (lf 1810525)) (lf 3277077))) (node (node (node (lf 1543626759) (lf 3293521) (lf 1543626759) (lf 1543626759)) (node (lf 12148121769) (lf 1008889889079164952) (lf 12148121769) (lf 12148121769)) (node (lf 17114325167) (lf 12013649934) (lf 17114325167) (lf 17114325167)) (node (lf 909419) (lf 8117504219226196017166) (lf 909419) (lf 909419))) (node (node (lf 97316511015053) (lf 3539325) (lf 97316511015053) (lf 97316511015053)) (node (lf 1548461) (lf 131951596470296) (lf 1548461) (lf 1548461)) (node (lf 44535120453701) (lf 882808893070671932) (lf 44535120453701) (lf 44535120453701)) (node (lf 9224480056518695862450) (lf 8117450194722365145136) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3825475609) (lf 1135014318951071772) (lf 3825475609) (lf 3825475609)) (node (lf 483379) (lf 7084333443002902364200) (lf 483379) (lf 483379)) (node (lf 14430150867) (lf 5903597689503081414664) (lf 14430150867) (lf 14430150867)) (lf 17114816751)) (node (node (lf 990895282651873420) (lf 1135014320561684532) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 35738222026805) (lf 1112477078017802248) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103053717661) (lf 84671790792716) (lf 139103053717661) (lf 139103053717661)) (lf 3391779))) (node (node (node (lf 40134926082057) (lf 3375457) (lf 40134926082057) (lf 40134926082057)) (node (lf 6912598055) (lf 1144000076923781148) (lf 6912598055) (lf 6912598055)) (node (lf 12953575601) (lf 936833390257528858) (lf 12953575601) (lf 12953575601)) (node (lf 69826438291503) (lf 8781442897289941483546) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 114910844559497) (lf 107214464483380) (lf 114910844559497) (lf 114910844559497)) (node (lf 11879702695) (lf 1080958479038251036) (lf 11879702695) (lf 11879702695)) (node (lf 1794253) (lf 1112510067393658948) (lf 1794253) (lf 1794253)) (node (lf 16443416757) (lf 108864268189756) (lf 16443416757) (lf 16443416757))) (node (node (lf 85232590957989897477251082) (lf 1144021518340046878) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 466967) (lf 9298023796645367906344) (lf 466967) (lf 466967)) (node (lf 14832804037) (lf 8781343808202534502408) (lf 14832804037) (lf 14832804037)) (lf 139654890127552)) (node (node (lf 88521357582479) (lf 1035935129564659776) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570745373) (lf 990866690986631176) (lf 68723570745373) (lf 68723570745373)) (node (lf 15101305041) (lf 8117414146134136815628) (lf 15101305041) (lf 15101305041)) (lf 3424565)))) (node (node (node (node (lf 548871) (lf 3506497) (lf 548871) (lf 548871)) (node (lf 53330676293657) (lf 1135023667417153620) (lf 53330676293657) (lf 53330676293657)) (node (lf 103915996946589) (lf 882782497342382092) (lf 103915996946589) (lf 103915996946589)) (node (lf 1876165) (lf 7305604285601620901902) (lf 1876165) (lf 1876165))) (node (node (lf 1206980094170578948) (lf 3309933) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11879653543) (lf 131953476108340) (lf 11879653543) (lf 11879653543)) (node (lf 1728707) (lf 891800691847618592) (lf 1728707) (lf 1728707)) (node (lf 16175194321) (lf 7674638256163890004000) (lf 16175194321) (lf 16175194321))) (node (node (lf 5704687641) (lf 878300893584719896) (lf 5704687641) (lf 5704687641)) (node (lf 35737416622121) (lf 1080980469271134236) (lf 35737416622121) (lf 35737416622121)) (node (lf 7449731143) (lf 990906279244038224) (lf 7449731143) (lf 7449731143)) (node (lf 17114833147) (lf 8781641079862801956934) (lf 17114833147) (lf 17114833147))) (node (node (lf 6241361947) (lf 107213927022636) (lf 6241361947) (lf 6241361947)) (node (lf 4362543157) (lf 131953878564922) (lf 4362543157) (lf 4362543157)) (node (lf 15034122392) (lf 7674728314962298044424) (lf 15034122392) (lf 15034122392)) (lf 3260685))) (node (node (node (lf 565253) (lf 3457353) (lf 565253) (lf 565253)) (node (lf 106113677893777) (lf 1135032463510175844) (lf 106113677893777) (lf 106113677893777)) (node (lf 8523341883) (lf 806229005224329230) (lf 8523341883) (lf 8523341883)) (node (lf 9076870067985174806694) (lf 96766553096206) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9961593105864873598986) (lf 3408249) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 15704899756) (lf 131956428898400) (lf 15704899756) (lf 15704899756)) (node (lf 1630279) (lf 882803945067020336) (lf 1630279) (lf 1630279)) (node (lf 2023669) (lf 8781541979780278698016) (lf 2023669) (lf 2023669))) (node (node (lf 14429659287) (lf 810733699330375708) (lf 14429659287) (lf 14429659287)) (node (lf 132503030833297) (lf 1144000075715772444) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178579089) (lf 5239505895649074839560) (lf 132505178579089) (lf 132505178579089)) (lf 16980598973)) (node (node (lf 121506840682651) (lf 131954482987054) (lf 121506840682651) (lf 121506840682651)) (node (lf 1531963) (lf 1144052859924365436) (lf 1531963) (lf 1531963)) (node (lf 51133398294557) (lf 6936615359831718608908) (lf 51133398294557) (lf 51133398294557)) (lf 3162395))) (node (node (node (lf 9597689991) (lf 3359063) (lf 9597689991) (lf 9597689991)) (node (lf 12148121733) (lf 711654512695427100) (lf 12148121733) (lf 12148121733)) (node (lf 35738356162593) (lf 1112477079225761818) (lf 35738356162593) (lf 35738356162593)) (node (lf 16846282987) (lf 130851414065166) (lf 16846282987) (lf 16846282987))) (node (node (lf 114908697059465) (lf 3441023) (lf 114908697059465) (lf 114908697059465)) (node (lf 11879686285) (lf 9371657643955939688476) (lf 11879686285) (lf 11879686285)) (node (lf 1477224663142154308) (lf 1112510066856788028) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 8121131093) (lf 8117459201921619902512) (lf 8121131093) (lf 8121131093))) (node (node (lf 88520954929289) (lf 878297595452440606) (lf 88520954929289) (lf 88520954929289)) (node (lf 1532083) (lf 8264952085320225423400) (lf 1532083) (lf 1532083)) (node (lf 14430134419) (lf 7305550239107557474312) (lf 14430134419) (lf 14430134419)) (lf 1148555360443678910)) (node (node (lf 18144022454287) (lf 954870335869190202) (lf 18144022454287) (lf 18144022454287)) (node (lf 33539064504365) (lf 846751504722788360) (lf 33539064504365) (lf 33539064504365)) (node (lf 9298167940976811278492) (lf 7305631306099873546252) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3408169))) (node (node (node (lf 9740205152083657170950) (lf 3514795) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11745419399) (lf 783718703803252776) (lf 11745419399) (lf 11745419399)) (node (lf 12953559225) (lf 990876586591281178) (lf 12953559225) (lf 12953559225)) (node (lf 13503584176538449985582) (lf 7305793443383040573466) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 7674638247921714299016) (lf 116557896908867) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 97318524477583) (lf 8412499009715336232988) (lf 97318524477583) (lf 97318524477583)) (node (lf 1925327) (lf 16577495108) (lf 1925327) (lf 1925327)) (node (lf 974951) (lf 8781641074365243818044) (lf 974951) (lf 974951))) (node (node (lf 102814874558611) (lf 878297596123529256) (lf 102814874558611) (lf 102814874558611)) (node (lf 1515699) (lf 1008898683561574440) (lf 1515699) (lf 1515699)) (node (lf 1098999269653364932) (lf 7305631303900850290696) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3162371)) (node (node (lf 7010483411371519295630) (lf 1135014321366990912) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 95509714830349899516968988) (lf 12013600776) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15101206689) (lf 8117450174931155845132) (lf 15101206689) (lf 15101206689)) (lf 3424567)))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 1204357) (lf 1204357)) (node (lf 10625756967207516209176) (lf 117660831383638) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 7084401006900703232156) (lf 891811141905858572) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 61029808136231) (lf 8781343811501069385742) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 86321394720901) (lf 3285391) (lf 86321394720901) (lf 86321394720901)) (node (lf 1450153) (lf 1008908580776837178) (lf 1450153) (lf 1450153)) (node (lf 55530236715013) (lf 936836691409895456) (lf 55530236715013) (lf 55530236715013)) (node (lf 132507191877809) (lf 7231970441589584003104) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10182981059645553180690) (lf 954870333587488792) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 1369121227842879528) (lf 8486511165991677591580) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 16040730831) (lf 13959618640) (lf 16040730831) (lf 16040730831)) (node (lf 17114816747) (lf 130855843250256) (lf 17114816747) (lf 17114816747))) (node (node (lf 2214830093) (lf 107213927415852) (lf 2214830093) (lf 2214830093)) (node (lf 4362543129) (lf 1135039060378615872) (lf 4362543129) (lf 4362543129)) (node (lf 6241869851) (lf 8117459179931387346952) (lf 6241869851) (lf 6241869851)) (lf 3211535))) (node (node (node (lf 1155205) (lf 3195211) (lf 1155205) (lf 1155205)) (node (lf 123708011454617) (lf 1135033563021803622) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575611) (lf 1112485874513608718) (lf 12953575611) (lf 12953575611)) (node (lf 16175112361) (lf 103363622961166) (lf 16175112361) (lf 16175112361))) (node (node (lf 96217938911367) (lf 3506553) (lf 96217938911367) (lf 96217938911367)) (node (lf 1417261) (lf 131956831551590) (lf 1417261) (lf 1417261)) (node (lf 98531217785703672605851654) (lf 990888681219186736) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007219) (lf 120957017227296) (lf 2007219) (lf 2007219))) (node (node (lf 14429708439) (lf 107212853280796) (lf 14429708439) (lf 14429708439)) (node (lf 7084346957107568115856) (lf 9297915704756752678942) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 8855446076609906966672) (lf 6936606350433440595976) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 16980353213)) (node (node (lf 103914654638221) (lf 878307492533633076) (lf 103914654638221) (lf 103914654638221)) (node (lf 11585104751532957909018) (lf 806221308240166920) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 68725718556701) (lf 78074720927756) (lf 68725718556701) (lf 68725718556701)) (lf 3326235))) (node (node (node (lf 10134610055) (lf 3490135) (lf 10134610055) (lf 10134610055)) (node (lf 125356406571176) (lf 810733704497758236) (lf 125356406571176) (lf 125356406571176)) (node (lf 11806208975238779568160) (lf 1112485875318915098) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7181475885) (lf 8117288053041151606810) (lf 7181475885) (lf 7181475885))) (node (node (lf 88520417976457) (lf 13086818315) (lf 88520417976457) (lf 88520417976457)) (node (lf 26941189316623) (lf 7084306414808068325404) (lf 26941189316623) (lf 26941189316623)) (node (lf 647235) (lf 16577429564) (lf 647235) (lf 647235)) (node (lf 8389566517) (lf 114361021104176) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805780617) (lf 107212987498526) (lf 10805780617) (lf 10805780617)) (node (lf 11363716799950966136882) (lf 7084387486198430908456) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 5704933445) (lf 5903651732698609958920) (lf 5704933445) (lf 5704933445)) (lf 17114734817)) (node (node (lf 17044242358287) (lf 107214866939962) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723570860061) (lf 891787497708085256) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555735073) (lf 8781370831999322030092) (lf 53332555735073) (lf 53332555735073)) (lf 3359023))) (node (node (node (lf 92918464454789) (lf 3424613) (lf 92918464454789) (lf 92918464454789)) (node (lf 1384489) (lf 1008898685172187176) (lf 1384489) (lf 1384489)) (node (lf 106115288670369) (lf 12013748250) (lf 106115288670369) (lf 106115288670369)) (node (lf 132507192058031) (lf 8781532969282489057306) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1204243) (lf 125357412974692) (lf 1204243) (lf 1204243)) (node (lf 131403519221903) (lf 9297969746852769595420) (lf 131403519221903) (lf 131403519221903)) (node (lf 1053962173398220994) (lf 1112503470458011718) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 2023639) (lf 108864805060676) (lf 2023639) (lf 2023639))) (node (node (lf 837756402579759250) (lf 878307491728326696) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 2023609) (lf 1080969475228434476) (lf 2023609) (lf 2023609)) (node (lf 14430134471) (lf 8781370829800298774536) (lf 14430134471) (lf 14430134471)) (lf 3326211)) (node (node (lf 855771900802154638) (lf 123158389325896) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 139101174472891) (lf 806222408020246540) (lf 139101174472891) (lf 139101174472891)) (node (lf 6913024035) (lf 8117459182130410602508) (lf 6913024035) (lf 6913024035)) (lf 3359035)))) (node (node (node (node (lf 1597587) (lf 3342661) (lf 1597587) (lf 1597587)) (node (lf 123705863954589) (lf 131956429316192) (lf 123705863954589) (lf 123705863954589)) (node (lf 9298023808193998979228) (lf 1112503466565697548) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 13208400242012120989734) (lf 7305631307199385174030) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 918820095555379332) (lf 3359091) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 101716705222793) (lf 116557896908872) (lf 101716705222793) (lf 101716705222793)) (node (lf 11953940559313576148996) (lf 10737836064) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16174948529) (lf 8781496943784004911136) (lf 16174948529) (lf 16174948529))) (node (node (lf 2080579607) (lf 131951596429336) (lf 2080579607) (lf 2080579607)) (node (lf 106114751783081) (lf 9371954881531346681884) (lf 106114751783081) (lf 106114751783081)) (node (lf 16040714383) (lf 14764703795) (lf 16040714383) (lf 16040714383)) (lf 9372081034554964132026)) (node (node (lf 51129505521677) (lf 878300895061114926) (lf 51129505521677) (lf 51129505521677)) (node (lf 8120639513) (lf 138554572243016) (lf 8120639513) (lf 8120639513)) (node (lf 16846135515) (lf 114358336749576) (lf 16846135515) (lf 16846135515)) (lf 3326223))) (node (node (node (lf 1006706695) (lf 3178833) (lf 1006706695) (lf 1006706695)) (node (lf 8265006124671624773776) (lf 139651063988344) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12819325103) (lf 891811142040076302) (lf 12819325103) (lf 12819325103)) (node (lf 15436906664) (lf 7674737325460087685134) (lf 15436906664) (lf 15436906664))) (node (node (lf 927837191354318991) (lf 3375485) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4094009357) (lf 138548129792120) (lf 4094009357) (lf 4094009357)) (node (lf 963883583311200390) (lf 12013928496) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2056403) (lf 103365904662576) (lf 2056403) (lf 2056403))) (node (node (lf 2214797335) (lf 1026927927893983260) (lf 2214797335) (lf 2214797335)) (node (lf 8855301943827497287824) (lf 6420241649148895789096) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 6107603027) (lf 8117197971152999383048) (lf 6107603027) (lf 6107603027)) (lf 1720444884832141422)) (node (node (lf 846764701413228684) (lf 1026927929504596020) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12819325083) (lf 806229004821676040) (lf 12819325083) (lf 12819325083)) (node (lf 12839492374438441811996) (lf 6936669403027247153164) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3178785))) (node (node (node (lf 13356032135) (lf 3195229) (lf 13356032135) (lf 13356032135)) (node (lf 1368103) (lf 1008892088102420508) (lf 1368103) (lf 1368103)) (node (lf 106115691421873) (lf 882790197346467866) (lf 106115691421873) (lf 106115691421873)) (node (lf 200119438622764) (lf 7305703371390492999706) (lf 200119438622764) (lf 200119438622764))) (node (node (lf 114909770817677) (lf 107212988088350) (lf 114909770817677) (lf 114909770817677)) (node (lf 61026184060943) (lf 9297915703657241051164) (lf 61026184060943) (lf 61026184060943)) (node (lf 876635) (lf 891820486345408580) (lf 876635) (lf 876635)) (node (lf 16980549845) (lf 8117450201319434911804) (lf 16980549845) (lf 16980549845))) (node (node (lf 1269787) (lf 1035935127282958366) (lf 1269787) (lf 1269787)) (node (lf 16443220149) (lf 837761897721184296) (lf 16443220149) (lf 16443220149)) (node (lf 12544308438262509879364) (lf 7305604282303086018568) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 16980517057)) (node (node (lf 10551816850933027094542) (lf 954870336271843392) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 68723839311917) (lf 936823494652878856) (lf 68723839311917) (lf 68723839311917)) (node (lf 1585320401323032608) (lf 96766418878476) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3309873))) (node (node (node (lf 756683911430455428) (lf 3424615) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1333091880732508168) (lf 837764098355052588) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 7121298999747529801888) (lf 792721503333777440) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 140203773452463) (lf 8117504225823265783834) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5570224147) (lf 16107724944) (lf 5570224147) (lf 5570224147)) (node (lf 16040583343) (lf 9297996768450533867548) (lf 16040583343) (lf 16040583343)) (node (lf 14832738501) (lf 1112510067527876678) (lf 14832738501) (lf 14832738501)) (node (lf 2056315) (lf 8781587035567761784900) (lf 2056315) (lf 2056315))) (node (node (lf 981886983952621714) (lf 1026927928699289640) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1564839) (lf 9297996781644673400884) (lf 1564839) (lf 1564839)) (node (lf 14430150809) (lf 8117360100739585015816) (lf 14430150809) (lf 14430150809)) (lf 3178761)) (node (node (lf 35736342749213) (lf 13087211592) (lf 35736342749213) (lf 35736342749213)) (node (lf 103916399599773) (lf 720652909616037900) (lf 103916399599773) (lf 103916399599773)) (node (lf 1876069) (lf 114358605185036) (lf 1876069) (lf 1876069)) (lf 3522875))))) (node (node (node (node (node (lf 548869) (lf 3375425) (lf 548869) (lf 548869)) (node (lf 35736342732825) (lf 1035944475614822484) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557073053) (lf 806241099718197260) (lf 106115557073053) (lf 106115557073053)) (node (lf 1876195) (lf 6493947546356924235790) (lf 1876195) (lf 1876195))) (node (node (lf 122891) (lf 3195245) (lf 122891) (lf 122891)) (node (lf 11342766217) (lf 837768496401563700) (lf 11342766217) (lf 11342766217)) (node (lf 811075) (lf 882803943993278496) (lf 811075) (lf 811075)) (node (lf 9372026984762097385646) (lf 130852219371546) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 5704458259) (lf 878288798956634136) (lf 5704458259) (lf 5704458259)) (node (lf 1450033) (lf 131951864905756) (lf 1450033) (lf 1450033)) (node (lf 5436465223) (lf 1071965570347876403) (lf 5436465223) (lf 5436465223)) (node (lf 8523833435) (lf 114362497499206) (lf 8523833435) (lf 8523833435))) (node (node (lf 51129505521691) (lf 878300894926897196) (lf 51129505521691) (lf 51129505521691)) (node (lf 2023575) (lf 954865383637680186) (lf 2023575) (lf 2023575)) (node (lf 123159665344664) (lf 8117414143935113560072) (lf 123159665344664) (lf 123159665344664)) (lf 3178765))) (node (node (node (lf 4630585349) (lf 3375433) (lf 4630585349) (lf 4630585349)) (node (lf 123705863954577) (lf 1035953271707844708) (lf 123705863954577) (lf 123705863954577)) (node (lf 8523358271) (lf 9396215820) (lf 8523358271) (lf 8523358271)) (node (lf 15503777959) (lf 7231916388498450808846) (lf 15503777959) (lf 15503777959))) (node (node (lf 25840603750407) (lf 3539315) (lf 25840603750407) (lf 25840603750407)) (node (lf 15772016813) (lf 1008922874427998292) (lf 15772016813) (lf 15772016813)) (node (lf 1026932878448541828) (lf 1071955128343183392) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1007667) (lf 7674737335355692335136) (lf 1007667) (lf 1007667))) (node (node (lf 10268893331) (lf 878288799225069596) (lf 10268893331) (lf 10268893331)) (node (lf 106114751766697) (lf 1135039057962696732) (lf 106114751766697) (lf 106114751766697)) (node (lf 184724396580942) (lf 15973376110) (lf 184724396580942) (lf 184724396580942)) (lf 8389369917)) (node (node (lf 51131384569869) (lf 1008913530592428078) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953526425) (lf 9372081013107238862932) (lf 12953526425) (lf 12953526425)) (node (lf 53332555817045) (lf 5682236762817187397644) (lf 53332555817045) (lf 53332555817045)) (lf 3326229))) (node (node (node (lf 2617368583) (lf 3342673) (lf 2617368583) (lf 2617368583)) (node (lf 11611218053) (lf 131951597060120) (lf 11611218053) (lf 11611218053)) (node (lf 17114325151) (lf 9530433550) (lf 17114325151) (lf 17114325151)) (node (lf 876643) (lf 114358739402766) (lf 876643) (lf 876643))) (node (node (lf 114908697059469) (lf 3359103) (lf 114908697059469) (lf 114908697059469)) (node (lf 1417357) (lf 1080980469002698776) (lf 1417357) (lf 1417357)) (node (lf 40136939708425) (lf 1112496872717058108) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007157) (lf 107763951239216) (lf 2007157) (lf 2007157))) (node (node (lf 3825410057) (lf 1144021518205829148) (lf 3825410057) (lf 3825410057)) (node (lf 417827) (lf 9297942731852075089960) (lf 417827) (lf 417827)) (node (lf 14698586323) (lf 6493893499862860808200) (lf 14698586323) (lf 14698586323)) (lf 17114816703)) (node (node (lf 990895282853224588) (lf 1144021519816441908) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 35738222026797) (lf 806241099449761800) (lf 35738222026797) (lf 35738222026797)) (node (lf 9298167940976811344076) (lf 6493974566855176880140) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 3457315))) (node (node (node (lf 9740061028098481635332) (lf 3408225) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11745435815) (lf 756691608480841758) (lf 11745435815) (lf 11745435815)) (node (lf 12953575585) (lf 936847139119169562) (lf 12953575585) (lf 12953575585)) (node (lf 13503584176538450182222) (lf 7231970438291049119770) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 114910844690577) (lf 107214867136570) (lf 114910844690577) (lf 114910844690577)) (node (lf 12819243183) (lf 9371720694350722990108) (lf 12819243183) (lf 12819243183)) (node (lf 1925325) (lf 13153894451) (lf 1925325) (lf 1925325)) (node (lf 1135041811574325428) (lf 8781541995173441486908) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 85232590957988797898440714) (lf 774711497837576203) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 516135) (lf 9371810772940340330536) (lf 516135) (lf 516135)) (node (lf 16443482325) (lf 6493974564656153624584) (lf 16443482325) (lf 16443482325)) (lf 139654889996480)) (node (node (lf 105014166282383) (lf 131954483134528) (lf 105014166282383) (lf 105014166282383)) (node (lf 95507501207548606221221916) (lf 990890333439754248) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 123709890896033) (lf 103363488743436) (lf 123709890896033) (lf 123709890896033)) (lf 3522869)))) (node (node (node (node (lf 548883) (lf 3522881) (lf 548883) (lf 548883)) (node (lf 10625612834976808796184) (lf 1144030866671910996) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 139100905971885) (lf 882803942651101196) (lf 139100905971885) (lf 139100905971885)) (node (lf 16443547845) (lf 7674539167076483022862) (lf 16443547845) (lf 16443547845))) (node (node (lf 1206988890263601156) (lf 3342701) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11342766217) (lf 98965711159348) (lf 11342766217) (lf 11342766217)) (node (lf 1859779) (lf 891800695136108576) (lf 1859779) (lf 1859779)) (node (lf 16175194289) (lf 8117360113933724549152) (lf 16175194289) (lf 16175194289))) (node (node (lf 5704687645) (lf 878304192119652376) (lf 5704687645) (lf 5704687645)) (node (lf 35737416605737) (lf 954848890963263516) (lf 35737416605737) (lf 35737416605737)) (node (lf 5302181903) (lf 1112510068198965328) (lf 5302181903) (lf 5302181903)) (node (lf 16980599019) (lf 130855172161606) (lf 16980599019) (lf 16980599019))) (node (node (lf 33537051025421) (lf 954870334929666092) (lf 33537051025421) (lf 33537051025421)) (node (lf 3825639465) (lf 1135039059975962682) (lf 3825639465) (lf 3825639465)) (node (lf 1794139) (lf 8117450172732132589576) (lf 1794139) (lf 1794139)) (lf 3293453))) (node (node (node (lf 9463472261) (lf 3490121) (lf 9463472261) (lf 9463472261)) (node (lf 123705863938193) (lf 1144039662764933220) (lf 123705863938193) (lf 123705863938193)) (node (lf 4228243487) (lf 1112473779885522958) (lf 4228243487) (lf 4228243487)) (node (lf 16175128805) (lf 8781442890692871716878) (lf 16175128805) (lf 16175128805))) (node (node (lf 87420906365063) (lf 3424633) (lf 87420906365063) (lf 87420906365063)) (node (lf 128655344124076) (lf 1135030261064368224) (lf 128655344124076) (lf 128655344124076)) (node (lf 56630687899719) (lf 1112496871911751728) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056437) (lf 8117504229121800667168) (lf 2056437) (lf 2056437))) (node (node (lf 10671546515) (lf 878300893853155356) (lf 10671546515) (lf 10671546515)) (node (lf 106114751733905) (lf 9372080982320913285148) (lf 106114751733905) (lf 106114751733905)) (node (lf 1080987069898670284) (lf 5682227753418909384712) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 139105067049149)) (node (node (lf 103914386186381) (lf 107214061633582) (lf 103914386186381) (lf 103914386186381)) (node (lf 11585104751533025091634) (lf 98416626425882) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 68725987057749) (lf 7231763265011608305676) (lf 68725987057749) (lf 68725987057749)) (lf 3195163))) (node (node (node (lf 10134560903) (lf 3408215) (lf 10134560903) (lf 10134560903)) (node (lf 15369412781) (lf 756690508969213980) (lf 15369412781) (lf 15369412781)) (node (lf 35738221944865) (lf 792718200235491354) (lf 35738221944865) (lf 35738221944865)) (node (lf 1958123) (lf 6936696432321592819738) (lf 1958123) (lf 1958123))) (node (node (lf 97317584773263) (lf 3506559) (lf 97317584773263) (lf 97317584773263)) (node (lf 103915728511117) (lf 6346436651858344083484) (lf 103915728511117) (lf 103915728511117)) (node (lf 1477220814650114056) (lf 12616958003) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 8121131061) (lf 108863462883376) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805780631) (lf 878300893987373086) (lf 10805780631) (lf 10805780631)) (node (lf 1466515) (lf 810740299956912168) (lf 1466515) (lf 1466515)) (node (lf 8043744303020015894674) (lf 8117206978352254140424) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 17114833137)) (node (node (lf 34636831121435) (lf 1008913531397734458) (lf 34636831121435) (lf 34636831121435)) (node (lf 33539064504349) (lf 882780298319126536) (lf 33539064504349) (lf 33539064504349)) (node (lf 9298154428528259072156) (lf 7674566187574735667212) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3424553))) (node (node (node (lf 9740205152083657170948) (lf 3539297) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 15503581351) (lf 810740301567524904) (lf 15503581351) (lf 15503581351)) (node (lf 106115557105825) (lf 990890334647713818) (lf 106115557105825) (lf 106115557105825)) (node (lf 13503584176538181550126) (lf 7674728324857902694426) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 7674638256168252850316) (lf 116561319952468) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 131403519221927) (lf 1080959578549895196) (lf 131403519221927) (lf 131403519221927)) (node (lf 1794243) (lf 1071964475467087940) (lf 1794243) (lf 1794243)) (node (lf 974935) (lf 130854501072956) (lf 974935) (lf 974935))) (node (node (lf 120409073885339) (lf 878300894658461736) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564857) (lf 1134999473396580392) (lf 1564857) (lf 1564857)) (node (lf 1761367) (lf 7674566185375712411656) (lf 1761367) (lf 1761367)) (lf 3195139)) (node (node (lf 720663361889681550) (lf 1144021520621748288) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 106115557187765) (lf 9127780360) (lf 106115557187765) (lf 106115557187765)) (node (lf 1843361) (lf 107761535320076) (lf 1843361) (lf 1843361)) (lf 3473719)))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 1597573) (lf 1597573)) (node (lf 88521357631641) (lf 1135024766928781398) (lf 88521357631641) (lf 88521357631641)) (node (lf 9298023808194401697964) (lf 891789700019830796) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 13208400242012121219142) (lf 6493974567954688507918) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 95117487743109) (lf 3309935) (lf 95117487743109) (lf 95117487743109)) (node (lf 12416524425) (lf 102264246042682) (lf 12416524425) (lf 12416524425)) (node (lf 55531042021381) (lf 1112503467907874848) (lf 55531042021381) (lf 55531042021381)) (node (lf 1974481) (lf 7305757417884556427296) (lf 1974481) (lf 1974481))) (node (node (lf 10182981059645553131524) (lf 1008913529116033048) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 1369129474381430828) (lf 1080987066340999196) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14027448463) (lf 16577593424) (lf 14027448463) (lf 14027448463)) (node (lf 17114816731) (lf 130856648556636) (lf 17114816731) (lf 17114816731))) (node (node (lf 4093911069) (lf 1135001672419401772) (lf 4093911069) (lf 4093911069)) (node (lf 8120705081) (lf 131955623100488) (lf 8120705081) (lf 8120705081)) (node (lf 8255135771) (lf 108860778528776) (lf 8255135771) (lf 8255135771)) (lf 3244303))) (node (node (node (lf 13221601413) (lf 3260747) (lf 13221601413) (lf 13221601413)) (node (lf 123708011454609) (lf 16107724920) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953575599) (lf 846775145766289422) (lf 12953575599) (lf 12953575599)) (node (lf 16108011748) (lf 8117450176030667472910) (lf 16108011748) (lf 16108011748))) (node (node (lf 783713206245908614) (lf 3539321) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 33538393350157) (lf 16107307128) (lf 33538393350157) (lf 33538393350157)) (node (lf 98531217821732469624815622) (lf 990890336124108848) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056439) (lf 8781641058972081029152) (lf 2056439) (lf 2056439))) (node (node (lf 14429642887) (lf 954870333855924252) (lf 14429642887) (lf 14429642887)) (node (lf 8855301943827497320616) (lf 1080958479172468766) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1080987069898670224) (lf 7231754255613330292744) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 139104664395965)) (node (node (lf 121506840682637) (lf 107214463893556) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819341499) (lf 630578722608611336) (lf 12819341499) (lf 12819341499)) (node (lf 12839366271999406669852) (lf 8781289767206029213708) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3359007))) (node (node (node (lf 11208351879) (lf 3539287) (lf 11208351879) (lf 11208351879)) (node (lf 125355869667460) (lf 837755302262030364) (lf 125355869667460) (lf 125355869667460)) (node (lf 11806208975238779502624) (lf 846775146571595802) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 8389435437) (lf 87971265249306) (lf 8389435437) (lf 8389435437))) (node (node (lf 97316510998665) (lf 107212585435160) (lf 97316510998665) (lf 97316510998665)) (node (lf 61026184060967) (lf 8264898035527627112476) (lf 61026184060967) (lf 61026184060967)) (node (lf 745551) (lf 1071960077420576828) (lf 745551) (lf 745551)) (node (lf 7852564565) (lf 120958090969136) (lf 7852564565) (lf 7852564565))) (node (node (lf 12416458905) (lf 954870333990141982) (lf 12416458905) (lf 12416458905)) (node (lf 12685090997) (lf 7822257249148155150376) (lf 12685090997) (lf 12685090997)) (node (lf 64327672045637) (lf 6493947543058389352456) (lf 64327672045637) (lf 64327672045637)) (lf 17114734785)) (node (node (lf 86440483642843358226989070) (lf 1135014320964337722) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 35738221977645) (lf 891811141637423112) (lf 35738221977645) (lf 35738221977645)) (node (lf 193520556802128) (lf 7231916387398939181068) (lf 193520556802128) (lf 193520556802128)) (lf 3178801))) (node (node (node (lf 92919001391241) (lf 3506533) (lf 92919001391241) (lf 92919001391241)) (node (lf 26940786663433) (lf 92368641392680) (lf 26940786663433) (lf 26940786663433)) (node (lf 12953526449) (lf 1071955127940530202) (lf 12953526449) (lf 12953526449)) (node (lf 140203907735727) (lf 8117459189826991996954) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 221203) (lf 126456924602470) (lf 221203) (lf 221203)) (node (lf 11745419407) (lf 8412553052910864777244) (lf 11745419407) (lf 11745419407)) (node (lf 14027432133) (lf 990900775847247923) (lf 14027432133) (lf 14027432133)) (node (lf 206716307161204) (lf 8781541999571487998020) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 981871590655615122) (lf 107213658587176) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1564851) (lf 131952938647596) (lf 1564851) (lf 1564851)) (node (lf 14430036119) (lf 7231916385199915925512) (lf 14430036119) (lf 14430036119)) (lf 3514795)) (node (node (lf 855771350710796430) (lf 126456924258376) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 103916399665325) (lf 693631311851765772) (lf 103916399665325) (lf 103916399665325)) (node (lf 15504023779) (lf 108861046964236) (lf 15504023779) (lf 15504023779)) (lf 3391803)))) (node (node (node (node (lf 106662426886276) (lf 3162439) (lf 106662426886276) (lf 106662426886276)) (node (lf 88521357598865) (lf 123153356161035) (lf 88521357598865) (lf 88521357598865)) (node (lf 1564735) (lf 990890333708189708) (lf 1564735) (lf 1564735)) (node (lf 16040911075) (lf 7674566188674247294990) (lf 16040911075) (lf 16040911075))) (node (node (lf 918828891648401540) (lf 3391859) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12416589993) (lf 123154966773832) (lf 12416589993) (lf 12416589993)) (node (lf 11953940565910645915652) (lf 12013797408) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1007733) (lf 7674728328156437577760) (lf 1007733) (lf 1007733))) (node (node (lf 5838675991) (lf 131954482806808) (lf 5838675991) (lf 5838675991)) (node (lf 97318524493969) (lf 1080989265364287516) (lf 97318524493969) (lf 97318524493969)) (node (lf 1712209) (lf 14765416540) (lf 1712209) (lf 1712209)) (lf 2072701)) (node (node (lf 51131384602653) (lf 878304193596047406) (lf 51131384602653) (lf 51131384602653)) (node (lf 12953526453) (lf 131955623395412) (lf 12953526453) (lf 12953526453)) (node (lf 14832853147) (lf 8781587002582412951560) (lf 14832853147) (lf 14832853147)) (lf 3178773))) (node (node (node (lf 1543577607) (lf 3211601) (lf 1543577607) (lf 1543577607)) (node (lf 8265006124671624741008) (lf 702645114417414168) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12819325087) (lf 936847138313863182) (lf 12819325087) (lf 12819325087)) (node (lf 16108011688) (lf 8117459183229922230286) (lf 16108011688) (lf 16108011688))) (node (node (lf 927837191354310790) (lf 3391869) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1450157) (lf 1080949682676662296) (lf 1450157) (lf 1450157)) (node (lf 1035941177349128326) (lf 11812134960) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2056371) (lf 8781496952580097933360) (lf 2056371) (lf 2056371))) (node (node (lf 1677910025) (lf 1035935127148740636) (lf 1677910025) (lf 1677910025)) (node (lf 8855301943827363070096) (lf 774711502937882664) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 5704933395) (lf 76974940848136) (lf 5704933395) (lf 5704933395)) (lf 14093884496544902529086)) (node (node (lf 990879889489084556) (lf 1035935128759353396) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 16845856923) (lf 1112473779482869768) (lf 16845856923) (lf 16845856923)) (node (lf 139103322218709) (lf 7231817308207136849932) (lf 139103322218709) (lf 139103322218709)) (lf 3211553))) (node (node (node (lf 7305658333200028598407) (lf 3277149) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 2751782947) (lf 131951865495580) (lf 2751782947) (lf 2751782947)) (node (lf 106115691421857) (lf 1112496870435356698) (lf 106115691421857) (lf 106115691421857)) (node (lf 1639378441198141484) (lf 7674638252865355120666) (lf 1639378441198141484) (lf 1639378441198141484))) (node (node (lf 114910844559501) (lf 107213659177000) (lf 114910844559501) (lf 114910844559501)) (node (lf 61026049777679) (lf 9371702679952213475356) (lf 61026049777679) (lf 61026049777679)) (node (lf 12175328519692063621130) (lf 1112497972765573188) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 16980549813) (lf 107764756545596) (lf 16980549813) (lf 16980549813))) (node (node (lf 32437673631771) (lf 131954482855966) (lf 32437673631771) (lf 32437673631771)) (node (lf 1098981675520925874) (lf 9297996775047603634216) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14832804051) (lf 7674539163777948139528) (lf 14832804051) (lf 14832804051)) (lf 16980385985)) (node (node (lf 88521357615255) (lf 963877535526600768) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723839311901) (lf 936847137911209992) (lf 68723839311901) (lf 68723839311901)) (node (lf 15101305041) (lf 8781442889593360089100) (lf 15101305041) (lf 15101305041)) (lf 3326257))) (node (node (node (lf 756688309476966532) (lf 3457383) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1333096278779019272) (lf 94567664255020) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1597507) (lf 1112485875721568288) (lf 1597507) (lf 1597507)) (node (lf 9372026984762366017742) (lf 114359544709146) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10403111059) (lf 13087408248) (lf 10403111059) (lf 10403111059)) (node (lf 16040452239) (lf 9371783744745506291740) (lf 16040452239) (lf 16040452239)) (node (lf 13758931085) (lf 13288128563) (lf 13758931085) (lf 13758931085)) (node (lf 8523849851) (lf 120959433146436) (lf 8523849851) (lf 8523849851))) (node (node (lf 1286173) (lf 131954482937896) (lf 1286173) (lf 1286173)) (node (lf 1564823) (lf 8412580087702768582708) (lf 1564823) (lf 1564823)) (node (lf 15101255833) (lf 96766150443016) (lf 15101255833) (lf 15101255833)) (lf 3211529)) (node (node (lf 53328528793629) (lf 138551552344136) (lf 53328528793629) (lf 53328528793629)) (node (lf 139100906021021) (lf 806232303625043980) (lf 139100906021021) (lf 139100906021021)) (node (lf 6778806341) (lf 120955675049996) (lf 6778806341) (lf 6778806341)) (lf 3195197))))) (node (node (node (node (node (lf 90119) (lf 3408193) (lf 90119) (lf 90119)) (node (lf 53328528777241) (lf 131955624009812) (lf 53328528777241) (lf 53328528777241)) (node (lf 139101174472877) (lf 846753699786547212) (lf 139101174472877) (lf 139101174472877)) (node (lf 16443547845) (lf 6936669404126758780942) (lf 16443547845) (lf 16443547845))) (node (node (lf 221195) (lf 3244397) (lf 221195) (lf 221195)) (node (lf 1384615) (lf 98965710766132) (lf 1384615) (lf 1384615)) (node (lf 1614019) (lf 882793495881351200) (lf 1614019) (lf 1614019)) (node (lf 9372022478413690945710) (lf 7231916398394055458848) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 3557007385) (lf 878296495538143256) (lf 3557007385) (lf 3557007385)) (node (lf 26941189365801) (lf 8265096193911231774748) (lf 26941189365801) (lf 26941189365801)) (node (lf 7449747535) (lf 1071965574978715718) (lf 7449747535) (lf 7449747535)) (node (lf 8523833403) (lf 8781587036667273412678) (lf 8523833403) (lf 8523833403))) (node (node (lf 1946378253) (lf 878304193461829676) (lf 1946378253) (lf 1946378253)) (node (lf 9076653869361316282518) (lf 9298113878533520130106) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14363033752) (lf 103363220307976) (lf 14363033752) (lf 14363033752)) (lf 3195149))) (node (node (node (lf 106501) (lf 3408201) (lf 106501) (lf 106501)) (node (lf 88521223381137) (lf 131956697751652) (lf 88521223381137) (lf 88521223381137)) (node (lf 4228341807) (lf 16577036300) (lf 4228341807) (lf 4228341807)) (node (lf 131407143526599) (lf 7305703364793423233038) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 9961593097067773902854) (lf 3252619) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 15772115117) (lf 131955623592020) (lf 15772115117) (lf 15772115117)) (node (lf 1026937276495052932) (lf 1071944680231256096) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 811091) (lf 8117459193125526880288) (lf 811091) (lf 811091))) (node (node (lf 10671562903) (lf 878294296783290396) (lf 10671562903) (lf 10671562903)) (node (lf 97318390276241) (lf 1144046257217454108) (lf 97318390276241) (lf 97318390276241)) (node (lf 184724396580936) (lf 15972884590) (lf 184724396580936) (lf 184724396580936)) (lf 14020088513050675216444)) (node (node (lf 88521223397517) (lf 1026927929101942830) (lf 88521223397517) (lf 88521223397517)) (node (lf 12416524441) (lf 138554572243064) (lf 12416524441) (lf 12416524441)) (node (lf 68725987057755) (lf 5903597691702104670220) (lf 68725987057755) (lf 68725987057755)) (lf 3424537))) (node (node (node (lf 4764852231) (lf 3342675) (lf 4764852231) (lf 4764852231)) (node (lf 15369347241) (lf 83572548370456) (lf 15369347241) (lf 15369347241)) (node (lf 1581121) (lf 16577052686) (lf 1581121) (lf 1581121)) (node (lf 1007723) (lf 120955809267726) (lf 1007723) (lf 1007723))) (node (node (lf 88520417992841) (lf 3383707) (lf 88520417992841) (lf 88520417992841)) (node (lf 12684992653) (lf 131951596863512) (lf 12684992653) (lf 12684992653)) (node (lf 44535120453641) (lf 891816092325429308) (lf 44535120453641) (lf 44535120453641)) (node (lf 8389599349) (lf 8781532981377116962864) (lf 8389599349) (lf 8389599349))) (node (node (lf 31338296188937) (lf 878294296917508126) (lf 31338296188937) (lf 31338296188937)) (node (lf 417811) (lf 6862999535715749363752) (lf 417811) (lf 417811)) (node (lf 14295916691) (lf 6936615357632695353352) (lf 14295916691) (lf 14295916691)) (lf 17114718399)) (node (node (lf 1302559) (lf 878307492936286266) (lf 1302559) (lf 1302559)) (node (lf 35738222026781) (lf 846751500763291656) (lf 35738222026781) (lf 35738222026781)) (node (lf 8265136760400524181660) (lf 6936696424625011425292) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3506467))) (node (node (node (lf 9740205143286557491204) (lf 3440993) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11342766215) (lf 131951999713310) (lf 11342766215) (lf 11342766215)) (node (lf 106115557171377) (lf 936833392875012122) (lf 106115557171377) (lf 106115557171377)) (node (lf 13503584176538450182190) (lf 8117414153830718210074) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 6493974569610265067656) (lf 105562780491840) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 11879702671) (lf 6862972507520915324956) (lf 11879702671) (lf 11879702671)) (node (lf 1695939) (lf 13154803780) (lf 1695939) (lf 1695939)) (node (lf 991351) (lf 114361826410556) (lf 991351) (lf 991351))) (node (node (lf 87421711769747) (lf 774711499381112872) (lf 87421711769747) (lf 87421711769747)) (node (lf 516119) (lf 131952670212136) (lf 516119) (lf 516119)) (node (lf 16443416773) (lf 6936696422425988169736) (lf 16443416773) (lf 16443416773)) (lf 139654084690112)) (node (node (lf 87421577519247) (lf 105561169879104) (lf 87421577519247) (lf 87421577519247)) (node (lf 95509714830349899919687724) (lf 1112510063367127048) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 15101304993) (lf 7305793435686459179020) (lf 15101304993) (lf 15101304993)) (lf 3359031)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10625756950164884652056) (lf 1008923977362178134) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139100905971869) (lf 1112496869495832588) (lf 139100905971869) (lf 139100905971869)) (node (lf 1892455) (lf 8117261024846317568014) (lf 1892455) (lf 1892455))) (node (node (lf 1206988891270258698) (lf 3162479) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 12416589993) (lf 1135006071808557108) (lf 12416589993) (lf 12416589993)) (node (lf 1613893) (lf 936836688792412192) (lf 1613893) (lf 1613893)) (node (lf 16175194321) (lf 96767761055776) (lf 16175194321) (lf 16175194321))) (node (node (lf 10182836931263069306884) (lf 878307490654584856) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 11215908654132681343016) (lf 9298113862040845713436) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 7449731087) (lf 13959299123) (lf 7449731087) (lf 7449731087)) (node (lf 16980599003) (lf 120960238452816) (lf 16980599003) (lf 16980599003))) (node (node (lf 51129237069837) (lf 1008913530458210348) (lf 51129237069837) (lf 51129237069837)) (node (lf 8120639541) (lf 1144046259230720058) (lf 8120639541) (lf 8120639541)) (node (lf 6241869907) (lf 107761266884616) (lf 6241869907) (lf 6241869907)) (lf 3326221))) (node (node (node (lf 1122437) (lf 3539273) (lf 1122437) (lf 1122437)) (node (lf 106113677861009) (lf 131956831969382) (lf 106113677861009) (lf 106113677861009)) (node (lf 8523341871) (lf 806232303759261710) (lf 8523341871) (lf 8523341871)) (node (lf 15504023721) (lf 7231970431693979353102) (lf 15504023721) (lf 15504023721))) (node (node (lf 96216999387271) (lf 3449251) (lf 96216999387271) (lf 96216999387271)) (node (lf 15704998060) (lf 131956697333860) (lf 15704998060) (lf 15704998060)) (node (lf 98531217821735768226848834) (lf 891811144321777712) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 2007267) (lf 114359947362336) (lf 2007267) (lf 2007267))) (node (node (lf 14429642899) (lf 878304192388087836) (lf 14429642899) (lf 14429642899)) (node (lf 132503030800529) (lf 7822176178857304195102) (lf 132503030800529) (lf 132503030800529)) (node (lf 1008921229322190992) (lf 5903588682303826657288) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 16980549853)) (node (node (lf 121506572230797) (lf 1135014320159031342) (lf 121506572230797) (lf 121506572230797)) (node (lf 94905178124558541550665754) (lf 98418102820912) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555767837) (lf 7305550241306580729868) (lf 53332555767837) (lf 53332555767837)) (lf 3244315))) (node (node (node (lf 11208302727) (lf 3424599) (lf 11208302727) (lf 11208302727)) (node (lf 15369412741) (lf 774704907478728732) (lf 15369412741) (lf 15369412741)) (node (lf 35737953509409) (lf 806241100657721370) (lf 35737953509409) (lf 35737953509409)) (node (lf 1925347) (lf 7231844337501482516506) (lf 1925347) (lf 1925347))) (node (node (lf 114909770817679) (lf 3539327) (lf 114909770817679) (lf 114909770817679)) (node (lf 12684992653) (lf 6641584557038233780252) (lf 12684992653) (lf 12684992653)) (node (lf 1477224663142154248) (lf 12617932860) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 8389566565) (lf 8781541988576371720240) (lf 8389566565) (lf 8389566565))) (node (node (lf 10268893321) (lf 878304192522305566) (lf 10268893321) (lf 10268893321)) (node (lf 1482805) (lf 9297969753449839362088) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 78074452492296) (lf 1744981) (lf 1744981)) (lf 17114833121)) (node (node (lf 18144022421519) (lf 1026927929907249210) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570860085) (lf 882803942382665736) (lf 68723570860085) (lf 68723570860085)) (node (lf 9298167940976408625308) (lf 8117288045344570212364) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3457321))) (node (node (node (lf 84122371432583) (lf 3375461) (lf 84122371432583) (lf 84122371432583)) (node (lf 15503515783) (lf 837761899331797032) (lf 15503515783) (lf 15503515783)) (node (lf 12953559217) (lf 990876588403556378) (lf 12953559217) (lf 12953559217)) (node (lf 110621361574202983892762670) (lf 8117450182627737239578) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 7674638256168252850312) (lf 117660831580246) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 105015240155279) (lf 783712105122873372) (lf 105015240155279) (lf 105015240155279)) (node (lf 1925315) (lf 1112519962998456388) (lf 1925315) (lf 1925315)) (node (lf 2089207) (lf 7674737355146901635140) (lf 2089207) (lf 2089207))) (node (node (lf 102815008776339) (lf 878304193193394216) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515687) (lf 1144006672785539112) (lf 1515687) (lf 1515687)) (node (lf 1540295949585891350) (lf 8117288043145546956808) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3227907)) (node (node (lf 855771900802187414) (lf 116561319460936) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 106115557187757) (lf 1071955126732570632) (lf 106115557187757) (lf 106115557187757)) (node (lf 15101206689) (lf 8781532961585907662860) (lf 15101206689) (lf 15101206689)) (lf 3506487)))) (node (node (node (node (lf 1204359) (lf 3260741) (lf 1204359) (lf 1204359)) (node (lf 88521357631633) (lf 1026943873429831776) (lf 88521357631633) (lf 88521357631633)) (node (lf 9298023808194401697948) (lf 1112497969007476748) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 13208400242012121219110) (lf 6936696425724523053070) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 95118293082253) (lf 3342703) (lf 95118293082253) (lf 95118293082253)) (node (lf 1515689) (lf 1135009370343440442) (lf 1515689) (lf 1515689)) (node (lf 11953940565910847266882) (lf 990879885126164512) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1974449) (lf 8117414157129253093408) (lf 1974449) (lf 1974449))) (node (node (lf 10182981059645553180676) (lf 1026927927625547800) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 1369129474381414440) (lf 1008892086491807772) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 16040714439) (lf 1071971072536854608) (lf 16040714439) (lf 16040714439)) (lf 17114816699)) (node (node (lf 6241394717) (lf 1135014320024813612) (lf 6241394717) (lf 6241394717)) (node (lf 3825541145) (lf 131956428505160) (lf 3825541145) (lf 3825541145)) (node (lf 12765696388745191374874) (lf 8781541966586139164680) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3260687))) (node (node (node (lf 1613957) (lf 3293515) (lf 1613957) (lf 1613957)) (node (lf 8264866511433774596240) (lf 138554572824700) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12953575583) (lf 882803942785318926) (lf 12953575583) (lf 12953575583)) (node (lf 131956832239784) (lf 107761669537806) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 927828394321764486) (lf 3187075) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 4094042157) (lf 138554572406908) (lf 4094042157) (lf 4094042157)) (node (lf 98531217821735768159698950) (lf 990888683031461936) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2023635) (lf 130852622024736) (lf 2023635) (lf 2023635))) (node (node (lf 7895918115861830975622) (lf 963877533110681628) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8855234388183685070992) (lf 131951999123486) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1080987069898653840) (lf 7305541231908302716936) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 1139548161054572732)) (node (node (lf 121508719763613) (lf 954870335466537012) (lf 121508719763613) (lf 121508719763613)) (node (lf 12685107355) (lf 1112466082901360648) (lf 12685107355) (lf 12685107355)) (node (lf 12839492374438441861148) (lf 5903651734897633214476) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3440927))) (node (node (node (lf 13355835527) (lf 3490139) (lf 13355835527) (lf 13355835527)) (node (lf 125356406538372) (lf 85771571232796) (lf 125356406538372) (lf 125356406538372)) (node (lf 11806208975238511067168) (lf 882790193923776538) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 200119438622820) (lf 8781370839695903424538) (lf 200119438622820) (lf 200119438622820))) (node (node (lf 114908697043081) (lf 85771571191836) (lf 114908697043081) (lf 114908697043081)) (node (lf 34637904994319) (lf 1080956280014962716) (lf 34637904994319) (lf 34637904994319)) (node (lf 876623) (lf 891820483057057843) (lf 876623) (lf 876623)) (node (lf 7852564533) (lf 130853695766576) (lf 7852564533) (lf 7852564533))) (node (node (lf 12416393353) (lf 1008913529518686238) (lf 12416393353) (lf 12416393353)) (node (lf 134702859493557) (lf 8264979106917989695528) (lf 134702859493557) (lf 134702859493557)) (node (lf 6241820741) (lf 6936669400828223897608) (lf 6241820741) (lf 6241820741)) (lf 17114603713)) (node (node (lf 10551816850933027127318) (lf 1144021520219095098) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 35738221977629) (lf 891787500996575240) (lf 35738221977629) (lf 35738221977629)) (node (lf 193520556802080) (lf 7305703363693911605260) (lf 193520556802080) (lf 193520556802080)) (lf 3211569))) (node (node (node (lf 6198790635083801870468) (lf 3359079) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 31339370061833) (lf 1134999474738790440) (lf 31339370061833) (lf 31339370061833)) (node (lf 12953526433) (lf 1112519960179884058) (lf 12953526433) (lf 12953526433)) (node (lf 132507191861423) (lf 108861986488346) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 679955) (lf 16107307019) (lf 679955) (lf 679955)) (node (lf 16040452263) (lf 1080966175619760156) (lf 16040452263) (lf 16040452263)) (node (lf 14832771277) (lf 990900781685899334) (lf 14832771277) (lf 14832771277)) (node (lf 1693419988264583224) (lf 8117504248913009967172) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 981886983952629915) (lf 954870334661230632) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1466535) (lf 1080980470344876076) (lf 1466535) (lf 1466535)) (node (lf 1108003719927611542) (lf 7305703361494888349704) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3547567)) (node (node (lf 1318945) (lf 16106717195) (lf 1318945) (lf 1318945)) (node (lf 103916399665309) (lf 806229005090111500) (lf 103916399665309) (lf 103916399665309)) (node (lf 15772475619) (lf 8781541968785162420236) (lf 15772475619) (lf 15772475619)) (lf 3440955)))) (node (node (node (node (lf 1089541) (lf 3211591) (lf 1089541) (lf 1089541)) (node (lf 106113677910169) (lf 123158389522528) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362592315) (lf 1112510063635562508) (lf 4362592315) (lf 4362592315)) (node (lf 15504007367) (lf 8117288046444081840142) (lf 15504007367) (lf 15504007367))) (node (node (lf 918828892453732493) (lf 3424627) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11879653513) (lf 16107307080) (lf 11879653513) (lf 11879653513)) (node (lf 125908377182341) (lf 10738393120) (lf 125908377182341) (lf 125908377182341)) (node (lf 958547) (lf 8117450185926272122912) (lf 958547) (lf 958547))) (node (node (lf 2080563219) (lf 107212585238552) (lf 2080563219) (lf 2080563219)) (node (lf 132503030849705) (lf 1026906485001322524) (lf 132503030849705) (lf 132503030849705)) (node (lf 53331750412361) (lf 16577691740) (lf 53331750412361) (lf 53331750412361)) (lf 8389615709)) (node (node (lf 4093878285) (lf 878307492130979886) (lf 4093878285) (lf 4093878285)) (node (lf 12416622761) (lf 1135039061720793172) (lf 12416622761) (lf 12416622761)) (node (lf 14698569883) (lf 120955406614536) (lf 14698569883) (lf 14698569883)) (lf 3195157))) (node (node (node (lf 2617319431) (lf 3244369) (lf 2617319431) (lf 2617319431)) (node (lf 8265006124671490523280) (lf 774702708455473176) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 17114325179) (lf 1112503466699915278) (lf 17114325179) (lf 17114325179)) (node (lf 16107995304) (lf 108861181181966) (lf 16107995304) (lf 16107995304))) (node (node (lf 79724190736521) (lf 3416479) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685025453) (lf 1080956279746527256) (lf 12685025453) (lf 12685025453)) (node (lf 1035945575395639430) (lf 16577331248) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1859795) (lf 7305793455477668479024) (lf 1859795) (lf 1859795))) (node (node (lf 18143619768329) (lf 131954482839580) (lf 18143619768329) (lf 18143619768329)) (node (lf 1466419) (lf 6641611585233067819048) (lf 1466419) (lf 1466419)) (node (lf 6107619411) (lf 8781280757807751200776) (lf 6107619411) (lf 6107619411)) (lf 1720444884832141374)) (node (node (lf 990895282853224602) (lf 131954483036212) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 9224227824150620029082) (lf 720650710592782344) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709890928797) (lf 7305604284502109274124) (lf 123709890928797) (lf 123709890928797)) (lf 3277089))) (node (node (node (lf 1122313) (lf 3342685) (lf 1122313) (lf 1122313)) (node (lf 3154452519) (lf 85771571626012) (lf 3154452519) (lf 3154452519)) (node (lf 12953575613) (lf 891811142845382682) (lf 12953575613) (lf 12953575613)) (node (lf 200119438573612) (lf 8117360110635189665818) (lf 200119438573612) (lf 200119438573612))) (node (node (lf 97317584773257) (lf 107213927612460) (lf 97317584773257) (lf 97317584773257)) (node (lf 61027123585039) (lf 6420241642551826022428) (lf 61027123585039) (lf 61027123585039)) (node (lf 1695949) (lf 936856486645727300) (lf 1695949) (lf 1695949)) (node (lf 16443547861) (lf 8781532987974186729532) (lf 16443547861) (lf 16443547861))) (node (node (lf 85231410240267290920763402) (lf 107212987891742) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 516153) (lf 9371783751342576058408) (lf 516153) (lf 516153)) (node (lf 14295916741) (lf 8117261021547782684680) (lf 14295916741) (lf 14295916741)) (lf 16175079617)) (node (node (lf 88521357615247) (lf 1008913531800387648) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723570810925) (lf 936823497270362120) (lf 68723570810925) (lf 68723570810925)) (node (lf 1843421) (lf 7231970430594467725324) (lf 1843421) (lf 1843421)) (lf 3375413))) (node (node (node (lf 756688309946753158) (lf 3506535) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 10920724719606218145800) (lf 131952939237420) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 565315) (lf 846764694902824992) (lf 565315) (lf 565315)) (node (lf 9372026984762366017710) (lf 8781587012478017601562) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14161207443) (lf 138551552508028) (lf 14161207443) (lf 14161207443)) (node (lf 131403384938639) (lf 1080969474154692636) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832738445) (lf 13289021510) (lf 14832738445) (lf 14832738445)) (node (lf 8389615723) (lf 8781641078763290329156) (lf 8389615723) (lf 8389615723))) (node (node (lf 2214830107) (lf 107213658980392) (lf 2214830107) (lf 2214830107)) (node (lf 2023615) (lf 131953475518516) (lf 2023615) (lf 2023615)) (node (lf 15101239449) (lf 8781442887394336833544) (lf 15101239449) (lf 15101239449)) (lf 3227913)) (node (node (lf 35736342749209) (lf 139651063988296) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557138605) (lf 720652914179440652) (lf 106115557138605) (lf 106115557138605)) (node (lf 7852564549) (lf 8781641047976964751372) (lf 7852564549) (lf 7852564549)) (lf 3277117))))))
set_option maxRecDepth 524288 in
private def p38172 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbcc05c501f869e095a80ec02100d1406e1db8176a03311c43b24fc783023fdc07a8fc68f63224c3d85017806201f280ac72b0e621b0a809c0511ee5404627284df0d12188433e4fcd85860952313c883111622dc43087ab0f1a3f32280cb03011911de282851f0a0e142426c84d709aa174428084fd09f6189c23b80112022014402d805700b2353c7238db31886311c725802108ca404c0d084e101161e343c788611006222c42f86570b7217ec2a784a6a0271744809501189f613f42728d031c7e3c347848cff1bea0154029901103421194047878d10c2222c809865a88ef13ec27e85d109ca11dc71f8f0d1e1237d480881a1011e1e34430869111163b8c32d847120271c7480746918e4a1a42808c2b305723b3417982aaa01f1a243b446918576069425ec65b1e66023a23bc4fb09fa174427084df097615cc2ba86910a9e15ec2b39009097911962328477070d40362708b95869a0072581cf330cb512f627084df09761bcc25e8e011e2a349401381a101161e3c401885f0b721c743928eed08e21d943b486250c3e18c43618745070e0d541d4469189c2137c25d86f3097a13ec27e86911c02392c78a86250ba2162c69284df02aa3fd405b802703420334113808b1dae2c0c3c682b90b5a2184445865a8d23137c804462789f613f4282851f0a0e142426c84d709aa174428e84e109be403c2e98ea91d6e328464e8e2100ae12ec25e85730aea189c314900d2022162c34886710e862e5436185ad0b5e2e6c582873103891a4664e8ca109fa404c1c38157074a03c43488766a02713f46e884e509c2137c1808f250d0607a43488e551d1e03c40c782b91fd217ec7f8501189fa374464e8ca109ca138c2a785670d86009c0d0874301161e3c401885f0b721c7439287650e363a64219846b070d403e27d84df1e2a3c2472380572011403605c8673153d402e0a88078a01318847b945018a0e3c043448500a00f04e4105807d200b09cc18b50018e3a196a280c4df0a0a3bcc2848e37200214042838f0109ca1a0434186270c521d0c3a3805719ce33ac2e884e109be12ec2b985750d860e1c39785650ed20e942c55003824e1612800c5071e02142417e8e369fff1da433a87648a03141477985091c6e015c2838f010a3a137c2808efd0ba63a840608ffd85fa02e27fdc8610fb53fe6422885f0a4213542da4fc380523f0a7fbc083004e064c0454ff583c607941c34f1784c23c5a7f9c5d30a4d3fc601380911e6619627f7c86111153fb627e80a09fd700dc2534fe98062129a7f3c34907420d727f2c68f0a651e460338791116e1dea7f1c6950a6520e641c84dc9fc3204c41e4fdf8f1e200c422477f914e1dfa7d6c3a300f923167d688c49fbb1e4c7edc8b911090ebe1a1815d075d3f660c28fd786860eba7eac8051fa7231c4624fd181ea05827e7cfc101193f36045800302c1204e45c88129f9701f40754fc98ac6128a7e3c1611f8b3cdc3c24fc3811612647e0c78f1006206a7dfc6eb1e2d2036406880f11851f8e45787e28fe7231c3f94fbd831e354a7ddc15300f13ee60a982389f6f157436141f18dce0e3c0f84fb58a8615da7d9c4430d01212e37386cb1e561bdc7d6884a9eeb09e47a4c3691e921f223f2c1d706d23dd43db47778eee1f92424c8bf10913ec60c58e4e9f5f0d24201839d0dba0d727d6c8c711513eae1cc8fa38dce3e8a3e7c8990f9d3ea640488ad915e22b27d3c1491f4b1dd44594fa384fe1bdc7d0c7cf113222c27cfc349073a0d727cec3990dce0d0436681f18dee0d4c3f088aa83db07b41be81f09f37062c6db4f998eee20327cbc40f0b893e562ee85c48f4f1e9c0a4489b90a221f644c887c8ef31de444d86a88fc322fc3f047e78ef21f9c1b447cd915e1f3243bc8c710ed3d367a68f2a8f4f1e9c45788089f271c2c3614f9182a601f23d4c4c317a91dd63ba87a89f1f0d2c37787170d853e1637585f11f093e3638183ad86860eb27c5c877118e1f227c4c8c710953e1e69c8d35098634da7c2c4ad0c313e0e24c8111102e1e8e44987a295a716740ba43cd95a62d241e68b529f030e541c78b489eff1b6c39b4f7d8842115c1b48f4910093dee01a809a9ef300cc798447588ea118c1c34f77910e205645388148ae31bb42b84f23806a3c8a7bac8af0fd53dce24484bc9ee300d427e809c9edf0b2c04e4f6d869a04b47944f6b811a3da61898f678f0e22e43eb4f65816e02e403d8079026611047b1c3a71e513d8617486808ee302343c48771102a126a7afc78b1ebb224c42e4f5b85b63d4a7acc5131eaf1a2c2984f558e4a1972046c08301193d4e04280a89ea30b9c05c4f4f8ade3d36354884d1e9722fc44e481d916e20727a4c8c70fcd3d1e148807a9e8b05041074f43808e02a27a0c29900f53cfe28985309e7b1e1479dc8b70f213ce60a583869e6f22dc3d54f358f5a22e43c94f33911621843c64f3189f20272797c515017114de27284eb0a5d14d629a84df0a6d0d8e1b1836708a53cb62d686d10e4d21a643588689e5714e42b74f298de209a41c34f27887e1c5c1df4f258a3602f2791c4fd09493c86211820308ad3c7e377867b1e3b09b43154b7d871e0e545be4f1b8aee04ac2c5429d87160d041ea835285170a7414583869e330e2c1e184509e2f17c430b4245848a007237ac6e70de9) (ReplayFast.packedGroup 6 0x1b60e380b680d701b4000806a82c7058c313907ea1971a5427a852ca1930df423d50b1890e42c42e246278c4e177431390c789ee140c85a50b18ad215848584829915e20a2862c68b0a59430e45387a0a18322b443350bf8f5622dc4084fe3818a3f8a427c8af109d42f632890b8a177012c06580b6a173193c36150b58d2a14b2313c6271e0942ce0a08fd1041a1eac45b87ba8c4f058c313907f8e4a3c22830c04b017e02e2825c2fd20c1189e28486270a06412c8398e3f20b340cc060907ea097189c27f85090a0e412c0b1871d1d5242cc0e39059216942de025802d017e01ea82cc44d0a1238fc0c18fd10f5622dc3ea87bb062e08341398139028241646ca50b39d5213fc38e90b3216b39dc0d7859d0bbe172a859c5091c7e42cc83947c190061f02859c1830a0641146ca844d09b2135c26a80f50282008c85988a70f42043c1a783cf02ca1eac01988b711061f5432c83170bf609cc12b50b38fb21ebc32690b2a163423427950ab8d121d82846c64b0c921b0a82cc04b005a02fc03b478f8a060bf482c462782c6189c3c784d909ae42aa3c7c7251be5189e0b186270f1e0adc26c8df50bce42c4278859d211a39dc047878d0f0a218445b87db0f5642ce26c84d501ea05941d583c9062a0b4415850b18e3a136426a85cb0b8a05f40d5854f011e39dc01380f50f0a1e2445b88a70f561e840b283cf02291e3e31384e309ca13ec839878f1e09429e23287688f1f0adc0b1871d0a06142471f8df519fe3bcc014808d0f1e200c40d8689214e0bf434180bb20d60ac422281df077d429e2f385091c7e134c0638d95099212642a785c90456403a84ec2230ec942261d582b0a10f3c9c15846279e0a41cc15b81630e3a0c1428184d70a123aa471f8df5089a19e40cc878d0f0e218445c888b0fb61ef432c8315062e17ec16882730c4e02e405d8011038e08442e8900f04ae10dc1ce847a8c4f3aa46fa81990c4d421624380310949189e18280ed01e2012c28184d91d5237d4226808f0f1a1e1c43088b90fb61ef418a82d1017a00bc0e38626a0e73c14817c5071e19189e10690070421058e0b18ee2897b036c7f24163856e41cc28184d5097a058c27c80db0c4e40bc78488890346224c42e909d0b6d189e06d84f90a06429a0b1c1631e0912f683981630c4e12f484290870a1e4224857c5ef215b1a3c29a50ab8d223c22844c503211242a627b90a78bca14ba843d0871b5d42168398163097a038484244bd9be2067c25e50a589f2428e019906ca1431234361509f8c9a426284ec5d10a5d426e09c8064a1330b14155509782820192841c1a72106026a3fec8b90ff942565ae83c3169d424e1d2847aa107138c0ba4627a106189c06081631e0a13e4848c5ef0a063f8a313c6271bc20ae4843c0272055189e8418627210e077c846508f89ee17947f2508d9bea063473b508b888e0c52313d083210e071c0ef8626a10f420c15b9086a113136426b8df70d223c2a313c4d909aa40bc6fa86271ced421e281903b210b37d481c8d94a10741cc7715081a0fe026a839d073032a3aa283fc0111ff941de0098178a0e73aa42269073056e135c83b865aa0fb13c415850739dc641cc83e44bd89b2135c25e8df0a0fb40bc15b84d9111621843c6808f1be93de61628f78a0f700cc82a5079818a3de283bc885111222e444987d70ffe0c541f482d1075641d616282a8a0e7067c0ca8dca9e5f012c0658f2ea0e3224c3ff506f90061e3a0b1c16320bb142471f50358ac6171a33cc4d92069058e33c81c70a0e41740ef8f0d1dc640bc73b8883116e1eac26c84d520ca06240b1505f85fa40da82ed05d1dc53f4626c84d51fa1417628485072096140c26c8ea9205e1134442888b117221843eb878d062a0b4482e8d95009602e405f90351be94176754902f1112224c42e905d1e12113428485072096221445c87bd0cf2071c81c8df509fe00cc82f817d20db0b14050506b8d121d0c34147bf91261efa834c8b70fa9419e45b87ab02c6419617e9063875640da42dc8b910b541863268682a0bf050410646798a1219e471f505d89aa417233ccee30a0619e481d8d950cf21424283904b0a063c3481c8df50182413617e80baa07f21ec45788ca972703048198011016d19e628485072096140c82690451b2a1424283904b209a140c26a8ea9089a40bc44288891172224c3eb883d10ba0c5418b82d104e602ec05e801100320154029867920ba3c2233cc4ff0cf2149c264903e8cf3141c786868919fe340c28185d10c7a19e430e84f10b32166c34185770d861d1c3978565070e2e4c1d285848cf313fc279864b0c9219e43b387610e5e1b0c2ae85c7012e3e7c128505d8ba6410a82dc8891eba16da82cc0bd0032415e32684f2a0ab0b1412850538d121a0a826c51d060a140c754844d209a22e43eb831505a2414605d80bd209f012c078504d89ae221432d504ba0960adc718504b85660adc772904985fa411e32682aaa08b012c05f80b6a08706742db503d890e13f401a903ca083048c425503f9f923bca81ec60b094940ee02580c7016d40e6010902aa06f193415850358332023a817c4d7205e3b8a819c4ff018240c60da809aa05f0adc32d502d80420232815c4d70a0140a627282f50555409e27284df0c421a343405025836e08fa811c0cd2043)) (q (ReplayFast.packedGroup 6 0x5b433c81630a163bb40e080c50a0613e47ab41c18a163bb46f28cc91dd2422c0e085ef0a1642b477641c18a061a3c52e81c120be0bf40b480baa1170ae40658d87207217a42858eed0d1e140c8658edd098a433a665c77d0f0f22e43c34cc989ee142c77685030d16224e2f1852c91173324665838690bb04e42a7858a8f1f121c01b84a489b30acc82444bd8282019a0b6c67902c6142c286850302da1e3c72584bd02fa136427c80db013600540d181891c8e436470844d9833e36ca25ec2b70a1a142c725850309ae13548458e4720b61c942e8865b1112224c42e85b90a9e13646d984f90979136626b865b111621843c684d90122007c0148f831c6d422e2f290c69e4f0d2c79344d38056135426985570b72126482cc85d1126205a3c7c16d0cf2058c28585030f1e05f482c90812116033c28181df211e0632845c0cf209941660be80cf033e380427c809b0022062405b81df1d093f9600b80b6831b06346fe81911b8506360c681a51d011e3e33c816d02c6142c3c74fb58e4a196a3c7c78f1a331a3c0678abd8bde14d23dec503211d1e3e067850309b2135c26a82b70f1e3c54392905b0cb61744444888b1126218442e878d0b72153c3de8e010122007c0148f831e011ef627c852e8f1f033c28190a88c4f0be41c3416d8cf2058c286850309ae435c0b68e471c421c9415b819d0cb6416c44585d110c21e343de8d191b6505b686b867902c6142c281816d02fa189c0cc819d1e2a42046fe462782fa3acc75b81a5210237420b6c6790c4e19e42f481630a16435c33c90dd0a063ed47f28fb502c6142c86b86792116437422683050a061a3c0b6893f157a417c058864d20b205c4279416da1ae058c28590dd1f6a07040b6816920bd05b63c7816d20bd3ed628181630a16435c33c908b21ba139434790e1089a0c1486f847b06e20dcc1d285891f6a162a870c74706021a0a86fc1c515fd437626c84d71e2a1a44700508b8a063acc75b82b720b6174484584d709b21a446e850d78cf2177486b50db874a43240ac50d98b3a415a1dfc34b087a0efa82cd0d90d0613c482c843708f60dc40f750d9888a07bc1bc8f2720bd435e8638678957b2bfc58a8ac90402417c55e84332125420627c80c52101260e4c18199030606746e04db785fa3c924c1c983034a06446db49839b9e0634729496992d226241858982a0b7135c26a872520b5422e06284f91fc9419e1a583bea0b3279482b4f83890e13d42514d1989f242d25c9c7bf041922762268314910b1944361467982c6141477381630a1a141433c8e448fbb0b147b847a1858a0aba33cc67902c6142c28285030f421f7444281df1e2639f482c81911e1d221628181630a0a19e43d080c11726142c3ee80b70022005c841904d1e22064473f47dd8cf21e840b1850b0a0a140c26c84d709aa1f740e381df1e2639f482c82b71e1e1c9432d906711051f7633c87a10182058c28585050a0602ec17e87dc90f722bc43d47dd8a06030405b80bb05a2014c02a8b9309ae135468b8d191e220adc392865b110a222445c88930fae21742db85d105f20e1c845815504791e8633c81630a0a435c3d081c703be39f415b8dfb031a136426a808f20ce1e123edc64d05591e860b185050f42067c6fd47ab90061f723d0c5030cf240ec0b185051b361e840b185050cf20adc3d58f0f1bf61c9481c47ab8a0a435c15b850309b237ec6888d152072023c38e878d10c2179c3ed831505a202f402a80530d12429a3d0c1630cf2141415b850320761e8426c84d71f051e862828d9b088e141426c8dfb207200842f3808f0e3a0f243c28789116e229c3d587a1113a39f40d5859d0b922b4c11c854f01e604e4088489d89b2135444e50d78a0a43562858f12a163150c361489d81ea059233cc1630cf2227282dd05b0cb52b0604b8ac0a10f2cd404b8a66913b141477347ff913a1aa233cc1630a16143428284d70cf23c3c7898e451d5e1c940ce82b7089a196c44488930ffe419683283e8a0ab042c1064f839e1e1a446fd46798bbe19e23dec4d9011d19e60b1850d0a0a3e0c33c8e4509ae0adc32d888911261ffc44288b90fae1ef42828eaf032a113428183eb069e41540e38315041a0b4483081411b3541562268315062e0b4413980bd00224152834c1af1cf919e626b82b71f06196c44588610f1a058c2828dfb0cf23aba7c1c1630a1a141472290d50e3a058c28284ff1d5e43642268d151a22142c7898503210e071c7c18ef920d242c27c1c5051d5e421c0e384ff21b211342858f13056e140c7c190698b3a39f417e90612166366a7c1c4ff0a0a172c7c181af1b3641a473e50878a0a13fc68a8d110a163c4c28190d71df242c4278859d05fa1a246889086a1af141427f90d90a163c4c34490d6a1b305f40c185cb0b3a39f286bc5050a0641146cd8d110a163c4c7c184f10b3a0bf4843d0870d053e0e27f85050b9617140d7854f1cfa03d47c150698a06411483081c705a23f4418a90690f553e0e01584d3028213147c150d582c60adc28585051e2637ec757844d0cf21e3443086890fb60c5c13984d711161964869c5fb0c7d43462fd82730c7d433e014808d1f82433a313c5e90c4d433e26984990b5a2e5a866c24500ed058e0b18ee2a0ff221445c883c9fc71df43cfc8b90f3d189e27c85031fc5) (q (ReplayFast.packedGroup 6 0x12628c2c0330596026203bc29900ed460e26e87b122fd46062f6858aa2ff03d40c58160a2fb1c641df4131870e04b4098801ca2f73cec05351798f621e5c05351778c4218d28bac6df0ad5412e2fe904aa2e7188425c51719022164c3f5516f894a128c2af86df0c061b0a8b6c051003945ae081801ca2d315ec25d4f358f420aac16883ab1ea63cd40b25167a236126a8b2c0f502c1458e0a9807ea2c300cc8b0515d81b245728b0c2c50131457e21583ad119e1cfa7bdc4fd1ef545761608f70a2b700ec7ad51598ada455e2f68588a2ab15b42c051538ffe21e28a8c51900ae0b4405e514f85a24472467c7fb119d453632d914b89b616da8a4c5570939052e0a58288a28f183c25b5145912a19a28a1c05100f544f679b8593227a05828a0c1a1011d44fe79b859302ca44f600687eaa277164c89cc0f502c944d60179134a26f183c39c8664a26b0a4403b51338042022a888d0a70e524442898c64d225f145c3108680a25b00ec053512b857240b2894c2b92165449e302861d8c3a17e2892c0cd05e6146c05d51118e961d9a87ac03b1ea543a628c80571ff920364068726a1c3146402b80bca1bf1e1c85950b582a61622859c027011941ce04680011ea541ae14c807ca09709043f4502f85b63d0a804c009014d3fc632182db0cd50a6e02b880e85130a2414d83869fd7146402b80b69f8f00ec3c28f3b1ea53f0e24087ea9ecb014424491109e5709044184f1b85ce02f278cc02121e93c5e0258f64918f020c7e148bf810e3f1a45ec17f216522e60418ff08ee300a43b848b78de63c6a457c50521d1229e28290de83e31b340f848a5857a4492451c51b21c122862f490b4913f192c83548998dd63c5a30cc6eb0c31186e375861a8c2b1bac30a46178dd6185a24cc47f0931127623f849c892f11fc24b449b88fe126a1d9c343076515be376856e911f1bb479546f98dce1be237bc6e70ded1cfe374873e8e831ba43a0473b8dd21cea39ec6e90e7912de24084b687630d0c1d8415f810e057a0b2c08702c912be24084ae896b120425a44b3890212ca0b0c08702c102ae04280aa86a70d041a940a7810a029a258c481096121ce20f8f188117020c045408f8106023a048c083012121c6430907290d7146c82548618a0a40ba407c51720111fee40787fa8fa3203c3e847b9901e1ee2419c8af10651f1e45787c6900722bc439477390061dca3d9c8030f651e9640187a48f37200c3cd47ef91721fba007c8b9001d165e435859690a721ac429482d90d620b2120c899048120ae44c882a8fff22fc3ff476d917e1db242bc8bf1179211e45f88708feb22fc3fa47d3918e1f4a3dac8c70f69200643088008edf229c3b74821914e20823f5c8b70fd51dae45b876a906f22dc44746a9914a1aa241ac8a30d5120ce44f86a890632284354459790ae165a2a0c8470a81137641a84dc8fdf20cc26e47ed906e13723f5c83109b90da63f783688fd31fb41b447c78fd60da23e2c7e906d109063e282408f871f1c120476d8f860902007c76d001d1dce3b9800e8edf1dbc007476b8ed6003a7a1c50d010a3d0a7f4c4871fd13e062438fea9e3b0e647c044c18912130225cc48909711d2e377874a8a9b122c2a644a3890e128a081c34d02050d761a4835c8daf1bc478e462b8de218aa14ec6d7053912fe24484be8977122425d45f9891a17e2250c4870941129e24384a6894b121c25245778de615da254c4870951431e28d90c6a177145485d4f23890e3c8a892c0cd05ce077c05d912389d60aaa890c54f0b8d447e06680570a323d4288ec2bd0555446e409877ca2330af412a51178d2e1d9a88ac2510dc23e7a889c29304a918362ce9034895300dc27d85690c1a12a281ac5e1206942062cd9080a22300bc00e503589f640d2887c4df09d2171a886c71d0b910bae1758386912b218444a510b857a094a884c6030c0e1b0a883c2bd05ce0aa415584eb0ca20efc05d50218a364082882c10900cd437606f90dc8153011c04284810efa1e4c40f806700d2029c05484b1023a10b412f90f4a2071c441575101810a1df43c98067014e04e40e38236a1f7013487d446188c20bc419d50ff8c1e18e287ec0d909fe06d4160809ea1d3020c87450ef81a643ba87dc04f070d43e606c84ff206143de321866aa1eb407403383971ee943ce38e858d0b893e2e7c58278a1e33ddc32c50ef89fe06d4876c02d013543ae2a790e6a1c7130c01490e30a4543a601090e88f07200c3c150e9a1c6437a873c56d0272160a872c1ab15a5438e41e87870115437e2638522a1bb054c040c29f00ff01fc0088080a1b3121c27d8563006e128a86bc64d05d20aaa86ac04120393d2e1b486a91e961fa2867c297070d431e02a82ff017142b636c8736a117079c1c350818b321b0a839d0d520e540e615083868fe30da440787f09f9304e42c547ad91721eb27b1c2c520913d5e1d1847a8f7b193c15846798b1618fc7b18634838318fc31e85f50c5505b624384fb00623f220b1c16d02c61434719816d0cf2058c2858503038205f477690811bca3d5c81c87bd1dd2063c73481df209940e60c98e989eaf140c0be908109b2379406580cf1b0e3a6481c818103361c747348ee90b3a13dc726c5e30b9533266648dc71b7606146f14cc9999206040cd8e6699933a5c0c78e4c8383) (ReplayFast.packedGroup 6 0x1872999c83b0a454cc63c38fa5907a148a0a4cfa502914cbe9628ee2a65b00ec0238d36a3cb00a48f2532b8c4218f2994c12f00394c9e0178256a64b1ec43c58090a647420439785650b914c862b29080a63f3f4c4314095812a00bc0754f7d8616097c7be531d8a12148a98dcfe10a454c660158498a62f148c01592d4a47b1b3491e53158fe622ea989c0291f9e1262988c5050a454c3e37886ef0cf94c3601d8068a61713c4157530980b23dca3b8c47f0ee14c1e12382aea60b43ec03e50c58a264312981c54f25fd4c0632185070fd545ee01d917b0f094bfe32c85fb094d4bf615c865aa5f700b406980789ebf3d7c2da52f9a5c6130c97bc83d1026461a3e9c7d30f91173e02384b28b93172427185cea45705fc915523185b648c297ac1810572023a979c4f90a614bc6014927aa5df01e403d826524294bb628a852ea5d741bc44b4b0396060242974c04709613c5e0188f16a2ff164c8bf485f8f66217a82cc49920b216d2973cfdf0a494b96010803b21ea029c80e8067085a046c183825f1e314b8e261926ca5c31e343cc808d0002029a886c029011a1e1c41e8789102a138c24c85270a46153c2e8910d20554b7e27292dd876e0aba96dc02725b3068404552d7808212c296acfe1093148b6014808a8f3b05040bf80f502221e7479d8f3724590a9e00880170b3a06bc2798179054e0282969c3b702f14b463e78830a59f146c83052cd8d921bd2387c11b04020522386c70d0e1e13ca965c21d016207ca964c42f0e794b1e18081e501754b16028880ea587130c29052c1890e13ec27952bf89fe06d42e352bd88fe13243b852bb8c9a447295cc7071fad4ade2199066a56b1b442d98726a567015c28c80b8a5631bf439e52af80a212ec2be80789f4b3e9437b52ad884a114a955c42308a54aa627a9084a54f103c7f352a582d20efa951c42325430e5437b929f9f52114a94ec5ed0b094a6e41f8522a533142429192711ea54a163c48787102a4a1424d5113806e182c8895107914a441a94bd267114d4a5615e84f10b3a166c15582af05ca419a949c4450e954a468a98616a51f1c742e2528d8b8e173c2c6871d25171fac441865a9edf00cc7b7528990f6213c353c6170d4e15ba943c345001d4a16020877d103e019c03484b323f70e5c8fd52478082491a239c68d08e54a0e2ce85c6a50313c42e3527f8dee3ea422844bd804612f293ec02124f7066c0455279a4d6148293bc155029a0e1a93ad17b0ef549ce3b78788a4e31e6c422526f8396029a936c5d30a4149ae3c18844a4d301048f0c02123c1499e410883ea4cb008432c8f330119498e7ef808ca4c3164c3f7525f83f60c5292ecf3b0fa9496e79d924aa4b3005c03e52578bf6407a3f6d1450fd949563889066a4a717ec79152518f0601a2927c4e5055549363c18838a497011c28680a6a49315d425d52478b22163c01284c50962019c08e8499093612c425985550be23d3a922d04508824182921c2db0155490604b82aa9e2f14640288f731e2e12ea90fc02d243d3d6e2878f5aa47f13fc0d7809aa47b0e3c37b523b817e012c0168078a473205c40d87a30f0648d691a8110a23700ac02084c5223548de2e585c70db61c3436152358012019a919c8691069446e25e911b230f00ac8c352318396143c055922f8cd222543cc522d80763f42915c023007612f43be877b0f5a3cec7e85229839644b2913c4fd214548963058256a4470b040505221806a13f490fc0d51edd487601a84fd2437158c251521980ca0d3c90bc27304a1481e0259206a0730a3481c521582ae053c1c35213809601e403d8157029e0a34313838703d202d2175c0b705d602e2908c49113c1483e0b482b0a41b03cc12b834f021d482e17f8301070d48260e383ab02bd189e17a862685d7110417540c9805e012c0648f46a40f03247a852058f0e44ca901c60b1f011aa63fd86a8a403177c2e251e18326478225ac56f096947fe0298055070d47f61dd817aa11707a484551e1a3c2022a8fdc2611f1622628bcc593039645e40b051f98f7e1e5a8fbc05b070d3f460e58fd1014d47d68f18792a3e7011c28681cb030247c60538f3d011547be3218658a3db15b425b91eb8c1e18ea8f4c1411479479e01d8066a3cb471c04551e38f0e3fda8f0c7890efe12f28efc2ab055e09948eec43b0605476e3108638a3b33f048a451d78c4a12fa3d7d0c30f5d47168e28f42a3ab037c0404077805e01da8e9c2e305554746063851b218e3fd481d51cf818e47360258ffd8a363ff28e5c5e1046d408e28d9022a39302348e3cfc1093547163c987870119470e25982d10c1e1a028e0d06f107146ce26291b2a37f17ec24d51bd8b420ef40bc51bb8c3e17e28dcc2930c7d46de159808ca35f11fc8d751b583be02f2892c59f0d8511ce066912505e6431c0f281e31fea0a2c239833aa36712048d751b1830e45928d7c1a10aae231a882c8130efe441424c51ad8a3641128d5c4b70ada16228d4cf3d1e85469e3c98787011d4696371835ca34717b43b451a18bda467e3b4919d8ece1c2c3a5519b8172085c05e5199887e1c5c3a5519790fa1fa28cac0b700a60e1a8adc50f22b5464e88d8498a3230e7c1ae518f8abe159c3614f398b2605920a8c1511e71463640d906f0115462e21d9066a3131e1c04551878aae)))) (q (q (ReplayFast.packedGroup 6 0x4e0e01a9382a54f193c2fc51278dba4a9a324c649224d528e7f08522a9430d74129549780a2525a7f0cfe1093507860f0901aa93f1444449549d886a0c0aa4ac0e12929526e14c807ea933190c3345497805e3d1a9dac2e927693ce61a383431e7149ce1a38345005249cc9164fb39f6619f2a24c02f2891525628890a8a3b300a48ec92daa2434e94890922ca92711fc463549185a20aaaa47c50908fe02141a383450076132401285230ee62112a46c3470682155c08a4fed806a3fb2a45c347068252260a0810ea90f01049a05485a5ee49b2976c505098e4e7a144c4f725d9052e1448079029601ea144c04f009a0544144807ea9070afc1da82e5055152061da82ac9e8f038c7a353a189ee4e82a3fcfc1228151f690a807ca8f70ae4a3cd3fb1fbe50827ddc04b018e3eeaa3bc813112151d628884baa70b035c9c25473805a0b0406a8098a8e305d427480b6a20300ec88050a189164282036c03900d948d63bc88ba9ff3030c81047a58ba6132401285570282065c7fc87830f4a48d2a37c04109794eae9d588a6a8db216c7ed85b509b61962a35d4031e853d86326868d1ec151a6305878ea8cf15e425c4f3f8d263cfa9a8c59d035640d2941c0db26a1486e27d921aa2fb13fc941417182e245f2974c4c525d15196284926ca4a3494440d48cf8d3214d2342c42b0e0e0eb4467873c8cff1a14275867ea8c706840cf8d84a5770ba495d4cc98e061c9a4c1c983199151863718fe6a8bf1b24a2ec3990ded516e1ef8352a8b30e6c9a7545787321be2a19c42b286507d609981f48f4f046c1c987a7255551563f98f8ca8a71fcc3ef527f8d9a49faa28c06304fd513e36386f6a89b1b341a9544b824e07aaa24c29104a9511e3818fd6a88b1bf439f54438a1245ee8bd9132a8831bf421287df287f3f4c39f543d8fc20d4aa1dc6f728731c9ca1bc85711554f7e28793dea5431b1c95054358e66172aa19c7070e7d50c602180450f8d50be14c80e6a85b03d408a51c38a1a470aa15c6e31f3d50a67e987c8a84f1dfc03248f191e20072841c1df034e420c04d801709be02da977c44125dd3cc606b8f309ecf0c5c7b3808ea84b0e9c1c354238156497418a54218336023a967c2fd259d0a560178355052a0942a0fc31307220c52a0ec2c72699506e0dc91f8a83306bc05054178a8615daa0ac2872827189413852d38b3a4b4aa08c7350d85406e2ce81b120354bb62ee92eca81f501c0b0c3870c4e0ed415440f981f2046c0b05373807a4dcaa06c03d00c9502e02b801ca81309643198250a80f0d5414b8250a80b033c976540385a2427aa00d15b05b64ffa999cf3b266522f60c481cb089a050445e53ffa4ba0c4a04fc0db058e027a8fcc03327ed22f645e820d23f244b29fec4f901b6026a9fdc5d30a494fe60628f78a7ef0b3c05053f58082131c25e4f45832e3d129f9c7290d854f4602084c727a14fc62f5852ea7a34f4445351e3a3c620f29f7c64d0d0d4f7e9ef8f52a7db037c8b153eb87760aa29f4c3ab0f414f9e277801ca49f0b0492753e58086073c05353e3847600ec09c81c724eb49d403353e1802209529efc799112a19aa9eec50b273d4f6e0179118a7b3144480953d78a2214ba7f1cfe3021d4f5609c85d104794f4e284803b0a464f469358068a79f131c453926b21a93cc60168f30a79b0b6c7b4cf69011d40962369024a1db13fc0d790ec83bb03f40ee81749e6b0b1479a53cb858e06cc04c53c985860aaa142c28504a14f1e14880df06794f162fd8252a7874b9c96d421b845a086c7f54225817a089405c44778a4611dc29353c18a0e3c029dfc7250c862c0a9dec34308521fc29ddc261277317c430c53b78a0e14929dac3b70559439e3c4877f0f0a2074020850b00ce439c258478f89ea1e3a9d9c8cb0e7d470e0238f3b103a470c7a9524f81860b9c927809d0022448c05c524f85ce493a9d8c44d062d4e4627c80dd1edd4abe01680d70a224abc9c853af8b2606140b053ad805a4e0a9d5d07f0cb14ea601284c909314e9e830924525dd4e960148498a6a7158c9a953a38be2191c8a98fbe912713dc44953a18a221774297539f808212ca9cec2b9011944860be9120a0570ae4815539b89ee22829ccc5e90a694e5e357856aa72b17a434a8768a72717a42c5539189f2035c297538f81ca14d29c6c6bf0d5e4e3427a856aa71b1afc35785f5094a15aa9c5c1010a994e260cd8f5f9ebe023a9c3c123111d1cee37e873aa70b13e487651d780b6475a8fbc05923ed4e0e27e84a2a703009c045937f9fbe4c42941c1af25054df603a83a702b14dee2888576a6f30b1412c5279a4f2019a9bbc8b70b014dd602084c500cd4dce01f87e6a6e30a4c129536f84f24db67d086f6a6d71e1c8db536980ae146425d51738a2e45ca9b3c32d0c7d4d9618e82a8a6c7004412b53618d3218fa9afc5070a454d769338522a6b7072c0af53598a1a4ba29abc03326ab0b1404e535389f612829a8c4ff036a027a9a7c6cb0ded4d3627f81b901414c9607a8027264a059299ac34b06924cd29a5c72f0ed14d260db8418a68f3c9c3415345a2ce019a9a1c12703e90496094812500394d06264802500cd4cfe014808ca67b14247a9479180761e447a9533b8d1218fa99cc2f705f60e1a99bc1b70e66172299ac1b708e21ccc20b461d8c06) (q (ReplayFast.packedGroup 6 0x1dfc16187a50282521c6098df31b96177c8014f4da37e2ff40b380f129f64accaa3883d107e21143fe88130efe1f047a6954901693d367a69549807212f27a6c1c7256602e427582ab05620acc16183ab28de3d346f05547914e4d7c6fb51bf82ce34f26e5c29706aa501c129801f237d2ff60b380f129f62ff469782fd1b9555163ff88791131372e0128bff17f6146c330847f256602e46e58011114e14149e8883d107609cc13a8fdb102620749d4849b273e4b5c36a85fb0bfa226429c825510f24e8c15987ff0cb61c043f7868911ed2ff617e8bfca08b522ca6583530fbe1ddc9b988c30d421c9a5fec16701e2146ca7d92b30172414401c9049206e0acc16181630a4620fc3bf84bd108a1f0441e88130ffa0eac0e38f4d1a651ade41f877f0979059e5fe95450d6e0e1401680bf00960b148b0809d09be1384822801d02ce040aaa2cc2717f94fbe28d86ef0de20bf49f74bfda0c22ff46fd506b805e41aa5fed50f17f954c62c99300a477071c85f5061a476418402580bf005a055c0a782f92a61418683084eb2131550e1ec81f0aa630bd41c382c52a61550607e801caa7f3e8413e553d8692095aa9dc5051d9954d62e98ed4aa63403404e53199f421be282ac04b1b6d3d36226905497fb54d47a68bfd053200bc02582f505f251f27a6d53517fe2fec14c95310a0a53ec23f94c1005620f4421883b1026225440e93190936154c2ac85fb0bfa54ec6e9863b0c86183c024c4b3095e1994003804926021c147a6553b853200bc025807d17fa3c94a8192152a7310f481b55378fce1f2413e5535aa621414a60883b103a20f4409879f053200bc02594fb00fa04e4a9a85050056521498c849b0a9e17ec31d82570c1e0d3c25984af001215b42c0810f032a177c6f155358a0a530441e88130056126c2fd8fccaa67049c1c35055a632065482a83e4913b0adc44e5531aa4e37d20b7c12d02dd54be1619048aa5b00ac24d552b8c8643c2a94c13303dd45460e39150aa4f1224a7a93a6aa3754348708437088a1d92a86c443086a1d92a7dd4fb2a1a53b45eccbd917c213146794bd98992130c5ec54ed8a3253b2a86d4fb2a1a543c60d550d8de61bc402584bf0986543c60b4fb5856e3ed28b2c17f22c953eea7d950d1832543c5ee84c519e2122402b80331729543626484c317d65434a878c12aa1b012c2448b95005a308aa7dd4fb2a1a546ca90528b8c864a2aa92d0cf29e1548e83b8ee6aa433c142628d9aaa3f13fc0d790a2aa0f541c2ef87290e5e3edc8be5517a116188ca8b541989fe5062a8dd50f2a3554761618ee6aa3754346fd5519851a188c31e5517a11602c41385515810e164c9fd9513a60220ea867c287219d544607e817aaa1b130c26494fb1b2a5434a87c299216d543626194fb1be9542e1db950985860aa2a81c62304e153eea8194fb1bf545ae019916aa9f7146402b930b9ee6187c25d85750ae653ea96fd509062d41de16383b7035a4b7c9859077014154267ed87d6aa0f13fc0d795058bbe4c82a81c4c9274e34f4a828d7ca9f7015c24482c5006653ec00e8627052e095430486c302061944a81550589920a6c02b851909763dcc6d185070c1e15d432182c5006653ec16886270cd20a5c448825504a23f6c2fd83550cb20adc6c354fb80ae1224162803329f60072a81c2c500661e8414b83bd04aa540630486c2a9ff10f40f754fd853638029d3c0570a3212ec2b98575274e3dcc312802f05323d9403e810302ae422c3139050a9f74384154816f887a05bc0f753a7809602fc01693a6a9f320dc3ea54f7a642171c39a9080a643172c99085c88423066410854f5809600bc5ca433985de02ec21b83389ca7061c0c981a11ca553ce127801ca9e3004c12a54ef86920962801c3872962400a175c05505d553b637886f300ae1302a75c1df02ed53a60d0819f1d2d539e74d81a51d6953960488fc10931538e06682ef03ca02d2a70c5931ac142fe8c390bf22fd537e2838f14a9bb141c2828d96a9b735bca3fd47f230d53660149263a4c6148aa6bd1871d4d535628385051d55534e37884c0a9a3142c96b54cf827209cc03554cd869e532e0a084bd0012043aa5ac28f2969532628385051e15531e2c98e7ca98b16dc2dd84d509221482a61c34d069605e2a60c4c30a453f96261931095a706ac0ef8fe515a552fe2f59404a97b17a429651258dc23f9a2d0c5a1224952ee0c3808aa3170abc8c582aaa9734b9c04554b7802a0942a5ac35504a552ce273801ca32b3fd48ca54b18de604cc1c354af882a05a420d54ad8de218daa55c19323c952a641b883a9fc300a42618fe126213f7e7ef93fa8297037c0a553bf85764efa7bec3911ef93f460bf8fd0a2f306148bc513f810e44fa89ec087227941ce28490728f4f07fc3d342a789fe0a9a971c50525c54c960c39324a5471b1c951469181061a42a46c02b2919522e011948aa5d31434974545b8d9e516aa53c6c90ded1e76011879ca20f033488352cb88824b2a120c34504811f0e1a287c28edb0d143b64541890615028a4c02b229107c61a081f0a89b0e3ca264285805e0a12841c0c12105529621294448b9f14342e752dd85864b7230ec64f0c394cde2f39336a2270af488952b988564ae2963c51b258d44ee0c5913aa1e343c424d541b89fe506aa15c4012855) (ReplayFast.packedGroup 6 0x134c91d82a103ee028c685802b01f1342e06093cb1dce40cc7888ed11a1a342c32182b720c20b146cc809d004a137c87880bb016e17ec17c8053219e552a826c14509a6030491d851b209948ee0a284d30542077c91d8e5d0066077c06090331cf655d47bbce7f27963ddaabac1df18ca31a40f181e50182146c863927705fa19349e585ed08ca08fc158889f254948ee2698033028a134c150923b2ae955de68a8d111fe955d68198f0ea7d34fa489d5573a5ba0edcab8c1a909e205da7bbcee70f03190c8c38f771f69134e6fd82a1828a11fc15084d30992130c3c09571005a35f2ab8c0c121063eec8198d551aee35ec04380570a320a6c9598f7329c235fcab482d10c1e559e32187ec8f0300cc3c0485faade217c8bf47818f021324060847f21063eec81995692acd1e0626484c30f01134e0a284d3054155b628385051d9d134e019908309a63d8c23f95711dae55b47305571a0663b52269c0331ec603049e590832ae255cc9af85231dda3a14392819109a555ce97b957181824f2c8198ee9058a0adc53e54718022004c06081df034e51c2ab7c5930aae062c2da556daa6255ae4089186aad3141c6d1478181821e0417e92b31b29559e9e58d871b4635846cf82b7010e4c2e2c9930aaac316b424c555d856e1c9432f54fb80223ff28e6c02d1f751e0606091cc854305143c084c909860a82a54c1e30f7340e40a8807e854337d402b85191ee634f406381532076189403f82a10f714d76a5490f699474d7496b4781aaba1e04651529d82724a72651c523107a204c8c38dfc984b0104a7d47818f0205146128057194614146fa4ca38072015c651508da11a3eca651cdf50a4620fc3bf9341027220f440993a90a9e20ec40e85e1194553ee01294fa984b3094aaec5071c02141414d8df499474b5c2b68584984b148c41e88132752557470086431946154c6124ca39846309c2918843112a0b4417c82f50cd249dc3078ca31bea400628c8f729947148c41e88132752153c41d881d25ae15b46514c258c860094291883d1026126c2fe93a90daa153c41f877f1fb620ec2f08c25017a137c27484eb0b8a40041554c25984230942a7881d08fe077c6e18087260216543ff884d2ac237d49599565843a162aab0d2d7290e0474447555d804a148c41e881309364ea441f877f10762074330829b1bea0104a7dd3d125ae12cca43811d2ab91e063c08d3c8837106c1518416a6f31b841ae4bfda8c20d7436e85c890db1ccc3b447b9984e308c7fa478182ce05120edd2c7218e054403b4167818e012c0a98076828b53ec0b3814517fa076c769453989363ddc32e41db9d5e366c3dc81db1dce00cc22680250282065429c877d0f021e7c40987bf0932126c109854f0bf617448be8e7d01ea4de408745399a22345425e8039008214e478247b9a836076e91c8f0e81f3461c40b8f5d0f46204479b8557031603d42c990bf227604442da80f90852076c2ec87b910d9551eaa7849aa6f30d3c9bc53e98c824fa2a6bc6430a161faa7a7c6430a161fba2aac5550aa23d3a91cc0250282461c2ab81972471534615b930b8e4a4a2a5fecdfb028b059ca7d8bfd028a3d8c98594cd8a0e3b5a985c1451d1e05146be852326161e9476a530b828a35f4012883d107e1e7c409877f093617eca664f8ba5ee148a2cbc5971069051e44c8261028e3e2a7f1c83d10264ea441d854f107e1dfc40e94d1290e3d362b6813919450516aa38fe3028a015c0198489172a53b429cc519261505160a288a726be3d8c7554145907a204c0a294d7004a3d320a2c025107a204c24d85fd0bfe17ec9d4883f0efe210c7fd8fdb2836058c7b185390c8655846468c8b1d2a0adc32d954b0e4209cc0358069062e0c4c2a98145027a00fc2108f4aaac3009441e88131e9b126c2fd95609947177c2c24539804a20f4409849b0bfa17fc9d4883b103a3f6c6538ca31d563a6c7a693d125ae4e7c15b865b0a7222643909152aac70e040ac554d8bf65532aaec88f11362262800c2b320013f8eaa38f631fc655749af8ff31e29557e2729098a7630adc9d84fe39ec6551ca0d955f26be148c26b81630282015c244941b09fe00947f185fb21e20adc7764fe380660b14aa590a304b20074139817d069e03cc7f1806aa99b13fc162814100d609cc01980a104a605f4a665561aa9a4f427a6c0411e99557eaa3955d804a20f4409849b0bf620fc3bf955b8282553403555598e5e1712aa3d5471ae154c60439530aaaf0eac1f455479ec6551caaad35f1b45554e15b87252aa3190c32d5547907a551c40991871b3d551e0159546aa9f17ecaa55547907a204c24d85fb10863fecaa382b727625536139954b80660b1412a55498c824262aa3d41b1b0d453615b8725033a45329d1c5fb092d46fe082876a97fb059ca7d8bfd29da2edc6008c172007229c02086b697fb2ff46ed4f4d8a0a009441e883b107e204c40e877f2752126c9cf92d700d21b54130853927452ff66e88bfd29f646fc7008f4d0a32551a7a6d4fb237e3d345fe82d11c024d7c41f877f108655242838643112a19a43078f732005551e9af883f0efe0504a438df4a00753ec8df8bfd1e9a0b44700935f10863fec44e883f0efe400ca378de0a007059c07880b729f62ff48df8f4d05f20bd4700935f107a204c9d4854f107e))) (q (ReplayFast.packedGroup 6 0xb4418a84472002183c33387390bda1d92795d0e103be3cac73e519d8cca43c639c87649e57122402b90e103be078c28c84bb0ae6040c00e90010c4a4acc111821d1e6e061c07a8f2b2aee091412583a8a08b01b48228f12a1d317b43b35045853612d211cc471035208e2795d0e124120aa2684c465233a429a13ec4b50a32015c13e806d01f2022407892b305a234246cd8eaf00524e743c68fef057247bc2ff8ffb283e0c5432192fd0f12430c3bf8895113a112c0a081931e5612447b981170c1e0d4ca2086669e57064c01491e128fe4112684c06d1e2603e413e84b5011203c487444b580da3c1407c82b91a1213143b885fd0bfe00a49ce87890efe435413a93130f0a11fc25a939d0f121dfc0208785103a1e347f780830c86535c97e93dd0a761c043759051068a3caa25ac0f9098a4c4c014804100ce2074041847f20a2154c09e82410eda214443c86170969435626290d4a0a346fc0334d0984fa01b46cd427d82ce342413e806d1d5d19ae246801c8c2715dc2c3427d81f201b4335861320aa04e4014939d0f12430c3c68fef0572012c02f8089005e0a647898f0523de09f40c985fb05a24834a5990508cd703e4014939d0f161efc3c490c30f1a3fbc15c804b00da071c309813903260834335844d1dce3c4c8f78299005e04e42fd920d04ae095400e834f081624cc24881168cd704e40e3820f041a17442238d151a221a243b395190e8e4852309c04b20d509f6014939d0f1a22547fd8fef0572190c285866b25fa507c18a866906265294309942904f940ee2ce817a827707fc18a406d80da132409d8d7d0276012c8fd851929da12ec2ba9235018e054c81d90f100fd48d609d91fb29da32ec9d351fb80da130c09d8ecc9a0b1be4462873c827703e403684c90052020c23f813b03ee059c68280570a323dcc30782b9273a1e343c287871fde225441e829b2ad214946d1864326023ae432d86650e020b642d38ebd8e7e4c7c2eb4d0580da1324261813b02ce365209dc0f900da13240148089273a1e3444a813b01e2341402b85191ee64acc14d860f05a2368c75cc5072931341609d806d0b2f130c2648d948277342407c806d09863aa4014939d0f0e20f43c68fef0f0a0ae426184c9010611fc6808cfd0b2e218409d8f0c8b2f340c67f804b20d60a64344933b2a3217ec90a86590c82228a09dc64325fa4c048f793b727f61b3c24885fd0c864e743c68fef25fa1c043c490c31ff60ae40c982250222082c0a1813b062a0c5c16c82d52a6d089607b80f50b2d058e2c594cf0c7d01b607c806d1d7a533407c806d02c6341475e91fb1d72148c41e8843102622549d2854f0a32015c76b90010c1e526416890e125660894ab24eb9857655b4291883d107e1e1c409877f22664e9491a8eb9258e061c72d51fba99a536275ec4d91d792a1e4578fe126222a1c41f930b27493af6a6c829b2a753416682806d1af92a8e23285ed27952a1e408881b103a1e0c97690d523f6521a0b1c0f91a0a01b404480f102c6533407c8d0500da02240788163250a00a429194d9107a210c15d87871026225404593a50936194c32a810d25660b44a76851900ae4004307861f09762a8c54386690ae60d2480a8ebca50b00a4942956d0a4620f441f878710261dfc04593a5246a3fdc7445285810653746b28d770326438a0b1d0e909b219840148163011940ae282928482c700a4a9d8d7d250a3b32036c0f900524e743c3883d0a4e0ae49898523205616b438e85d10a061354988935f0f1a3fec2a7806d27e6058c02b8f150b9229f40d5919b1dda3a14168932507920c520b1c16314fa3c2a9f9c29b0e3a17440b18f0914fb06dc2e4406d81f200a49ce8787107a149c15c93130a4640ac2d6871d0ba24c449af878d1ff6153c682808901e24fcc03692b305a23adc44e8eed058629f2036c50309aa53740b194d51e1617240d88e7923c201b445f53f380524e743c3883d0a4e0ae49898523205616b4988854f21d21c742e881631e121724344900f080a29fa9e5c7690ece1c2c3a59293088643829bfc65105554dae291883d10264e940148787011620fc985c77f24694b1e0ef9572a4770e741c352358212521a878c1e5197640e2682c1671a0a3426a7695269a0b03e46828d0921e23a2476791cd8a0e45ae8f18522a1e300bc14c9018a1070a6431f4d0989b234243b850618bf61dc2684c5fb2051341607c802905724e743b893130f0e17ec2ff85fd0a9e20f49af93110a46149c26a902b02c6174438e85ad078240a46828d09299217240d88e790aa64c946648703246940a614c933aa03300a47f093110bf620f49b582549e830d2c81b44d3805e3d02150d37f011903e615080f91da505162a7918081f305142698e7b054239f480c814501f2134c1508033239a41846cd84c508fe03049e58ee7056e021c73d82c5013a40a426f84e109ca0aac3d0918b05f20d2c35a86bb232a0dc48b580571e063c1c438930aa0c300cc819504d80664f2a3d7c7af022940660a284d3018253ec0a284d30182431c963851b1cf6123c81993ef05fa3ff49e580bb2566014c81b834b077e49dc35d86ad0aee15ac2c34f77a7e615aa73dd471210503e6269803301f2051426980c10542420c8198e5d1cf641347bb40f989a600cc07c4d0b8bda406207cd04d028a) (q (ReplayFast.packedGroup 6 0x18da2d5c5270b55372e17390e08b572f1c7574527ab06149c6e592bb0b5653748b545ab978e4aec2d54dcb8a4e372c7b08ff70f0e20f4aaa4dcbab06149c7b08bc70b5735cc2838bc700523cac29182bb107a359c3c382e72a16022c0c38d528a4f149c6e585aa95c317ec57045ab8b5600a4293808d060a3cac8158bc725763aaa02ac0552a0516ae29385ab1b974af42fd8dca9d2f1a5c31f4dcb852600a4046878921861dfc570c19329960d3c8854a878326532a2d5d5830a4e00a47958bc705ce438495d82bd223a0aa4a5a8651254a3a6c0cf8ae08a4f560c18282b30576149c2d582e7239a2a1c824911d1dca13ac154950b075639e47fb819323c203d43c280391e6e549c05e45ab85260aec15982e70b562f1c18290491d363aaca85902b1cae061c89945ab978e00a423f951326be163441e8787102644cc24d849902fa17ec2a785ab04a6441474a93dd1d4d149eac18e972576473415d8eed05ce438402b8293282653b41598029223a55e427284f10552520c1a58ff70f121e1c40a883d093612646e585fb0a9e52c412994f10a4e148c7f9854d07ee174491b94de9d2f560c02b94ed05260aec1598bc705ce504c8708e97296a412474d54b5a1c2071c14d950b0552395c1d580f5030e057c7e291329d2f0a4c5e3802908fe544c9af858d107a1e1c4099133093612640be85fb0a9e16ac12994b51d2e447427285cd1f5e1a5c19a54b584a60d240be94b521164f747295105808200a49af88af107a441441f558d88de0cd20fcc509107a20ec41f87871e761dfc899912d03f2479a8fac50d008e47d47a9558381122f1c0748697153d2f1e5e3958d0d2e17b4ac184790ece1da438580cd23324a4c05d84eb056156461a582b0ab1f0a4c34b833cab1b0b9c5e3531f8e3a4c7aac5c2c929694dbe1cc936eab133ae444a884326bd561e1738336ab0b0b9c88e558385e64fbc7a08472ab030dec315557f819a441c23682e706653f068a08fc1229155f61648334a1af0afc86b4d4b9ec2352aabdc8170f46045a26ec4dd1eba16e2abcc6052aed443e396873521021b0c2ae8573221e153400b84baaaef187c95353db85224f6aabac5e102a6037c8125171a2e2461a141c28305c60ccaab6c5e509ee172aab2c19f1dcd49d601d9274aa6f1bbc33f4e0d830e3832a93c1c702bd544e04194adaa264d7aa3fc2d10c1e3ae2a14c77d0f264b929eec2ab055213941fc85cc94fb178453e53c7857e0cca9aec2bd055d4d2e34c8abca393126c8a9c5fb223144462fd91c89f931bbc3b34f198a1e00ec3c287891e761dfc0538f531e32019a788c23f024e08ea6c4c5fb23b12f2e34b85170c423624984952705152f1e5e58bc69c77067c0484d898d2e4caa5e5c5e70d2e11e414992bb17960acca598334987f49dc8ab4bcb85261a5c014808d0f1a3fbc3b4863f0e3a17ec32f4bc78d2e11e49ae8bc705661a5c23c82931e212f1e5e38293187e1a5c95d942901ca2f2c6cc90d323b12f2e014808d0f0e20f43c68fef0d2e11e42618bcb0c864edc32d85d117e31c743b44bcb97de2fc47e48d96978f0a4c61f869708f238ec9ee911105660aec9e3833d066a039416892bb17962f1c7734bcb8bce21b25e3c5090052020c23f8bcb178e36243218523253220f44218045008e204c3f788950932126c29d8eb921ee17fc2fe86190e0a454a96ad2d50a4544469ee92bb0bce1a5c23c934b05261dc498985fb0a9e52b499b82bd066a094c17282e306920d741b89110a7bb38ec1498c3f0d2e11e49ee82b3278e0cf419a80e505a246bc6cc8be517ce4a640238fc91b254f7671d8293187e1a5c23c93dd0d2e11e49ae94e528fe3662a72c0292993142493153dd81ca4f729dfc1a5277d4d7615e93c69c7730fc86e8d4e987f30fc34b8479052638ec1598f11866a4aec2f694b29c7711e4816878d0f0a3fbc79d85ed29c930fe78884c5099253242f78c3d187e38ec7e4c69708f217b43b487670e160a4c31f863d0bea182431286c30e6e15cc1649157066a110c93b414582720512788d2bb052653242f7869708f24d747e482b32a6e0cd416885ed0ece1ce4ab291af1e21559601d864327bd3f269ae803b005240b498987890a9e1dfc03385ed1f914d7614994c90bde1a5c23c953b05660cd416895650bda1d9c39c935d235e3922ab2d1af1c8554ee34b91b90ee154de15980292a6e0b4419a827327a554de01d9298a6bb4d7c283935caa4f0bc43a3867ea9cb1a5c14987690c7e1c742fd865d09ae1904a67d14f21e946e62fd91b89e33046c21682dd1e3140ae014902aa9934aec149869708f25324a66c2bd0669532634b85e708f252ce3b3876928e31c2c221874a9ec3145c3108f60a8531a5c23c9428a8831e1c40991208bdf1a5c2f7938ea8530a4c9ee53f389ce138429953dd857a0cf29e5c6090c0a1b0a7dbc5651f6d4e9e27b85e321894e9602b84baa63f00a42e285cb0a9e05f4a72530b8d2a4e62942c6e90dd6199291ac59d0362172a904c6950c7d058e34a85e902c547ee02580cb09a546fea768cfa910b0ac43de8884a08b0a647e64f2b8a0e498a25ad3bb294a199a1f2c34f07c909f627292dc83b7012c06381da81f309cc1a7825280db01b476980f900524e743c688951ff63fbc3c282b904fa12d402b806d208a190c97e871d1e56) (ReplayFast.packedGroup 6 0x36245d84bb587f20324262816287f3012406483f92226362a5d8c2931d2d0fe61fc8193028201247fb878921862ec43058ef89763008477c8293006e129c2a7901f022d0fe602491131d3901261fc958f1fc600ac0648bb517620a4c261935f107a210c41d8813112a126424d85590aa617ec2fe80490c1e3b92024c81d0c86142c24080489fc7563c7f180410986562a7f1d58f2b3e130c7f1935eab3f0fe4acf958e87f30fe4ac7d5a52b1e03248898d34ab1f569c26391132b1d569ead295a6a51f420494755a7a2263722ad2d5a52b26569aad4c5d32785569e28580c91fee1e1c41e81930526444c32193b70d2e4fec2e8863f1b1a21b42fd8d81057622e2ad2c0c92b4a444c6b455a5a22600842638f2b057622bc749818705ce542c72755a38c1618faad0c69710d918de30782730c6d567e261850b1b9e461c40a883f29ba14821fcc4c301920fe2acec0211e55566e26380412b1556661738a87857e2a1aacbc5630bbe1a5c2c58581025605641b683a5233d565680a8768ab27131c934558f808249a46f4958b897a49ac9af51378ec244dc31a5587898a49a2ac1c69721a555fe1cc8278aaab068ca9dc7250b75549e15e957ea057009c8154fbb80623eeaa89c48700622e52a81d07f23dd2fe6275911c97ef2fe45fb8386a9e300bc87f54df902a1272a6ec5d31ba1536e2bf807ea96b141c7004e67830e399a9e3c2e7278d52ae0de8a4ea8eb049c0f754118e6648d2396c72d282150b615f82aaa7d74b9c04641c382f6070a6abc19f030e355a9eec03b09794456148802f222a4f6a9eac55d0a994f168928250a5a70b949f55009839640249d750bfa30e205c7ae87a30aae42fc07a956f038e4f5408852d180a251d2961c5dd01c614d295ec34f285949ce28292c2a47704040bc50b98d32527a39ac59d036e0edc9a481790e5a1cd408090b9055d481e288852ca3cb394402781c0a39313c42e651b98a0e392a8a2d1eb0b9d448e1548651256d0cee987833aa21717ec90451058a1a3b8a830c1cb275d081e0fe820724e9206679d90f48b57451440c433d87f20a7c01785ab01c61a647a38e51009e013419e82b320c24d8219ed0ff08ea0cf22d5c3f9005e0a7c2d580292216559477382bb220944862e7935924963d0c1318fbf11364e1a885d53b057616ac1fc8bc725764f6c2fd80290936205441f935f23ca064c74d510581221e2440a91c886770e1c176833b1c0710e434142ed85da380a2d5c3f90b5644127dec2c91f79441683093daa1ff0d241284fbd88de563a2d5c3f90b560acc90382e722453e5634d939888b70b9422d83329ca31bc431e45ab87f216ac0718699153d16ae72885aa90db11bc4364e578a9e1532728c3f922164f6a2d5c5ab07f22f1c01492bb27b617ec24d91e510223cec7ca8eb1235e061c2878ead1ca2542c72b901a9f2b00a41fc93db0bf6126c40a883f2639395e0e382d1015516ae15983f9178e4f6c8d785fb1c3e16ac8f24e0385e20e1a6cbc787107a4c726b5c68d05d20cda6a9cf430a4f0b447f943f98a4e39341fc48c783624b4a1fcc8c70a4e1a6401483f901221e2440a91b909350fe60b18bc707f2064ca6d43f983260af40b18527178e0fe40cf8d66918f354c46382b30a4e1a6414983350576058c5e38089055235ac8f285fb0caa094c1f68faf038a2c926b5c1931ace35bca858fbc918f2f1c293816305660aec6b584f70d320a4c19a847f223a13c40c991e5118e17ec2a782531f5e3e526b5c69905260cd46b382a907f20fb49e291e49aa7354c6b581930526149c34c82bb0566058c8f285fb0caa094c8d78e031b0935ae14985270d324aec16881630052064c04591e50f1a1e1444a8f3b1ad635447a1949f1b2d35ae2fd88930a0643fca4c4d5385a2058c5e38d4305c60b945e38163257635cc287864305260acc15d8d6717822f0c2938029235e35bc1fc808b23ca1e343c285fb112a3cecac593e10cd23d0c1c3860f1ad615d425f43f997822f0c0be81871aa60fe496e859d076e1824302865102f204043614e4d81a24c2a653c28b066d32062c685ca98ff14447b94a87876e0aa21f9c3492475058e29383f3005202343c4877f2626153c3b885fb02c50fce1f9852687f313dc2ce829304a653c40bc83f91c990fce14983f3056600a463f808b23ca1e242fd877f21862a1a63fc19307e514c634c85308ca700ec8f043f385660fcc06886990526561a1f9cbc705760c1401492bb220a194c1f98e9b18fe3204a74850f1e3213dc94a942910261774890465380761a645e383050052020c23f9273011647943c386531cae329ca1491af0a06224c75a4e578f1a225478c850f25090fce95d82930d322f1c1f991af030e3ad472b92dd09d6224a1f9c17d05662f1c95e82d12a160cd488e82a91ca6139427883f31c994af6287802921ea1e443c98813239b042424c516ba5a209e2882c2930d320aec1598bc71c2e46bc70f85ab23ca17ec32a82531c072c142078b9a8b57520c6178c3102fa061c701950b076e16741718179002603f4a03838681f3050403580f92995149e29385ab1b3540ae0c9809095c30a4c81545ab8b5644141498029011a1e24861877f15c21dc2543c253069e2a1a882c2932b06149c882510b8bf652aa882c2bb1dce0acc815c2e71fe71a5cac64ee58d2e))))) (q (q (q (ReplayFast.packedGroup 6 0x292e0e38a4b27f63472579c2b315c1292e1a5834d20751eee15e82a88c2733fc1a68f64897b308c25e82cb15c112f661184bd0a120d3430987bb0072011c01d8bd5091200cc00e47bb9e760d2c1a680a71ea6071c168907d02f5184e3098c2314961eec25e8f3b0a120d2c5dd803b1ea60b440df82cd05511eee6c98c6d17761eec3d28c588f7731b435e86b306960d247bd8fed059a0ca439b8c550e4a067457d8af307862c0225eca4b1846184c284877b1076216462f84bd1b264fec63644bd8f762f9401d84bd099240f467047bb98e6174c0be837506f20d2c1a681ad17924e0c2a785b50b1a1eea5e4cce70ba61e942ab81631791317e41d88111496308c309802d159a317c6c981ad244233dc42c850919ce174c97c855702c6331a67bc34919ee338401584c3093617ec14f825698bf00b456680d518da317c9718c591b973dc47bd82cd037d292e6118613158e31ca420c4ff243d1eee0f9817a8c2714240e58f03108230740c285931fbe2ecc6e585d30d820de43dd883b10b2083c9db85b5027230a42a792c50c2521061ba837902b607ac0e5850901ea292c9d787b110824fea525c1cb0a12292c79d922924962f9467b901f805a2b32525c17f0396056c3bd901f17ca035452581bf059a2b8280fc03b02821e749a0854f270633827f1c50927f53f7e28481cb225a3c6e79d883b27f53c0e61184ff1ede0d2c165803326ca43fa6f8c83b276d372e79d8f372011364e1ba837906960d340b9c1f302e5360e92d878499e70af45704ae586924892570c29129e12b7e64e8cbb15ca2b7c28e829b01f2349256fccf315be131c67f4adf8a3a2b7c5704cf399fe33cc0648bea99e749a461147a98f522f3c2638cd88f5313243d44c1b841a1ea419e4ae5a49e32ea56fc34b15bd2b860648bef00922f5256fc2f3206d2b361a6848922d92b1e0d7886c958b012ca894abf8da6332248dc15b0379246607a917890db1674a61484980de00722adc097038914ee0c08e7485df3ccc8f74007800e002c980420d89920cf20b1c19d2a7503e60b1804901f20bbc1068df4871b3f7c93e420d8192141c33095a92b2e3c220b1c16305de03e40648d3d0a0e198406495a92b2e367a0b1c0f905de08340a080570a3253b406493a51ee6183c29d93b70ab6210c0cb817f112a3ae4168816321c107a62fd865682c714649d2813300ae3dcca7680c902c630746e081e905160e3229dc1630a75156e9db8843108a1f0444a820f22a23ae229dc5d31bf9058e2ba848f0b46058c9a985630ba215f4316862f158a4edc563891912362afc41d86cb26020e6437b853b115621242ad41638c3e15cc0b142ef81920bbc6cd482b905620c2177c2ef1bf5154e37086c2871b1a5cad14359838e372a177c2ef00923c12177cff70f161efc0c98023028203e402b851906b214649d285730aea015c7b9861f29da198406485d102c63c3c9df8ee708de1a5c1774163890e13ec9a985630c0e058a177d19f0ece0bbc22290e085c30db48cf41638b1605641b590810d861c342e240f985c2012407c85070c8603240b18d371fee064cad487871b2620f429285d10d2e21b46c182bb11720e262fd8bb082c7058c0648d3c82c7015c28c94ed0a0e190c0648ff70f1a1e1c9d28f73112a20f430786250a4a3ae433285d105a21ce4870813317d611d488b40f985c2141c3218049071a03e46f38ff7032656a43c687871de23fbc44a883d0a4a174434b886d1db20aec45c865b0bf61c7489b40f98a0e190c064830508fe132401281630a46305441e883f0282204c3bf80672752126c00385590aa617ec2fe87ef01f206540bf8de12b3236fa07cc5070a4620fc3bf883d0f3e3f6c1c480f90e020accaa8438d871a08346f643bf832e37aa106c14100ae146428386431fee064c3c6878b0f0e22543df883d0a4a17447b9860f1d721994168873921c2071c1068447222d0e3601284c90a0e148c41e8813107e1dfc0a0806b04e6560c24d4389897a00fc0a0806b2996522c1c64359841e071c78d42e185c20b2457042e187123b9c149804905c237c47778f030576560c7e042e185c20a4c34b82e7223a0af4891833485c3015ca768ee705260b8415982bb18320b9cabc902b21c2504c845825306b21b0a170cee7032a1984149830505ce0af481582e105510e261498ee700920e2415982bb183630646f8851900ae55e4173911d252a02f4a0982a90ca20efc84582530d861f4e2b98fe286b314642b993a484a70d64304825287130a4c773819500921984064830505ce447415e82a90ca233cc87083bf05c30d2c05194ed00ae4384a0992a5211646641c48acd15be2b9412f842f05c21f4c13c4cf38cc237c47778cf3203d4d16aa88fef1086229a8b5d5311075451e261833c9bd3451c31e45a98b5255425dac29321fd0fe62a793828093493c02480c907f234e401180411b9a05048898de9098a2ed42fd9344a0570b9c1de82a89fc704049ea4bb5857a2ed25f0c71d0ec12ed65f08bb497fb0e845fe4be18526094c33082e70552466434b85df0ec23ebc19a438d871a45aa5dac04907f2032469c8dcd1bf2444c88d8de887f30124255866101920a4c1fc8bb517c235b47f1901f976217ec01486970bbe0704436838106de3b9c0ac82bb0b1640ac2a794df0f113f8e0648d991dcb) (ReplayFast.packedGroup 6 0x3cec2f494951dda1a2c27284df19a6333c06592c52a3238cc7719105008e46ae7a182d1206e1a04341843f0c1e48548d554958d2a416427c8de509ea3b74014930b0c860ae4294939d0a021e3438e8fef1ff647bc2fd90058ed248242239004a0b306ac7748ebb0bde3a647ca80dd01a2038c6f28e331b0e49f43c28f3b20b2139427a852b1dba0cf42628ee3292a3bb428794cea92b1884897831d0c794fc628988a0a0b33aec8478f9501ba37940718d87067a13147718ffd8a222282306c4f527e106ae3068e991ffa361c8778de52b2e06aca788eba8357183474c8ffd1b0e43bc6f28027292a3b8c07085e5035639a427b90a9280a144c7198eed205e41643c955979ffa05b46c34ffd8c1a3a647fe80e51d76033c71981ab1cd2008c06d8de520b21e4c8ad8eed2b1f17949a5c4f721893ff67fe908fa8d23b727fec60d1d3240c4776958f1c6606ac7348ffd1bca061c91687851e76456c9a58ebaa063144c8474ffd8c1a3a6427b8033206105c67fe864d05fa006427980bb02e240daac7c60d1d32551627b85e5280945f628792428c1b06ac7348ad31c66072c0fb81ed02fe45f46f281bb124a009c2ee81ab1cd2072c0bf84f7117e47cc2c68ee30b961444a4f860d09e545f60d58e69243a3b749cd85111dc645f4a14cd872587035c985517d898a48aa5c9cb930f2d2b4e28a939a835706ac86c8edc83571774ac58ee303563a6427b942922fa3794ac38d872586224c29780e31d762b4c3458eeca5871774a14958b1dc606ac74c917d1bca561c6c385150a2638cc77692c31fed50a6ac58ee303563a642a7939b0a2a144c7198eed285237940c99587245a361c961c7851e7640bc75d8699258550a6015958b1dc606ac74c81af270a361c8c9c4c50282464c8f34ad3ab0e3fdc6c3878501963cec8178e328c1b190438e8b0305721a6475d41ab835618340d58ad31bca4ff601993fc95a706acaa28d8715a638cc76e84f70b3a17942e3854f199a3344ac58ee3220a1314a2094292625562e288939a95a714540678ad2aa8b13dc2ce85e50b8e0774a4a81530aba54ee2bb8588a9e32f1c76e53b5857e4ed2a6fc03100f1532e0708695157942fe01590bea90b0b0c157544387e20aba9ffc013002e01ea9a1c441268548de2208302a31b00a48c6849c8bef4ffc7a942a7891206bc2ce85dd0fa613cc15392370bee3dca8d8c0cb05113fb61638fec9f8b009c8d88fc5297543b605f90eca86b493c036541380464142a05c06d01d54a9e30792a6a7ab1eb479d90089e331e1479d915b1e3145362e993fb107a216c7ed914ca75f3ccca1053a581ba3cfa873c18f22652b6e2a790e694ef2b6c04b8a76a6cb06b48fc52f58396492a8a5c08f0f1a1e2c7f78f5d229619720ffc1ff25554a5e37585f12a8904a60938129016d36ee6f1818b1b754a5605c8441016d49a638383aca4bb0c34228412f8a9604bc08152238066488a92dc5df286948960578cdea3134a5c976516d8a9e3e028a8c2d1226f0d2c3dd5123806e0a4c572511780ae400283ac50921e941660c39188a09f13249af927122b540ae1a684892815400e0a991569fbf06ac4364f418aee455a781c1532301160e0a985829b2f03240364d93a6e62012639c6412b212f061688f4094970c0cac841f986f215da057cc7303f20c1428e8a4b00da0d2415c80af158a00bc5e0878d1fde0a6412b85fb23de32746764bc1949602bc0fc83050a3a01b456294f509da321463982b9011e4bd40be94c318b102be0fc8c73057202bc86f883c815f02bc0fc83050a3a03c463982b9149601b45e0848900ae4acc28c8f73172a0b44307801f011a1e3444a8eb9193a00dc6764bc19b2633fc28288a70a4a2f042e990d917c9364e0fc83050a3a292c03687a92622336267bc0370c16096264ec34b20bd292e05781f9069632741688a4b17e60b6c81b8c289497310c64e82d103f20d2c16d82b9206e5644652864109ca13c467b808d25ea00045258c7499ef1424041834d0f1a1e1c7f7883d0cb64c749fd85250e3a34842e885cb0b8a05f42b18ced21c613246838f6517dd331e41e883b0f0e3cec8394c9d993a07e418284bd056631cc62180ab8a12331c83980ab0f1a1e1c7fd883d062a080c2924cc78f261e6479d87871ff620ec047831504121492639c0af1845317e3a5876098ab146c792904f01752ed62e9802b290a155c26a9058815f02bc5da8ce69837141497c4bc987ae2d1a5dac1f9060a14740368b01858a12f2579c09d15c313943d04adf898e400a25ec37706ea0d2c15482af0c9a0c0a057c1f9060a0dd425e837706962b7c32680af00960c0c83a40af83f20c1428e82c5097a0d2c7b882a9015e03ba56fc34b0f41252692e889c8c27136c2dc41f999762b7c0fc8c9c897b121c01a8b9483f307e4621432b859600cc5da41f983f22bcc30941f9897a07e40c0808f0c2614240e587851e76029c01c837506f2056c0f5802f069a2524570832b12ba0072570c8db172925264a48b948c2707e40e584bd0302510c5f541f9897a184c0fc804718e6292e2848d9302fa023c3c287871e7620f452580a683f3184c25584bd03f20acc570837706f20d3402e8c1b179e00dc243801c83f3142401084c703f2365c29082072265184e6398613097a364c0be8ff70f0e20f45f585092886)) (q (ReplayFast.packedGroup 6 0x15b48c79037096e1c5c307867e89b31f9476e838d09b205b477444d9999e334c1c680ab1dda1f9476e803120163a640648ebb03563b9c0af8de509b21e343c587871fde3d7441e819b27f6174c26a84d70b6a153c15c92fea017012c8e880c7201513661c680ab1dda057c6f28cd3199e076c74c84d928413d061c687e502da3b723f2c15f1bca02ac776838d03563b9c9628ee309860cf475d87e51cd102ae0558ebb071a416414f8f40a0b302ac75d94951d32457c1c680ab1d760a440179059056606ac77384c31dc601448358697278a18fa8afc1ab1dce141c291815f23c6379282cc38d20b23b740d58ee702da3ba40558ebb0a0e057c6f290dd2b523a6282cc15f1bca0e340558ebb005202343c6829f1fde1a5c31f85fb23dd402626194e48157057c6f28027071a06ac773815f1bca02ac3f28e691dba190c2408083011a14043c28787260220f40b693b70b4e3ba2734c02909860a823f2c15f05723792055c38d1dc602ac76e87dd80a20a643059017210a3fa426f916881570e34771805102be37940d58ee71b2e0ae471982db01563a640a9906a82bf0e340af8e33017e06ac6cb8edd1ee20acc27e8ee720b2012c28390850bf61f922cac0bf0fb9057e16281ab1dce021482c8507071a00b48b88e9920123ba427f809d014203540be81af1d7639a407a81cb24861e4c3cc87ad112a057c8b28ff10b2a457a804c08522e23a640d58ee720b2141c1c6802d27f620f4421883b0f5a225479d90091cd246b406a8ebb1eb640bc16d80391dc63ae43078f651ee6137c27580a102d61e828d6c1ab1dce4164283838d005a3dc476e92f91dc60a648a15171a0b2190c0d58ee70a0e0e3401680d321de3dc404c8ee91dba069c23f8e6922e2130c77190ed80a2134a82cc38d20b23a64866c0d302a6526a82cc2c503563b9c8768edd219a38cc28490591dd213fc776838d005a02840d78e6903964b1477184c32666492a876d0591dd205b41c650cda0b23ba427f81f71dda0e3401681ab017e012c8d6851b248a365c876809d1dba07bc243812d0252433282cd2791dda0e340d58ee71b2e38cc28492f9265d408641e93d510753d069f6838c8fcb0e349d694df0a9e054c3f28e98994f01347a047e5871a06ac773816d1dd2174c0cb93fb28da20f209ec42d072e097c09e87e4871b0e340d58ca71bca416476e926b204238ca935c0c300d940866c390591dba49ac776864d2041565ea019298aad7174c0118141202150a6139860b2a9549ae0d5838d194e37949358e33018601b493c526b994e37949359279a07a3b72935cd8703563b9c2838ca71bca44be26480250a464f4c41e82731026551a82ccca7207a3792813c52324d6479a653c1ab1dce361c65382b91d760834a4a4ca7871a06ac7738d87004202343c3883d0f0a3cec3c68fef0112229c7718ca7041a3b748138e9901d203e482c502783563b9c1c68d8719a6333c0668e330a1200ec7a982d1204e3bb4a149550a04f203c3469027002244bc800c64b22dd329e6c38021011a02241c681ab01d61e1c41e8d871dce229c77180571d7603c43c688951fde203c88b8eed0c1e141c32191a9276e3ae4332871d0ba20b4439c909d21c10e366c381ab1dce49e4272838d1c66142401d8ca71dba13f46f280212ad63aec15c939d29921e142638f3b20023b8c7a98eed05a21a24897556b994e52568898edca8ff1404a14c71d08f21a5c8d152d980424b62653c38d1c66329c6f284ff28523ba2a1ad1c32ad550a60d58ee709924bf62848f8aa043329c6f281ab1dce132401d929905a24262653c02503563b9c264820d1d760ae4a64438d871a3bb46538de520424bf296cc4c7054140860d58ee700424e743c3883d114e0a6c7714ca7835613f4a1a8edc8673408402982f30d1a0ce4653438da5b20e346f252d983563b9c27e84ff1dba3ba426481ab1dce141c7c5438d83563b9c28392d91dba13ec774838d1d3250a48838ebaa8530ae480052d9841a01b20b8c51b02e149e693c8d871d764b6476e908f806e423a97ed2bb1d754b660d58ee709920cf47b78de4a4f3361c0d58ee7060a49e476e84c9004a01b4719850900764f4c94c82d1060e0b6c9318eed213e379293ccd87207a37940d58ee700420ae40468787107a229c77190011dda203c008908f8c161292800c1ab1dce00840468787107a229c77187851e761e3444a915b1c66015c959947f2001416614d8eeca023141426392789fbb47bc668cfdd205d333616282530d8506ae808908f1bca334466681ab1dd2416428185131dda144477185151c660214817879b0f26204c3ca877f104251a476e94290902491c3218838a11f41640d58ee9211e361c01090110a2a144c7198eed22b61e4c3c392d8a023404445051a98c864bf2882d085006217ec251865d0a9e184a847d08f202241640d58ee90bd2431477688a1299614542888e991c663b8c97890a785b646a2808d4951dda1a2c27c8de509ea3b7401484e509be41640d58cd3199e4c2c2f4939d0f0a4414a6580cf1b0e38ccacb8ee3101e1884808805900b618d43a190ad214d565e26291c2a20b13e46f2905909ea3b74014930b273a1e243bf94951dda0ae418291051b0e039c14d8ee3098a43543b894f184e6442a882c4f91bca416427a8edd00524c2c9ce8785103a) (q (ReplayFast.packedGroup 6 0x51842d8822916722e14214815d07a61c0c7eb87fb11860d7436283f2845307242d883a108c606ec1bd847b043e09c4a3086c7109208a252cc8c1115a1bda424c22f109123362189444909316c4363945d1156215c54883f387a63322114cb2f16aa10a40ae83d30e06476c66441c98742118c0dd837b08f608a4117946114b20e8423181bb06f611ec1148233039208bc52d871d17fa07dc2d68a5f07671bd4156d0c10bad072623181bb04e20e841bd847b045e08a4a308a610ea20724531424b926600720e4ca590d96297a0ddcfaf037502d602580b48377518413894d7055a399c57081bb28da09340e48af516422c2458f8bfd23910726a3082ad1cce2b840dd81c90d921b5458641c9a8c209c423194d707e6107421b82ad1cce2b840dd946d163a54941268ae715aa4fb4574824328c20724a3083b312822be45949433119a147452f824b109203c21d9c6f5239222a4ad78afa83932cac5888afd165a2b2c56e86e70dea0e642d683430e06097c45488b30fe61f9c43485d703920eca574c27129ae0ab47338ae1037608bc531ca5514be47245314ad5960e2c5c58c8b1b0daa1bd44548fd325622c543318b130c622c5c56a95b316352b9e5748ae715e22bac36a91c915dd2c76a368e6715c206ec15683f329ae1d7c1268b1d083a2c943678b23164e56cc1218ad6949b0c1c526546daa4a09c41544bfd8d961b4459448c5918a1bd20ddc22903752b8657084ff17fa08a47f3946d0dc200bcad55503873247425fecae12a0608cc5fe550395c254941568e6727da13fca8155b587324d3aad9d45d2b6322a4ad7cfd3288956b612182a8ab4f3b9c6c084c71db1233646588cd115a21a437a85d50b5a2c32a9fd07d25992b86733834907e60dfc23281bf27da0ab4a92827115c2540e1d0815900be0d7436280332b4e026c037950312522504493825f0dea0e64a9f4e6787e610dc13894611cce1394278817702f608a48938fe700261b8490081c52b57552cad3c24326fa0272ad2c59d0b89472637a907d918a50ca733d52504e20ac2156c3f3086e5494138817d20fa399c119875d02fa5494138946127da472415684ef09ca569405080112a050ab61389525055a56961268e670ebe090c31f51c982fa260c8e482b09c9f01d431d4185830a393c74f81831cdd061676d8e65030a3a4a727c19d0322393a733c4632b4a0fcc21b952504e20e841ae86e10d625184733937d0b0222dc87095a7241203b2ad3c3a106ba1b84aa54e6787420564017817d06ba1ac4a308e6701361384271817727da540c02893769ccf05f483e8e66ab4b05f41f984372a4a09c411795a520fb41f40bb55a582fa2ff40c68af380662bcaacfc1a31dcd0fce1d083f2aa4b0e8421a83f387e61aac1ae5503874200740178158a9cb087c21b81eea7db0e849f6546d874251b2733c17d17fa06326ddc4e109da171a0c6c18d1b7606847334dbb831a36ea9b6c25f2afe0e64365936c88c71a5c23151c989ca4722a6fc4df1ee5118e7f386e10d560d2431f84630515535e377843907e509b621a86f104da0fcaa5dca3529e552560b981eaa8db08a40ac503b838a40ec0dd53ed86ba1ac40814fa1aafe1b1c7d086f484e30e84219827108f60af49f6544f8c861a42138d46107420d7435586b10866513c151824307e608cc138862528d9212e1cc884a84e309c402d946d8aee1602a27c43307420d7435586e106925494a275465856e0ae46ef544f843e08a41d0835d08661aac1f986ad256e1ac4119946102ea13a427882ab04da09aca128580961f1c940d18557161d512615d82b71bb550967b98576a7db0e841ae81590dc251229eac265016248da97dc15300a24bea9dac4f511414eb628a88a0a74b13e445051c7804a471c8164fe38a12072c0538f3b10763f8a9c7c02d017e0272863c51b0096431c03c807b252a04a4a1242e985d21f6a579c2c515e546de14c815320d646dc9f0532f8532482297fc26506054be637182588ee70d141a38772a17f062c85f52cb85de023a940d03900f949e627292808e331c648c54a778e4a29da935c509204251926f8d3011be149a63f98f16a48b540c9db5011808240428e5c1532395490e284808321c548361ec927ea3c701fc03d9001809e4852792c4e520010c061808f24a3b74c547eb51d184be0c1c13c51ad8d721aec2bb83810c5511661a4839f070d115622c835f08a945c611a847a910b0ef444251699f5248f25a0c421083e2d028b2c1b501dd457e018912180a201f255fc3cf157d07fe1c981fea0b3009ca5d4055850e015222dc2bf08b50a0e15e8282a0171a2c8ed4ff18a1e3fc27a0c0c524d53c6e27c93a495cb00dc5724f17885649a2129c29704a51f4e2cf87d29ddb2b1478b4ee98c9a4ed2771c399289d3b7609392ca992302bc64840a98a1a02a275dc01324193a6634c938e9c6717a49eb467d8e8619f26f2c1df019a3faa669c5051e3640ba667c60b1fd11f9679d881d2241187616891308b6b1204a6b44d9831e143c0e5913d0f0a49ec000800322f106ae7af878d0a9e3fbc97f415f835602ae7738f411dd202ac74c815f1bca1364719838d8a1256a2055c4d91c6602ac776838d258a3b8c02387e51dba3d0477481ab1dce14240af8de519a6333c0a992db0f0a3cec40e861d1e861a248ab918105a2) (ReplayFast.packedGroup 6 0x259e2fd87e692cb0d2c16882db05520b1457287fa9117023c3c68fef1ff6196c52d83168ff72fcc0368c0c8e0f0d2c38382d12a12335416d8c3500da2b94661470782fa0ddc1ba870719aa2b94661806d060630d459d93cd14d6025c6044707815e07dc1bb837506960d2499a81a908e21c1c181806d15ca0b0c6708ced18b2259c4b284150b26141c38e928a8e0f0d2c1a48b4316762d0459f838b0822114c5a288090da61f8c1a944298d120d2c1e684290c82190ca428cd4879b0d2c1a48afb079a2bbc38383cf07a62b3a383c34b06922d1c1f08ad088530d2c1a4888b08522d4c5a38ad10eaa1d6c3af8b5f16b62d745ab86fd0d9a48f42d894388853222c38387fb15e22c34213842908560c443eb8fdb0f5a196c55f8b610eaa2dba55fc703247a22ac42b83b122fe2afa578c75b15e12c3644587070ff62c347c68b62961b1d5478b8f8d16e11fee3fb87fb115a230c91e8b610eb62d8456c8b6d0ebe2afc2d88b6a8e0f0d245a48acf0eaa1d6c3af8b51169a2d3c5a5870708561b1c2d883ad262a1c9a445c0af03ee0d2c1a4888b168e107c5a683951617114c583c80915f322b437c488b815e07dc1c5888b083e114c4048805115a1fcc7e9923d15f21d345834af99f1a2db2445c447015e07dc344837706ea0dac1bc834b06922b445858b5d082e2be4586888a95f3111c1a580af03ee2c2c2f386bd06ea2be2586c34b015e16c42f68b5696170e2c3a68b5f16b62c268b492ac960f50cc5b74afda55a3f54a194afb86960d2457d83c717912bee1a58349159e0f0c5684af98e961d9257bc0470a1a0b6c2fb4af58b621c9a578cb610e9a1b348e48b6495df0d2c1a487550eb62dc45ae8b4f16da41f491e4a6386960d2484a8a5b86960d241e483d9168d29466cb8ac519bd29360d98f7a8fcf00cca9e46d195ca30da325ccaf25b22f12201cbcf181a337c96c8cd884db203c008917309ca192c25184a50a864422127c4c9004a00ec2848523253221249e9883b04be0e5c79d91d1014e1f240ddc42d02361f9a0b9c4c9109101c61178158802f005c1d08a5b02b101be272865122dd005e0a98017074206ec0388a6308de0ffc1f682490bf6182c26982a9069209b431e86950d1203b45488627181e32246568cef0572064c9654017874206ec038824f0492298c22f846f0da20ffc20083ed08060d2400b804f00de012c87d94d702e6294465f90ab06062932531c1bb07fe100401680a109ca0fb4a424a5980523f3c24e4a5180f6478c0278a6314b129365288a4d149d2aa6245848709c2172c2b54463849e1b841a494f327ce118c54bc71b2141298e0c38193189529665fb817f18010fcea1b83f28da3296436887570ebe15fc0dd83ed08062a5c53188a91fa62aa42d98bab28662e32554cba128662e0a54bcba70b662e72531c1bb0afe100c3af8a630de91a16331868494c71b2c3638b9e94b306ec1e084010ebe100c1f6875715ee2c8c5938b2524d222a436386f48da31d7c0dd840107da1b4457b86d115521d7c2bf81bb0802100c1e08b2316162c9454b8ad68da306ec1e08a6314b22bbc3688af11992230445d88ad1fa61d5c3af945d28662ea2578ca5915de298c3ab875f03760fb41e08b8f0da21bf495a88c1115a51745c54aef8ebe06ec1f68403171a1d5c3af81bb08062bbc7e9943317552bbe52c8a630ebe06ec20188a92b6a2e9a52cca630eae06ec2bf83ed080629645c38ba517462bbc454945694b3298c3ab857f03760fb41e08a59170a2e243638ee30dfa50e252cca630ebe15fc52c8b9c95df3f4ca194a5983760f041cc86c714b23322531caa90ebe15fc5318b68955309240384a6383760fb420183c10eae1d7c5ac8a6302b60574a728b3116661b2c5544a6395de2dbc5b886cb0e06298c95a4aefa5721c1c3fb87fb115a230c95a8b6d15d71b2c37a4a978d962a5a29dcea70a7637ca574c02b2292155cabd43bf95260efc6e44ad59ca62b546e0817f1b9d2b9e6de818b1bd52b86378863a80e306ec1d08ae103760ffc038823295c311c40ac40998066026256ec1971f612b560cb8f9a9597062c6dc4aad805a0262554c6f5154b50dc6644a978e060e64a1d4a938342064c74f4a9181e2365c0764071845e06ec1d0937d02b201c47e64a6f898a0cf2534c291045129961d0815894c7230445686f494c3017c0ac4a5b88e206ea424c509204d118e276801c86bf0d7c31f4383805a4d321afcf290c690bae076806f017909c609781030a8e1602119c29904534f84269421f87060baa0e4c4c929b106ee13881bb03920994ad641c99f5e0e8423181bb06f611ec11782710452087c54b83a108c606ec1bd847b045e09c454a81c90742118c0dd837b08f608bc138823314dd0ab637e84311d7908ce1d0846303760dec23d822f046609c45498463074206ec1bd847b03ee16cc15695b4843f08a41d0846303760dec23d81c9043e08bc42485b30da20f4c38183f3118222ec45687f3075e0d7c23183a103760dec23d821f045e29a21d7c429075d0d7eada934f06be3f5c0ae8a6490930e8423181bb06f611ec1178233155a07241148463074206ec1bd847b045e07dc1ae86c50b5e0ecc55d42298742118c0dd837b08f608bca308aa90742118c0dd837b08f608cca30822f154a07241d0846303760dec23d821f04e2)))) (q (q (ReplayFast.packedGroup 6 0x7c452f4b1f8dba0d7258ed19104b12c6e94a81ee963300948b3930c8c53016c3148f72962f0b149c74b15a3f601b2589c5a723512c46aa791ee961f039c9854b0d848e18d257dc6312a952bc606b84f91eb12bbe27a93f095b703546e543398a360ce2568c2932a9507a60f4954a959f4bbc05b4acd8d8e50ea55fc39503f707ec9554a77840a4a82175c2eb01e1203610485b1101a4ab2535c39504124a7c9a74131888204c2531c4412a65296e36983d906a529461058452949708b42ad49e7826a4ca24cac125002d25c61fe925492d7030c7b74967853e450a3dcc967009e01343dc496780f201ec146815092cb14242838db492570dac2fb8ce6911713149cf46c181ba4bca1b5c88b19760dac06e801f27310dae65d836b067a308a1b5c7fb06d62fac2628cfe86d7222c00f949f12561fec2fb86b306d61b041bc81590ad64e4a495ccbb1116039400f8abc9073190c28788389117344465d8095197602bc5e387fb11162fcc5d9803b0992454494c488b865632ea3fdccf319751f9e60c901f19e11b460718f3e8c97153c7f443f98c9643741fc464b80623e0c00f80e30a6a0a7ca6d45f7a24632ea1fcc0af1a210a261fc879c812b0b9c89b401f8d2a1a5c00f809505660a24655806d09790a2604a82b3069233da00fc095057217dc34b809505660de41a583490c9609cc319863104b2007c01980371766303425e82af00da445c2728c13008213143688499230e153c60e8289297e17749be858a8da349445d9464b8d2e0254159834904a22b940198c0d097a1a5403645f7812a0acc017829921fd14e606c8f7088533f1c81644038b4e16d204ac69701290d3601084c515b64c4a177c2ef2059027e0d9809e812b1a5404a431185b6143c2fb4095812a3442059d0b31996435204ac689012a18c43198299016609cc1888033058a53ba188c311222e0d345d98bf3181a0f3601184c927a50d3601390b30f0a1e2479d877f069a32ac6768bcf22b630da1a6c37706ea0c0c1a68f2b09922f143f38bb8869b2fbc62484c926190c463d48403069a00ac7348f2b1a0d02ce04a86890c6218cc14c827321b240f401b94ef094a138c272900d0622445c059434d9766304c01193d081670f341a5834d2b220b440598313058605ec3eb818d17d6481461143cd8c963012188c37706ea292a04ac689062210a404a83cd0a7201b45628cec8a730ddc1ba834b06061b446148027011a1e347f782b10c8214e432c43cd815e1fec445892b26be20f441d87871e760f32495c33f12ca3cec41b892b203e4d7c41e88430f0e3f6c7fd90b32aa221b45f9492b925600ac29c952a92cb20ec9af492b986e40bc66c488b911602ba3fdc0af0ff6222e06391628ff702bc19f888b1106223479d906f079a001c61b84c31876407c85987fa800f141c3218883106e4a1444687ab1e760b6c7f88f5b062a507c212800728621c149d943cd879a42cc5f98f5b0072544a445d1ef0a7317ec29c486d8a0e190c9428f3b05b63fc47ad8315283e1bf4212943127651b461e680ae8a7300bca9e40958d1210a4188809506ee0dd429c83030da22fbc5dc87e711061e1443690b3176521b64b391ee8fcf0b6c1a58f3b106e3d6c8178eb900722f5430782b109d63dca368c02310da190c36888a72756131c150883b0bf63cec8ad87e690db3124572850919da1324a6c8b0118511b46368959d26be20f441d8fdb1e7647bc8ad85fb0fcf1f9c5f946d1899201843688f5b05b61e4c3cc8fdb112a47bcaa88eb90d9e4eec383c5f110f2211c300453995ca01b4673442986221a2468b842915ca337c0368bdd187a456c3c98787205a2c0460c44298852294461e44298d120c4468b8349005e095c2fd8acd23de334467843cd81a6458a188c689012a32c418883c119821af435986c1079a10a465a873715ca32ac2b58b0e8853190c05785e7085243bc5e280230e0e2b943f38cab0bf6132429c470789fe21b4627864306921c742e5858d0e0e220c52d47078312021c79b930122720f3c495442990da313c0c48349180a22e401385fb1606024438e87890b9220542a78ae5264e32ac9d48bc4879b1a2404a8cb1062233041e684291969104e2fd94a0879b0f0405786bd0d66168c39287372aa2220c446906f228230140d38c4f2a620b144ca4311998232c432180af03ee2ebc19f815f266a11c465a831102fa06cc0d48c05189e164c8a088b9004e4c943c28b032a621b3c381848509061ffc40388ab08aa517c4f3431199820d2c1a48412812b1a241a58349012a330465880af0622057c99a8471196a0f34209c41708261c74aa8888d20de0b1c8a08c04879b057c32180af03ee2ebc19f817d036606a46028c4f0b26450445c8027264a1e1458195310d9e1c0c242848312e21ffc403845486231a2404a8cc10d7a1acc1e083cd085232d439b8725062110a60be8cb10c8602bc1a481b5180a22e4013809115ca17ec3c38cab264e20f45e284c926bd02563448d1108520254383431194c62bbc5b14095878205f405786bd0d660ddc1ba809515ca33b40368303062230a40da80330e6e348453b90fe862331cc445409582fa02bc1bb83750a0e190c445896506222b9460687fb00da17dc1818a6b00722cec4b5809517290c461e086bd0d6606d439b8a6306221f5c7ed8a5b8cb2) (q (ReplayFast.packedGroup 6 0x67c0be814b00da17840af81f58e6611c40a991571f721d9422281f48297052c5ad8193030e3954013819f02fa179c9ce87851e76054c0b69157230239942a1873308e23ee419f834d826615da19fc1531f7208fc0e380c71c1245f473985170ed2404c10fc6710ec90556973939c8297064c0c38e55004e01dc5ad892b029638140be819f02be14240aa8e5902a6087c3c3883d2982396c11bc05120d5087e0a9802f236e0a642fd91211fc2396a0aacc530bce13ec01890850946180c303856121021cb42e5414b9b2e05b472c40e588b6052a03bc0a70326061c72a81a1011205f4072818d1abe03846388c6d02a617ac11b823f08d210dc87d807681cb029c0c981871caa009c0be85e509ee03940aa8bbb1aae2ef45b7821f019e4e746a0878d112a0cfc9a58d62867f190c16d8b2b0a1e19a42fd92a6843f13dc2f293d71ab650148548d410a264e748538d6282ab03842f28153239646c411f843703ea1622072c4f70326061c72a85e5014e067c0be892b01ca03840aa815f18a6054c5b7807f0a6e14d431886330bf105565e3816d2aea3992072cd5501ca2f1c19f8d58814f064c0c38e55004e067c0be8b5b014e055410f95451c0d087e27b85e52a8a30b46158b6f043e38140728bc71c120cfe81a84e90c19087e35c86af0d7e4e743c68fef057230ac61684f70bca15a48628e091c2646a41a691ef0e3a382c2fd8b312ad905560538b5b0772064c0c38e55033e05f47068ee70bc231a4632833f019a11b45e3902504763c447368155206a3fd4274821e867f31a4632806d067d029e5ad83b90326061c72a8027033e05f40538ee70b32397499b803b273a1e1479d8f5b1cfe31a463285650aba19245a9459998d231945e3833f8b3239b2053c19f02be2da4053817d030e009c0c98e5516b6436427b85e5218a2dac5b08b7116de0cfc5d68b6d18e92dc63798c6118ee162428682db02721e425b7d32129ee15743964b6180762d825b5cb5b09ee064c0c38e550bca43145b480a7004e436401d8b6b16c32d745b04b6b8326061c72a8b5b0c0a13dc2f290c5014e009c86c8b6b18ae316c7398b6d9e324e725b5c17d0326061c72a8b5b16d2029c2f2803b004e2dac2fc860f16da1e1c9ce4b6d8f26207c7ad85cf1cf12dae93c854f05724c4a5b4c17d16b6064c0c38e550bca13dc2888b5f240e007c5b54b658586411a053c17d030e009c0c98e5516b643642f2892b16d22db427b85e50076028c5b28b6f01ca0b242369025047604e40e39343014e0ccc3ca8273284d2dbe72c84c51cb52da627b85e5010643145b68b6516d239646288c4d1cb6398c23f80a9288216347a74b6d89ee14445af8b6baaf2443c9904b698bca039423693e320492d96281850d0a5e039472d4b638de616025b0ce73098a39e25afc6f30de212e25aed39d1e7a3d6a1dcc3b916b7061c0d08e808773067c1dc815e8b3340d42cc859b0ad10ee60c981871caa0ee42b193368ad344249a944a189f616642cd9109094215a459843b9830e0ee42648e7096b3183c88b4b3189e246ec84043b98326061c72a85e10772061c01381931caa2d640be8b31057231446268e59049e3812598c51d00be02245ac80eb011a1e1c41e8b3118563824616935f2626384c2a7910d0c9253da5acc51d00da39c21dcc193030e3954182892b057e1ccc23691a308da4d245ac868d067a11b49a48c5d1ce64f0453e85650aba4d7c41d8f3b07721b0c32782ab05a20b9c87a8e0896b313242638c5d1cd629f42b2855d07722d5eabc86c296ab049c2228f28969b0e9c2c44b1d858a2c74aa54b4ba88602825a1c433086a40da40dc39d0746095a40bc433086a0ac212ecb5504ba0b146d38817090e38640148b42902f121c70c84891c3613842738b4c8f470b4444f425d96aa17ec2438e1904ba369c01487a30936206c837939d16951e8e5aa84871c32122470d848d002a122c00c8c31185e13146a1829900fa18241288b531fcd09762438e190912386c12e84c3098a38747988d4284bb0054270809d014209746a180d5053238541288b5713150976245801509c218242438e19014205f42fd84891c360094020849b102e206c3d1878300d209cc128834f04ba153c2b58115283203d472a425d890e386401285fb0936206c3c18811090e38642448e1b00820054270802500d2028423e898b11a627bc5ab90510ab209749b789fa96ab2d546d38b59058a121c70c84891c36005412a82991a8613144c54b5996aa369c27080150566028412c825516ae0a4c70a4b57856613bc15b8e1707ee0aba5aacb5505722d2e70a84871c322d2c19e4b55890e38642448e1b16aa39a49048e1c96ab121c70c84891c3609cc14c80b31a852d4e32886c296a315ac30492f8969b130c5a64b4fa2061b0a5a6c8a11c392d2e2438e190912386c00a80190986131470e8f471a852d2626d8656968f1414263926c968b13fc0504b43856644425a0c2630cc63efa59fc12b28492cee21b81f29673097c1858278966710849504b318a124402597c29114d329a49e2807e965b0a7c1608d6a88c31a3414f80df08c21ee2595c2b923de220c4468f3b20de3d6c000939c96531424264931a964f031c7764b25872249721d7c703075d2c8e12c829723492c8627588a094bf157c7c146518ca20ee4a424a5394a6) (ReplayFast.packedGroup 6 0x23ec47f8d5711c20f8c474830d11be0a8c47e86c717050f8e47e88ff0d8e10ac46e83990dee22a47e988fb18ee005400c801b0eaa1d7c48088f1119a236ca1988e50546237c6b583e307820f7c46c8ba3073a238a6b5c6fd0d8e0e6437b88ab10ae3e747968af511c623b4a1588d89aaf0c2c4748755120223f421783990d8e56c437b4d418b4e1fba690c4c51a41097e47f842b11ba23f41cc86f911523f4c12f8fa09a43130c6bc4c6598ca260268bca2b13760f644f04cf7937e07c451a499193220f7c4df4cf3930a07c44c94553891a122c1a4855299db26241ec898497df31b45f74b83970623a2215c42b11f533665aa8588980312342448c0099ab13b400d817b174605e2668c39b0ded332e1cd839313d1330e36986c713812b3e56780b8995f198c964426584ca5272616c0150032006c47488f10416235247ac9e9075a274a215ccaf08561d54480442b995e23fc344842b086618cc3188c770dfa30b497f88f511e623845a08663207e4b22616ccaf085610cc1d1801f18ee006427380b9016e09941518c2d08f646540ef86b5256d10ae65786330eaa24042158a39145654fc4ea442b8c6632bc3aa89010dfa23f447988e5085631c496643ad8e06107c1e483ac970723f447283950dee107c1e48b829983099491b4cb5872a115c40488ad0dee1b1c3648a2a869b122c244834c995f32bc12188e911fe238caa188fc996328ac4f08a292a8626ea657c63311fe23cc32a88de96b72d6c4c84c7588420e54906425f891a12241b2825f04c231d447088f512021b5c33092b09957017c7d54c778d2e23ea63ac48d0912097c13088e11e3e23d2639c159037e049ca884b3b824e2cea638d43f115131b61ec83c9136131a620f83c908a131964b683d912e531866e787251b8d314e0418c5286ff10e41bf4c5d804a4dd25aac3a716a904862168120962b032458a4b3987222ce21e9c02909350ebe30291ba863b0f4c1d742ff863a4f5202ac2ff00a918a602d94148887145c314431f863e110a62dc4d5248d02a601080a8815b02b4a8b4c5980423c6262bc4c3203108961a382248e6b3f7c39a41c19ca20702629c50521c52ed60cb8bb498a3008ca4440f983ee03e2627c2bd222931365639506989712047a74c4980da03ba513ca27140126a612f8261135114ee27084891dc247e429d45bf890e122c2df8c2e987b168c2b54a9787da118a1bfc4ef09da0dfc2198a969877282c2488a2a941b27fc51684911419269e4d38491134525564ac849112a930d64fa863112e90886222822128e9289e2488a16940f289c2488a069863121c2458c2f8dc615aa489c9b9021a2802084c109136e041c4894675929a04344aa4443888619d497f4a2f895a28ba5fbc41117ed2ff600a86d917f910d627784e7086a380a616c4ef002a52141f69408985713bc155467389c20054339418d831a23625adca270caa28da573cb5b15cd19ce050822b01390d8636d856a8503123424486730dad09ee140836104f5309600a80191f2130767c49386983302e411180bc982710cc1584c098dde1c2c8504a5b8716296a602d45306a508562438c051b19070e276801b042a070a602c48709123bdc2638ef0975313b45d4493d927a12b449b479180421e42600c2690c552ff636e825697ef0ff41574bf38c1242825f7c9b3079e271a5ead21113b50f461e883c50792265a1e8c98907a227aa5e7c4ef055d0f2e1e5898707be27521e5c3cb079e265a357c5d30d5d2f26270801527ed2ca60128b290932126c28488a7107620fc40e877f184906ee0dd87c904f12f169b69298977b49dc1d44bbb9e7a456a5d7c931138e0f4c4f54bad80a212ea5d5c43f08860ac25d4c01b02ea0fec0bd4b8da05e49c49af428586de0d741424b89971a06545c4454d8022004c2b9854d09d212ea34ec69d0e7d2e9e28d82fd03a9000615c831105b600047b541f5874e07d2565cb5b1596376257ac6c70dfa2bd25d2c36d06de02c418186610e752e8e21b821908f52e867d48b68973f10d41908b9d845e424a5bdc3dd07ae2dea5cac0072aa12e3e1618294971b53a45c481a31b9d2e2e388873686cf1b1c95086f706ce3e9a5c4cb890326065c6f14b89a9d2371a5c3c04d2a812e162008f9e970751544544b71872a1be25b6c5c31efd25c60b4843d12e12dae1d1832508f5246e0fb891a96d3108422843ff873a0ffc23d4abf84c209fa34fc123157e0e5440488ad109e1a7a485d331011d1a7e2b7869f0ded0da6376836910a615c20ead1ff01790486052812103a907f6481892d021624d2084c10d0212242a0aec15d03fa39525b0cad51e822b7474f817f1cdd2d5e375826303752cc608d93bc94c722a491e472d97222e6c1e48b808d5f142481085248ce3049ca72460d856a057a2fcd15b05b6143c9174599848e0aaa2b4c44d03323d9a2b0c0311f0514de3798588894713a4271852e867f01647d990ce83eb0994531418780524e720a5c4712345029e28493ea80ef05f40c981871caa029c03b8b5b0296355c6ae873303ea0cfc6aa8bbd17760ae42f08e690b92356c2b2855d0ca22d5a19fc733178e07d66ac856314f9052e5ad80770326061c72a819f02fa052c773833f02da39b403685e103e90ee6118807c8297052c19fc193030e437472a414b96b601dc0c981871caa))) (q (ReplayFast.packedGroup 6 0x9fe3a6827f08aa3c8422b83c10842107c18f89af129626741ee8717254a24a218fc74d04fe115c20f8f2101363ffc8cc894f069a3b742c4427f8496202443d88ad0f9a1be413f824b14521234244831f146218c478f897f167226b218fc409098a4eec18f4409957e0c7e4bf809b065e1a54036831f135a098c9dc82991a4109fe3a68809115a1be451c880b10d21f34244862d146209fc2048abf0c6625fa204c4c9098a1a54752427f813618cc4bf826128a209fc48f84c9044e176c2d88940849723544f9840913b227e445889fb072a1a7439d874d13fa237c58380150032006c63484551e4227241e083dd12a61c5c952824a91bf27f44ec89fb072a026c27780150032006c0fb82090406092c4a98445024e1be445a8f9918d2272438b88d982d24a940f583fb01620aaa34ec9d913e627ec1ca80150032006c3b2869d0412080c105824b12a624448938971136a260c4e48fa910e51a764ff842513f60e5422b88051fa6202445689fb0d3a1bda458c8d5081227e436e89d913e627ec1ca874d13fa1cec45886f9115222d43f98f9911be23644a992ab07820f64a3089b491b3235420489d913f21b744fd874d13fa1cec1ca86f911521fcc093809b043a236246fc09b03ee080c4a9812711b34df44ba830d0616262c4d082a3075a2722458c9fb13fa27641ca89f313de16b49a788b310d222c41018953116f0d342c048b18bae27ca39dc58b13b21d344fe848d09161cec1ec83c9136a27243718f8e8e7727cc4fd89d90e9a27f4363891119a222d47cc88b10f9e082c1ca809b091a122c9518b3308a6254c4d0841f1ffe272417f8f8f05461b7c46c46dd803e27644f989ff084a27ec3b283950dba1cec488820b16151cee4f989ff0136123400a848b0032006c39d89ef11fe15ec12589f104121a7c0af8953202a0874650473b872a109400a801900364d3c53588a9116a092c7cc92ad0406254c4b8926913911b764fd8395003e122c244873b11be27bc9a788a91f121b7489389b5078627244b88953116e4e1c4f846dd878213b427080150032006c12585c707ae0f1c4da89c90dba2e2a46fc3c1002a006400d88ff28c2092c1eb89b48e77123400a848b0032006c2c586db0a6e1b0c38889c9078e237c12544098e761d6c4fc44078136138400a8409080e11c4470c0a11521236e245848906e215da39dc73b0eaa27e2462c09b065a01d41178c488e77235439d897513fa27fc37e88c513ea27ec3b0839905021be44d088a9085e50fa462c9fd13fe1bf44f9809b002a006400d89fb0ec21b1c19886f5115222ac7e98857195e23344d089532a1a088c5d2847b078250cc57a89c907e2092a39dc9fd13fe09cc4fc8c3513f61b1c46286fd013632bc466873b1342254c33082fe91ab23544fc48d993f625d44c5950313420a0431d48d593f61d7c3ac875313b227f44ff8741872a1b1c37b88a91fa652922e1c25f141116be4a083d71381097e4fd8491145107f61ca83c324fd026e12f809b0eb223ea04dcb8311d2026c12f85af0b8623b4246848b0e5e1ca40fe88e307161d041e188e5069625c436188db0de623bc82088fc8e83097c04d873302bd16be04d825f11b21ccc6ab81fd84be026c394872f0e66123424583490d860dcc58f418d87863c5a04dc25f002a13840c6809d01361044245848911f623f43a681fd11c6238491e871112e222a45b688db1f1223b49c388b711dd07f60c688fb04be138400a809b013a1d344808b8311d2104447e86dd224e237c39b88d511da1bec3a0945883870f0c0af418d91f607f40c6825f0e9a16bc0e1863111e225ea4c1c8ff247a1bdc36589b692f72e0c12f848b0032139c4708971047a23fc59f88fd11b623b411f88ee91e32e0c12f9127047a09244b888f0921b275c1e2899891e7109420f89d691e323f448088e52a7e23ca0e1c1c304be07f40c68b8309de23c4893823d12e20aba478c1c3296d08fe1ca90408387097c0fe818d082208fc36c8b8b0386237c8c081fc847f097c0c684110b5e1d3411f8bfd0e6e1bec46f88fd072a23c4a538741120123c6516897b140656d43a0c42518e1198e15189a4847f097c1218631031a10442d7874d03fa2e0c11f8711254a2e2c1518f7f047a1b1447e801909ce122c59f83950dee22a47e988ef12020e5421288f10e82281433189a291e341043a0895b0cc6252a11fc1f711e20e5411f89bb139e28b41e18b0891e3270451d89d307160f0c57e423f872a07dca5388a9116a3f4c7cc823f136223fc0e189cb0216243211fc41f08a60f0ca1989c483fb063412f81c509de2fda0c6cb8304be063411f88f10db61cc436e8b8903f923c65c1818d185a08fc478825f11b23284246848b202a260c36148f1803e4fcc64845af970623a20c6c18d0b5e007c47d45af8036005400c88f10b5e2e0c47488d90782097c604890111fa10945358ba311d916be398825e831b2e0c276801b031a530c8de88e911b216bc6abc8e307ae057a2d7c01b002a0064478825f091a122ca3086dd11da1b0c2d78d1e98ef22d437c4ba3890e122c2b54b8384be1d6c47d498389da006c388872902f2260a470c90111c6239483e88e092271b6c60448ff8db6237a470d23d11f9237e243848b0b8615aa46ec913127110ae21b812729290f8e1cc82611f45097e21588dd04be) (q (ReplayFast.packedGroup 6 0x7c377848d090e122c4558857053a1b7c36186fb187a1c9a14ec8ab023e085c12e85990d920a744dd85a311521fcc04d871f0caa33cc04b83fb1362107c7eb891b25410fee38b83fb05464a944cd840912991b263f08a5b1371166642b87e119861d343938cc90df632c452d8655136233cc1fd82a3254a266c4a689b90813080c599425f842e0974661824b023e1d34246848b081212442cc86e5144e097c5be8f8f0b5a1be455284928b3307ac08f821704ba102404d8599118222b4331810b247a247c1138305013618cc34a897f061a264c04b8a908cc72dc44e04599803e047c10b825d0812155c66186ef091a122c39386fb2a0110266618a09136e0e5437b829d91561f8452d425d842e092c00f811f04ba102414e8a270cc628241ca86c70dee22a445a87f31f320eb424987170b31198e125825f0d960e5437b88a9115622d43f988571f320eb479684930df616661fb92a512aa14ee10192aa8927272c24889ce853b1bbc246848b0dc63e3c3618c310df6168c14e839515990a7661885a314521b3c393829d117511466658a50881309743a684ed09c2172c204825f18622822204c11f0e9a097410b83950d8e1bdc45a8f99072a13b427085cb049630c41f181fb08110f8e49a84911275097610b824b023e1d3437784ed09c2122c00c84e70c5a154c37d871704ba172c1f183950d8e114459f84930df222ac42b8f2d0e4e16c4618893489271b1c1ca801b09da05e437d8a19139a24e4507841f095a1bdc95088a903ee1fcc7ec853a88a311444e689151272107c53b44518d8e0e5437c88ab10ae1c9c2d8892f1206107c10592a087c7287c4a089d3041216c420f8451123e332c1f144519462122c00c84e709122cfc50984ad1e11097608f86ef0aa61c5c370821703d609742288fe70492102c4bf830d132511464e9841f143e247c665820b07c7114c402829d8fe623d212ec6ef0aa61bec1ca86c704ba1bdc45588570e4e168c618858a84bb1bbc2a986fb0c5a122c00c84e7167e097457c88c084bb1b1c39385a31862160210bc11f0e9a07ac3778a3914420e5437c88a9115622d43f987e11f32085c14e83e313aa107c229820312c21114a2689c30aa61bec12e43e38e9a1bbc38b855303e2270a14ec74d0dde13bc14e89d50e2e154c4e183d5132e0a8c4d7830b0b32260214ec3c307a209344e142178496007c3a68a3914420e5437c88b51f3222ac3f088a90fe61bbc246848b091228ac2488a0b042e270c3718f8f0d86275437d874504ba0f0413fd46106ba0dc4a9d425d883e3f5c229815b03ee080c105896128ea248210bc74d053a265ca26834110ee0e5404d801909ce0f0422683d70786250c4ea871705464a944d78961017a0c2c4c086311466098c5ab8fbf12420b6c113825c823f007c125811f13d6244c22b8bd4823f277c12589e90dce07ac04d871d0d8e0f8c4f08491259a276c45488ab116622d43f088570eea047c4e3827f0caa1b8c364898907822ebc3318fe7042e243c121895119961c3c598827512e5047e4f0849113b6123424587171f1e10fc37189b3071e516c4c482a3289a267c4d989e1092612441e083e120ce24c40b48951085a26cc1c783410dce005412b82730c620c5c4f187d704c62d5c3cf87f1023e04421f1c9df0d8e1c74246848b0dea22ac3f08857116218247c741eb803e092c27684e1091a122c24481eb13be27a4228862d13c6115c4f586c70dea22ac3f0885711623e3c36f89db0b8a16b4319869712e63b2c26283e2916327ac36389c704fe1b2412683d08d931c0c7968cc913b6168c618445183d6277c12589e9003e026c246848b13c2124436489db122627ac34492cd115622cc42b877508a21b8c45b8f8f138e19544c488b107822ebca3082170486243c4a8897300c6332c3874451803e12444ed8913259a22ac3f08450916f007c48989eb13d21b244ef848d09161b8c7c789c70caa262433188b19992057c2d8840b1261198e04d801b07822ebca30809720760d342c4445193d6466413fc9b317de51320f5c24b091a122c13f81f70e9a07ac50f8a21072a1b1c2288a170dee124445588b514021f847cc8c69139a3e3c37189b907b2516c5b48663131d114650f874d14421b1c1ca801f0dde026c45886f7140222d47cc8c69139a1c5c21f855313720f64085845116d2237448a8423134a255c0588169289507ae125827f03ee1bbc04d848d0912080c10588b712be247c222834d024e284c471862d146212b434b869500da2a4476481eb189a174c76548e3916e09fc101895f0416247c0938209128207dc04d937d013613bc24684890d2e1a5431d8a911e3e490245bc27f0416080c0fb83950df222d47cc8455116e238c22286970d2a01b40f981270b11238e1ca874d12c231a44a78689233122de1a6857b12091156245848926ed102645b895484ff007c125827f143e0e5420488b114021b2c37b88b51f32115222bc6d91811115622a84570e9a108420f8a21134a27341ed82a3131d22c650f8395091a122c48986df14423e3c36389cd0dee3ea46344409943e0e5400f8a1709221b245008913196a1bdc1b28423084222a44ab89a510ee0d341408a0f1f0a286213fc74d04fe0e441ca838b12fe28e44e082430492264c32a8a28863f1bbc246848b0e2e3e3c2a986e30b85) (ReplayFast.packedGroup 6 0x121c24581b907e215ac35586c50b1240e40998119029208b437a88a9116621dc7e9877503d60bfc4d788cd129507ae511892303d6258a17fcb41146623344ad422d946228ec4d6868513a5081604d84ef09c200542f682ff0ebe081431f806d152208b418f82c716950cbe1f880a085ff07642bf811f03b217b43b18697053a026c548806d0d120a041a6828d02be2f242df809706a6477420a4281823e026c140834b0ec60bfc1a6832f05320a721a9c09b09de49021a6c015003201f474b829c85ff0bfc2bf81d886970bfc14083c103b21d7c102857f063d08163af8204863f026c00a801900da03bc03e83a308f610d409b431181360e945ce843306fe33542b281be85ff047c140876101361d94198829d078213bc17f8b9f18262e7217fc76101361d94198801509160064244807d074611ec1be953a853b312404d4281823e17b43b087650502026c198940b058a19ca140c09b045e08c600c906a83b307642f6845483b3092c08f8a0d03b20a7434b8c3b0b86026c00a801904621a540368a9101de1d045ea875f144e4b3445488ab1fa6215c4668955086e0a041e090931f5a11ea140c4910136195457a898d012e0f8a118c1d90d2a047c14e85c3049630ec36381d9141a08c434b86f500da026c07788a90fe63f4c14086fd0c620a345128caf134e0c0ca4e843b17aa0eb42494281823e0a742e1824b18761b1c37a88a91fa6283437e81d90c760a044d3842f0e7d0a760ec875908a908c634481d9940e092a09bc63f180218d208fc1d9026e092c08f8a06845b08c403a80ee83d70e6c38741499452245c50b8959073608040a441378622076408f82ff16b61bbc09b829d091a122c116863518021d0c36186e30ed210e427384e10a5a33dc4df83c107c207ac49f431183b2047c17f8b5b0dde04dc14e848d091608b431a8c010e861b0c37187690872139c270852d118a28e449089c303e2041c1e081eb128508b60ec811f0c7d08169b3809a826f13bc1028bab026d08160ec811f05fe026c31f832716b504de0fd86ef026e0dc404d8015003217a42bf85ed00da4a0407741378eae047c0ec82ff013604dc2f4857f0af217b403680ef00be0c441168a3913d6250c50a8921259a0e5408e82051f4d08b649f8a3513ca08b448e4311945627845148917127608b61ca83dd040a0d9a0b4c72519ed04de2bf85bf013608b43ab811f03b20bfc0fd8019003617a42bc806d1522025c1af813703da52bc0b4815f17de0f2c4e141fb8d66121c24581fa85ff1d3c0ec811f04960a744898a06853b139c08f84e10a5a07641258487091612241bc863f0aee0a7405790030f510a76125809b091233c42628bdd00ea16220ecc11f03b20a743a889e4853b076422b834b023e2744377870b0aa626fc14e83c303e10a7608f8a3483f7177c2b541d9823e07ec3ab89e5023e076451b9543146909fe244848709163b9c26185df1dc2155c8ba8a0884bf0d3c1ef8cec83f7047c0fd8a36844709742c541eb81360ca45ce8015003207aa0fdc11f14360764369811f146a0e3c37c88ab0fc207ec1e0835283f7047c51a81d9071e1be445987750ed20d3c0fd82231322057a111c24b0992047c21c809b06522e7448e870f12ba088c23d88db0b11097627682fe83f7047c3b4843909ce138429681d90136005400c8ee707c20f3c1ef81fb06522e7412e81eb125d0976246848b1f1e1b7c2c541fb813613bc246848b07963e3c36f82ab131a2e7c085890683b3047c0ec89be83d708ac04b8b6b00fa03c20ecc11f03b21d5c37785530e8612241248121038246b41c080170b1107660ec811f0dde07ec4d985530e2e271c126812107a207aa0fdc1d903f6093437785530e2e047c09081eb07b60f244c3421786de0e7c0e041fb823e26fa0f5c6ef0aa61d0c24684891e3e30044f28a35135625f418586c7072a2e8437b41d9823e28da090c2490c79047e3aa8753023e085c0fd83d9079204844e0831f13a504861258217023e07ec1ec83c907ba09741ed81eb089a11241e0874d04be31b44c286630e2e3c9c95282a31152056c4a6899b10ee1ed4185812118ca18c44de826303b23efc3198d1683b30c440ec425f8916122414e825f0dc609fa14ec6ef0aa61c5c126898684bf1b1c1258a270926097c2d683b284bf263415189a30616090c4bb425d8dde1234245892d125e1c5c7c785530dc60f8a0fdc2170496047c12e825f03f60a74aa189b885ff1b7c554429d823e092c10b825d04be07ec1ca84ed09c21d342e58cc308fa122437c88a9115622cc43b885710d20a74468892d041216c49508b330bb61c9c1b2899b0986147c35186ff0e023ffc30c87ed1e150a76125811f042e097412f954303f713b4270874d0b96122450f8941138208242d8838b081207ec229895f08420d344d68a13050228c4256841b1dc1097e10b825d1986047c246848b04be0a7450f89c107160fec4e987171f1e10fc36f82ff083e1026204880885ff047c3a6809b084610844af89ad1ffe0a0417f863a883f026c277845308a207dc101891f12be049c46c43fb8716026c20f870307f628a42cc8cc90caa168c4c98a5b012e1f7c3f087f3100e3f5c48d84528b332304204c7e314b50fee243848b0dbe296c3bb88c3187a332214ec21704ba330c08f83950dee097c10b825d1986)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10142ad423586e243220c6c941126224b40c681f0844725a4111897c845b121c2458b8b0ad606341944223861a0c1c4cf41c38b821044525418d831a24b41e389b0831b0f5c1e1892e823f16bc4f441198b2e5482086c10d13d6097c4d9410d821a270c1ea8996821b0f6c67641098136138400a80190232042434b810d0c661a5408f824d031a01f40e1912711c1047e08f818d0387042408c86331849063608481190d2e043424686d90d2a1d6400f824b091612245ec86c30e522e8c9bb411f8212046434b86330d2a026c83d8a90821b138427388a1023e046411682230386026c270801500322a44624807d031a04342198b9d07de0cba086c1c3002a006403e811f01361d942bf8235012e09244ed89b3021a24c2124c2491382282408689408493070c1238391023e046411186f91156215c12489c5138626dc49686fd07ba4ad2124c11f0eca070c3668109023218b415189a906960c74185810d1251091e4b68977021a249a11ac1c3296d063604d811f023208b41118c490386005400c807d152201b42778235055e047c08c82230212092c04d84ed0036025c0bc82470eca15fc2be81ed06920ca413f83910df222a43f98249125a25140c6892e8493057c1e38b7a848f122c244875f04ba4dda111c09b0bda1d94117822b044508d608f8bcf1a16026c1678a90845b070c08c85fb023e092c04d84e1002a006400d8489069e0934116846317b201f4612813915224494050838302fa2ba4124422d8232093437081c30212007c08f809b003208b43b2837f07da0e745ce847b20d619cca05422d8136138400a80190bda0a7462480a100fa0fdc7f341c3821218cc08c4109823e026c00a8019021208b4123863d03861d8c3b0823503f601f417f41c3838613bc1238e5102321b64246848b002a43fc5a742499a1a130c67d4247845a070c0848119023e182414c8297048e09243b385ed05fd092604d84e109ce1d74296806d281619cc077424781361d8c3b0917106ea0dfa116c30506d6070c08c811f091a122c2448293048e08b43708e510c7a1b0c37d82490ec60cd438886d70cc2096c1cc8c771f321f44abf82ed06ca27b44cc890d16490bb61cc957f06ca341212dca3b13d2264c4e988f3078a1cf47ea8b2484930464123822d060a123408f82930c7a026c277801909ce006c24483210d0618ac12d94bb07324c64abf4247852625f2116c1c3002a485a0e1c119091a121c245822d0db2091c72882ed060a0dac36187290ad6046411686d9091a047c12482ed0912091c31e84e709de026c18c86830c56096c728848b060a0dac3618711049a04241a6896f12e6070c4b6434d869a27a44ed936d133d0d361c882790f9a20244e88873137d09fe2d7827e86930d244bb432993d2276c4ee832912a10bb627084e711420bb21a4c97f12f2251c194cf1d20810c764bb89db0616268a176c11f04921d9c08c8247058a0a72124c119045a1b641238e510212047c04d84ef09c2005400c84e709121d74194852d00da09240e08683173e0b147e5424981360ca4246848b06ee0dbc1bd86c3173a11ec3948ba3230108b6084811f013613bc3b18761046a08b440b8b6a845b026c084811f0ec61d84194822d046a138400a801909ce122431e81fb00fa070443588a101dd08b61b7837b22e107ee04d84ef091a139c2448b9f21261a0cac04109823204241e0824919ed042608f822d0ec21d8c00a8e5105da43fc1a4809b046a13b420294c303f60c7408486c70d96282a176c11f045a1d8c237845f0ec2026c11a811909de13b4246848b00360bb420283ff07de05e438d86c30d8a1b7c084831d89da13842e6894117922b52084c3ef080a04244db89c3136224b457585b307e50426202801b09da13842e683ef02f20f0404d8487247a22a445587f310ae0d34086810916c2272c505842b063a19d21a6c92f126a250c2ab8cc885db047c116876305da04621a5ccab05ff026c2f48c4885db006400d8a97296d08b6246801509120c7c116830505260b247f9836b0c7a3944a0382ed0dad08b608f82ff0ece138427388a104590c7e246848b06f20e1480a422d8bda01b404d84e1152203bc8fc82cf053208b217fc4e109ce1d74237852d080d0a7604d801500322a441dc940a845b103ca5b420585b6076601491c48233046434a84e702321384a5e411983b2047c125848d090e122c24481190db6081414e822d0ece007c5ec8f76845b076408c86db090e122c116429d840a046404d84e1002a1d6c31f813707460cb421a840708f608ac836940a840b046410286f10c6a1d640f5809a840b08140ec811905031b6c246848709163dda102c1d902321b6c04d84870916007c31f8075040a08b62de856a840b0de424584892a7507ae3788e4f0a6d0466140811f0136123400a8489040a1d843b283310d12052414e811900ea18ec3158381002e095a08cc11f050208143b28149069a047c102876501361d8419882810d1201b40a484ef04ca304c08c414988e2057a08cc11f040a1d9404d876106621a240368265074618c400f828103b213b42708015053a2a4423d805f045a02841ff8aa90d561b142c49039026604640a4831f03d6247c4a08107138107ae37a88a9116621dc7e9877505fe07aa18fc9091336041c494422d80be1d843188765003e) (ReplayFast.packedGroup 6 0x61646a89f3003601c40c288df0e75047e2838643003611f408f88d30a4620f442187ef1ff623544f985d3044227f410a89fa844301c43a6875b0db9085600d80710e021b1c37a88a911563f4c42b8727089a22744ec82d90eaa51144ff411f8032047a09bcadf1ab1047e08484870912047c6c74019803601c400f81090136121c24486950d2e1a244388ceb1de63be47628f01003237b405f8e3705b640bc66987991dfa3fec2ef889d026e06e40af40198212121c03886891e02190c34b8ec50572042427684e1090e005400c829920d656a40c9802711723bf428085fb0bbe1c7412b82550b961714205946083f706e492d41c383320aec04741958c86001c32c418593fe27f44fd874113b104362638f86803701c4084848700361a5477c401b832a0434243810900e21a2478086971d8a1224779856d013613b400d818522ae363c1178227043a131c4ec81751266254c4fd8e7103121a7a0cac10d00e2042424384891de6141434b86891d8a3c040c28d8f098e328a0c2c1090136121c06980c7184a37b471b8273000105a608484870d123bfa09bc4ed09c2172c1408dba821b042408641218b263f12083d0771ca901c64fc8107021204dc038857d003205a4090848720d6363a0b4c109090e3be2090c109090e122408fc4c71de504362438ea080e304dc084811f0eae1d3c0388587020e05a42ef85ed13f2026c277801909ce061410a810d0242065431f81c303f6025c07480bd241e08820fdc30502121d5c3a785df0bda026c276848d090e122c00c84e700360b0407480bd044205e47c786e1077e24b44a18931128231d449441c3813603c40c68097146e0c742d9893e832b026c27784ed0032139c00d832701e203bc04b80bd16aa0884340919902f10486086811f091a122478f8b0d0c7904364fc8107026e04240c2811f0eae1d3c2468487091612246158f1f0c6a048408695a70c123e3c20a418d8212121c2448d751d82131c75f4185826e047c3ab80710b0e026c246848900ea18f478f8185031a3fcc1118194831b026c038858700ea18fc12681850912123408f809b00e2161c03a863d1e3e04dc08487570bbe17b4083848703862ea40c6819501aa0efc0de893e831b026c2738305031a0bac04b824683871224246811f013601c42c380750c7a3c7c0a781370eae17b422281f3019206544be818d853a27920c2c489091a047c04d80710b0e01d431e8f1f0212053c09b85df0bda13b4243801b1856292c49f83bf030a42dc0bc8175087e07ca08fc0710b0e026c08f80751ca201c42c3811f02ae026c03a81fb020e05a409b85df0bda123424590150c7e2c7c084875d013613b4243801b0db22e2ca5b81c302f206140c6411f8912121c08389f9026e04240fd875d00e2161c0b485df0bda026c27680150462569c1168371024e2c7c08f81c318e62e2c36c8258823f042427684870036047c0ba81851262249449b823f126908b64fc8489090e041c08481370bda05a4038858703f608c4ad3875d0bbe026c277801509ce05649be836f074218fc0e086d90d06094476e81c3045908c6246848b202a0c7c1b9815883f701c42c3810702d204dc2f6809b09de13b427080150ec607ec118832d01e24df41c28235059e47e41f884010e362fcc12c42318912041c0fd80710b0e1d8c1d281370bda08c4ab181c08463026c27784e70d060c8418c41fb80e2161c04d80750c7a04dc2ef85ed03f604243b1809b090e035423781c5077e24fa0fdc763029e005c04d8075026e17b40fd83c1146a25f47ce89be832b04242438ec482d327e40388109090e0d4c7819224826f1154038c07113f1041e27084e7297901c60848489090e3bcc27084e7020e15fc2968109090e04dc0389225184a0d4a038c63f0dbe15fc244819509da123424380150916428411881c107020dbc1bd919f002e01c4140856b15521d847c78169049210141284249813608bc00d831101aa40ea0b4c09b045e13843388b3b246a0324188407180e2026a09bc4e109ce041c2bf852d013601d41a9857b032a0424246848702d2131c1258137046242847db86db042a1da411782491ad108c604d848d0916139c3a18231066905a6083857b02d2092e31782fe82d3138427381070afe14b404d807506a606540b490a1091a122c09b83490e8608c644f9015173e1d9a0b4c57f01361b6c36f8769045e0cba083c10909c2005427383290a5a08c41a586db0dbe1b8c2b287690ec2085421c8259049624740b489c3020e250a1a5c4e109ce0ca4296823106a616240ca8281032a1384273852d06a64284244848d09161d841a58f8f026e46b41a6863c86a7042424384890f52337a1a6c4ef260d0d2e2458489066a07e48504349826e0cd63a190aa865f121c0848cdf050204242438e9d19be13842468b5b04923bdc2b2950504861da41bf824a84932d6c04d85a3032e1da4124893e865317b42f482310212121c19484c71b1d0ca608484871d3a362c0a0891c863321ac0774195890e122c35581950ad50bfe5178a10832b27e424384890212337437786f10de6026c2ef8fc90ec214dc47f8733045e24f4662819519110bb6282927324ce12ca14ec30b135509fe1ee880c84bf00940b9425d8056528a12dcf131e2a392c75b926b1d09092e04d822b002a10145b582568493)) (q (ReplayFast.packedGroup 6 0x7a2193c3271d190e7697b8fe4863f142418f43958bf654b21c7c5fb15a10ca619480d506410ca61948e8e8697541499187291f6e171a194c34b06221474077802d283a0ca21a2c2db25310ca61a583110a3a03bc0b68ea91d420c4428e80ef06520d141a643298a0a0c44194838f056e0e546418ea315ee001caa691ee872b011c261929905b63ada1c7c3110a0a0ca47118e19298220f47ed82b723de0dde2fd82992a950d2e1a58e8e847f40f47488e8909023a1c7f2823f10750d2e1c78107207a3aa4198d077068e39542c98377008e142484f82d12532130c56e834a820f40f40834247815e3c8c9c1855f0ca24422083c395048e3aa41988593020d0cc604283310f263cec41d8fe50733312c7514331810a5354188902f0661091ea6a83111c36388c70c84812982091c41d4395862240f4193438f871e3a3a0f4ce891d0e130c748935f0c8620f47ed829903d10e3e0dd903d068e0ddc1b38ea886ff20ec79d946a86cf057c1b386610a12148c41e8fdb056e0de63928fb509b6068c1a443778622386c70c850509863e2a0ddd03d06220c9c1bb81bb19163aac19a8e9483770c441bb94d506520de426181bb1fc90de67518c8306690ddea6a8e1b1c2e388c70c94c120fe554a1b3c4c31d410d4e90a8588869b0c4471041bb907a20ec4098f3b205e06ea193d4d5064e3a9a1a4c5050692148a1a5c64d01ea3cd21a4c83d1076216c7ed85b90fca197a1a3c3111d4e3a7c70f834589860ce60239596866b554c15b8006866312047118ea3008e130c7f29299107a0b44aa487ee865f1c6415743299c2e3a6c18f8e92864f3a7c70f8eb5063f40bc93894c08623493c190831f02da0c4418f8f71058e0c841938035015e32849094327837e3dea190c00f1ae10c7e28e806d1d410c4600780bf1ae105c6163817085431bc4a9b40c39ff2004428d80c30d1a0ce404e84e5261d0a7679d8d52848f387c11fd531020d06ee8c38ea2801f003c889829c82e7462413184c727a221241cb81ba820b0c440eb400f801e091c6e48c83190e09bc14e8ea90a0a131c98882a1107620fc79d877f25ca4aec70c823f1d45003e123826f053a0c147548505098e147418f8049067a369c04292d502e60414007431f848e0a7475491472576374a123c31f09fe0a741828ea9059600cc7b794190186395404382471c32008c07a800f8082131c24088a723124f44424883d04c20e5c00782790be61db43e54247853a0a4c1238ea8863f3aa414e84c70a0a229c41d881d25ae3cec02084810a3a0a4c1238e9f25763a8c02486432a623864042929924961fac16f812303ae163c188c7b7109e15ba123c4c70a0a0094123429d9d1e3aa414e90d906210a06263802105010c763058b1c86230c44263851d04de0a046e488a700da20ec6d38f3b205e2ca2188c5a30a0a131c188831d190e320c45386432836462441e883b1d2618447ed881d056e196496b93450d9e1c84300886f10ea211c3bc8869115614fc37a85d71896177c50e431d8a0a131c01292d51fca153c41d883f103a1dfc96b8f4d18b90c4618e831f0082131c188431f8a0a131c124431d898e1474751806d1652388a175c505098e4f44a5182730bf6095214ecea9053a0bac6e28e8d0633068445742eb914e20f43c388132256373c1758023006e229c41e87872256373c5fd84c70a0a20ec40e92d7107e1dfc4218ffb0ffa3f6c8c486eb00824f44033827304ea09dc08e860b06323f3412b82551b8e31841a782b30cbe226444087f108920c5421383e68633554c7e68dc685d7131c8c38dc8853b3aa4011829d28524f4214ece8f053a0bac02084c7114e20f4409918706233d8c84f8e1905ff0b4494c42eb80460a74263848127a2229c139883d10763f6c409954b0bf6126c75195312aa6395483b8e92853b14142638e9f0493009412493d085030ae4150426f804200946e4424d8aae4b52125c58b04461622124c273048f553ca51423f8a3a0124754423581d2293a118c1a9076e53aa117c67b28e102d606380b4845b0d141a3876a844f05b471b42238dbe42c2110d2d127b24aa42b0862f0af6457a10fc593117d08561638f70831b0ef48b741179d8a01b471541138c8617e2001c1170006044a0c2c7f3288d060600a826f003905a60418b132601047e0c091a725e9042610f87688137014428b84ba80e30edc158401b81ce4e8200cc2b107ea0aaa00bc3f528c1005603886970136047c00c801b00e2042427784e1090e1a2434a8efb1d8205a41398015059e47e4a5b83f70f41005603881090d2a047c2438ec10032006c04d86891df605a413981f709c20054773844d056e0b140508989296e1d7ca158235002e162a0b4c4890212121c7778d8b0a16190c0c281691dcd061608484871b16113415b83170fb21dfc0a084890212121c7778d8b0082008c0324169891204242438eef0082138423e941b26ca3bdc73680230282021c2c9924d00c9026e00c801b03ee01c434a81690135047e00c801b03ee01c404d851d023e05a634b80f0823f061400c801b00e2042404d84ed09c2121c08f818d11aa27cc11085d302d2172c0dc809713160adc3448ede831b042424384890d123bd42638d90830b147400c8071030a1a5c0c6418580e2235410a869d0e9a061210ac0710212026c24383311d89) (q (ReplayFast.packedGroup 6 0x376a1a3c00f006e0d1c3058d3f05323fa4889851d080d0fd61ee80af05da00dc28e8dff0c160fd426384a71a760a64889840781da112403f43f5808e4a6416d91131bb10f7605782ed0a0a12046d88db50ba654549db860b1b4a20f442d959b1a5642147f484e50a9e058c1e8d2dd1b550bb61e883dd080e11542e993b710763cec7a182d10a0a4f943218843112a4a14042883d1896164440e8813008e3f8c23d8299086a2a1c01784550ba64edc41d8f3b0a0a4f943218843112a4a14042883d1896164440e88131fb6216c4228481008e102426182ed26b21844243816307ea155424a8772890f301c2aa93a327b510d60238dbd17ea130c17693db26b2184421a44558ba64edc41d8f3b1e860b4428293e50c86210c44a9285010a20f46258591103a216c0238cd31fc637546018db92a16130c176815f08aa4d6223dd59b183634d222ac6110aaa058a204cddf22a60fd2203cc1b1bdd0f760238085183e37fc6f584c3063e10ac7f292991bb234ec41e883b05a2204c6258f3b103a0af49ed858d25ea4d649bf85fb0c1218146e0856d092e102436143d19b6206ee60d8dac826f003c81e83dd008e0f442e98fe3080e334c9db883d1076216c7ed8f3b1e860b4460d8137053206ec72c954b20ee17ec1fa815e826f115414981372a9641ec83b86091f3e1a5ca66445595be35d221ac5552745101e1ee804707a23f8c2828455183639cc21a8ec7059603542034435860a41dc21a4455808e306cab58d9087a30f7401980af1e2a11ec22a83d11d860b2c06a825b165d0f4667182990c86011c019902f07ce0b6c3c987991e763b6c9ef8fdb112a20ec39c8eb9276e183c2e8863b0bf6195c38e907b171e1d941e8845f2609115622a847a88fb130c12ec50504ba552a23dc47b15be363223dc047010a130c18f842b1fca4a646bd8be7107a20ec16882cb0526204c6258f3b103a552c155858d25ea4d642fd8609217a357c2b684970813040472b43dd8a0a12041ee847b2a2a11f420482cb01aa306c2038e0888131414240951518363824712914d081111f62e993b7107e1dfc60d93f51a9111ee60d8e3887bb38d472483dd08ab0a64261935f081b20f44098395872a552a1eec4c326be20fc3bf83dc880f101c19441478a0a003c28e840d08aa051c1a38e01009200dc6ed8d3d0c16453414c84639f9a057a0a3c505090202bc28e81470092106c6078dd5068e54548a68d351b7a377c00ac02f171e542c00a862688af112480b43d787ae37b222acdfd081b003c22a903d0a0a120428e834708ae0124a8a841b0819115e28e8f011b2e368a206cec5081a39c222ad03d001e147478a841b15be543c6c641478ba614746f792e300da2c5441e883b107e0c1469f8813103a1dfc0a344519fd201f4224cfcd28c2095a1fac72516920fd221acec7229a3b7a1e3c59d078d10be28283ff9fca528c1ff92d488570c7c321850509864d7c4218895250a0094a478172884f0b1c1c141fb89fe07ea20fc263111e226c30b441b809201b21ebc02507ad10562fd864a881f3d0c1689036881b4534201440781aa101a205c0c91d89102683b8e2e880f0b340d68aac880741dc0af44018d12470a1ffc7e510750fee1c88f4916710fd6392904287e7493c6a843ef8dd61bb425743ed876e057a1f3d02f05b625221f1d0771b09051e2618041004a40449768069028e126a0b9c04726be20ec94c8f3b02e6492a1f0c01324b10f76a378d4c87af05048084347898e010435b8b46864300b405f90c6853b021c930400f801e3aa20b2cf370012059211ac2c92b1907ae0de8234820f0a7c018860b04aa3fa412b82c928c1003e0079113068d041614e878480ab011c042850509024d7c11f9299107a20ec16f8c4b1e7620742c7924b0962048c082400f80aa041c1908347001e07aa180d3c902bd07ae28e80ed015e182c6b8801705322b8202ac347001e0c846b8804b006202bc90184d30532182c02a906b029e055c2bf81eb28fa482ca9c830087ab0c4c3d1918e802b00545c34131802a04c21e8c01513290f3e00a89e6824b005409243cb802a53ca1e4c01529e90f1e00a905687730054386439f802a13ca122c0150489007600a801c86430ee4748800f068e0c841cf816d1d1a190c348815f078b00c430590448773003c1a38321073e05b415c8eb71d66009c1d6c643010614140aa839927390e7e6b28d730c860ae4041850521b235bc01393c325b60e6628084030f090d9e0c78e54802f182c324829909a6526c8428fe904524d8c27184e528c2005c1d0840d21f6463c3a4871a869b227c8c7434786420d1c190800f1d4239a415c8d65005e0a6462b4347a28e3a82198c2bb02bd09762fd825c86530a440178a688643041c6e8431185a24f2212dc2cd155a0a4457983f720f507a63078686820f041c27f8329064200b49aa4107a07a07a41948321165a041a0f4c3290642041c1a683111d5202140f48331059a2ab40d68e550b26096c1cc87931e860a7c293425b9caa120428e84c3047e096a198c02d015e0cc4644829f058251cc0df807b00fe4b4c800433183d20c9e26192fc847f45ac9af41e9808e3a7c261929905a206eeaaf921e820f3aa40dd8331020d06ee7548e8f020e0d341b38346820f0c4419381bb020e08fa0ddc311064e0c840dd815f0e4a) (ReplayFast.packedGroup 6 0x22548f5866885ef01746f640b58062031c3dc82f903ca02d2178cfdb10b61c947da81a30c250bb60138154850b564c007424980ba376a0fccfbb1a79051e2f681530a6e051a0eec59321124c920a3c4ab0d12455c8c0856d0a8612dc307867f0c6a1d0c0fc9108826f101420891a28203017469e40d38572498a02ec4ab00ba13fc069813700663dbc87c80d52576051a069c0d30986040409b8ec4820301740ee941b020213fca8f8b1704670b14016829904aa41ec304835d050a0db4181937f20ce0aa20eec1370202034c26184c700ba12ac6c88bcd00660c7421781b50bc22d14159805d09fe0214003902f2aa21e4c38e8c8118950406080950f00ba034c08090ef02da130c71b805d0956506c0078505008e427c168815f12923d4a080c10101a504de90e805c81a70174a8f813680bb034c02e8089095601fc866903d07e9034e04484ab0466034c03f810381b2069c8c240d3811212ac03f8249011212ac03f82331cf6069c02e80d3244e38d2069c233034e034c02e81031b1a0d1c19c8efe820708cc0d3922680bb0224255807f219a017404484ab05e212ac06c9185034e040a02ec08909560bc402e8101a07a0e5202ed03d05da069c73d90a320ee0dfc27287a10876017497f830320f6552c1b7937880bb069c85184e50f420ef427181dd06fe39ec20380330a0a12ac17b805d003a04047c5837f214613943d0843b160230e48678649199a4ce2203c1a7008e4a64200c2d106fd0ffe0a9804d2302505c8ab4395898e130c6c7437980464f448c482730c1e1a2431e43218a0a148c41e8fdb008e0d141bc4137806608cc27f84ab026e3dbc87c83fe826f0c8409b8e6086430e5456f8320872b0e5419081f7046613fc7b780d5257612ac18e4395880204dc11984ff058a101c6be8ed7271e4d7c41e8813072a05b471244079afa4b3c71544018642141499992f487ff035495d831c864308cc255832b001d04de81e84ab07fe003c56f823328361414291883b1e76210c7fd883d10260ffc09b832108020e547324401846613fc58b85050a46210c7fd84ab07fe003c44e82d1080238240238345080d1006282852310863fec25583ff001e4ec4139840c864308cca0d832102bd0e5601582992a8d0c86282852310763cec25583ff001e4bd441e82331fb6210c7fd8137102613fc9d8889d04e62c5c16882b7072a427c5888e38826f00cc18284ff0a3a04dc6ac8c4926a904dea0d84ab001e0c1497a813708020c7209bc51d026e01b41904401a80622721ffc233065706d427f90a2846740f41198efd05db0224255807f05da12ac081c0d91ede139482682cb0066493c88e918b05c61aec356829320f63f9c1ae837102060074a4d805c85db08cc04484ab00fe0bb419580f5031640f42c98505090208fc8668ec71aea01047b1864d1e6a3892195d03d1cb10bb6176903d0a0a148c41e8fdb07fe3824023832a87ff03047b1904d1ce6554c732432b868a4a64168840685db14142408fa50f5a0bb2175c5d3001d098e0d98fec84670224255807f073a0924131844901b246140be803305961414119935f107a1e7c01580f529460bac2fd829326e24f841a7810f027244d46cf423381b20cac16580330a0a00aca5182eb0bf608cc21642638492011c06c8f6f09ca0b2c1314249873a0ffc866824887ff0ffc215847d05321002216cbe71b4211cc6a643ff8a0a00ac1ff4263a9224a620ebd24b1e86173c9ac842d04c6048c0eb92890f6d11269278e0e886b11e485f442fa1de40cc6a44409a5763bfa203d09f1ce5100628e806d1af6353418f83391b410fd626184c71b190f760fb805481a7034c8b043d7804a131c217437faabe428a1a3c4c726be20ec79d915b08563b0a18ec0332836051c254831c828f506c01984ff028e0b2c149896b1ede506488c907b0c1218141ae837106de0db402e862b003a040c35d90670f760c8c31e4147806613fc007851d028e03bc9aa432195be351a0a3c51d00da2b7c6c7413795be360203fc137028e0bc403f92bb015e0a643058ae1002e1474076825d8c163fa414c802f0096115a03fc2f1001e097409b81470ba6141429292bb00fe06ee2618dec80ff06ec051851d01da20ec79d850527ca207414c85d326b201fc54e8a710afe2a844258a9a83774aec19081ba85e304dc0a38d3d098e003c12e8b4710760bc409b8147068e182c01b84a509be139420043479a7a174c1eb42f1801e09742e985050a4a003c09b8147107e1dfc17881372576003c09b814704ba14141a38d31229a54bc6994347907e1dfc9fa800e8643141428e806d1baa4534a978dde85e34fd4695425d826e37f40a3c147001e09741bf85d30a0a149212ed2bb207a003c0a382f10986174c282825d0a490bc60a3800f0a0a49b460d825d84ba3d8c712425d907a1eb42828481229a0974176d3e9053909767b18e2f1c12193496e4147801e097481e8033015e0ce426184c719c6363414c82ed1d8603540a382f123c50bb614c8ce30066427c16882f705f63d0c90a8799260a3fec5c783dc84bb40f4057825d0986131c71a8ce30642363212ec34704ba0bb21eec89d1db5097614c825c868f4aec12482ed9ec638d2124c5050a3a01b41248d4c828f0a64165868d01aa0cda09bc00f015e051c09b82ed07ba0fd41a38cd32226)))) (q (q (ReplayFast.packedGroup 6 0x59c0d08e348377040402685050a3a12ac261802900da034c65d8c33034201dc0cf8193049238a2080c04d0202490c7628101009a490c0238299005e017428284ab04fe0ae4047878d0f0a1e1c7f78f3b103a20f47a1924b0a4a0b4c11385a30376054c20341bb838e028c28e800f015e03b4937820327fe0c746778e730376478a18ec6891ca20bde54c8b4323c5089e2558101009a0ae404785050f0e20f4292822700fa003a113c04d2486174c77e410185ee130c76284ab00fa141402682f709860c74255800f044e009c15c808f0f0e20f4292878921861e347fd8fef053200bc0259007020247bc2fd8ebb003904060808f0085ef013428282f71d8a314c026431d863a130c19081671c6d0c8618e84c3009a1414255800f1d8a0ae4206431da702013217bc2b912150a5686e800e8493057c0b7800e83f301dc963800e83c3066c0cc8eea837716748fe416f83c20a64017815320d64c14027846906aa2ef203fcc57009b01fc0264055989e5332026c055009a01740b7959b1a7905be02a805d00be05bc14881bb060a01340fc80850a0a12049af94ad10763cec40e93e526b214fc2b788510f9e09ec34b8b6682df017c02e8299037601340fb851d03f2028c02e80ed008e0154282935f068a29c441d8dd504f63cec40e93170f92492c60e935880ab05bc02a423f8e5248020fcc1f900ff436403f41f980ba36cc02e8ded02de01340fb805d0a3a106c700416f80fe436402e81bb00ba05bc6f692bb00ba01340238c27014619840fb80af0a0a147407683d70a464a6469e883b05a240dc01782991e764bd46e181e98776478a0b7d2bb03d201746d6805d009a07dc56f816e83d3017428e81d780da36ca0b7c1011a6901fe02681f7095601fa080c04b005e415400e816f20bd013608092bb009904060268661020207a41eb84ab001e075c08081e91fca20ec261881d26b215b402e850507ba34f20f4c2f721b2075a0edd52f02bd075e026866100ba04040eb84c703b607a45948dea83d3092402e81db0202075c2638047009a0e7494c82d10c9a4f246ef94650641076e08081d7009a123c01b86490c16480c252855f0ace131c0ed41d78956003c02e81d700fa34ea0ebc1e9020212ac007805d03ae01f469841d78956003c0eb807d805e0a640a983ff00f9075e026864d008e198402e85050a3a12ac7c392990a460b4441e883b27920aac7ed8f3b103a34cc15987251f6a136c1a4819103ad07a6026810100ba182c0f490291a7507a6305804d00ba07a48148d3083d3480c2b3855f0a9e182c026864900ba07a41688f430f260bc48148bb717662d4c69941e9806e182c25284e509be480c2b3855f009a192481b8f8f20a5076e27284df008e11dc94c883b05a2207481b85cf1f1e07a2086c5fb2ab9040608083790099040602684ab001e017428281011a5600bc14c815300fa00e40868dad09863f9441d881d22b212c2086c2990c164cea080c04d0956003c02e851d03f201b46068c0f03b634d2026c04d00ab0174700404d8956003c02e851d009a039402a8101098e436486e8f8682034d7c41f877f107620f4409805d21b24374080810d085637b2086c81d0a0a4b5c2b6805d1b5a4ea4a43854f25390156255800f009a039402a4107820e475202ac4ab001e017486e9113021a0a5402a8db1085637aa02ad35f107a204c02e8055047d0a5602e8d3b00aa34aa072c2932a4d0136255800f00ba10bc07290d907a2376c14c90d90c86017422b84c31b5a3034607902f02a60c743c9906b056651947ed804f009a4f8414a83870bf611741da86570e3a4d2222bc05d0a0a148c41d8f3b103a40bc6d6850502a641ac01c84b10ada0f7698b854f08ad0f4602e810d091a0f446d4842b1ba9043628e84ab02190f4602e84ab001e1414291848d107a20ec41f8041102620743bf8345096236b42b693a9290e153c09c85e10b09039602e80e5098637b407284c70202182c01b84a70956054c2af8ca720d5039602e842f01ca0f446ec83dd1b510f469af883b1e7620f4409805d205e36c411fd1871b590396217805d26be20ec40e860b01ca123414c908509ca08fc8a28da8847f4d7c41d8f3b107a3f6c02e8481205e36c411f955307a23692072c05d085e46243758493180603946d4449380ba10bc02083451b65123602e8d2b171a34c2217c51d00da01746f690d900ba10bc26381671a7910be02e851d00da12049af883d1fb610bc6f58dd5047e554c6de92c71bbd10be0b3848100ba123430591890c1e008c21793d0891b4d7c41e8fdb1a7634c411f955302e734b49638d3281cb008c0b940df853e00c406f80e4882b1bb425b416383361c940b184152295122e1dd84898ada30fa243c479234111ce9f7847288fb1a5c533447b8d624dda230c68d060a24ac14f80311ca2118222bc5e10b05115699f8789102a0f4c2fd8785103a02cc31b939e88931414261802901a510ee0c9800e885f09cc31d442dab52003a206d4791df9101e0fb91570bae15b443384b710f6185c7df86450cb1052e38e814a872b4d4403b43478ba6066ca5c427f8c860ae40418505008e40bc16d8fdd0f261e649ef8cc70f0e3f6c6258ffb0a4a023caa88705062a507c367827e86731c943098690863b190c02e8c0b0a0a36b4817819505b62bdc3cc85fb04e6) (q (ReplayFast.packedGroup 6 0x57c39281a5006e182c0f585b9298e077c792933b11460a5c1ee41eb8a9e480a0ddcd151a2211c432491a324061cac8c74017802e3c3c7698dfb1d5e0ae4a10878d1fde554c77391ef0bf6110401b9044802f3c3c6fd8ed31d5e0ae4a1087890efe34546888f13037607ac72280ed0c16005c6cd8021007611720f5ced31d5e057c2268f0f1bf6066c15c94210f1a2004392906483773c4c7878dfb1da63abc15c94210f0a3cec0cd84571c8a06ec32682c325ba07aa0ddd2c51e0a06ec1db840e88af3c3c75782b928421e243bf829b1e0a182c22b8d9b0042010422ed33b04e6425a22bc60b210511563cd83d088931a440af444181e20b0c53f443b8a1e48a2217c0250992528a215c7a529c1106e2648d9e881b06a491d44098ae612e21ecca9907b22a2a1ffd0cf00a609121e5c6bb07fd07860f094e68027004c1e542958dde0a5207fc29901fd08fe2cd823e84471bcc111432f89e20cba12dc0d504b5101e2648b1887bb32741ee431b8a0a4172132c31b04c90a9e28882a6856b0ad42b443b38d960eca1ffc6b511090fd6283951487bb4fbc5d343d780662c721e8c0851071054614c802f260a43ec0a880ed09a50f3e37787150d8615242a285868797152c1dfc3cf0aed0eb60288f90873b38dc75081cb1ce10e1e28b8051063a110ca3e437980a20d5618e8344869b2d7c1a24349aa6a3a3a1a2d1f724920e1a193c01304a10c6618c8f6c864304bc00e431f95fe2b5c1858aec863b1bcca694319888a110434142958db63e4a147c5d31ae10a1602b92b3236a03c2141c80f00b20a2c995428184e6019213fcb1b016d09e62e981cb10bd0926168868684633f9c8354229809206ec7574227898a115210bc0271c7507e638e91a283b71314a1a41bb80924bd473e41818cee0cbc1cf416f869e0faa0b3c6bb0d5a15aa02ec02524a2126a026c0bf1ee10126024860b009a017401084c7009200dc28293cf24c609cc1598254815b09cc7e6405d8092017402690d9015a059c0b78da104fe444c6bd416f8092444c024805d21b2059c9018be717ca19248c780370c16129426f804d004e02b46bd939d0f0a3cec3d18f4282cf01243058f810a9e00dc25284e5015a017486c804d25b61e143c58f3b1eba3d0c16893c928c60ce40af40ad815a017402490d91b3d02b60249113009200dc30584a509c6017486c80ad009a141424084ab25b61e140b38d451afe190ca9886912b5205bc6aa4167809a017402490d9015a009c15c83ad1b4502b695d804900ba0134056878b1eba059c5f28be71a9a146c17e8649069a480a0b3c04d0342012402e860b1f02153c19c81db1a9d02b601392db273a35ea024c0ad098e059c02481812621059e02680ad0502008402084c70a0a1e143c48787103a1dfc41e92d7273e4074033935f072e098408e82790f9221dc7c486a6809302b4263850500921dfc94d4163a5763c02024c04d015a40b415d913302ce06ec0b18049220e38ba024c163009a02b40b39133205a131c020901d04e606ec159804908da549c61c873500ed058e0268163015906ee15d82810082131c2558e2502be47840fc4181809a40b40108041098e020c2828481107620fc79d881d045a1dfc1f792e482cf02b402684c70a0a4daa0b1c4ab05090416a85807681cb11b417394832a4e0a0ca16828f09d64652056c05d1b1e01348a3805d1afa11240264049809202b40728efd020a0c7c1eb4105809a451c65b8cb3049e4022072c04d063202b602e804d015a36341fa833d009a00a402e850501a635ea056c04900ba0c9c6c74049815a058c0828e3501ca058c0828e350a3a02b40248408820b013418c810502c702b48a3804c815b02b4026851d020a0a0408b410580ba363a056c04d0a0a1474261802900da034c8d78e2880bb02b402e84ab057a0a4401792bb27b6094434b8609042e0d72056c05d095602b414a40ff8c1608a2056c0ad00ba0b240268291020a3fda056c05d2226017416483050ff601348a380c9052200bc61c8ff327b6520c3288b8f04a20b8c302860921f60e1c36180ff079501fe0e1878b1eba0aec2e9816280bb00bc026807f00ba0a64305819f08c5017602e807f0c160a64026850502a641ac9f082b3011e1e1440e829902a641ac8ab803923d9017603f90d900ba013428284ab001e56a476a405d80fe013402e850509560ae404787850f0e207441e85250ba202b4023827f0532182c57091ed216a0a6457290d90146147400780ed0ba6005c78a40ad80fe02b4282804d0572023c3c28787107a182c14c85250ba220740a9906b007247b42c440ad8a0a013403f860b1fd2153c14c90d90572023c3c3883d0a4a1e24861878d1ff60174255800f0ba6009c056816700964d8c95e8e0e82cf182c14c802f200e3aecad1863b0cd60604344862a815b003c2e9851d0c16421426f829915ca4364723829915c200bc0258acf20d6401c0a781571d7602b431d866b02030604315407f809a12ac080807f02ce32ec65681a100ee067c0c982491d85059e03f81670202013425582b908760a640d08077033e42cc3c28f3b2496071cab98edb02a60f84872407f805e0a6403f416f82be08c40074167837604040268227063a059c61c8c3700ee067c0b78e2e863b040402684ab087502b690580ad18a9089e026805d077e) (ReplayFast.packedGroup 6 0x5c05a82f7077210140778099035b0f1454f409991f223dc54f83790ba62aac0ff83cf0a0e0fd46f8914d02be0b3c04c81ad085639c20ffcab5095619843108517088645cc9958ab316be519c984857d154e291457588a9116a21dc7e98f990c3618541b286a30e7a2ae43a3874f0eae07cc22c8ab71532299c1ec81fe880b005c11480b505ee0ee496284051d423acc7108eb70a120b6c3218456880b005c05a82f707724b141148299079e141c321863d0c1e10149fd8d1b1c8e18fc91885fb1d02065415b8402880b20f44218813112a101416d8eb8880b38dc0f48e46879f392c78a85090d5e45342018e848773003c18d80491e1238fc8a6839f82be1abc83b8e7685ef02d400b806d05ee487467580491de6015c019911726d2187c626832085ef01b405a8017015e08a477e8ceb1d42012477980331ec64f048a6815f059e445c9b486250aea503a114d03d0169088e27e851927063c8c02b8f730c3e4da4111857b0c0e05461dc85790ec21c4c1e7839e816b005c05a8e8f1bb608a471580ed05ee4364762840502a235f2202c04921da3b3217bce8f071a3b52133d2c51dad09861138ed684533a3c0248ecd1bb6028c02b8117101e3b5c28395a921b23b520a8c4c90ca502d600b80b502a208a4076826121da099c54f840f056b0ae415a84c9267e368c5f48d4f0f1a1e145ca8ffb112a21b215ac2b919ca38dc7808d8f172a44ac3c688951ff61e146728e3710da3c02130c229009203b40578ef3001e38fc18d8d0319fa34046fa802901a6055415c939d0232174453f878d0f0a3fec44a8f3b0086064c7868a5d04c2057c226802f05320bda130c733080a1da2114c0af00da3a846f682b900923bcc11480f11b1e29fc959912b05a21e347fd889d0586057a114c0491de614646f682b9258a3c0432185df050e057c0c988b921a20ad20a8c0b5002e0984076804902a22a7c13390ed06f20f14114840f9bda132469e4229857208a42849478878b3a842648d7086f3106c77e428796be2eb480985730c4a187c80a876908be11ac1bc4267815e4cac310851708124c2431a8b5f078909860368ea11bda3bf415c804928f23bcc14d93c0816b436405a423f8bbe4d4c2b1921b0c06181c11f8b630a9a1b0a0a3d0bd258102d600b80af028e03c402480b5156a0544305908f1f02568c557863509be157c2b38287052e4b34378861f0d860d1445486fb0e8a10747e9873f157108a67238e4b1c4236cc2839478844f203c8b986210a2e004437985730c6a3c9433e910882a3003c7848df5063651ea05ac017028e012407880af016a0544a76851900ae4da47f592950266182c867863e82a321840078f0928f637d205ac29b29f602d20a3c01700621f7405ac00f00923c246fa82eb0572066ca1094790f1a135426b8fef26063d7a00bc0171df2051c05a832b00da39147698d0f1a2634546888dfb00520ae4046878d0f0a3fec44a8f3b00863c4c2248d9b044e099c78240438572190c16d850f165600047ad8ff1205e45f4a0f866904c24eec0218431232d02d60a38ef900da39147698eaf02a208a46248d9b283600cc0af923f016908a60a38ef902a213fc769806d1c8a3abc1148f1305b6143ca0d815f056e1134a1181cb20d2428a114cef9028e05440368e45258a3c142868047053251ac3c98795102620842ef863f0c7a17ec307802b093a12dc2a7915482a33b4c0368e451d5e37ec5488029057202343c4877f04523c4c0a88d9b0076177c1138f050c424cac31a82730bf6019442e8a5884530ae4014808d0f1a3fec16d8a7f113a54720a8ced31c8a3abc6fd8029011a1e1479d878d1002345468892c51e0a08a492581c7081e406c1d583bb02be559422683e90e3a177c807951929360e940a84267901e4cac133805908ca1176867874721d1110693b91752301051e78781471df201b4722847f1da6110478986430a1e11746cd915b0f263f6c14e95532a4639f222ecef900da39142208f130a1e3b4c16d86431e1e115e14c863f0c7a17ec30785ab2291110677c806d1c8a3c3c0a38d151a22115c2208d9b004a1984042847f1a1e344c78281190a1a51ac3c9879510261dfc4108c5b09361264986939f0fde17fc2a88647252d115e72292c51e0a51ac3c9881305323c3c77c81e9a1a645220a3cef900da391423f8ed31a1e344c6fd802905724e743c6878520de3fbc7fd88951e76051c0f48f132aa20b6c7ad8b2b07a23fc48be871f0e46507c02180450bfa163c2188f4a83d307a4224d2c500f9051e77c8ed31bf600a49ce878d1fde0ae454881471e26554ca8e8a7e828f37ec77c806d1c8a3b4c15c8d151a22051c6cd82271e0a11063108517101e4cac204863500b20f16304908d219d089e286822683d347648d785fb22ee04620a3ca9100da39147698dfb00524e743c28f3b0572345468892c51e0a076411482d1005e0a640f49036802f436400b40b5917a39f200bd03d1e1e37ec00b81471e26190c22486431da637ec15c8471016a366c01081bb83f2140205ac0311da637ec68a8d11016a391459580010bf602b20a3ced31bf6051c6cd912b0f163d740dd815f034a07ae0f58338828f3b4c6fd84411c8a0ae49628f050a1a011c1e2815f034a023c3c28f3b103a3d0c16881468883345468891cf1b3644ac3c58f5d0376))) (q (ReplayFast.packedGroup 6 0x379c2f682932af23fcc1718e9724ee092a063cd8f018e4b6c3c28f3b05260b2471b852720e9031e063850700920b242d1959905ce2b9c88e82a90c820eac1d6913f0f0a41621d6ce6b223e3952063c04925760b247518d911dea068496d911f0f0a38e479d850920ea0b4488e950b055219040638e728737141cad4438781d23ef21c1d2db0f161efc10f8f451ab10de6aa982db111a1eac44e434b809237d203ec34b00f90dde0248df28697054c0188001075a18c4319901309be421219ccf65077604ba0f4d4c924c606ee2838e2c82a707a40a985e703750c860248ef28637086489442f98572023410cc78d04321e120a9cf030bda054c2c4854322ea17b40a98589053241ac7818543185e4d8a17bc68900010ad60248e3c850f14248f842658e3a5542130c64d268e40da11fc0491e1508be28491b88453072462f42279b06023a111c6f1097d054649581508437146c02b862121c2130433f84452a5108667fd88951e76010a103d4ed19b9080681c838683ff43b400741fb853208a20fcc299224106ee01781530375078e8ad9271276d0776aa5907b20ee44920ddc58b037616220ebc47f08aa456a0e4c76908721d820ddc543077d069615b819482a313ec11f41498ed208bc3b3413780ae4da49638320818f0eac89f4017834a005a060c51926d2445c2bc857b0bea054412540998df248f4575839b0005005eaae83390bf645b2000c017000202640248ecd018e03047158509207a3b1497d8d7d0992009401d8b9925aa2f149e940c18146030428c8057022e3dec7f5880f252a086c10c919e818f000400b80991bb6031c09b8ec5029235f4a0584c9153d052e310932b0c6a09cc2fd8406829301240f48ecc826f376c0248ecd125607dc09b8d7d01d600842f682271dae2aac55a81491daa0ecc2b18aa6829323e49df92db0342057c3c28a5d2a6206a4730413780921f7476640c780923b3465f892b0146015c08b880f164e3b5c9b491171afa190c312861f004205342b980c708ca0cc40dd40c788e207ea000c00101320cac00b8049026e0264063814501d607746fa831b1b2a3bcc15c81c8828b07a403e40c7802e012409b809900da339c6f68ceb1de60ae40638d8f22561e347f7814d222e0a6c3128f0108ca07e4aa84137a1b200060a581370002026400b90cd03ae051478a8e471dfa413c6cf414583c607fc284803b02921324012825f028a4b520a4c1491e0107fe71b8e4b0bda11fc26480250a0e27dca568b970b4a4b520f1c04903c6353c6d181490072053401985ed1b1e0b1400e81ff04e2155c83b8b77056e057a0ffc2c50066151c5a841eba3be41ea0a6c14d0aea455a0a4c64305b63d6c9ef87930e723f6c87495530291078e6ca8e3f1de6413c78641d7a19a075c407803903fe078c30e929883c707ac28b8b5f0c424c2420484430992339c0f141ff8a2e2d7c31093090886310c232845d265507ae28b8b5f0c424c24204844317d6078e232863521d21d1c22041d78092365471f8ef300760464acb414b826e005c000809900da33ac67380c100923bcc28c80571fd64a540f19117053617b43128d08826f40f4000c01703ae052c000813701d6077654f840f153e0ae415a8a7f0c422c3499541378002052c0eb809900da53b46738ded1b1e44ac3c68fef222e0a6c9b486251e0215d48d4846503f100060a5801703ae02640ee80eb0002308c6d98d3d044e00ec700864305b6044c54193df0c1e1ce431e826521d100060ee82b914fe07fc09b86430002391c34895a3156a07c41218a8a826f0ae453f8f151b4644ac3c581a11eba297409b81ea83ff1884305863483bb0a6c9b4911729da18942ba81dd18462a8a0eec29b222e18949b4857503ba183ca7682b9006e40acad18273052e3fd487082d1062653e475c41fba02a468a0eed4ed1a4a2a8a0a5c01703ae01246fa8d950572052c779806d063607220a5c01703ae01247848d951bea44ac3c58f5d0f0a3cec15c809902960c6c71f800121ea068478682d10c9a077473b807103d707ac0af414b809237d47848d95004244ac3c68fef03f63c349df814b235107ee6fa912b0f1a3fec15c8d0319fe146c90195a30c9209cc1ea41d7813207a40eb4001800209cc16d82b9165617ec31c860f1d72224444b87870f3641ca0f4c02f05320eb2063c06d018e4acc7f594ed19ce0be417a94a88297052c0af41d780fa026205ac1d71bd9026600b80b501323a3c0f481fb1afa487476281170992009462485090bbe48ac54e8e61040e06bc52b41fb83d202bc02481fb1d9907a674780af1daa0d240ff81e91afa03bc10087a51d8908060248ecd1e463dc42fd82b3248a09820f4c0491d9a0d2476a92c51dae4edc41e8813207a07a476241ff815e028c08b8223035b0124766409983fe026417b80b5002e0804710828701de48740d6428799364b141a58eb706ee0652100c01703fe026417b80b5050e03bca0d803302be48fc22681ed1532299c86d85df148a08045554287815e07ee02881fb053241ac31f912520f507ee2ef81fb09d20a1a1a5c2b3056e0e0c0af41ff81320bdc05a8017001e012471f81ff1b2a050412f921d1de507fe0078049015e506c14c815f056e07fc114c6050c7d07fe2ef8e3f1a0613fc626834b03da39dc0e5908683d30a640f440998452) (q (ReplayFast.packedGroup 6 0x148c41f877f023610bc01292d50daa153c03680ef0b162a8409c934100d600fc9b7411b819a14740028117004a1324247892b0bce051c0da80eb25aa10bc2a785fb257e17243978cbf21020bdcabb811a828f045c066851d000a0094264848f01d64b542a7933705ee147403680250992051c19881e88237147403680491c4e046c76741478a3a01b46ee811b1b51045e08b80cd1da9045e0668005004a1324247824d01d714742848116819b052c9278005019a01241068df4819b24ac00281470296033428e80f9041a53f2066c0eb001e11cc06682e70d2e121c0a881e509d602ea0a8c2e708f21a5c8749199056103ae10684c901d637946e840eb80ae03ac6e880cd25660b445ac958881d705440758dd282a30bcc811868d0435052e002814b257608bc1c7842e82970014264833d1b66001408d80491bea052c700411b8c86141c264935f10862254942883b1e7600ec1e6825f291e4a64896811b072e0b7c16e8f74828f051c927815082c3015c13f84ba82a305440b080491ec238fa0a8c005037605840e984c91ec205420e9c00503a6051a0a5c68d029506ee0b080490375074e06c803b09920b2c346829305fe0cda0ddcf611e1106de149932a82c30584002822f035b0094264824c82c3391c0028147225e14242838e48828f0014106814700923d846fa4151976a003a0a3c0051256051c0a8820d0a3a01246fb8c1701f203940074151841a0ddc4b28025099211fc0248df7182230546d7935f010a4b5441e94ad049e3f6c2d44147800a051c0a8820d1c010546106851d01f2447c6e84147800a08344b284c9004a0e24a5140a78ca20b0c1298160800b00140538ec4825b2d7c2508146800b0014053804902a23b32002c0a7000a3b52053c0a71b1e029c09683ce81cb03340729106831b0aec10b412d814e00140a88d9e814f0014053812d035a0c840c68049249e38fa0c6c92b243a012467d803509fa0b041748539001e0a240c68e74835b3d84096c0a7249e029c002903d1dfa38dc78084ff025a058e0d79222825b190c87e850909fe0e740f6912d0f263f6c3cf8ea10596506c91182931ce2057c0be8e970d2e17ec59a8023028203d432b83df021d029e02480a712560e0c05380051256436413680491e11029e002892b2226029c7808ded037604b428e80f91d4104b602481f702c6447c02480210bc20334103812d08da06dc0d6412d825a3b620ddceff0a3a06ec07c8e9e8377012488f8ef0835b08ec78881e505164f1a075c5e708f21a5c02b94e3233d029e88981ad1e02029c28e8386814f14740748ded0a0e00840538e191c5e190c15d819905de1404a5c85fb0e3a174434b8e9714fe0c943b440a782be0aec01080a70ba2190c34b80eb14fd06b6495800522263c0477e8ded009206b477986512af233ac0db85e1221e3edc53e41ad82be0a4c15d958305dd04b632182bb28fd04863c6889516b23ae2060d01b118e0b9406040eb8d2e008428092650e3a17ec3b483251d2d031e3798222818304b40f94005818e35f406381ad000a031c7624005818e001414d94ed1256445c07584fd1e464e0c303862d018103ae28e892b0242168c1a493690ae6445c312861f0c1e146402b94ed01e24acc7f5929504fe0b44a5880eb02fa2e2400083b708d640543188419082e0a941ab83a10d86168438d8753153a290c0318a7282434da42b991170c4a187c307903d02420b440e981bb01d5074ea76892b03be074c0af85ed04724054a86927681d73b5c0758dda83a73b5c1d98dda8243146428e828521c2071c73081211bb506ee2d18aca81d744cc9758eb8800b031c81e851d05ee00146ed802103760d1c747400587aa09f428e80eb1c56376c0dd803b0042020c0fb8cb91dae32f473093bf0b26439c0c7815f0f0a1e2414380051e764c043bf81c703a617447a9847111ce08f47be909a84fb09f41eac51d05ed09f66ed8ed7289e057c13e908e837714240dd43cf809236521e2c28f0a4a20f442d95551b0d087e0e5821e800b020c2838df1000a52e21d9c021277d031e88980c685030a0474b439b80923c32141c0491c7d09b628b8b5f0d1a18841368fb30505031e6c7839b018e0ecc92783bf020638dc01d80850c86036428385a300660b2c7b784e5223a462c16886bb0d5a4cf45a883d70f263cec2fd8fdb1076195c9db8d410b5a23aa1dfc0d920990ece063924f076509fe28c80570aea09fa1d9c3b31d410ee632185930a0e4edc6f8883d10761214241885b227e16dc7c6872307710ece49580c707360ecc71b803b0a0e246473843b98e3e1aa21d9d24f1c6e0eb416883b305820ee40078c8900660a4c84c83bf2af24dfc12884eb0c122e1436194cd0c5a10221dcc17d05be0b7432185070ba64fec41e8843107620fc422879f112a3cec3bf87c1250a4f941dc43bf858200cc15492d302d6007402c828b2a950ee601d80230282522c03283fb04250ece20083ad8076141c99e8f3b10764fec750439b9e0224ac02483839de60b2628b8b5f1795094e12986c282c73bd488f8ea2818f37b406381630592513c6c042c980424efc0af40c7a576147449580c703ee0b246f7835981f20e1a164c92b018e4aec164839b071a38e2164c92b018e174c02492bb2b320e6c77a83590705031e02494830ca20b240638c0f1b92) (ReplayFast.packedGroup 6 0xc1428e91170c5a0002031d14d033a416a00bc007000a0ae4010808d0f0e20f43c68fef011202d40318049019a218429285d1002e4d4c27d85630bf6180c3038b6323de197c683928e802f02240318049016a033401b860b094a13947848007000a0ae4010808d0f163d743c68fef0092005c786815f0622030a066c00701420012031c007000a44ac3c68ffb057202d403180cd21b2182c847920309be13945af83af01d6203c31080590c6a18ec00f8273219e463c1898749049103ae895878b1eba1e1479d878d1fde392c83a82d11e2a005c18040cd8a3a001c0028305016a44ac3c3883d0f1a22547f782b90092141c32182ef23524edc2fd871d0d9e174401b908f2406030c26f84e309ca0b4416a8b5f075e18a406986650e72000400f918f0e361d94219881b0689018e05a8007000a44ac3c3883d0f1a3fec15c83050a3a0a6c28c9369019a4364847920309ca11dc2bd80eb01e2058495992dd05a207140f0831300c628f2075c0b5000e001406690d9053644ac3c58f5d0f1a3fbc01b8f15002e04dc0af40cda22e183c003800522561e1c41e878d112a3fbc182851d0a0e190c07591a9276e1994168871d0ba21ce495990e1213a03c205ac0070642001c6f680b5000e001489587851e7638dc8ad80a11e01030e15c82ef22561e347f791a90d9e22547fd80491d720c4c13a80d2816b001c06680a3000e0014182851d018603c495982d1016a03ae090912a818714740038005060a030c05180b481a71c1c9dc40c38c86141c02b8519000e0014010912b05720554280878d01860482066c29b1e01030e2e8871d05a2225488b8c190c1e4672049c4ff168a459404e403f8c0e04b2003c0d3007e01246ca80cd1ec2024c0668151007e367c06980c3019a001c07580930236130c01f8ee91ec209e46ad40eb807e045c057800f17862f2a003c09301d641dc0618007007e045c6b982791ac5046e28e8147060a0bdc08d414782364aec066411b822e00fc08d411781a6045a075c0c30a1200fc0758147035a149441e8787030e34f20a3c049007e051c6ca40eb81d6034e18283d5007e001c6d140c3807e1474061830500da001c17b8d50818700fc06680931256034c0c1814b059a030a0c1c0d3019a00fc00383f281a7060c1e7803f800e00fc06981d3034e147418282f71c01074e284912e834f142401284c903a6498a069c03f060a001c28e806d05ee392a050c51d00870c1417b40078086028427f81e5060a14740038c4926ad02860f4808503ca001c069804308fe06b46f88d9f1ae20de420194e0800f001c1958042800f07a40f2851d060a01b406980430142069c0f683e317c60c1433082b7000e0654aa885fb0e3a17b41bf954b2a1a4bfa0f6c1e501a6010c5f48335080502860698d9f03ca07a402482db010a034c021850708fe53846ca83d129a2559c3cd815f0c1e4cf401982cf036600e4a6f80a083d314740f2830500da034c6a741e5812603340f2866102a10796049804320ee034c6cf80d308fe07941fa8d6083cb034c08b8d70835b0a3c6cf416984fe4da2069c0430a3a00fc18280d3189201b40b484ff26ad05a626480250a0e4b549af883f0efe10bc2fd904f0aae556c70f40d38a3a0c14036832b0992009428392d5209e155c723404381a634f428e8169060a01b406980430a0e00a415c8643273a05543c687851ff6225479d92851a9e0b6c10c917d062a080c5df416980861474066809303060d6400740d3891e1474264803f209e4d7c182883d0f0e061c05a404381d6010c0698d3d0b4607dc283802902d20ae4321939d02aa14043c68785112a3cec7f882ad22f905a628e830500da353a069d04f0a3a0c1424780b5004a132428380d2808703ac0d68d3d01d6147418281ad00da141c23f80291a9e0b6c9ce81550f1a1e147f78ffb112a3cec0b481bb17c6010a0d6c51d060a01b42648025209e4d7c41e87870a0e4e740d68db082374bdc08d41d38992142498e83cd10760c1c40c41bb8dd21bac336418381260334495814705920546399846f0d2e177c0e4919e828f00fc69e8005007e045c0a38d711b3e05440e94147807e045c6b880cd028e0a6c01f8da282a314246a74117812603341df80ea812705440668093022e06bc27f9222822f012401f8d95022e033449582c8822f057c01f8d3d000a00fc06681170306368c0cc82bb07124b2a0c1cd2f1ae6359c32182bb267e0a4c3c68fef2b061962049c0cd007e0794049414b8092352a049c03f019a045c0a8814b02be358492781ed1ae2177c0c18d4f03960b0434b8a671592024c5d8829304a218241ae8b8505c1052e28e8117029603a4066803f03da35c46b08d4f039611f20a5c049019a00fc0dd8117019a00fc0a54151807e367c066803f1256054402482c91b2905460a88117019a00fc002924f045e155c1e24151807e367c08b80cd007e00140af815103cb01240ddcf611b2905460a881bb1a7a141c0e9c029068d06ee0ce85d31a7e4bc415d87250f161e1c8a58f5d107a53120a8cd2f289e35ca0a5cd711b46051e28e80f882370a3cab48520822f045c06690fd01d5045e0af80eb019a00fc00281031b3e068c06c8d610e4a155c2c985b910b23cdc89d83ab15e503ae01f8d3d000a2f1c066cd7d007f045c2ef851d019a001424780eb0992))))) (q (q (q (ReplayFast.packedGroup 6 0x43b2053c005000e013c0074007800e054c0024063818e001400a802d00c602bc02580df101e445c3078007014e3c02063c0070a3a0014031830500fa3a82057c0071c6d029e321850700920ae4002805f004e3fdc79585010f1a22542668eb90cca209416c95ae80c7001c002840b000e38dc016c0150112001428e80a30a1200b418282b900fa03b40318029030e05543c687851ff63cec05780a721da0c141ea839a815f00140518089060a147403e80ed03fd029e16d917d04060c52031c02d002a001c0028027273a037c9628ce919ca0864780402d802a028c04480050a3a00b4031807d01da43b203fc71d0391018e002802d009f0144063802f03f20a4415e93db04a203bc892403fa3b23c52016c0491d9a0014148802f25760af49ed82510c12181414886970c7a070436b804f046a08c200ac0050a3a0054053807d015e00b401f80050a3a037c6cb8282807f001428e80a700fa0054075803f00fe02bc031800480ff02bc002802d001d018e031802d805a07e402880c705323d94aa5907b03ba449409791d7175a51f427583b50f41018e0248f0900c60e7a01fc0eb014e005403f80ff283601240518005053200b40af82b7089a00fca0d8f0d058a552c83d80cd0c123e7c5b940ff81461474002807d007e003a075c0a7002a03ac07f800500920a640168ed51d9a1abc0fc81dd1cc103fe02480a7000a01fc07f403fa58a00fa07fc2671d9901fe00a80a70cc2028c03f40eb814e1474002807d1d1d029e00a8005060a1fec06a802d12ce0a7c05380491a06478c90f82c128e6116c27f92d3037d005628e8005002a01f40758a91009200148768df4802b001461380491bea0054077c02f03f20c143fd9483242a0b8c3144015800a012400a8df481d7001c6f64015805e00540fc40df800e0c82066d41b09fe0b1484f864d28320602061c02f05ea2e3c09840638ba6018a05fc2cb04b60ca2053d0dd0009024e544862d151501fe002803fa83600b416294190465005e2b29558802b0a4401793db057a4f12003c51d002a0bdc0034015802a435c0034015802e00fc0af8015000e001403f8461001d00fe024800502da3c2200ac00507f2001c910826d0695001e002816d0092001c00b8f08800f012400a80170a3a001401f80c900fa0bac0078ecf000e029c6fb40078572001a00ac049002e001401f80c9002a141c28e807d001e02fc049833128f102fe01f80050192147403e801705d6029e05f84fd009600c4842807b00f24e0c2bf86331555024e28e800500fa003c6eb914d1bc100560248017007e0054283800501921474002807d0859005601f8017000a024c1e0851d000a032403e82eb001e2b1460b8c15276e20f441d87ad002a36fc56a80a6812702fc10a403f802e024c11f801701260ad401f80050a3a041c03e403f8186005c049800f00923b8401f8df30332012467a8cf9000a070c15d92cb043217ec9ed8eca807f024c061801700923b8401f8ecb19ea0adc92981948187012406180170126001467d851d00fa0fe406f40c38126005c15a823f002e024c0248cf519f2444c76580c3063637ca061c04919f6091a049c093000a147400b800f21ba01f2049d03d03ee024c28e80ed002e012400280ff0566001c6fa40938126005c00280491c820e349108df68127005c01f80490a0e174c9e18df4807f488400240178fba0012003d4210f0e20f42e9852509aa135c00280312842066c0d54005800e005c6c780cd01d600fc00380050126005c050cbed1a9e2fa418d403f807e141c075403f814200fc04980ef072a03bc88b860f26d215cc2ba8007000a03ac04994ed007e190c06185d10572005c182851d0002007c312861f28c6119480a87650e72199486f889081df445c307851900ae00fc075864301861744003800501260ae404780ef0f1a0b447f788951832196c332871d21e100fe02480171b2a02bc0498089000e0014182851d01e2030c00b851902d206b43e9803f26a503be00380050572048404740eb802e368a061c0172ad2001c00282ed0127024c050c049002e3652049c0a10126005c69e4093806a486c0668017000e0014182851d1e4617ec061809301d636845f181a51b0903ae00b8007000a2fa46d1833502bd024e13180928187005c6a740b5876e40da053c5070c86021c79c83b9039a44f2050c017018634f2049c0ef0429018e15b8062802f14740038005060a0bdc04980170696024c05a92030abe423c27283af09be2d7c86c80a1002e001c0028c21184636cc7008dfd0076078c16d8643066a53742e893df02be405423890f0814302840248017012637d2050c093016a4da490185430a9e00dc81590d9222e187c312860f29da005ca5a8007000a0c1428e8e011bfa15d42bc802301d61494a6e800108ca18c405082d11d72029c44840eb907a029e17880a68143308ca7685192566438414281c7043a3fd46e1858b075245fc0c580f50a9e0d3c3d74093800e012481e8ef3000e0014050803301d6001c00283050a3a0b140498007000a0c14075903d022e2c04abc803b19d63c046728efd0c86044c0f182db075a0cd49ef860f0ba2057c39c81b308e21d94851901509be102208bc0071c6d03ae0038049207a3bcc88b8007000a0c1428e80010c5a2bea053c0a702bd030e7918007000a) (ReplayFast.packedGroup 6 0x207424d84991e864ba444585fd083d010e2dd85b9033216442c79232802701440e48119008600ec05181db036e4c2c02f808901ce4b6c3c4877f235e13148ec85fb03421a2c28980250bd64314272930f044e0ae48bb933b04e6019409c858b22ae004c2a1857706c204d48d1824504562b8a113c36b03c23b320dbd2db0f121dfc8d784c523b217ec0128bc70d16089c0db8ea8844f050414041db823201440e480890086017c0518d1d1a3e076c76a80811e12078458741db9a3a0cf426282c91e11072608c804300a2089c0e4868b0a2642bc2f580db218a308c61384e503c2076c6fa41c980a2010c08c81c9044e17bc182836b1e36374488d82c91be9089e28993a51bf907862f590c509ca1a2c2898621088610247d992770c6a07668ba858a8393017c100816381462c3a08cc11902c62f1c17b4119808601440b1815302aa017c17b80d903920464081843501d507260f081c882c7010c028805f03c205440aa923902320b2417b40a9a88202a2021d3a70085048e289869311250206012939d0f121dfc3c2881d1e760ae401d80850a1a076492592e905ae0b4c091802508fe08b440e82b9098a02cc8e3931307de504c13b904a80870144040804306d6058c0578117039306ac5e54163898a0cf408b4081a74e02020a7c1b527f9020602193a70102045c7b080ae81034e9c04040b581b640c2040c05102a6045c262808121fa0542040c4ff2456058c07540518102363c05a808100a2053c6ca8043008e00a49ce81c9057207645e082d10a1a144c3c2881d0d160a846b8864d0d02183c3118b65056212dc245826083930c1404480a303ee2c3a0a7c081257635f205ac0b50402020469e411f8776122425b40b5829602060408051029e02d409b94cb1d4102d613f81371de607dc0e48a931d8a0ae408f808f044e1e343c288011e763bf47a182d1016a057c81b844d049907267798ec50572047c0fb81930392089a13fc13715e237b2040c14f010204da13ec56d1bd1053e0f9814f00a209f413f94cb1d5109fe04094cb1d1e061c3c2881d0572076416880470a1a144c34582a104fd09f6028814f03e60a0c9d38f0904fa4762141c14f03e63fdc3c28f3b1e860b4434582a1008e143440e851304ff1934ac886830d02183c31184b70ada0ac421f827e829f01440f98af1029d09fe2f48352829f1a2c9cc93f10a52053c3268df50a261a2c987850d008e308ca8c827d2292204479d881d235509f62fd932e829f4e9c6fe40818d26038c28986d109ca0c143fd829f0102055c0a79519067505fe07a817f26b509e604285930396460a136d0fb28f9094e123815080a34aec02881f3258a363c28b8b5f04da2fac6cf91d90bf61a2c407900b04a644c2136c08901464e84ac780e683e74aec17b405180a24b140f9820189f24fc20f9c51716be2ecc326868b101e188419f932a813713e42f580db27ad01460a5851700a20c7425581f3005e026c2ba82010c9a0bec19c82b0813f13e404f404980fa0122133c07d0295097e831932484b71884345863484a70a5c02c9338820f0ae4083424f9d0647cc785424d8e4a555a125cdff04963a0c08f8f0a84970ae46ff424983963a12103c4f7040d089e051839d044e39aa0e4c51309ee0f1a0e1cdc9004e085a0d6c1ad020e070c0e4831a83a3190c16d850f089a0adc1f3889d28461f5c3ea81d11fb63cec41b865b23de3d6ca4c8ff10bfa0114a22903f0c3106ce0d98029007d06eeac58ecc821f064c01382db0a1e0ae48948b5d04921e2400481bb2186043c1a0831a8493224444b88950f0e1eac970925f011d091e0e580ea847f0edc520423d85a22a1a060c0c1150d08c6884878e81ab525c148802f01a907e614e879324dd035634c81f8817f035405f4219804e0862072cac70461005e2ef8016812b0254072423b8b3e103211cc59f271508d60ad8ad4846714dc125423189fe0a9a117ccdb19ae0c6a111c33120590876591825483c7325c64c82f91d1900fe024803f03c60be210dcd7717ae2f4c17c42199aea2f345e882f8842f321c64182f91d0d08361b58c0c840f178ca0841ff8a221a6436041f9a3ca3d1a002c005298d07ce00287e683db0014acf41e9800a319a0f2c00518c5078e0028bda83c3001468841dd800a344a0e9c0051a1d07360028eb08393001464741c3800a324a0d9c0051a7106b60028dcc8357001468a41a7800a32520d2c0050ba9066600285d8832b00142674183800a132a0c0c00509a105a60028ed082c300146fc4155800a3c3a0a9c0051bf505460028eae829700146cd4147800a3bda09bc0051df104c60028e9c825b001477d4121800a3c4a08dc0051b39045e0028ed2820f001474540ff800a3ab2077c0051cd903ae0028e7c81bf00146ae40cd800a3972063c0051e0d02be0028f04814f00147644063800a3662027c0051ad901260028d78807f00145ef402d800a391200ac0051c85003e74b85fb007d001e0e591f0800b001428e80150112018c003800f060a2a4487680a6801f00540078063000e001428e8d97005a022402490ed009e03b2024c0050532012471380af25763902057c0290a0e064ca5c85d10092141c01483471c7a3a5cad085fb1c620aec96540a78092018c002851d1b2e00b471f400f802a018c00380050a3a022400780a71522)) (q (ReplayFast.packedGroup 6 0x18d4146807300ea18ac9c69392806300c49854045808a17f42ff858f0b2220aa01fc0171d9a3b94784403981c63e5200bc03f05ae0b4c2478013002e348c7fb878b0f7e1e243c2881d1e761e34400847f0326009c04480850572012428680472b0e47cc92593e5038e01548c685fd0bfe029401c809901ee01bc25b856f109a215442787ff0fe2219c3238143089e1fac1098591034901be16b82d305a2348c0428fbf00de21e444087eb0ffe1fc438087090b22113c1f4824b2a163baa052c6eb082902662fd82b90326009c01c80f31d0a368c2ce901b02f600bc14c815f0756095c22683e480ab3fdc3c28f3b0092492c0e3850d27ca064c15c802723e600fc16b82d3091e004c00b8d230f161efc3c68801000e153c2ab8d271d0a3c5402a85dd203613dc433815f2b4a1f1c226871d06a20faa037c6450c8e4a4202ac5570a9e3a1478a901b09ee17740af95a5089a1c741f5810b034a084a024c48f0026005c7864045832a126201fc0171fee1e1479d848f00263d0c7864031a85e482200bc2b91fee1e1479d917d0f1a3fec00b40199b12482200bc2db0276043a003c105000e009c0e981dd05f1001e0e78121000e010c0a84007803204dc0c98017008602247fb8789000e011c01882bb008a0cf40ca882f0fa209ec8618047032a20b44598099057a0a4c59e4031802e3fdc3c48007008e002486181930086009c04480310bfe00fc19e8045952206cc87680a6807f12440ca8111022a209c0a1943c8063005c7fb8789102a0f4c0038047032a20a4433882710ae209443b882f0f1a3fbc23f906f07a24764013849d0ab2190c3c587bf0f0a22540c980310e4e195a018c047008a143c79d93e50d461a8435287050c32069433782df014a1fc40a1820e800f143c7fb87851e763d4c1688007002e052c0758117053e2a1c0184039a1861dbc088824102861fa2018c69700a9005e00b8117007600c43c28f3b039e3d6c0904031802e010c8168ff7020d005e00b8019026d005e0218151039e04840a0803b004e3fdc3c4877f00ca09cc3c28f3b0f1a3fbc8378193014611fc021808900be03a4287864307a245ec87a858d05a2005c15d80ab2a16091a00bc2bd06660aa400b83f1149d005e15e911d149e28fc19984e5038a0e9400b84130cb1001e0c98027000d00660828049004e00fc018812d0092073c021806f07f200e40d380188073143c7fb87851e7600e40668f5280731e24861829f0342009c01c8009202e04e4088854f199d03362d18043011208f40de406f80be01240218089025a0f040d6811725b61e1479d878d1ff60b6c8be82b9021e1e9c18a4031825a0f0432180490342123c0218089014604d402f803101da06b496d8a5711ae1364837818107a220942c887f3076229541db80cd03d2079418d4031839e0fe414f80190d2e394200cc2bf006201bc00c82e52901006615f91d3053e478c136921508ce44841d481c10646006209ac049004e00fe96d87851e76444c0c6803e825b012401393bf0155012686c8154808704b4024802700762d7402181172226053409a418da2b6045a0a6cbc700860124096803b004e2d7408b4135808604da096c043020b073c09040a1802604b2040c6ad079501fe2fd8609231a1b0c2a781da808701240e780a1031a041478a92db0f163d740d08d251a4e34a469185eb03ee51a4780855723b202042fd85fd0bfe3c349048043029a1a5403f90ce814317bc05081cf1dad0286024850f04464b6c3c28f3b21ea0b440d0917b038e17ac0fb85ef045601c40af8cb9197a04d476685112196028476241358092088c96d87851e7617ac0fb85ef0456056c65c8cbd0f121dfc0138135098a51a4762422b8a1e4b6c3c28f3b21ea0b4479b906f010a39842c9822b1d9a12043f58641043108ae28890cb1d8a089e23f83d0844704142f78ed48433422489d419f806e297c1184105a1b2041209ec1392725041608285ef039e3b140c68f00820b562c2f781cf0092067c76b8cbd1d9a32e428784c5027a31641688223020a48b20cfd58b039e01240c680811e190636024803b004e2d72038c3b72ae201c209ec02721ea1e443c98787102647349164049809204f40138661044e43740a5413d8092009c0e7822721ba046a024c1cf0456532c2f7804928d20862024c0490bde05140a540a1831a1e2c7ae819f0aae4764392813c809301240a28d7c8093051402480a301410126116823921ba532c0244239845a123c009811b0bde35fa116c48f00260c14115807d023508aea658da2844f01f401f811a83c30c54a5290f682df554c392844d03c22224139907102de41ea0f0d553089a4b7a0edc5730471073e0098aef03e5072607381b78d1e4e6208fd4cb00f9022e0cd836680a317ec139805c8027073c0288023002604dc289868b274e17bc85785eb0a5a036c272930f0392047c573808b0f0a3cec77e8ce71d8a39c40f082b90b263bcc0db8f42823f07240288013039e04dc289868b0bd614b4272930f0bde4e9c011803b19ce3b140f0939d05723bcc3c2850d103a10a416886810c1e188c08f9036839f01440e48089002604dc02f80a325762c3a0e4c013026e144c9d28dec836f0b4412f413d8bfe17f40214135a4963d0c8f3813d26190466262850d004a05049ee92750efa1dec0e788131e76) (q (ReplayFast.packedGroup 6 0x143c8ae904d020602ac3928f6f09ca07b4165935d0756462c35683d70bf6195c4418887227e205401f400d801a094c00281050a1e011c72a917f0f621ecc3cb8073225a013a039c00d009204142d18adb044e04c2023c00d04a6001402481050b4603ac8bf87b10f661e5c21d814b15b6089c09b400d801a012405f814a801b41dc0558151001a0124160819d026e05040198046801b444c024400b80e6002c287800d00e7164c321850f03f20f4400487b320c1012602480ab00e6045c082837902a101ce02480ab022e0414aa988831e76456c1334049822e012403e9077020a01cc06f8263000a075c0774073820a164c131814b03ae04da037c3f703d50126024907701d50036006917880930414321850f02a209e40058918808f0a4c1288255069e17ec57440458046050490c8c508087131424d403fa29203ba00dc03b05b64f7a00cc08f1e6646a200bc2bb275e011a009c1a92ae6542c1db82c325ba330411d84f1217a05e41ad8326801f467c19681c0800f00741358302800702240518043000e004c001801b0032003c00180171b1d006600781cf0006368c0e7803f1fee41bc23f800f00060f446cf81cf007e3fdc3c488152186003c0098193000612aca468bed0089003e02481cf007e050401d80271fee1e243bf806504e61e1479d8f371fa21e347f78007001e143c00b90f505a201bc00c8e71150e057cac18046803309cc00c406f839e00fc7fb87851e76003c28790f505a2064c0248013000e42e400b81410076009c3c4877f00ca09cc79b8fd10a222d7c68e8e811dfa0204abc807f1d2d003e02481cf0026001c00790b91e29003e02481cf007e050401d80271fee1e243bf806504e6001c00985a30bd21a6c90384f5001e3c02024c0070086028c0448003161d01160138557008a4762001c07300264b1401f8193009201bc7fb87892186205411b8139258a0a6401780031e2901ce0038013046e0a649ec802f25a213dc2bd81570afa527c3168f651f9a095c0978b1f2b4901be009800704423c02024c661007e3fdc00380130a1e1e3444a804927b2183c16d94988093525c9ec860f25a212ac7b2812f0c8619a4168950b02be1a440dd8ed48007155c8a49257000500fe00380130a224ed40218eb700de010c750803f00923aca037c0072b16004a01fc043193e326c18d8e8e803742e400d4013839e010c0098eb7002601bc0218eb3007e01240218013002e3a8201fc03f00be01d2037c03f0076001c0138b5d28d201bc0039469007e004c021807314de3aa2039c01300863a82037c00709ee00fc02f8013008602240518c7b18f23a240738e870bba131425180a8807f004c021803f1ae10126149800723b217ec9b0403f802601cc01f80130086009c024806f1916323417c8e8880df001c9548043004e085c02180991d1d0126003829f26c100fe0248013007e01bc0e785fb0086009c03b91d9042e3a8a03bc06f0bf6010c013808900e6070c0f180991976023463e854f0aba15948c68a59217a0cc496e8076811b010c01385fb00de01cc04481c3013232ec00381e30bba13dc0428b63011a0acc198802f05321824302825121023e5c5b7408d8c8602343c687851fde16d4879865c81330ae41024073839e010c75b406f800e073c02180270ac205b436f806f03c63ad2037c04325b61e343c2878b1fde3cec79b8f5d1e860b44037902f1d1d01be0d080070ac2157c27a81cf008632947488ca90572441485e82190e4a395474d8081076e1ef48c740498086004c75440478c860aec7aa40138026005ea3480068027005c0038039002500fe01c80068027004c6c7803f002e004c0238007004e3bf493d87851e763d0c168804917f22282024c4e52239011e01f802723e6143400b80130086028c73880c1000e1a6444984eb02be0aec8a78428807f004c7794017802600fc779803f00de005c0098047004e012493d87851e763d6c762404980923b0a01fc073008e001c037803f002e009c04c927b0f0a3cec7ad8f43197632fc1688081033d02660248ed480e701bc013809924f601cc3c28ecd1e76456c6ca4099802e3c22039c007255217ec0378b2b1d9901be0e78f0d00de073c01f801300e63c0203ac007008602240b14073804e49ec3c28f3b1e860b443c58f5d0f1a3fbc0c98007008602240518ed71a4a34a415c8081161e13d42b09105231e1c941f687bc80df073c00b8f14807f073c00b8027007e093c01f81cf004e49ec10f87851cf23cec124924a807f009c01f927b043e1e1479d8e61205e39da01fc017004e00fc6378e5f18d60be201fc017004e47cc7844017839e004c0c98027007e005c024822f02da0ae410d8bbb0121012616d91f4802f005c0098f00802f001c02180890146005a01fc013000e010c04480a31d8a005e0b68b0e8027012400b8ecd009200fc00b836b1fee1e1479d878d1fde010c2478013000e009c04480a323e63d0c92582d1038e3b5c73085dd203602040af869504521c74a2486430cba01562fd8030809300fc7fb87851e7601247a182d1000e1a645fc8892809300fc7fb87851e76123c0098007009203546ca40499e1a1a64449850f09d6533a01fc049007e561c2478013000e0a4c00c800701aa367a024c0171daa010c2478013000e022405191d90bf64c2c904869501ce) (ReplayFast.packedGroup 6 0x14d406b8db30572023c3c68fef23de17ec84140198572006201dc00723620052013c5e501c214d200ac0031c55001e003801d002a000c71491fb02d10056001801d019200e400a401d8006018c0038d7b1a9a00ec006c0d1119d001e182800d0c86001c017804d0096016c6cb807d028e03fc2ca8161003a03cc0c9806f117244a401382d10bf61e343c4878b210a129c8228ffb21861efc26f854f015602f4088844d038e401c108406f860a01f407f802f032622e47b485fb04e6114202dd1fb009b000c00a92c31b620a64a348e35267e1e347f7910b23dd011e0018e46801b003401dc5e900c50036001803b1a9a018c022800d1a75011628a80c509f214ca01dc69500c5006e34a8762801b001c894878d1fde46a438e91ef0bf63fec03186950bd24012003c007001a000c15980151e620ae46d8400d85720acc0068f3107923cbc85d8c1f056e030c6f1400d85660c140368147057201340b040078006018c6a682b3057241e469d4003800e000c0378d9f0006001c0e78f15001a016c001800728d23bf2006c04722b61e543bf87930f3e044c307803b001a016c27c8003000e006c04d8c7f1d660044040815f059e47e49b2817d008a3a0200dc01b0006001c784401b8c86011c00d81d70e0a009423f915b0f2a20843bf87931026044c375803b000e021462e92e9098a184429f811d0ade126c42985ff044a4a1c41a405b8006016a037c003000e0554961800d80de000e0018073039e380486c807f008e0c14046811f1ba202040af864302a613dc2ee8c27184600349ec860f0c3e48c45b781b11b8500360018073039e011c182808d001a054a046c00300e6054c2ee81cf1c02011c86c807f1a7a00948ad87930f2a204c3bf8821011a37d42628c5d25d243ac24c408d800601ccac5815280ff000c6f68073839e01cc03f81212586368a03fc07f2836057a03fc07f243a01cc0238305011a363c08f92af1d420f9c779408d80fe01cc040808d1ae2035c985807e811b053c03f408183a2011a03fc04700e60c14133814b02a205b409b807f03a2057a03fc073084e052a039c0472836057c15b80730c860b6c8ad801b0f261e6439c8fdb1ff6227418a8447010205442f0807e8103011c039941b02be0adca0082730226183c0214073839e048490e8f0100e63c340a781191d6d01ce0e7958b0241011e0408047011a01cc0198b4480e701cc0468081022e011c9418e8f1e6235f404c81af03723984051815e808f01cc08b8081011a011c0a78e8e808f01cc0408117012e4e146be80a50a9e023490e8ec500561e748c98e61008e3b3204bc073022e025c04040a5856601cc08b8081014a025e04b930a814b01cc040808d0132045c90e8ec508fe177427f86430a1e021494640738102023403980a521fa0b0404680810066506ca0c815f013205440a580a301d5029604688410101028e0c480f5028210ec05187930f3e1eb462883c302fd028e0e58b930875020600180811bb5028613e85808103000c0a98081011902660e780031c02073c76b8099039e07fc0904099811a073c90e8073018e02840e784ff0132487c08d4099839e046487e81cc811b01bc02d800727223b52022c0f5008902060e7800f8d36527c01c85dd09ee17bc46788a1001e02049c985890aba4dea007c37d0702003a040c15926fa0dbc0e0407f84ca1d9203bc6950ecd01d607188ce80e703742ee88ce80df001c0018dfc80b7001c0aa404f8bba477c14b84eb112618cc12c821d163e1712024c6b90c9e462a023c0e50a222d7a006d30b0d2a1774017829903f6010c0e0810107020dec1f08271233e081c5ce400b82820442003c00b000e003401fc0db2615001e00582c5000e011c1554007807e003400584f921460b140199391039e028c02382af02d6001a023c00d001613e4590403f801a002c27c90a32722028c0e785a3037e00c659082c500de5212005c00d28d2002c0018dec8017073c0018e010a1e00fc006800b2996000c0518ddb05b60a6401880430bf6183c8a49477293100fe01f800a80871a5431e400b808600342f780031ba2010c00686990092000c0238305041a073c2d18c271bda002c027911b1bea14440288059052611d474b8769233e1d9c3a290ac809f17a4006400b8016010c00681cf0d3217a423794b3150d002e0e780031c02010c00685ef00063744001800b1b8501260018d3c8087000c69e8047000637b400180490086044c6ed4043801a010c0288511039e000c614804f00b30dc41be805906a9014602d862518fd013e0e7800300a20034021851116be013a028c1630019013e61485eb0d2a228423294b3233e1394874843f0561012602181cf000638040018ddb0c861bac255800322b6075c00d87930b1e16444098c21229217fc2fe8831106621f446593b906ca1cfa021c1cf00060144027860f008634fc69b8d310a1e190c16d8669112e1e6c817404380a2013c30781cf001a0094039850d098a222c40f881d0092204c139910b008501ce0018df70226375a028c003008e37b2027c0031a7a013c408802500e6000c31a85fb008637d2027c07300064cb40e78f3b009e131431a80510c7901ce34a800c809f000c6fb915b1bad01263bd80252619011ea34800c800f0eec003403f807200360018153020a190c024800d01b2)))) (q (q (ReplayFast.packedGroup 6 0x190c7f78659112a008428087230f0a020c189808d10de18042a8949300c20244015887911021db404787f08123120c46488cb0eda1f1c047c0fb0ed5023643b8fd30055008e00e80a50106001c89587850146021c2c785b505721e347fd86431fde196444a8023084210941898667277621e443f87f510d201ca035c2d504ea0c4a011c087011a1fd4051801d014a190c035880b10d2008a009c05b01ae004c060406b8146190c00e80a5000e1a4489587850106163c2da87890efe0084837845306c60e4c13b806500d6002403988671052213c2b885410aa2060a046c0a30c86007405280070d2244ac3c280830b1e16d415c878d1fde19643c4877f112a3fec01085010e4641bc4648879100e2134432802b08a60d8c185839300ca002403985710fee1504401808b8aa21802043c0a3003a029400382b90c86000c01085010e3e1c8c3bc883310c61fdc039405d86160172039c01d014a028c32180238d22008c0af405d889e1f14026c13f281900ae32181e1062a0c4c28584b48047028c00e80a50572190c003912b0f163d7401085010e3e1a4418282c30ca212f401181f70332016c016819f002601f4ab780c0804702942d180e7004606f40458a4e8047056c1db8022803b00d4051400780fe021c00e952f011a001c161804d1b1e155c0a5802b00e635f415c869516ed01360a584f50a2a22840a5401d8296145400e8d8f276a052a00ec05d1a7a0234026801d0cc20cc4014808f01320242047c0730f1a3fbc6be955302bd01366d1807305fa40dc0a5868b0a2a09841dd864d0d02188c0268371011a3274015868b26164e4c2f48b9d0cf2403c3048b8a811b2b4c0a5402b829601fc28a939b029600ac6c784f5275a01fa015c08d1b46123c046814b0142190c04781670056021c15c8b030e3a1a542f48228811f0234003805d011e02640cb818b034605cc6b840998342001a047c05d03420292046c07f0a9e021c0a58aef1b1e4e9c2f4868f001a144c046807300ba34649f884e309ca228c52c933f0bf61e347fd829b241218d4047809f06be0264050829b013e18d4451930f037a029c084876702920d840ea854319b1029e139930f088e0c3c16881d506320ffc57140a180e635f204cc2690d1e228c289930f0bd22bbc00681670132422c07e951103aa05d41f88148813f0dc4a0b8b4c81333dfc7ab8768811f064c6b8408d856601cc15c90490191021e02e8d3c80e701fc726814a80bb01cc01684f927e20172039c073018a052a03bc2fd0c9a05c4155407382964fe40a584f91eb20172031c2b9263e140202ec03101a9006628a80c525e5003606b8c9d0bd200642fb8cbb06d6003406340198bd20dd435e874b003e035c28a8045112614d429680cf09ea3494611801f00ba3384642819b17c2006202ec2b90c86007c0148be10a01002e00580630bde018c28a801500c6145428980a3006a0294288808500160174a65807e80bb0ae4321808300420172005c0630a22144c28a8503010a028c0408481006a0294041819b0c86002c00a82b9003250842d391c08017018c28a85d10a06144c2888081014600d4052819b0106021434d803900fe01040108a6f24fa01f43c28789103a16d43bf90c30b4a0504005806501e609cc9b080430142180c24f810080c713ac26f802d2b0a01b4847813680bb0e648954007800e3682027c4c501d501262f48076807f164c24d805d02ca204201ac02d006300c49c88033006a51a404684f901de013c88d8ffd00e500c6a348031009200d4019803f012e13e488d8ffd013101260188035006603bc024403f806a00fc019403189f247e418286610061013e9c880c8809302fc01fc2b7033a05ba01ad469007e029c07780bd006a00cc27c939126ca02a40478781098a3ff40374035806613e43218049009e021c2c980350102036c03187250322027c046847f0aae424426e409f8bde0202031c09f02bd00d60198049009e168c03180db006a29340af4063815203746e5403580661c9432180db1ee20acc32d803303221c9401a859311123d742dc854f1f05013e9c880c280930c14330804909f200c48fc40498066168c27c8f792146036c0df4033808e4e4400a90a5036a020485281b902be00cc85280ef056e06d40a080d901e900ce27c90a327221774077941b029e13e40d780f90066018c33082c5065e0124027954b04a218241ae823306de0db4181937e81f303bc06cc033058a036207ad30b0d2a2b02077d2c3005903b634d801481d7010402e40e98d7e4e5a013c695004d03962f5920680ab1e2440a80552291038627a807c81bf052c01680df04ba00b206fcd97026d03660928a6502b20e9c12840038006310206bc003188503560018d50819b000c62240c980063512063c003186d030e0018e048183000c70840bf8006351a05ec0031a8502a60018e14814f000c70c40a5800636ca051c0031c95026e0018e228133000c7184097800638ba047c0031c2d02360018e24810b000c71f40818006388203fc0031a9d01f60018e3680e7000c713406f8006386a031c0031771016e0018c46809b4fbc64e908b07b900ee0a880f90241008e1d88a7a8017008c005402d800600b2013c53501c6000c29a80d7004e168c02f803b1b663884026871d03260062026c00309ee14b427485cb02fa) (q (ReplayFast.packedGroup 6 0x2341d38a60807b436401e803f09ee04da01fc019026d00f604b806c8077011c04c81870f121dfc15c93130a9e025c75a807d1d4e04f462e40338aee014c09980908017002c42f402f8132374200ec38506e6298429b4007805200f4023805d005e001c01c40138a56007401f804d002600cc29484f709c600b401d8b9717222d9c59b8391061a2dd40338b9b00de14ec40488ad1dc62e62037c2a30e59019e5ba8b3700de0a8c582817702ba2e0201fc01d0a5214ac5cb8b910406082c1048b3715862c14019801316f210845cc876912e2449c5c081fd16fd0076a34803b005a011c272852b09ee14a4033803305a209cc5cb8b91166e108c101804d04de01e45cd807b07b60ae400e8dc71b9e4b7432a94850b6239541d5803e80f709bc02683130fae1e1c409902d1b9255846e7407984de0134168827300f22dd418982a304861f5c3ec8b8116fe1e1c3bf834307860e2c816806908a62ffc6c94079809a0acc15c82b71b8e0abc96e83fd1caa08d458240678a5214ac2728047005a00eca348b9717222de43b48067061224ac026804b0416020403f8ac316aa1d9a033c0790412080c5828067166d01e65ba824316fe0e2c1a08b79084209cc1378b990dce374481687890efe01a49b98a6280df10440e2406792e20ac2009cb7900262e42030c06d026d0176014803d008e01ba003c05d03ea001a02fc05f00cd001e030800680bb01740034071828a001a023c047000d00be0178006807b00f4003406380560d3201ac03500e1018601e807880bb00f403d405580aa1f6a02cc58b0c7e0e9c31a858102563ca2026c057013600ec031404b80960164026809700ad016602b8099013e012c02b802900b24e6c030405980ae016402580292b0e4e6c02e409f808a015a025c09f0096016488d8062813f015c01d809ba616015a02cc05928d2015a04cc03b2615025e27b801980522282001c019000501169fc8002802b01140014001802a000204ad52f000501de03b8002812336dc001408f802a2e72046c1290005022ea8d800281134da40014087a37e000a036c003002a01b2042d4ed0005020688b800280ff4384001407d8536000a03ad19b000501ce451800280df02e40014067802a03c2029c0530005019600a8ed480c700547474061802a376202ec0151d19016e00a8ed680b300547624057802a045a02ac2fd0005013600a8eca8097005476640478196000a01ec04b000500ee0678002807302dc001403583be000a019c0b1000500c600a8dda805b0314001402b8a32000a014c5150005009e02b80028047189c001401d802a3a1c15c8dc8802b005400e4005800a055200ec003003a06ac04a401da576000c00e8023011200ea00ec01d0d32000c013801d01a22af2013c01d0047000c06885150a62139400180d10a2a008c1738f510176014ca7f82b0803b00740a94023a576000c00a801d00762294001401da49e000a00ac699000603449cc400f8006014c0f380b680130ae41774003801200b407093f10005002601180a500120054042800f2366001a007c003005a06dc01694cb00460054071801c8013002401680030a262d7c06b8bca8013000c016851316be003c06b8023258a00240e44023800608040164009805a144c310840908861a2c00485eb01ca13947d9927703b2096a00ac009008d000e0078009005a011c03e80a3000600d4a658015003b02940d0922d00aa00b200ac02d0072000a007c009005a011c00780030072028c01a80a5005a000c95485fb002a4b6c3c68fef057247ba005c5d1001614ba007caef0059002686c8009005a048c03e8009001e168c016801d014a00cc051401d805600b42ee801d00de01d4537807e803b3a64016400980fa005400780270046020401694cb005a1794014808309ee001c051912b0f0a007404284c50b6a16340044027814a003c0168031004e02d40514027805a00c4011809a801f009c0168123004e003c016402ba17200b2013c027005a4e9c01681f7014600d45874027804600b42ee80270145008e9d3802c803b00b42ee84f7240e1a54016401386162d9a004c64300c5000e001801d014a028c003805b005a035c00a80ed28d20a4c03e8bc714de02042f480852412144402885fb00b2005c23a815f296655f2001c0a3003a029415c8643000e44ac3c68fef0cb21e1479b88951ff600842808691060a000c06680090be217f4011815f058600ac168950b05520eac0098593031e44e2009c0131ca900ae321941f062a023433388052559008e052800722561e3415c8ffb00d6190c7f786590f121dfc44a80210a021c7c34883050b4607dc0cd80e700460b44a0f83150cd20234333844b0a16209439f88cb0f8e04fc01e818300cd008e01180ab28d2025a011d50b058652aa004c0a3003a029400382b922561e343c280031ff601ac0108083010e120c0048317062a09dc16c80f700461dac01e93730f8a218c3fa80728047001c00e80a501460ae4895878d1ff601ac3e1824110d21fe40394009803a0294003912b0f0a028c32180870106163c2da82b90f1a000c7fd806b1fde19643c4877f00421404391906f0046066c225844f00560c2c02e88470eda013403080090b1e0da4045854080c3163c2418021010601943b5820b0a7a4e22015c483057244ac3c68ffb00d6) (ReplayFast.packedGroup 5 0x840008689000a015c036800b25b61e347f78ffb026e004c15c80ab0c1600dc0568316800b001c00280df03ee003c00d805e801f001c030800f09be423a007c03d000e001402b844d015607dc030821501be00440de815b001e005401f8a610742007c31d83b7000e001402b844d0156009c186801d082200a404981f1156100a6002800700ae112c226844f00522aec5468a950d9e3014a234029800a001c02b844b089a517c0f888a9150a06145474027800e001402b844d14ea07c4536401f800e182c030401d800a001c02b844d150207c453c40158022001c0028057089a02ac0fb8001003e037c00a87310eb200742c4858b0a8642f45fb40158022001c00280df028200f400281f7000e015c22680ab00c208540de815b0896113c5238a490d8e1bdc45487f3288e08fa008c007000a015c22680ab00c2085401380110029009e01e8007000a064c0cb8160802b001c00291e901bd0046002800701be015c22681f7011a29841d08a52800f111c34a85e900921da4385800700fa4a4ca59807e800f00f40028015088e01242f486950ed20034a3481f7000e03a414a85430b1200448cf837d06da2982008c447009217a434a87690e1602540084007800a111c024930b003217a434a87690e16004427281f7272616049bb812b0d7e4df40218f1f279100160038099000a00860a9801ba07a0182002c03d000e01b4005808300ae111c038802103e617b400d83c10242190c00482b92256068458186cf0f1a1e1438e8ffb112a1d9439c802905a20c2c5998027006a21c405780051f8500a6035864321ee199c28580d2804f0004013802b010201d43188ad88037002c0f9807100ae02ac306902d0f1a3fbc009c0572aa60482008c03d0e6e3dfc23d400b807a0552003c151007a001c01494690026374401684f9058e027483b80111caa00e40e38ea100163aca009c015009a001c22380130035016604485730bd2003434a95792b29006ea3482b9205a17a43c68fef0d2a1da438e91a9012a3a8a009c015009a111c00d8eb700fa4c2c00c8ea9098a004a00dc2b9267e1e347f791a90e3a4e5200ac0472615001e02681510bd2111c0038695002a374415c946902be40b43c68fef00360164aa9803b1d4501660af8695002a374400d82b9205a1e347f7803b2aa64c2c00c80492966467c0098445098a01fc755403b807a003480780490e8e1d0c39b8f7f0db2016200dc03d002a3744a348e9f00363ad403e805d00764c2a00dc2b9205a1e347f78bf12351001e0a88447000e00f435586b50dde1cdc00d4007801a001a02ac31f08220ff402a405d807a3a9c2628e9e807f))) (q (ReplayFast.packedGroup 4 0x84139801100ae04340af400f802a00ea005c0590072003c016800b003e44ac15c878d1ff60064004802a803300642728013003a02540138073011e0002013c013004b162402e85430065002e03e800f009200b40288011004a002c01b912b0f1a3fec002402586620adc012400b811215d40098081009200143eb8fdb23de55442fd871d00ae022c14b8026800b006427280890ae615d4010800504e60b4402b807f0562002c21e83bd03dd00d600a803f00bd00b601684c50956012c007803505721dc403080b2801b1314020800d1116183c021863504e617ec027400980120084030c5fb04e6015a01dc03f00ed000601d8000805f00bc0004047808e0002024c0990001002e00593ca8007000c00040438086000201ec0490001001e01e80071525017e719800080bb4e4c0004059a616000202bd2090001014601e8086808b002c86740238016008a00cc019000100fe27c8000807300f40324037807a37fa01ac03d1bf900b6003803d1df900ae01e8f0a8053001c780402780163ca2012c03d1bc5001600283148043001418b401f807a37ca00ec6950001006e0038dec802b00b400040138bd20002008c0010016014402c845f08d6018a007c045000100360008025103e208c4098783093653c4034400b801a0002003d4690003) (q (ReplayFast.packedGroup 3 0x40a480548017001400680270016003e02981270121002e0068049000a012c007802700160ae402c937d267617ec7e0400f801a003c005802f2236003400780051be90036002801d000600446fa8011003a000c006850b1c010046002804b001646cc0048f0c800b0014026800b002a021404080890aea004c03e801d0022016c0af80170bf6015c00c804500fe111421b803c803305241d18022802b001404d801500610016002807d006a01246e88eb7001344ac3c68ffb05720022002c005056e0214008815e800b006401a8085002201f40fb800b1c02057caa9888d0f56001200cc085001644ac3c68fef1ff6) (ReplayFast.packedGroup 1 0x59008e0004005801d0006006a000c0050096002c0048029000a004c012801d009201640058013000a012c003800f26fa298402183a5201e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38172 : (runProg 6 (evenMask 217) (s38172,get4 s38172 0) p38172).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [25] [4, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [12] [24, 58] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 33] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 45] [58] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 46] [58] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  intro h8 h10 h38 h47 h54 h56 h74 h82 h85 h100 h108 h111 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s38172 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3603,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z784,Z4596,Z784,Z784⟩,⟨Z1538,Z6044,Z1538,Z1538⟩,⟨(R (R Z2565 u18 18) u52 52),(R (R Z7029 u47 47) u111 111),(R (R Z2565 u18 18) u52 52),(R (R Z2565 u18 18) u52 52)⟩⟩,⟨⟨(R Z193 u100 100),Z3792,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R (R Z1015 u18 18) u52 52),(R (R Z4810 u8 8) u124 124),(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6307,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2855,(R (R Z7383 u47 47) u111 111),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z450 65),(R Z4048 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1194,Z5146,Z1194,Z1194⟩,⟨(R Z1957 u118 118),(R (R Z6583 u47 47) u111 111),(R Z1957 u118 118),(R Z1957 u118 118)⟩,⟨(R u57 Z3111 57),(R (R Z7761 u47 47) u111 111),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z673,Z4308,Z673,Z673⟩,⟨(R u91 Z1390 91),(R (R Z5668 u56 56) u100 100),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R u108 (R Z2270 u100 100) 108) u124 124),Z6829,(R (R u108 (R Z2270 u100 100) 108) u124 124),(R (R u108 (R Z2270 u100 100) 108) u124 124)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3645,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z810,Z4668,Z810,Z810⟩,⟨(R u27 Z1558 27),(R (R Z6081 u47 47) u111 111),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2626 116),(R (R Z7077 u47 47) u111 111),(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R Z298 u69 69),Z3839,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u116 Z1035 116),(R (R (R Z4865 u8 8) u100 100) u124 124),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R Z1759 u100 100),(R (R Z6332 u47 47) u111 111),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u57 Z2919 57),(R (R Z7448 u47 47) u111 111),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u27 Z529 27),Z4116,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨Z1235,Z5182,Z1235,Z1235⟩,⟨(R (R Z2033 u8 8) u38 38),Z6666,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u54 Z3167 54)⟩,⟨⟨(R u10 Z689 10),(R Z4384 u100 100),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1423 91),(R Z5813 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2322 101),Z6872,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3692,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z852 u18 18) u21 21),(R Z4739 u8 8),(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨(R u91 Z1596 91),(R (R Z6149 u47 47) u111 111),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2700,Z7143,Z2700,Z2700⟩⟩,⟨⟨Z381,Z3876,Z381,Z381⟩,⟨(R u85 Z1124 85),(R Z4962 u56 56),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1817,Z6486,Z1817,Z1817⟩,⟨(R u121 Z2944 121),Z7644,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u10 Z576 10),(R Z4180 u124 124),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5328,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2086,Z6732,Z2086,Z2086⟩,(R (R Z3236 u47 47) u64 64)⟩,⟨⟨Z721,(R Z4460 u124 124),Z721,Z721⟩,⟨Z1500,Z5970,Z1500,Z1500⟩,⟨Z2371,Z6926,Z2371,Z2371⟩,Z3475⟩⟩,⟨⟨⟨Z151,Z3756,Z151,Z151⟩,⟨(R u27 Z945 27),(R Z4766 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1640,Z6260,Z1640,Z1640⟩,⟨Z2806,(R (R Z7338 u47 47) u111 111),Z2806,Z2806⟩⟩,⟨⟨Z397,(R Z3996 u8 8),Z397,Z397⟩,⟨(R Z1169 u21 21),(R Z5092 u100 100),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1890 101),Z6546,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2981 121),Z7699,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z640,Z4248,Z640,Z640⟩,⟨(R u27 Z1364 27),(R Z5370 u124 124),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2148,(R (R Z6774 u47 47) u111 111),Z2148,Z2148⟩,(R u128 (R Z3311 u124 124) 128)⟩,⟨⟨Z753,Z4532,Z753,Z753⟩,⟨Z1519,Z6000,Z1519,Z1519⟩,⟨(R u108 Z2474 108),Z6983,(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3616,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z793,(R Z4612 u124 124),Z793,Z793⟩,⟨Z1542,Z6058,Z1542,Z1542⟩,⟨(R u116 (R u82 Z2582 82) 116),Z7058,(R u116 (R u82 Z2582 82) 116),(R u116 (R u82 Z2582 82) 116)⟩⟩,⟨⟨Z247,Z3814,Z247,Z247⟩,⟨Z1021,(R Z4832 u8 8),Z1021,Z1021⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6312,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u128 (R u116 Z2890 116) 128),Z7425,(R u128 (R u116 Z2890 116) 128),(R u128 (R u116 Z2890 116) 128)⟩⟩,⟨⟨(R u10 Z472 10),Z4068,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1203,Z5159,Z1203,Z1203⟩,⟨(R u37 Z1962 37),Z6595,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z3124 57),(R (R Z7782 u47 47) u111 111),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R u10 Z677 10),Z4328,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1394,Z5679,Z1394,Z1394⟩,⟨(R (R u108 (R Z2274 u100 100) 108) u124 124),Z6837,(R (R u108 (R Z2274 u100 100) 108) u124 124),(R (R u108 (R Z2274 u100 100) 108) u124 124)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3654,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z815,(R Z4684 u124 124),Z815,Z815⟩,⟨(R u27 Z1565 27),Z6094,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2639,Z7112,Z2639,Z2639⟩⟩,⟨⟨(R Z323 u8 8),Z3858,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z4874 u8 8),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1763,Z6344,Z1763,Z1763⟩,⟨(R u57 Z2929 57),(R (R Z7456 u47 47) u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4136,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1241,(R Z5190 u124 124),Z1241,Z1241⟩,⟨Z2052,(R (R Z6684 u47 47) u111 111),Z2052,Z2052⟩,(R u128 Z3187 128)⟩,⟨⟨Z700,Z4404,Z700,Z700⟩,⟨(R Z1446 u124 124),(R (R Z5870 u56 56) u124 124),(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨Z2335,Z6889,Z2335,Z2335⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3708,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u82 Z924 82),(R Z4749 u8 8),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1608,Z6162,Z1608,Z1608⟩,⟨(R u101 Z2738 101),Z7161,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z385,Z3882,Z385,Z385⟩,⟨(R u82 Z1132 82),(R Z5069 u56 56),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨Z1831,Z6510,Z1831,Z1831⟩,⟨(R u57 Z2948 57),Z7652,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z590 u44 44),Z4196,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5341,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2102 121),Z6738,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3252⟩,⟨⟨Z725,(R Z4476 u100 100),Z725,Z725⟩,⟨Z1504,Z5986,Z1504,Z1504⟩,⟨Z2378,Z6936,Z2378,Z2378⟩,Z3508⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3762,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u91 Z971 91),(R (R Z4781 u8 8) u124 124),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1644,Z6264,Z1644,Z1644⟩,⟨(R Z2829 u56 56),(R (R Z7348 u47 47) u111 111),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z401,(R Z4008 u8 8),Z401,Z401⟩,⟨(R u85 Z1178 85),Z5106,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1895 101),(R (R Z6551 u47 47) u111 111),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7718 u47 47) u111 111),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z647,Z4256,Z647,Z647⟩,⟨(R u27 Z1377 27),(R Z5386 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2160,Z6783,Z2160,Z2160⟩,(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨Z764,(R Z4544 u124 124),Z764,Z764⟩,⟨Z1524,(R (R Z6009 u47 47) u111 111),Z1524,Z1524⟩,⟨(R u128 (R u108 Z2478 108) 128),Z6993,(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z801 u8 8),(R Z4636 u56 56),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1546,Z6065,Z1546,Z1546⟩,⟨Z2606,(R (R Z7063 u47 47) u111 111),Z2606,Z2606⟩⟩,⟨⟨(R Z272 u38 38),Z3820,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u82 Z1027 82),(R Z4840 u8 8),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1726,Z6318,Z1726,Z1726⟩,⟨(R u128 Z2894 128),Z7432,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u10 Z481 10),(R Z4084 u100 100),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R Z1223 u56 56),Z5164,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u101 Z1985 101),(R (R Z6610 u47 47) u111 111),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u121 Z3138 121),Z7806,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z681,(R Z4356 u56 56),Z681,Z681⟩,⟨(R u27 Z1399 27),(R (R Z5713 u56 56) u100 100),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2284 37),Z6846,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3661,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z821,(R Z4700 u124 124),Z821,Z821⟩,⟨(R u27 Z1572 27),Z6112,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2680 116),Z7119,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z334,Z3862,Z334,Z334⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R (R Z4891 u8 8) u124 124),(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨Z1787,Z6462,Z1787,Z1787⟩,⟨(R u121 Z2933 121),Z7466,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4148,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1247,(R Z5205 u124 124),Z1247,Z1247⟩,⟨(R Z2060 u100 100),Z6719,(R Z2060 u100 100),(R Z2060 u100 100)⟩,(R u128 Z3197 128)⟩,⟨⟨Z707,Z4424,Z707,Z707⟩,⟨(R Z1472 u21 21),Z5953,(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨Z2345,Z6895,Z2345,Z2345⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3721,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u82 (R Z930 u81 81) 82),(R Z4754 u8 8),(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨(R Z1628 u64 64),Z6247,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7299,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z389,Z3922,Z389,Z389⟩,⟨Z1148,Z5076,Z1148,Z1148⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z6515 u47 47) u111 111),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u57 Z2952 57),Z7661,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z608,Z4212,Z608,Z608⟩,⟨(R u10 Z1319 10),Z5351,(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨Z2122,Z6746,Z2122,Z2122⟩,(R u128 Z3294 128)⟩,⟨⟨Z732,(R Z4500 u56 56),Z732,Z732⟩,⟨Z1509,Z5991,Z1509,Z1509⟩,⟨Z2435,(R (R Z6941 u47 47) u111 111),Z2435,Z2435⟩,Z3515⟩⟩,⟨⟨⟨Z178,Z3776,Z178,Z178⟩,⟨(R Z985 u81 81),(R (R Z4789 u8 8) u100 100),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u128 Z1648 128),Z6272,(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨Z2837,(R (R Z7357 u47 47) u111 111),Z2837,Z2837⟩⟩,⟨⟨Z405,(R Z4024 u8 8),Z405,Z405⟩,⟨Z1183,Z5114,Z1183,Z1183⟩,⟨(R u101 Z1901 101),Z6570,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7735,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z660,Z4271,Z660,Z660⟩,⟨(R u91 Z1381 91),Z5417,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2195 u44 44) u47 47),(R (R Z6788 u47 47) u111 111),(R (R Z2195 u44 44) u47 47),(R (R Z2195 u44 44) u47 47)⟩,Z3322⟩,⟨⟨(R Z774 u111 111),(R Z4560 u100 100),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1529,Z6024,Z1529,Z1529⟩,⟨(R u57 Z2490 57),Z7001,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3639,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z806,Z4656,Z806,Z806⟩,⟨Z1550,Z6070,Z1550,Z1550⟩,⟨(R Z2618 u52 52),Z7072,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R Z294 u69 69),Z3830,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u116 (R u82 Z1031 82) 116),(R (R Z4855 u8 8) u56 56),(R u116 (R u82 Z1031 82) 116),(R u116 (R u82 Z1031 82) 116)⟩,⟨(R Z1734 u38 38),Z6327,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2904 116),(R (R Z7439 u47 47) u111 111),(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨Z512,(R Z4105 u56 56),Z512,Z512⟩,⟨Z1230,Z5176,Z1230,Z1230⟩,⟨(R u101 Z1997 101),Z6624,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z3150 121)⟩,⟨⟨Z685,Z4368,Z685,Z685⟩,⟨(R u27 Z1403 27),(R (R (R Z5783 u56 56) u100 100) u124 124),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2307 101),Z6857,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3388⟩⟩,⟨⟨⟨Z88,Z3670,Z88,Z88⟩,⟨Z826,(R Z4724 u124 124),Z826,Z826⟩,⟨(R u91 Z1586 91),Z6132,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 (R Z2696 u100 100) 116),Z7135,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩⟩,⟨⟨(R Z349 u69 69),Z3868,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u54 Z1111 54),(R (R Z4900 u8 8) u56 56),(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨(R Z1812 u100 100),(R (R Z6473 u47 47) u111 111),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u121 Z2939 121),Z7634,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z565,Z4164,Z565,Z565⟩,⟨Z1251,(R Z5282 u124 124),Z1251,Z1251⟩,⟨(R u57 Z2067 57),Z6723,(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3211⟩,⟨⟨Z717,Z4444,Z717,Z717⟩,⟨(R u85 Z1482 85),Z5958,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R Z2354 u38 38),Z6920,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3742,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u82 (R Z934 u81 81) 82),(R Z4759 u8 8),(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,⟨(R Z1632 u64 64),Z6254,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R (R u54 (R Z2776 u38 38) 54) u56 56),Z7333,(R (R u54 (R Z2776 u38 38) 54) u56 56),(R (R u54 (R Z2776 u38 38) 54) u56 56)⟩⟩,⟨⟨Z393,(R Z3980 u8 8),Z393,Z393⟩,⟨Z1157,(R Z5085 u124 124),Z1157,Z1157⟩,⟨(R u37 Z1881 37),Z6534,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u121 Z2977 121),Z7688,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z612 u74 74),Z4232,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u82 Z1348 82),(R Z5359 u56 56),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u10 Z2137 10),Z6769,(R u10 Z2137 10),(R u10 Z2137 10)⟩,(R u128 Z3304 128)⟩,⟨⟨(R Z748 u47 47),(R Z4516 u100 100),(R Z748 u47 47),(R Z748 u47 47)⟩,⟨Z1513,Z5996,Z1513,Z1513⟩,⟨(R (R (R Z2460 u44 44) u47 47) u64 64),Z6976,(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R (R Z2460 u44 44) u47 47) u64 64)⟩,Z3547⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3786,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R (R Z1011 u18 18) u52 52),(R Z4800 u8 8),(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,⟨(R u128 Z1652 128),Z6301,(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨Z2843,Z7368,Z2843,Z2843⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z4035 u8 8) u56 56),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u85 Z1188 85),(R Z5135 u124 124),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1935 101),Z6579,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R (R (R Z3077 u44 44) u52 52) u64 64),(R (R Z7743 u47 47) u111 111),(R (R (R Z3077 u44 44) u52 52) u64 64),(R (R (R Z3077 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R Z669 u69 69),Z4284,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1385 91),(R (R Z5547 u56 56) u100 100),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2250 108),Z6821,(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3341⟩,⟨⟨Z778,(R (R Z4576 u56 56) u100 100),Z778,Z778⟩,⟨Z1533,Z6040,Z1533,Z1533⟩,⟨(R Z2537 u81 81),Z7010,(R Z2537 u81 81),(R Z2537 u81 81)⟩,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z787,Z4600,Z787,Z787⟩,⟨Z1539,Z6053,Z1539,Z1539⟩,⟨(R u116 Z2570 116),Z7053,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3810,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u82 Z1016 82),(R (R Z4822 u8 8) u56 56),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6309,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2856,Z7386,Z2856,Z2856⟩⟩,⟨⟨(R Z455 u74 74),Z4052,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1199,(R Z5148 u100 100),Z1199,Z1199⟩,⟨Z1958,(R (R Z6584 u47 47) u111 111),Z1958,Z1958⟩,⟨(R u57 Z3112 57),Z7770,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z674,Z4316,Z674,Z674⟩,⟨(R u91 Z1391 91),(R Z5676 u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 (R Z2271 u100 100) 108),Z6830,(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,Z3359⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3651,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z811,Z4672,Z811,Z811⟩,⟨(R u27 Z1559 27),(R (R Z6082 u47 47) u111 111),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2627 116),Z7080,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨Z300,Z3840,Z300,Z300⟩,⟨(R u85 Z1070 85),(R (R Z4866 u8 8) u100 100),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1760 u100 100),Z6341,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z2923 57),Z7451,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4120,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1237,(R (R Z5187 u56 56) u124 124),Z1237,Z1237⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R Z6681 u47 47) u111 111),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,(R u54 Z3175 54)⟩,⟨⟨(R u10 Z690 10),Z4388,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1425 91),(R Z5814 u124 124),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2329,(R (R Z6876 u47 47) u111 111),Z2329,Z2329⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3694,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u82 Z920 82),(R Z4744 u8 8),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u91 Z1597 91),(R (R Z6150 u47 47) u111 111),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u54 (R u37 Z2703 37) 54),Z7146,(R u54 (R u37 Z2703 37) 54),(R u54 (R u37 Z2703 37) 54)⟩⟩,⟨⟨Z382,Z3879,Z382,Z382⟩,⟨(R u85 (R u82 Z1126 82) 85),(R (R Z5017 u56 56) u100 100),(R u85 (R u82 Z1126 82) 85),(R u85 (R u82 Z1126 82) 85)⟩,⟨Z1819,Z6494,Z1819,Z1819⟩,⟨(R u121 Z2945 121),Z7646,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u10 Z577 10),Z4184,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5329,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u121 Z2093 121),Z6733,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u128 Z3239 128)⟩,⟨⟨(R Z722 u74 74),Z4464,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1501,Z5972,Z1501,Z1501⟩,⟨Z2374,(R (R Z6927 u47 47) u111 111),Z2374,Z2374⟩,Z3479⟩⟩,⟨⟨⟨Z161,Z3758,Z161,Z161⟩,⟨(R u27 Z954 27),(R Z4767 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u128 Z1641 128),Z6261,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨Z2824,Z7341,Z2824,Z2824⟩⟩,⟨⟨Z398,(R Z4000 u8 8),Z398,Z398⟩,⟨(R u85 Z1175 85),(R Z5098 u56 56),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1891 101),Z6548,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2982 121),(R (R Z7700 u47 47) u111 111),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z642,Z4252,Z642,Z642⟩,⟨(R u27 Z1365 27),Z5371,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2154 108),Z6777,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨Z755,Z4536,Z755,Z755⟩,⟨Z1520,Z6005,Z1520,Z1520⟩,⟨(R u128 Z2475 128),Z6986,(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3618,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z796,Z4616,Z796,Z796⟩,⟨Z1543,Z6061,Z1543,Z1543⟩,⟨(R u116 (R u82 Z2583 82) 116),Z7059,(R u116 (R u82 Z2583 82) 116),(R u116 (R u82 Z2583 82) 116)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3816,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u116 Z1022 116),(R (R Z4834 u8 8) u56 56),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6313,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2891 116),Z7426,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u10 Z475 10),Z4072,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1206,(R Z5161 u56 56),Z1206,Z1206⟩,⟨(R u37 Z1970 37),Z6606,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z3132 121),Z7785,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u10 Z678 10),(R Z4332 u100 100),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u27 Z1395 27),(R (R Z5702 u56 56) u124 124),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R u108 (R Z2275 u100 100) 108) u124 124),Z6840,(R (R u108 (R Z2275 u100 100) 108) u124 124),(R (R u108 (R Z2275 u100 100) 108) u124 124)⟩,Z3376⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3656,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z817,Z4688,Z817,Z817⟩,⟨(R u27 Z1566 27),Z6106,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2646,(R (R Z7113 u47 47) u111 111),Z2646,Z2646⟩⟩,⟨⟨(R Z324 u8 8),Z3859,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),(R (R Z4885 u8 8) u56 56),(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨Z1765,Z6454,Z1765,Z1765⟩,⟨(R u121 Z2930 121),Z7459,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4139,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1243,(R Z5191 u124 124),Z1243,Z1243⟩,⟨Z2053,Z6713,Z2053,Z2053⟩,(R u128 Z3188 128)⟩,⟨⟨Z701,(R Z4408 u56 56),Z701,Z701⟩,⟨Z1447,(R Z5871 u56 56),Z1447,Z1447⟩,⟨Z2336,Z6890,Z2336,Z2336⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3716,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u82 Z926 82),(R Z4751 u8 8),(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1614,Z6236,Z1614,Z1614⟩,⟨(R u101 Z2740 101),(R (R Z7165 u47 47) u111 111),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z386,Z3883,Z386,Z386⟩,⟨(R u82 Z1133 82),Z5072,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R (R Z1839 u44 44) u52 52),Z6512,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u57 Z2949 57),Z7654,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z596,Z4200,Z596,Z596⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5345,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u121 Z2106 121),Z6739,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R Z3263 u111 111)⟩,⟨⟨Z726,Z4480,Z726,Z726⟩,⟨Z1505,Z5987,Z1505,Z1505⟩,⟨Z2379,Z6937,Z2379,Z2379⟩,Z3509⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3763,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u91 Z979 91),(R Z4785 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u128 Z1645 128),Z6269,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R Z2830 u56 56),Z7353,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z402,(R Z4015 u8 8),Z402,Z402⟩,⟨Z1180,Z5109,Z1180,Z1180⟩,⟨(R u101 Z1896 101),(R (R Z6552 u47 47) u111 111),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7721,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z650,Z4260,Z650,Z650⟩,⟨(R u91 Z1378 91),(R Z5400 u124 124),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2168 u74 74),Z6784,(R Z2168 u74 74),(R Z2168 u74 74)⟩,Z3317⟩,⟨⟨Z771,Z4548,Z771,Z771⟩,⟨Z1526,(R (R Z6010 u47 47) u111 111),Z1526,Z1526⟩,⟨(R u108 Z2479 108),Z6995,(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z803 u8 8),(R Z4640 u124 124),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1547,Z6066,Z1547,Z1547⟩,⟨Z2613,Z7066,Z2613,Z2613⟩⟩,⟨⟨Z284,Z3823,Z284,Z284⟩,⟨(R u116 (R u82 Z1028 82) 116),(R Z4842 u8 8),(R u116 (R u82 Z1028 82) 116),(R u116 (R u82 Z1028 82) 116)⟩,⟨Z1728,Z6319,Z1728,Z1728⟩,⟨Z2895,Z7434,Z2895,Z2895⟩⟩,⟨⟨(R u10 Z482 10),Z4088,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5173,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u101 Z1987 101),(R (R Z6611 u47 47) u111 111),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u121 Z3142 121),(R (R Z7810 u47 47) u111 111),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u10 Z682 10),(R Z4360 u124 124),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u27 Z1400 27),(R Z5748 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2285 37),Z6850,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3384⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3663,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z822,Z4704,Z822,Z822⟩,⟨(R u91 Z1580 91),Z6124,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2686 116),(R (R Z7123 u47 47) u111 111),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z343,Z3863,Z343,Z343⟩,⟨Z1095,(R (R Z4894 u8 8) u56 56),Z1095,Z1095⟩,⟨Z1788,Z6469,Z1788,Z1788⟩,⟨(R u121 Z2934 121),(R (R Z7474 u47 47) u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4152 u100 100),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1248,Z5206,Z1248,Z1248⟩,⟨Z2061,Z6720,Z2061,Z2061⟩,(R u128 Z3200 128)⟩,⟨⟨Z711,Z4428,Z711,Z711⟩,⟨(R Z1473 u21 21),Z5954,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2348,(R (R Z6896 u47 47) u111 111),Z2348,Z2348⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3722,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u82 (R Z931 u81 81) 82),(R Z4755 u8 8),(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨(R Z1629 u64 64),Z6248,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u54 Z2760 54),Z7301,(R u54 Z2760 54),(R u54 Z2760 54)⟩⟩,⟨⟨Z390,(R Z3934 u100 100),Z390,Z390⟩,⟨Z1154,Z5077,Z1154,Z1154⟩,⟨(R u37 Z1878 37),(R (R Z6516 u47 47) u111 111),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u57 Z2953 57),(R (R Z7662 u47 47) u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4216 u100 100),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1329 u18 18),Z5352,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u10 Z2126 10),Z6764,(R u10 Z2126 10),(R u10 Z2126 10)⟩,(R u128 Z3298 128)⟩,⟨⟨Z735,(R Z4504 u124 124),Z735,Z735⟩,⟨Z1510,Z5993,Z1510,Z1510⟩,⟨Z2450,Z6944,Z2450,Z2450⟩,Z3536⟩⟩,⟨⟨⟨Z179,Z3778,Z179,Z179⟩,⟨Z989,(R Z4792 u8 8),Z989,Z989⟩,⟨Z1649,(R (R Z6274 u47 47) u111 111),Z1649,Z1649⟩,⟨Z2839,Z7360,Z2839,Z2839⟩⟩,⟨⟨Z406,(R Z4028 u8 8),Z406,Z406⟩,⟨Z1184,Z5125,Z1184,Z1184⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6572,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7736 u47 47) u111 111),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4272,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1382 91),(R Z5460 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2198 108),Z6791,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3327⟩,⟨⟨(R Z775 u111 111),(R Z4564 u100 100),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1530,Z6030,Z1530,Z1530⟩,⟨(R u57 Z2503 57),Z7003,(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3641,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z807,(R Z4660 u56 56),Z807,Z807⟩,⟨Z1552,Z6072,Z1552,Z1552⟩,⟨(R Z2619 u52 52),Z7073,(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨(R Z295 u69 69),Z3833,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1032,(R (R Z4859 u8 8) u100 100),Z1032,Z1032⟩,⟨(R Z1735 u38 38),(R (R Z6329 u47 47) u111 111),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u128 Z2905 128),Z7442,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4107 u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1232,Z5177,Z1232,Z1232⟩,⟨(R u101 Z2000 101),(R (R Z6653 u47 47) u111 111),(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z3155⟩,⟨⟨Z686,Z4372,Z686,Z686⟩,⟨(R u27 Z1404 27),(R (R Z5784 u56 56) u100 100),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2310 101),(R (R Z6858 u47 47) u111 111),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3689,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z827,(R Z4728 u124 124),Z827,Z827⟩,⟨(R u91 Z1590 91),Z6134,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R u116 (R Z2697 u100 100) 116) u124 124),Z7137,(R (R u116 (R Z2697 u100 100) 116) u124 124),(R (R u116 (R Z2697 u100 100) 116) u124 124)⟩⟩,⟨⟨(R Z350 u69 69),Z3873,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u54 Z1115 54),(R (R Z4901 u8 8) u124 124),(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨(R Z1813 u100 100),(R (R Z6474 u47 47) u111 111),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u121 Z2940 121),(R (R Z7638 u47 47) u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u10 Z566 10),Z4168,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨Z1252,Z5313,Z1252,Z1252⟩,⟨(R u57 Z2070 57),Z6725,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R Z718 u74 74),Z4448,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u85 Z1487 85),Z5966,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R Z2355 u38 38),Z6921,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3743,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z936,(R Z4761 u8 8),Z936,Z936⟩,⟨Z1634,Z6255,Z1634,Z1634⟩,⟨(R (R u54 (R Z2777 u38 38) 54) u56 56),Z7334,(R (R u54 (R Z2777 u38 38) 54) u56 56),(R (R u54 (R Z2777 u38 38) 54) u56 56)⟩⟩,⟨⟨Z394,(R Z3984 u8 8),Z394,Z394⟩,⟨Z1158,Z5086,Z1158,Z1158⟩,⟨(R u37 Z1885 37),Z6535,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2978 121),Z7691,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z618,Z4236,Z618,Z618⟩,⟨(R u82 Z1351 82),(R Z5360 u124 124),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R Z2138 u44 44),Z6770,(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u128 Z3305 128)⟩,⟨⟨(R Z749 u47 47),Z4520,(R Z749 u47 47),(R Z749 u47 47)⟩,⟨Z1515,Z5997,Z1515,Z1515⟩,⟨(R (R Z2461 u44 44) u64 64),(R (R Z6977 u47 47) u111 111),(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,Z3550⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3787,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R Z1012 u18 18) u52 52),(R Z4801 u8 8),(R (R Z1012 u18 18) u52 52),(R (R Z1012 u18 18) u52 52)⟩,⟨Z1653,Z6303,Z1653,Z1653⟩,⟨Z2850,Z7371,Z2850,Z2850⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4036 u8 8) u56 56),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u85 Z1189 85),Z5136,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1936 101),Z6580,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z3105,Z7746,Z3105,Z3105⟩⟩,⟨⟨(R Z670 u69 69),Z4292,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1387 91),Z5596,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2253 108),Z6823,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3351⟩,⟨⟨Z780,(R (R Z4580 u100 100) u124 124),Z780,Z780⟩,⟨Z1534,Z6041,Z1534,Z1534⟩,⟨Z2541,(R (R Z7011 u47 47) u111 111),Z2541,Z2541⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3614,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z789,Z4604,Z789,Z789⟩,⟨Z1540,Z6054,Z1540,Z1540⟩,⟨(R u116 (R u82 Z2571 82) 116),Z7056,(R u116 (R u82 Z2571 82) 116),(R u116 (R u82 Z2571 82) 116)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3811,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u82 Z1018 82),(R Z4826 u8 8),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6310,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2857,(R (R Z7390 u47 47) u111 111),Z2857,Z2857⟩⟩,⟨⟨(R u10 Z463 10),Z4056,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1201,(R (R Z5153 u56 56) u100 100),Z1201,Z1201⟩,⟨(R u37 Z1959 37),Z6593,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z3117 57),(R (R Z7771 u47 47) u111 111),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z675,Z4320,Z675,Z675⟩,⟨(R u91 Z1392 91),(R Z5677 u124 124),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R u108 Z2272 108) u124 124),Z6833,(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3652,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z812,Z4676,Z812,Z812⟩,⟨(R u27 Z1560 27),(R (R Z6083 u47 47) u111 111),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2630 116),Z7108,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨Z317,Z3841,Z317,Z317⟩,⟨(R u85 Z1072 85),(R Z4869 u8 8),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R Z1761 u100 100),Z6342,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u57 Z2925 57),Z7453,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4124,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1238,(R Z5188 u56 56),Z1238,Z1238⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z6682 u47 47) u111 111),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u54 Z3178 54)⟩,⟨⟨Z691,Z4396,Z691,Z691⟩,⟨(R u91 Z1426 91),Z5816,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2330,Z6885,Z2330,Z2330⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3696,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u82 Z921 82),(R (R Z4747 u8 8) u56 56),(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R u91 Z1598 91),(R (R Z6151 u47 47) u111 111),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u54 (R u37 Z2706 37) 54),(R (R Z7147 u47 47) u111 111),(R u54 (R u37 Z2706 37) 54),(R u54 (R u37 Z2706 37) 54)⟩⟩,⟨⟨Z383,Z3880,Z383,Z383⟩,⟨(R u85 (R u82 Z1127 82) 85),(R Z5025 u56 56),(R u85 (R u82 Z1127 82) 85),(R u85 (R u82 Z1127 82) 85)⟩,⟨Z1822,Z6496,Z1822,Z1822⟩,⟨Z2946,(R (R Z7647 u47 47) u111 111),Z2946,Z2946⟩⟩,⟨⟨(R u10 Z579 10),Z4188,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5338,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u121 Z2096 121),Z6736,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u128 Z3241 128)⟩,⟨⟨(R Z723 u74 74),Z4468,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1502,Z5982,Z1502,Z1502⟩,⟨Z2376,Z6934,Z2376,Z2376⟩,Z3483⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3759,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z967 91),(R Z4768 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u128 Z1642 128),Z6262,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R Z2827 u56 56),Z7343,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z399,(R Z4004 u8 8),Z399,Z399⟩,⟨(R u85 Z1176 85),Z5101,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1892 101),(R (R Z6549 u47 47) u111 111),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2998 u124 124),Z7703,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z643,Z4253,Z643,Z643⟩,⟨(R u27 Z1371 27),Z5372,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2155 108),Z6781,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨Z758,(R Z4540 u56 56),Z758,Z758⟩,⟨Z1521,Z6006,Z1521,Z1521⟩,⟨Z2476,(R (R Z6987 u47 47) u111 111),Z2476,Z2476⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3619,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z798 u8 8),Z4620,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1544,Z6062,Z1544,Z1544⟩,⟨(R u82 Z2587 82),Z7060,(R u82 Z2587 82),(R u82 Z2587 82)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3817,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u116 Z1025 116),(R (R Z4835 u8 8) u124 124),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6315,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2892 116),Z7428,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u10 Z478 10),Z4076,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1212,(R Z5162 u124 124),Z1212,Z1212⟩,⟨(R u37 Z1971 37),Z6608,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z3136 121),(R (R Z7789 u47 47) u111 111),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z679,Z4336,Z679,Z679⟩,⟨(R u27 Z1396 27),(R Z5703 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2276,Z6842,Z2276,Z2276⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3658,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z818,Z4692,Z818,Z818⟩,⟨(R u27 Z1570 27),Z6108,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2674 116),Z7116,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z331,Z3860,Z331,Z331⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4887 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1773,Z6456,Z1773,Z1773⟩,⟨(R u121 Z2931 121),Z7462,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4140,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1244,Z5192,Z1244,Z1244⟩,⟨(R Z2058 u100 100),Z6715,(R Z2058 u100 100),(R Z2058 u100 100)⟩,Z3194⟩,⟨⟨Z705,(R Z4412 u124 124),Z705,Z705⟩,⟨(R Z1469 u21 21),Z5891,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2341,Z6891,Z2341,Z2341⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3718,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u82 Z927 82),(R Z4752 u8 8),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1620,Z6245,Z1620,Z1620⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7296,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z387,Z3885,Z387,Z387⟩,⟨Z1135,Z5073,Z1135,Z1135⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z6513 u47 47) u111 111),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u57 Z2950 57),(R (R Z7655 u47 47) u111 111),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u108 Z598 108),Z4204,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5349 u124 124),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2112,Z6742,Z2112,Z2112⟩,(R u128 Z3292 128)⟩,⟨⟨Z727,Z4488,Z727,Z727⟩,⟨Z1506,Z5989,Z1506,Z1506⟩,⟨Z2380,Z6938,Z2380,Z2380⟩,Z3510⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3764,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u91 Z980 91),(R Z4786 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1646,Z6270,Z1646,Z1646⟩,⟨(R Z2831 u56 56),Z7354,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z403,(R Z4016 u8 8),Z403,Z403⟩,⟨Z1181,(R Z5111 u56 56),Z1181,Z1181⟩,⟨(R u101 Z1898 101),Z6562,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7725 u47 47) u111 111),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z654,Z4264,Z654,Z654⟩,⟨(R u91 Z1379 91),(R Z5415 u124 124),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2170,Z6785,Z2170,Z2170⟩,Z3319⟩,⟨⟨(R Z772 u111 111),Z4552,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1527,(R (R Z6011 u47 47) u111 111),Z1527,Z1527⟩,⟨(R u128 (R u108 Z2480 108) 128),(R (R Z6996 u47 47) u111 111),(R u128 (R u108 Z2480 108) 128),(R u128 (R u108 Z2480 108) 128)⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z804,Z4644,Z804,Z804⟩,⟨Z1548,Z6067,Z1548,Z1548⟩,⟨(R Z2615 u52 52),Z7070,(R Z2615 u52 52),(R Z2615 u52 52)⟩⟩,⟨⟨Z285,Z3824,Z285,Z285⟩,⟨(R u82 Z1029 82),(R (R Z4846 u8 8) u124 124),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1732,Z6320,Z1732,Z1732⟩,⟨(R u128 (R u116 Z2902 116) 128),Z7435,(R u128 (R u116 Z2902 116) 128),(R u128 (R u116 Z2902 116) 128)⟩⟩,⟨⟨(R u10 Z484 10),Z4096,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5174 u56 56),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u101 Z1988 101),(R (R Z6612 u47 47) u111 111),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u121 Z3143 121),(R (R Z7835 u47 47) u111 111),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u10 Z683 10),Z4363,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u27 Z1401 27),(R (R Z5757 u56 56) u100 100),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2296 37),(R (R Z6851 u47 47) u111 111),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3666,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z823,(R (R Z4712 u56 56) u124 124),Z823,Z823⟩,⟨(R u91 Z1584 91),Z6126,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u124 124),Z7131,(R (R u116 (R Z2694 u100 100) 116) u124 124),(R (R u116 (R Z2694 u100 100) 116) u124 124)⟩⟩,⟨⟨(R Z347 u69 69),Z3864,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1109,(R (R (R Z4898 u8 8) u56 56) u124 124),Z1109,Z1109⟩,⟨Z1789,Z6470,Z1789,Z1789⟩,⟨(R u121 Z2935 121),Z7477,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4156,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1249,(R Z5218 u56 56),Z1249,Z1249⟩,⟨(R Z2062 u100 100),Z6721,(R Z2062 u100 100),(R Z2062 u100 100)⟩,Z3203⟩,⟨⟨Z712,(R Z4432 u100 100),Z712,Z712⟩,⟨(R u85 Z1475 85),Z5955,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R Z2351 u38 38),Z6899,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3724,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u82 (R Z932 u81 81) 82),(R Z4756 u8 8),(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨(R Z1630 u64 64),Z6250,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u54 Z2771 54),(R (R Z7302 u47 47) u111 111),(R u54 Z2771 54),(R u54 Z2771 54)⟩⟩,⟨⟨Z391,(R Z3976 u8 8),Z391,Z391⟩,⟨Z1155,Z5081,Z1155,Z1155⟩,⟨(R u37 Z1879 37),Z6526,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 Z2954 57),(R (R Z7673 u47 47) u111 111),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u108 Z610 108),Z4220,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u82 Z1344 82),Z5354,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨Z2134,Z6767,Z2134,Z2134⟩,(R u128 Z3299 128)⟩,⟨⟨Z745,Z4508,Z745,Z745⟩,⟨Z1511,Z5994,Z1511,Z1511⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),Z6972,(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩,Z3545⟩⟩,⟨⟨⟨Z184,Z3782,Z184,Z184⟩,⟨Z995,(R (R Z4796 u8 8) u124 124),Z995,Z995⟩,⟨(R u128 Z1650 128),Z6286,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨Z2841,Z7364,Z2841,Z2841⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4032 u8 8),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u85 Z1186 85),Z5132,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1932 101),Z6577,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R (R (R Z3073 u44 44) u52 52) u64 64),Z7739,(R (R (R Z3073 u44 44) u52 52) u64 64),(R (R (R Z3073 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R Z666 u69 69),(R Z4276 u100 100),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1383 91),(R (R Z5469 u56 56) u100 100),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2205 108),Z6819,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3337⟩,⟨⟨(R Z776 u111 111),(R Z4572 u100 100),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1531,Z6037,Z1531,Z1531⟩,⟨(R u121 Z2516 121),(R (R Z7004 u47 47) u111 111),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3642,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z808,(R Z4661 u124 124),Z808,Z808⟩,⟨Z1553,Z6078,Z1553,Z1553⟩,⟨(R u116 Z2621 116),Z7074,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R Z296 u69 69),Z3835,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u116 Z1033 116),(R (R Z4861 u8 8) u100 100),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R Z1737 u38 38),(R (R Z6330 u47 47) u111 111),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u57 Z2915 57),Z7445,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4108 u56 56),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1233,(R Z5179 u56 56),Z1233,Z1233⟩,⟨Z2011,(R (R Z6654 u47 47) u111 111),Z2011,Z2011⟩,Z3158⟩,⟨⟨Z687,Z4376,Z687,Z687⟩,⟨(R u91 Z1421 91),(R (R Z5811 u56 56) u124 124),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2311 101),Z6861,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3690,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z828,(R Z4733 u8 8),Z828,Z828⟩,⟨(R u91 Z1591 91),Z6138,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u124 124),Z7139,(R (R u116 (R Z2698 u100 100) 116) u124 124),(R (R u116 (R Z2698 u100 100) 116) u124 124)⟩⟩,⟨⟨(R Z352 u69 69),Z3874,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 (R u82 Z1122 82) 85),(R Z4917 u56 56),(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,⟨(R Z1814 u100 100),(R (R Z6475 u47 47) u111 111),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2941 121),Z7641,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u10 Z567 10),Z4172,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z1253,(R Z5324 u124 124),Z1253,Z1253⟩,⟨(R u57 Z2074 57),(R (R Z6726 u47 47) u111 111),(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z719 u74 74),Z4452,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u85 Z1493 85),Z5968,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2367,Z6922,Z2367,Z2367⟩,Z3470⟩⟩,⟨⟨⟨Z139,Z3746,Z139,Z139⟩,⟨(R u27 Z938 27),(R (R Z4764 u8 8) u56 56),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1635,Z6256,Z1635,Z1635⟩,⟨(R u54 (R Z2778 u38 38) 54),Z7335,(R u54 (R Z2778 u38 38) 54),(R u54 (R Z2778 u38 38) 54)⟩⟩,⟨⟨Z395,(R Z3988 u8 8),Z395,Z395⟩,⟨Z1167,Z5087,Z1167,Z1167⟩,⟨(R (R u37 Z1888 37) u38 38),Z6536,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 Z2979 121),(R (R Z7692 u47 47) u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z621,(R Z4240 u56 56),Z621,Z621⟩,⟨(R Z1356 u74 74),Z5361,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u108 Z2144 108),Z6771,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u128 Z3306 128)⟩,⟨⟨Z751,Z4524,Z751,Z751⟩,⟨Z1516,Z5998,Z1516,Z1516⟩,⟨(R u108 Z2472 108),Z6980,(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3551⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3789,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R (R Z1013 u18 18) u52 52),(R (R Z4803 u8 8) u100 100),(R (R Z1013 u18 18) u52 52),(R (R Z1013 u18 18) u52 52)⟩,⟨Z1659,Z6304,Z1659,Z1659⟩,⟨Z2853,(R (R Z7372 u47 47) u111 111),Z2853,Z2853⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4040 u8 8) u124 124),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1190 85),Z5137,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1938 101),(R (R Z6581 u47 47) u111 111),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 Z3106 57),(R (R Z7754 u47 47) u111 111),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z671,(R Z4300 u56 56),Z671,Z671⟩,⟨(R u91 Z1388 91),Z5602,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2256 108),(R (R Z6824 u47 47) u111 111),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3352⟩,⟨⟨Z781,(R Z4584 u100 100),Z781,Z781⟩,⟨Z1536,Z6042,Z1536,Z1536⟩,⟨(R u54 Z2547 54),(R (R Z7022 u47 47) u111 111),(R u54 Z2547 54),(R u54 Z2547 54)⟩,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3615,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z790,(R Z4608 u56 56),Z790,Z790⟩,⟨Z1541,Z6057,Z1541,Z1541⟩,⟨(R u116 Z2581 116),Z7057,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3813,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u116 (R u82 Z1019 82) 116),(R (R Z4828 u8 8) u100 100),(R u116 (R u82 Z1019 82) 116),(R u116 (R u82 Z1019 82) 116)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6311,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2858,Z7424,Z2858,Z2858⟩⟩,⟨⟨(R u10 Z471 10),Z4064,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1202,Z5158,Z1202,Z1202⟩,⟨(R u37 Z1961 37),Z6594,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z3118 57),Z7774,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u10 Z676 10),Z4324,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1393 91),Z5678,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R u108 (R Z2273 u100 100) 108) u124 124),(R (R Z6834 u47 47) u111 111),(R (R u108 (R Z2273 u100 100) 108) u124 124),(R (R u108 (R Z2273 u100 100) 108) u124 124)⟩,Z3373⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3653,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z814,(R Z4680 u56 56),Z814,Z814⟩,⟨(R u27 Z1564 27),(R (R Z6084 u47 47) u111 111),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2632,Z7109,Z2632,Z2632⟩⟩,⟨⟨(R Z322 u8 8),Z3854,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 Z1077 85),(R (R Z4872 u8 8) u56 56),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R Z1762 u100 100),Z6343,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z2926 57),Z7455,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4128,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1239,(R Z5189 u56 56),Z1239,Z1239⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R Z6683 u47 47) u111 111),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,(R Z3181 u64 64)⟩,⟨⟨Z699,Z4400,Z699,Z699⟩,⟨(R u91 Z1428 91),(R (R Z5869 u56 56) u124 124),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2332,Z6886,Z2332,Z2332⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3706,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u82 Z922 82),(R (R Z4748 u8 8) u124 124),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1606,(R (R Z6152 u47 47) u111 111),Z1606,Z1606⟩,⟨(R u54 (R u37 Z2708 37) 54),(R (R Z7158 u47 47) u111 111),(R u54 (R u37 Z2708 37) 54),(R u54 (R u37 Z2708 37) 54)⟩⟩,⟨⟨Z384,Z3881,Z384,Z384⟩,⟨(R u85 Z1129 85),(R (R Z5051 u56 56) u124 124),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1825,Z6498,Z1825,Z1825⟩,⟨(R u57 Z2947 57),Z7650,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z582,Z4192,Z582,Z582⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5340,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u121 Z2100 121),Z6737,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u128 Z3246 128)⟩,⟨⟨Z724,Z4472,Z724,Z724⟩,⟨Z1503,Z5985,Z1503,Z1503⟩,⟨Z2377,Z6935,Z2377,Z2377⟩,Z3485⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3760,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u91 Z970 91),(R (R Z4780 u8 8) u56 56),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1643,Z6263,Z1643,Z1643⟩,⟨(R Z2828 u56 56),Z7347,(R Z2828 u56 56),(R Z2828 u56 56)⟩⟩,⟨⟨Z400,(R Z4007 u8 8),Z400,Z400⟩,⟨(R u85 Z1177 85),Z5103,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1894 101),(R (R Z6550 u47 47) u111 111),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7707 u47 47) u111 111),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z645,Z4255,Z645,Z645⟩,⟨(R u27 Z1372 27),(R (R Z5378 u56 56) u100 100),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2157 108),Z6782,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u128 (R Z3315 u124 124) 128)⟩,⟨⟨Z761,(R Z4543 u124 124),Z761,Z761⟩,⟨Z1522,Z6008,Z1522,Z1522⟩,⟨(R u128 Z2477 128),Z6992,(R u128 Z2477 128),(R u128 Z2477 128)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z799 u8 8),Z4624,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1545,Z6064,Z1545,Z1545⟩,⟨Z2594,Z7062,Z2594,Z2594⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3818,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u82 Z1026 82),(R Z4836 u8 8),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨Z1712,Z6317,Z1712,Z1712⟩,⟨(R u128 Z2893 128),(R (R Z7429 u47 47) u111 111),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u10 Z480 10),Z4080,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R Z1222 u8 8),Z5163,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u37 Z1974 37),(R (R Z6609 u47 47) u111 111),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z3137 121),(R (R Z7803 u47 47) u111 111),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z680,Z4344,Z680,Z680⟩,⟨(R u27 Z1398 27),(R Z5704 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2281 37),(R (R Z6843 u47 47) u111 111),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3380⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3660,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z820,(R Z4696 u56 56),Z820,Z820⟩,⟨(R u27 Z1571 27),Z6110,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2677 116),Z7118,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z332,Z3861,Z332,Z332⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),(R (R Z4890 u8 8) u56 56),(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨Z1786,Z6458,Z1786,Z1786⟩,⟨(R u121 Z2932 121),(R (R Z7463 u47 47) u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4144,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1246,Z5199,Z1246,Z1246⟩,⟨(R Z2059 u100 100),Z6716,(R Z2059 u100 100),(R Z2059 u100 100)⟩,(R u128 Z3196 128)⟩,⟨⟨Z706,Z4416,Z706,Z706⟩,⟨Z1470,Z5907,Z1470,Z1470⟩,⟨Z2342,Z6892,Z2342,Z2342⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3719,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u82 Z929 82),(R Z4753 u8 8),(R u82 Z929 82),(R u82 Z929 82)⟩,⟨Z1623,Z6246,Z1623,Z1623⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7297,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z388,Z3886,Z388,Z388⟩,⟨(R u82 Z1138 82),Z5075,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R Z6514 u47 47) u111 111),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u57 Z2951 57),Z7658,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u108 Z600 108),Z4208,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1307,Z5350,Z1307,Z1307⟩,⟨Z2117,(R (R Z6743 u47 47) u111 111),Z2117,Z2117⟩,(R u128 Z3293 128)⟩,⟨⟨Z729,Z4492,Z729,Z729⟩,⟨Z1507,Z5990,Z1507,Z1507⟩,⟨Z2381,Z6940,Z2381,Z2381⟩,Z3512⟩⟩,⟨⟨⟨Z172,Z3775,Z172,Z172⟩,⟨(R u91 Z982 91),(R Z4787 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u128 Z1647 128),Z6271,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨Z2832,Z7356,Z2832,Z2832⟩⟩,⟨⟨Z404,(R Z4020 u8 8),Z404,Z404⟩,⟨Z1182,(R Z5112 u124 124),Z1182,Z1182⟩,⟨(R u101 Z1899 101),Z6564,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7733,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z656,Z4268,Z656,Z656⟩,⟨(R u91 Z1380 91),(R Z5416 u124 124),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2193 u44 44) u47 47),Z6787,(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩,Z3321⟩,⟨⟨(R Z773 u111 111),(R Z4556 u100 100),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1528,Z6022,Z1528,Z1528⟩,⟨(R u128 Z2481 128),Z6999,(R u128 Z2481 128),(R u128 Z2481 128)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3637,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z805,Z4652,Z805,Z805⟩,⟨Z1549,Z6068,Z1549,Z1549⟩,⟨(R Z2616 u52 52),Z7071,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z287,Z3825,Z287,Z287⟩,⟨(R u116 (R u82 Z1030 82) 116),(R Z4847 u8 8),(R u116 (R u82 Z1030 82) 116),(R u116 (R u82 Z1030 82) 116)⟩,⟨(R Z1733 u38 38),Z6325,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u128 (R u116 Z2903 116) 128),Z7438,(R u128 (R u116 Z2903 116) 128),(R u128 (R u116 Z2903 116) 128)⟩⟩,⟨⟨(R u10 Z485 10),Z4100,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5175 u124 124),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u101 Z1996 101),Z6622,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u10 Z684 10),Z4364,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u27 Z1402 27),(R (R Z5770 u56 56) u100 100),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2299 u47 47),Z6854,(R Z2299 u47 47),(R Z2299 u47 47)⟩,Z3386⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3668,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z825,(R Z4716 u56 56),Z825,Z825⟩,⟨(R u91 Z1585 91),Z6130,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R u116 Z2695 116) u124 124),(R (R Z7132 u47 47) u111 111),(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩⟩,⟨⟨(R Z348 u69 69),Z3866,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u54 Z1110 54),(R (R Z4899 u8 8) u56 56),(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨Z1791,Z6471,Z1791,Z1791⟩,⟨(R u121 Z2937 121),(R (R Z7481 u47 47) u111 111),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z560,Z4160,Z560,Z560⟩,⟨Z1250,(R (R Z5273 u56 56) u100 100),Z1250,Z1250⟩,⟨(R Z2063 u100 100),Z6722,(R Z2063 u100 100),(R Z2063 u100 100)⟩,(R Z3209 u118 118)⟩,⟨⟨Z713,Z4436,Z713,Z713⟩,⟨(R u85 Z1481 85),Z5956,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R Z2353 u38 38),Z6917,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3739,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u82 (R Z933 u81 81) 82),(R (R Z4758 u8 8) u100 100),(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨(R Z1631 u64 64),Z6253,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R (R u54 (R Z2774 u38 38) 54) u56 56),Z7305,(R (R u54 (R Z2774 u38 38) 54) u56 56),(R (R u54 (R Z2774 u38 38) 54) u56 56)⟩⟩,⟨⟨Z392,(R Z3979 u8 8),Z392,Z392⟩,⟨Z1156,(R Z5084 u56 56),Z1156,Z1156⟩,⟨(R u37 Z1880 37),Z6533,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u57 Z2955 57),(R (R Z7680 u47 47) u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u108 Z611 108),Z4228,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1346,Z5356,Z1346,Z1346⟩,⟨(R u10 Z2135 10),Z6768,(R u10 Z2135 10),(R u10 Z2135 10)⟩,(R u128 Z3300 128)⟩,⟨⟨(R Z747 u47 47),Z4512,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨Z1512,Z5995,Z1512,Z1512⟩,⟨(R (R (R Z2458 u44 44) u47 47) u64 64),Z6973,(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R (R Z2458 u44 44) u47 47) u64 64)⟩,Z3546⟩⟩,⟨⟨⟨Z188,Z3784,Z188,Z188⟩,⟨Z1006,(R Z4797 u8 8),Z1006,Z1006⟩,⟨(R u128 Z1651 128),Z6288,(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨Z2842,(R (R Z7365 u47 47) u111 111),Z2842,Z2842⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R (R Z4033 u8 8) u56 56),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u85 Z1187 85),(R Z5134 u56 56),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z1933 101),Z6578,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7742,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R Z668 u69 69),Z4280,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1384 91),(R Z5477 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2222 u111 111),Z6820,(R Z2222 u111 111),(R Z2222 u111 111)⟩,Z3339⟩,⟨⟨Z777,(R (R Z4573 u56 56) u100 100),Z777,Z777⟩,⟨Z1532,Z6038,Z1532,Z1532⟩,⟨(R u121 Z2525 121),Z7007,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨Z35,Z3644,Z35,Z35⟩,⟨Z809,(R Z4664 u124 124),Z809,Z809⟩,⟨(R u27 Z1554 27),Z6080,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2623 116),Z7076,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R Z297 u69 69),Z3837,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u116 Z1034 116),(R (R (R Z4864 u8 8) u56 56) u100 100),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1758,(R (R Z6331 u47 47) u111 111),Z1758,Z1758⟩,⟨(R u57 Z2917 57),Z7447,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u27 Z524 27),(R Z4112 u124 124),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1234,(R Z5180 u124 124),Z1234,Z1234⟩,⟨Z2016,(R (R Z6656 u47 47) u111 111),Z2016,Z2016⟩,(R u54 Z3166 54)⟩,⟨⟨(R u10 Z688 10),Z4380,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1422 91),(R Z5812 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2320 101),(R (R Z6869 u47 47) u111 111),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3691,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z829,(R Z4736 u8 8),Z829,Z829⟩,⟨(R u91 Z1592 91),Z6140,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u124 124),(R (R Z7140 u47 47) u111 111),(R (R u116 (R Z2699 u100 100) 116) u124 124),(R (R u116 (R Z2699 u100 100) 116) u124 124)⟩⟩,⟨⟨Z380,Z3875,Z380,Z380⟩,⟨(R u85 Z1123 85),(R Z4948 u56 56),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R Z1815 u100 100),(R (R Z6476 u47 47) u111 111),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u121 Z2942 121),Z7643,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z570,(R Z4176 u56 56),Z570,Z570⟩,⟨Z1254,Z5327,Z1254,Z1254⟩,⟨(R u57 Z2076 57),Z6729,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R Z720 u74 74),(R Z4456 u56 56),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1496,Z5969,Z1496,Z1496⟩,⟨Z2368,Z6923,Z2368,Z2368⟩,Z3472⟩⟩,⟨⟨⟨Z141,Z3749,Z141,Z141⟩,⟨(R u27 Z941 27),(R (R Z4765 u8 8) u124 124),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u128 Z1636 128),Z6258,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R (R u54 (R Z2779 u38 38) 54) u56 56),Z7337,(R (R u54 (R Z2779 u38 38) 54) u56 56),(R (R u54 (R Z2779 u38 38) 54) u56 56)⟩⟩,⟨⟨Z396,(R Z3992 u8 8),Z396,Z396⟩,⟨Z1168,Z5088,Z1168,Z1168⟩,⟨(R u101 Z1889 101),Z6538,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 Z2980 121),Z7695,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z639,(R Z4244 u124 124),Z639,Z639⟩,⟨(R u27 Z1363 27),Z5362,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2145 108),Z6773,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u128 Z3310 128)⟩,⟨⟨Z752,Z4528,Z752,Z752⟩,⟨Z1518,Z5999,Z1518,Z1518⟩,⟨(R u128 (R u108 Z2473 108) 128),Z6982,(R u128 (R u108 Z2473 108) 128),(R u128 (R u108 Z2473 108) 128)⟩,Z3563⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3791,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R Z1014 u52 52),(R (R Z4809 u8 8) u56 56),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6305,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2854,Z7375,Z2854,Z2854⟩⟩,⟨⟨(R u65 Z447 65),(R Z4044 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1193,(R Z5144 u56 56),Z1193,Z1193⟩,⟨(R u101 Z1940 101),(R (R Z6582 u47 47) u111 111),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u57 Z3110 57),Z7757,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u10 Z672 10),(R Z4304 u124 124),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1389 91),(R (R Z5613 u56 56) u100 100),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2262 108),Z6827,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3353⟩,⟨⟨Z783,(R Z4588 u100 100),Z783,Z783⟩,⟨Z1537,Z6043,Z1537,Z1537⟩,⟨(R u54 Z2558 54),Z7025,(R u54 Z2558 54),(R u54 Z2558 54)⟩,Z3602⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38172 ok38172)
