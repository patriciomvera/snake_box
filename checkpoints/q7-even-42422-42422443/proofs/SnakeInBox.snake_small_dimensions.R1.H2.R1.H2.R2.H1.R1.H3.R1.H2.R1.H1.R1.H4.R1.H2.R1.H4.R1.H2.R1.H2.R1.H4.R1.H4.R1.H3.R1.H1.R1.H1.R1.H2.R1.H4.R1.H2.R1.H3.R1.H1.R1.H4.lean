import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s25769 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963865987097739310) (lf 57349) (lf 57349)) (node (lf 11215908654132681343016) (lf 9297933724652820332584) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16711852185) (lf 8707745983091911983112) (lf 16711852185) (lf 16711852185)) (lf 141304224522429)) (node (node (lf 7379454317793767399558) (lf 1117002668079775816) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8120639513) (lf 9371954891426951331886) (lf 8120639513) (lf 8120639513)) (node (lf 2105569) (lf 107762475499588) (lf 2105569) (lf 2105569)) (lf 3383707)) (node (node (lf 1302559) (lf 1144052856904466556) (lf 1302559) (lf 1302559)) (node (lf 869299194305118384) (lf 882803942382665736) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040943843) (lf 140750106083456) (lf 16040943843) (lf 16040943843)) (lf 3309929)) (node (node (lf 26940786647049) (lf 1144050654458658936) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989263) (lf 1153029268759904324) (lf 6375989263) (lf 6375989263)) (node (lf 9224480056518695862450) (lf 8191246189211708604484) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1026904287253135384))) (node (node (node (lf 1335443) (lf 1026919680415924276) (lf 1335443) (lf 1335443)) (node (lf 864788446912544912) (lf 963862686750916648) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14967070931) (lf 84672328613902) (lf 14967070931) (lf 14967070931)) (lf 141304358985951)) (node (node (lf 7600842271574581174410) (lf 1026938372113596502) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1126004373065261234) (lf 1135012667536048192) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 125909316706469) (lf 999895884232376368) (lf 125909316706469) (lf 125909316706469)) (lf 3408153)) (node (node (lf 4362330137) (lf 92368641327144) (lf 4362330137) (lf 4362330137)) (node (lf 11953940565910645915652) (lf 120958292705294) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1135037413930598572) (lf 1071986464021921900) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3424633)) (node (node (lf 3959808045) (lf 8264952076524132401176) (lf 3959808045) (lf 3959808045)) (node (lf 15034073232) (lf 140754066047104) (lf 15034073232) (lf 15034073232)) (node (lf 16980549845) (lf 8781650087062056714310) (lf 16980549845) (lf 16980549845)) (lf 963857191004717086))) (node (node (node (lf 1105927) (lf 1135009370007896122) (lf 1105927) (lf 1105927)) (node (lf 103915996881045) (lf 9372080988917983051816) (lf 103915996881045) (lf 103915996881045)) (node (lf 69825498701855) (lf 7231862345302922264590) (lf 69825498701855) (lf 69825498701855)) (lf 70927023743041)) (node (node (lf 954862087250813074) (lf 1117015865977405536) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1135011022429913260) (lf 1144024264971518024) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1108016365720846534) (lf 120959567822918) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3506485)) (node (node (lf 88255274414894044227608610) (lf 95667176210478) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8486466157489704943750) (lf 129754385776748) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1076488969238724782) (lf 999920074561929252) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 107212585435160)) (node (node (lf 129754184655012) (lf 8264898036627138740254) (lf 129754184655012) (lf 129754184655012)) (node (lf 14832804037) (lf 882786899952435208) (lf 14832804037) (lf 14832804037)) (lf 17249018101) (lf 900827139132686376))) (node (node (node (lf 9740205143286557491204) (lf 1116998270033264704) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1466519) (lf 8412679162496524402732) (lf 1466519) (lf 1466519)) (node (lf 8265145767599913156766) (lf 8781532962685419290638) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304358969569)) (node (node (lf 1677910025) (lf 126456924340326) (lf 1677910025) (lf 1677910025)) (node (lf 12819226783) (lf 1135032458745348196) (lf 12819226783) (lf 12819226783)) (node (lf 7584129097) (lf 1062939682348564516) (lf 7584129097) (lf 7584129097)) (lf 3211591)) (node (node (lf 8412526037914533249156) (lf 1008923973939626070) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1486246157188972610) (lf 135804451323940) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 111830139851395718072385586) (lf 1062970470150537264) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 136349106659448)) (node (node (lf 855780697969049742) (lf 864777997390446622) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14430036119) (lf 7305649318299359805448) (lf 14430036119) (lf 14430036119)) (lf 9372081034554964132026) (lf 1144021519011135528)))) (node (node (node (node (lf 1106053) (lf 107214061568046) (lf 1106053) (lf 1106053)) (node (lf 97318524526761) (lf 7379562412976084877352) (lf 97318524526761) (lf 97318524526761)) (node (lf 16711753881) (lf 8191246156226359771144) (lf 16711753881) (lf 16711753881)) (lf 139104127525053)) (node (node (lf 17985536004) (lf 1144024265844047944) (lf 17985536004) (lf 17985536004)) (node (lf 16711622837) (lf 900825486107148352) (lf 16711622837) (lf 16711622837)) (node (lf 15772475619) (lf 129752708055148) (lf 15772475619) (lf 15772475619)) (lf 3326217)) (node (node (lf 122606218076303) (lf 864777999537930270) (lf 122606218076303) (lf 122606218076303)) (node (lf 1153027620231119024) (lf 999897532694511624) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 62129722662957) (lf 1062957274534608964) (lf 62129722662957) (lf 62129722662957)) (lf 3309933)) (node (node (lf 3288670217) (lf 711652311524687896) (lf 3288670217) (lf 3288670217)) (node (lf 1958095) (lf 999907980940656710) (lf 1958095) (lf 1958095)) (node (lf 8121131061) (lf 999920076709412932) (lf 8121131061) (lf 8121131061)) (lf 83572212760600))) (node (node (node (lf 73733) (lf 1135006071473012788) (lf 73733) (lf 73733)) (node (lf 483379) (lf 9298167911833444024360) (lf 483379) (lf 483379)) (node (lf 16846119067) (lf 882786900355088398) (lf 16846119067) (lf 16846119067)) (lf 9445881521099733975230)) (node (node (lf 11879456905) (lf 117657073221718) (lf 11879456905) (lf 11879456905)) (node (lf 106115557187765) (lf 9372081002112122585152) (lf 106115557187765) (lf 106115557187765)) (node (lf 134705543946405) (lf 107764757200964) (lf 134705543946405) (lf 134705543946405)) (lf 3162411)) (node (node (lf 794649) (lf 837764098355052588) (lf 794649) (lf 794649)) (node (lf 8412670170696942895236) (lf 1071955127135223822) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129856897071) (lf 8191147092427720228900) (lf 62129856897071) (lf 62129856897071)) (lf 3375485)) (node (node (lf 401453) (lf 9298023787849274884120) (lf 401453) (lf 401453)) (node (lf 14295916691) (lf 6493893499862860808200) (lf 14295916691) (lf 14295916691)) (node (lf 16443416757) (lf 1062971572614955102) (lf 16443416757) (lf 16443416757)) (lf 1026907585788018718))) (node (node (node (lf 9597689991) (lf 954868683447631936) (lf 9597689991) (lf 9597689991)) (node (lf 6936804533563976614036) (lf 810742498443296812) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 69825364418591) (lf 7231916388498450808846) (lf 69825364418591) (lf 69825364418591)) (lf 70926889590849)) (node (node (lf 2080579607) (lf 1144037463741677664) (lf 2080579607) (lf 2080579607)) (node (lf 8523358271) (lf 1026943867859796064) (lf 8523358271) (lf 8523358271)) (node (lf 9076870067985174806694) (lf 122060555845726) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506487)) (node (node (lf 99517145063587) (lf 900825488254632000) (lf 99517145063587) (lf 99517145063587)) (node (lf 4899528713) (lf 98418103107632) (lf 4899528713) (lf 4899528713)) (node (lf 7584211053) (lf 8707863092075386617892) (lf 7584211053) (lf 7584211053)) (lf 107213927612460)) (node (node (lf 3288719375) (lf 6641602572536254922782) (lf 3288719375) (lf 3288719375)) (node (lf 16443416725) (lf 1062930885047582728) (lf 16443416725) (lf 16443416725)) (lf 8523849851) (lf 1008913530189774888))) (node (node (node (lf 84122371432583) (lf 1144019867797536832) (lf 84122371432583) (lf 84122371432583)) (node (lf 1368215) (lf 9371954890327439704108) (lf 1368215) (lf 1368215)) (node (lf 9371950412022486253726) (lf 8707754993589701623822) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304224751809)) (node (node (lf 101715094446217) (lf 1144040762276560998) (lf 101715094446217) (lf 101715094446217)) (node (lf 1581121) (lf 1135043453861691504) (lf 1581121) (lf 1581121)) (node (lf 6778593321) (lf 882802294323183664) (lf 6778593321) (lf 6778593321)) (lf 3162443)) (node (node (lf 6912548903) (lf 1135030261064368224) (lf 6912548903) (lf 6912548903)) (node (lf 1695883) (lf 120958292983856) (lf 1695883) (lf 1695883)) (node (lf 2007251) (lf 8781713125362212110384) (lf 2007251) (lf 2007251)) (lf 139651064135806)) (node (node (lf 8781505959783715618958) (lf 1035914783230836766) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430150809) (lf 9445471630853560107016) (lf 14430150809) (lf 14430150809)) (lf 1711438235534573676) (lf 1008913530458210348)))) (node (node (node (node (lf 1597573) (lf 1144009972192886830) (lf 1597573) (lf 1597573)) (node (lf 97318524493969) (lf 9298023796645367906344) (lf 97318524493969) (lf 97318524493969)) (node (lf 1117010369560772760) (lf 999920072682881032) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 9445872513899808129212)) (node (node (lf 1216014783430770703) (lf 1008922877850550356) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416524441) (lf 963875880890449984) (lf 12416524441) (lf 12416524441)) (node (lf 6778806341) (lf 882795696850763812) (lf 6778806341) (lf 6778806341)) (lf 3293453)) (node (node (lf 999886538786652302) (lf 1116979578671136798) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1614019) (lf 1153019920025387016) (lf 1614019) (lf 1614019)) (node (lf 13429788193594314407980) (lf 999907979262935110) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3260783)) (node (node (lf 97318121808009) (lf 6641602569237720039448) (lf 97318121808009) (lf 97318121808009)) (node (lf 13893165199) (lf 1153030368271532102) (lf 13893165199) (lf 13893165199)) (node (lf 7852564565) (lf 8781650085962545086532) (lf 7852564565) (lf 7852564565)) (lf 1135014318682636312))) (node (node (node (lf 565253) (lf 900822189384204346) (lf 565253) (lf 565253)) (node (lf 1466515) (lf 9150611973642008690728) (lf 1466515) (lf 1466515)) (node (lf 1135030266232520916) (lf 1071938084704993294) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 70927023841401)) (node (node (lf 14161191059) (lf 1144031962425442390) (lf 14161191059) (lf 14161191059)) (node (lf 139100906021037) (lf 8486529204579442917448) (lf 139100906021037) (lf 139100906021037)) (node (lf 1099004218327990436) (lf 130854501384302) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3440943)) (node (node (lf 11208532131) (lf 963864887921655852) (lf 11208532131) (lf 11208532131)) (node (lf 98530627489893313900199942) (lf 16577151124) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 110620845065368920025317422) (lf 120958896865316) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3506557)) (node (node (lf 3288703013) (lf 9150593950447406153752) (lf 3288703013) (lf 3288703013)) (node (lf 1531287650685304900) (lf 8190993954647226564616) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 974951) (lf 1153052361255551086) (lf 974951) (lf 974951)) (lf 1134993976845107230))) (node (node (node (lf 10134610055) (lf 1008911878976176192) (lf 10134610055) (lf 10134610055)) (node (lf 93696104730989123072213014) (lf 9150449846254446313516) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202833862875) (lf 8781442890692871716878) (lf 140202833862875) (lf 140202833862875)) (lf 70926621089889)) (node (node (lf 10671562903) (lf 125357412712548) (lf 10671562903) (lf 10671562903)) (node (lf 8523341871) (lf 1135030259722092640) (lf 8523341871) (lf 8523341871)) (node (lf 6913040425) (lf 1062971567783116894) (lf 6913040425) (lf 6913040425)) (lf 3375425)) (node (node (lf 125905692598437) (lf 1116998270368809024) (lf 125905692598437) (lf 125905692598437)) (node (lf 110514274869385) (lf 14765416602) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584210993) (lf 990899681972748336) (lf 7584210993) (lf 7584210993)) (lf 116561319952468)) (node (node (lf 91277957943850287122137102) (lf 8264916051025648255006) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 9003002017000365523092) (lf 103364428890120) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16980599019) (lf 1035935127954047016))) (node (node (node (lf 110511187370117) (lf 1008916277022687304) (lf 110511187370117) (lf 110511187370117)) (node (lf 1515577) (lf 1116987273641852972) (lf 1515577) (lf 1515577)) (node (lf 15101321437) (lf 1062970467868835854) (lf 15101321437) (lf 15101321437)) (lf 1157564759124410560)) (node (node (lf 828746454143238280) (lf 138551552344176) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8657575985) (lf 1112467182413004808) (lf 8657575985) (lf 8657575985)) (node (lf 8120770601) (lf 1062946279418331184) (lf 8120770601) (lf 8120770601)) (lf 3490133)) (node (node (lf 15503532199) (lf 1117018061578109028) (lf 15503532199) (lf 15503532199)) (node (lf 1794187) (lf 135802840907844) (lf 1794187) (lf 1794187)) (node (lf 2023635) (lf 1071964476071067716) (lf 2023635) (lf 2023635)) (lf 774702708119928856)) (node (node (lf 62125695688749) (lf 6420241649148895789096) (lf 62125695688749) (lf 62125695688749)) (node (lf 16711868617) (lf 8781442887394336833544) (lf 16711868617) (lf 16711868617)) (lf 141304224768189) (lf 94567329038380)))) (node (node (node (node (lf 1597575) (lf 900818890849321012) (lf 1597575) (lf 1597575)) (node (lf 106114751766673) (lf 900812291967615016) (lf 106114751766673) (lf 106114751766673)) (node (lf 14967087323) (lf 9445732839631948070920) (lf 14967087323) (lf 14967087323)) (lf 115457138711704186634747966)) (node (node (lf 113810124972175) (lf 1135023667417153620) (lf 113810124972175) (lf 113810124972175)) (node (lf 1414197357364863026) (lf 9371954901322555981888) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 6778560549) (lf 103365905383472) (lf 6778560549) (lf 6778560549)) (lf 3244303)) (node (node (lf 8191210140077751713934) (lf 900812294115098664) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1613893) (lf 98416626614286) (lf 1613893) (lf 1613893)) (node (lf 139104127590573) (lf 129757137289324) (lf 139104127590573) (lf 139104127590573)) (lf 3359091)) (node (node (lf 792726454291169416) (lf 6641611576436974796824) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 15101141137) (lf 135805525524588) (lf 15101141137) (lf 15101141137)) (node (lf 16712114405) (lf 1062970471626932294) (lf 16712114405) (lf 16712114405)) (lf 878294296917508126))) (node (node (node (lf 13221568645) (lf 1026922978950807610) (lf 13221568645) (lf 13221568645)) (node (lf 1387172460663054386) (lf 1134999473396514856) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 138553499295956) (lf 120956614983694) (lf 138553499295956) (lf 138553499295956)) (lf 70927023808625)) (node (node (lf 99516071190661) (lf 1035951072684589152) (lf 99516071190661) (lf 99516071190661)) (node (lf 139100905971885) (lf 1035937872975020104) (lf 139100905971885) (lf 139100905971885)) (node (lf 7449927751) (lf 999906879348654148) (lf 7449927751) (lf 7449927751)) (lf 3309873)) (node (node (lf 1351717) (lf 1116987275252531244) (lf 1351717) (lf 1351717)) (node (lf 8486466157489772093634) (lf 135802840580164) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 140203773452463) (lf 8707745998485074772004) (lf 140203773452463) (lf 140203773452463)) (lf 3408255)) (node (node (lf 130304007577765) (lf 1134990677303492632) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295916741) (lf 84672328564744) (lf 14295916741) (lf 14295916741)) (lf 2023655) (lf 878296496611885096))) (node (node (node (lf 13356032135) (lf 1035935129564659776) (lf 13356032135) (lf 13356032135)) (node (lf 1515671) (lf 9150485875051465343020) (lf 1515671) (lf 1515671)) (node (lf 140202699612375) (lf 1071960074937548814) (lf 140202699612375) (lf 140202699612375)) (lf 116061638510494949099438144)) (node (node (lf 14429708439) (lf 1135032463510175844) (lf 14429708439) (lf 14429708439)) (node (lf 17114341567) (lf 9372081019704308629600) (lf 17114341567) (lf 17114341567)) (node (lf 8121016393) (lf 1153051256912085100) (lf 8121016393) (lf 8121016393)) (lf 3227973)) (node (node (lf 125906229436549) (lf 1035937875122503752) (lf 125906229436549) (lf 125906229436549)) (node (lf 1646789) (lf 140749502103680) (lf 1646789) (lf 1646789)) (node (lf 70926084186161) (lf 9445615768031868780592) (lf 70926084186161) (lf 70926084186161)) (lf 125357412974692)) (node (node (lf 131404458762415) (lf 783713204097630238) (lf 131404458762415) (lf 131404458762415)) (node (lf 14967038163) (lf 999883788799164424) (lf 14967038163) (lf 14967038163)) (lf 17114816731) (lf 1116999921246863400))) (node (node (node (lf 110512261243017) (lf 1035937874786959432) (lf 110512261243017) (lf 110512261243017)) (node (lf 8120639541) (lf 8264952088618760306734) (lf 8120639541) (lf 8120639541)) (node (lf 17248821471) (lf 9445795893325266255886) (lf 17248821471) (lf 17248821471)) (lf 3252619)) (node (node (lf 981871590588432522) (lf 1135043458626453624) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 141300197744817) (lf 98416626565128) (lf 141300197744817) (lf 141300197744817)) (node (lf 909419) (lf 14765490330) (lf 909419) (lf 909419)) (lf 3162463)) (node (node (lf 15503515783) (lf 136349106503792) (lf 15503515783) (lf 15503515783)) (node (lf 6375989319) (lf 120959433859140) (lf 6375989319) (lf 6375989319)) (node (lf 2056371) (lf 130856649195630) (lf 2056371) (lf 2056371)) (lf 900803497686532120)) (node (node (lf 35737416605737) (lf 8264916056523206393896) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711950549) (lf 1071960074534895624) (lf 16711950549) (lf 16711950549)) (lf 141304224719085) (lf 1135001673426501676))))) (node (node (node (node (node (lf 286725) (lf 1026916381881040942) (lf 286725) (lf 286725)) (node (lf 11216124826914795126824) (lf 9371720700947792756776) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16711950537) (lf 8781532959386884407304) (lf 16711950537) (lf 16711950537)) (lf 139104664527069)) (node (node (lf 7379454317793767399556) (lf 1117002671837872200) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12953526453) (lf 9371846808334429126708) (lf 12953526453) (lf 12953526453)) (node (lf 6913040483) (lf 108861987127366) (lf 6913040483) (lf 6913040483)) (lf 3178761)) (node (node (lf 6375596047) (lf 864774701003046936) (lf 6375596047) (lf 6375596047)) (node (lf 9445602264933595545776) (lf 891811141637423112) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16846282987) (lf 891820488694218820) (lf 16846282987) (lf 16846282987)) (lf 3178861)) (node (node (lf 3288670245) (lf 1144052853481914492) (lf 3288670245) (lf 3288670245)) (node (lf 7449731087) (lf 1153057307447263300) (lf 7449731087) (lf 7449731087)) (node (lf 2007157) (lf 8707755023276515573828) (lf 2007157) (lf 2007157)) (lf 1026927927625547800))) (node (node (node (lf 1597587) (lf 1035926879670681652) (lf 1597587) (lf 1597587)) (node (lf 864788446912512144) (lf 8486511172588747358248) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 16846151899) (lf 738671712278970382) (lf 16846151899) (lf 16846151899)) (lf 141304358887647)) (node (node (lf 7600842271574514024582) (lf 1026938375871692886) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 9224227824150620029082) (lf 1144019866925006912) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 134706081079493) (lf 1062946279015678000) (lf 134706081079493) (lf 134706081079493)) (lf 3195173)) (node (node (lf 6509813785) (lf 1116985076229275688) (lf 6509813785) (lf 6509813785)) (node (lf 1026937276696404162) (lf 135804451143694) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 138554371768492) (lf 1153051257314738284) (lf 138554371768492) (lf 138554371768492)) (lf 3449251)) (node (node (lf 1342130966160048162) (lf 810731503327019032) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 15034024080) (lf 1153057310265835630) (lf 15034024080) (lf 15034024080)) (node (lf 16980549813) (lf 8781713137456840015942) (lf 16980549813) (lf 16980549813)) (lf 963877533244899358))) (node (node (node (lf 1006706695) (lf 1144016569262653498) (lf 1006706695) (lf 1006706695)) (node (lf 134702859460773) (lf 7084333445201925619756) (lf 134702859460773) (lf 134702859460773)) (node (lf 69825364451415) (lf 990882087504740366) (lf 69825364451415) (lf 69825364451415)) (lf 70927023611969)) (node (node (lf 7822230218758660702340) (lf 1135030260728823904) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1135012671898681516) (lf 9298276015816687157320) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1108016365720846502) (lf 999907978860281926) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3522869)) (node (node (lf 88255274378863047984037892) (lf 1116988374764159022) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1646665) (lf 135805524934764) (lf 1646665) (lf 1646665)) (node (lf 1144045712696787118) (lf 1062970469345230884) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 86871083409438)) (node (node (lf 129754989985965) (lf 8486258965512056012830) (lf 129754989985965) (lf 129754989985965)) (node (lf 16443482325) (lf 891794099207192584) (lf 16443482325) (lf 16443482325)) (lf 16712114361) (lf 963862688562855976))) (node (node (node (lf 9740205152082650513412) (lf 1116999922857476160) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1564839) (lf 9371909854331165917228) (lf 1564839) (lf 1564839)) (node (lf 9371954918371161194654) (lf 9445615749340171108366) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141304358969537)) (node (node (lf 1261038683667218440) (lf 1117019160754192486) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 17114325167) (lf 1117019159479058534) (lf 17114325167) (lf 17114325167)) (node (lf 7584129065) (lf 1071946881603321892) (lf 7584129065) (lf 7584129065)) (lf 3227975)) (node (node (lf 8412526040113556504708) (lf 1144031962760986710) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1695939) (lf 1062939679261089828) (lf 1695939) (lf 1695939)) (node (lf 2023669) (lf 1071977669405294640) (lf 2023669) (lf 2023669)) (lf 136352529252472)) (node (node (lf 1071961176731410598) (lf 9371846796239801221150) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 9076798001593970114710) (lf 990882087102087176) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2072701) (lf 878307491996762156)))) (node (node (node (node (lf 1138821) (lf 1116999921649516590) (lf 1138821) (lf 1138821)) (node (lf 106114751783085) (lf 8265006128515753967656) (lf 106114751783085) (lf 106114751783085)) (node (lf 1117015867253227720) (lf 8707754990291166740488) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 9445872513900345131228)) (node (node (lf 1171471) (lf 1144024269602144328) (lf 1171471) (lf 1171471)) (node (lf 12953526441) (lf 9150485886046581620800) (lf 12953526441) (lf 12953526441)) (node (lf 15504007331) (lf 130852219682926) (lf 15504007331) (lf 15504007331)) (lf 3178765)) (node (node (lf 122606218043535) (lf 963857191340261406) (lf 122606218043535) (lf 122606218043535)) (node (lf 1153027620096901296) (lf 1062947927477813256) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 68727060930605) (lf 1071964473789366340) (lf 68727060930605) (lf 68727060930605)) (lf 3342701)) (node (node (lf 97318121824421) (lf 8486258962213521129496) (lf 97318121824421) (lf 97318121824421)) (node (lf 1695887) (lf 1062958375723958342) (lf 1695887) (lf 1695887)) (node (lf 8389566565) (lf 1062970471492714564) (lf 8389566565) (lf 8389566565)) (lf 107212585173016))) (node (node (node (lf 2483101701) (lf 1135014320561684532) (lf 2483101701) (lf 2483101701)) (node (lf 1482931) (lf 9371954888128416448552) (lf 1482931) (lf 1482931)) (node (lf 9224371956933029675162) (lf 891794099609845774) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9445881518900173848766)) (node (node (lf 96766755192968) (lf 117660831318102) (lf 96766755192968) (lf 96766755192968)) (node (lf 106115557187757) (lf 9371900862525073948744) (lf 106115557187757) (lf 106115557187757)) (node (lf 1099008066820260036) (lf 14765490324) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3195179)) (node (node (lf 794689) (lf 864785696119324716) (lf 794689) (lf 794689)) (node (lf 1026937276495052932) (lf 1112519959374577678) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 69826572574767) (lf 8707655926492527198244) (lf 69826572574767) (lf 69826572574767)) (lf 3391869)) (node (node (lf 7315267629) (lf 9371810764144247308312) (lf 7315267629) (lf 7315267629)) (node (lf 14430134419) (lf 846754804398145544) (lf 14430134419) (lf 14430134419)) (node (lf 9298276040562678857908) (lf 1071978771869712478) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 86870747643934))) (node (node (node (lf 10134560903) (lf 954870336271843392) (lf 10134560903) (lf 10134560903)) (node (lf 9002857885867424759972) (lf 7822257251347178405932) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 105785658228184424664121374) (lf 7305703364793423233038) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70926889525345)) (node (node (lf 5838675991) (lf 1035953267949748324) (lf 5838675991) (lf 5838675991)) (node (lf 4228341807) (lf 1035951067114553440) (lf 4228341807) (lf 4228341807)) (node (lf 7584145509) (lf 129757137240172) (lf 7584145509) (lf 7584145509)) (lf 3359035)) (node (node (lf 99517413499043) (lf 1008911879311720512) (lf 99517413499043) (lf 99517413499043)) (node (lf 4899512329) (lf 12617932954) (lf 4899512329) (lf 4899512329)) (node (lf 70926084202605) (lf 8781713118765142343716) (lf 70926084202605) (lf 70926084202605)) (lf 102264246198330)) (node (node (lf 7449485359) (lf 6862963501421172195358) (lf 7449485359) (lf 7449485359)) (node (lf 134705007206597) (lf 1071938084302340104) (lf 134705007206597) (lf 134705007206597)) (lf 8389615675) (lf 1026913083346157608))) (node (node (node (lf 92919001325703) (lf 1144021520621748288) (lf 92919001325703) (lf 92919001325703)) (node (lf 2023591) (lf 8486529189186280128556) (lf 2023591) (lf 2023591)) (node (lf 1843297) (lf 8781541969884674048014) (lf 1843297) (lf 1843297)) (lf 141304224555201)) (node (node (lf 10268876937) (lf 136348770959472) (lf 10268876937) (lf 10268876937)) (node (lf 4362592305) (lf 1144050653250650224) (lf 4362592305) (lf 4362592305)) (node (lf 8121098313) (lf 891809493577941040) (lf 8121098313) (lf 8121098313)) (lf 3375445)) (node (node (lf 11342766243) (lf 1144037460319125600) (lf 11342766243) (lf 11342766243)) (node (lf 1794243) (lf 135804451422256) (lf 1794243) (lf 1794243)) (node (lf 2007219) (lf 891820490975920196) (lf 2007219) (lf 2007219)) (lf 711652313336627224)) (node (node (lf 1071961176664227982) (lf 9150620975343705309214) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101255881) (lf 7231916385199915925512) (lf 15101255881) (lf 15101255881)) (lf 1711436586065756268) (lf 1026915282369413164)))) (node (node (node (node (lf 1138823) (lf 1144021519413788718) (lf 1138823) (lf 1138823)) (node (lf 106114751783057) (lf 9371810772940340330536) (lf 106114751783057) (lf 106114751783057)) (node (lf 1117015867253129368) (lf 1062970467466182664) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 9445872510601273245884)) (node (node (lf 87420906365063) (lf 1026937272601968724) (lf 87420906365063) (lf 87420906365063)) (node (lf 16711622825) (lf 1008911877164236864) (lf 16711622825) (lf 16711622825)) (node (lf 59930162520101) (lf 120957286121508) (lf 59930162520101) (lf 59930162520101)) (lf 3326221)) (node (node (lf 999903581552459926) (lf 1144001176435408926) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1630403) (lf 1153057303420731400) (lf 1630403) (lf 1630403)) (node (lf 13429788193594314358828) (lf 1071965573300994118) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3285391)) (node (node (lf 101716168319113) (lf 6862963498122637312024) (lf 101716168319113) (lf 101716168319113)) (node (lf 16040845519) (lf 1153057307581481030) (lf 16040845519) (lf 16040845519)) (node (lf 7852564533) (lf 8781713136357328388164) (lf 7852564533) (lf 7852564533)) (lf 1143997877564981272))) (node (node (node (lf 4630814725) (lf 963872584167505978) (lf 4630814725) (lf 4630814725)) (node (lf 1482805) (lf 1035920280788975656) (lf 1482805) (lf 1482805)) (node (lf 123160135155924) (lf 792718206342397966) (lf 123160135155924) (lf 123160135155924)) (lf 70927023841393)) (node (node (lf 14161240211) (lf 1144031966183538774) (lf 14161240211) (lf 14161240211)) (node (lf 106115557138605) (lf 1026930673720262728) (lf 106115557138605) (lf 106115557138605)) (node (lf 9003074083391570215076) (lf 140750106034304) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178801)) (node (node (lf 15235063971) (lf 1008900884195442732) (lf 15235063971) (lf 15235063971)) (node (lf 98531217785703672605851654) (lf 135801498402864) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 110621361578709332567638062) (lf 1062952877159186468) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3539325)) (node (node (lf 7315267629) (lf 1035911484695953432) (lf 7315267629) (lf 7315267629)) (node (lf 186924762046546) (lf 8707502788712033533960) (lf 186924762046546) (lf 186924762046546)) (node (lf 974935) (lf 8781713150650979549278) (lf 974935) (lf 974935)) (lf 1135014319085289502))) (node (node (node (lf 11208351879) (lf 1008913531800387648) (lf 11208351879) (lf 11208351879)) (node (lf 1515699) (lf 9371810775139363586092) (lf 1515699) (lf 1515699)) (node (lf 140202833862871) (lf 882808890587643918) (lf 140202833862871) (lf 140202833862871)) (lf 70926621089857)) (node (node (lf 14429659287) (lf 1117018061242564708) (lf 14429659287) (lf 14429659287)) (node (lf 12953575611) (lf 1144037459111051360) (lf 12953575611) (lf 12953575611)) (node (lf 8121098343) (lf 1071978767037874270) (lf 8121098343) (lf 8121098343)) (lf 3440961)) (node (node (lf 99517145063557) (lf 1135012668878323776) (lf 99517145063557) (lf 99517145063557)) (node (lf 1646791) (lf 122057804431454) (lf 1646791) (lf 1646791)) (node (lf 70926084202545) (lf 8191237171017337569328) (lf 70926084202545) (lf 70926084202545)) (lf 117660831580246)) (node (node (lf 97318524477583) (lf 8412490003615593103390) (lf 97318524477583) (lf 97318524477583)) (node (lf 1761367) (lf 882790198487318536) (lf 1761367) (lf 1761367)) (lf 16980599003) (lf 92368305782824))) (node (node (node (lf 92919001391241) (lf 1008916280780783688) (lf 92919001391241) (lf 92919001391241)) (node (lf 4362543157) (lf 1135001672419770412) (lf 4362543157) (lf 4362543157)) (node (lf 141302345490653) (lf 1071977667123593230) (lf 141302345490653) (lf 141302345490653)) (lf 1157564759124213952)) (node (node (lf 102815008776339) (lf 139647305891952) (lf 102815008776339) (lf 102815008776339)) (node (lf 11806492703664705568816) (lf 98416223911944) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 13282196226605658701864) (lf 1071953478673088560) (lf 13282196226605658701864) (lf 13282196226605658701864)) (lf 3359063)) (node (node (lf 15503515811) (lf 126453501788262) (lf 15503515811) (lf 15503515811)) (node (lf 1925259) (lf 14765490355) (lf 1925259) (lf 1925259)) (node (lf 2023603) (lf 120959568150598) (lf 2023603) (lf 2023603)) (lf 810731505138958360)) (node (node (lf 35737416622121) (lf 6641602578033813061672) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430052505) (lf 891816089439748104) (lf 14430052505) (lf 14430052505)) (lf 139105067180253) (lf 107213927350316)))) (node (node (node (node (lf 1204363) (lf 963869285632622644) (lf 1204363) (lf 1204363)) (node (lf 106114751733905) (lf 9150485872852442087464) (lf 106114751733905) (lf 106114751733905)) (node (lf 14832853203) (lf 8781713103371979554824) (lf 14832853203) (lf 14832853203)) (lf 115457138711704186634616894)) (node (node (lf 6420178585566483398790) (lf 1144030866671910996) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105016045559963) (lf 1026926275673751616) (lf 105016045559963) (lf 105016045559963)) (node (lf 59930162274341) (lf 882802293920530480) (lf 59930162274341) (lf 59930162274341)) (lf 3260687)) (node (node (lf 253977) (lf 1008898685172187176) (lf 253977) (lf 253977)) (node (lf 55531042054213) (lf 806234502782550030) (lf 55531042054213) (lf 55531042054213)) (node (lf 138554371817700) (lf 130856648917102) (lf 138554371817700) (lf 138554371817700)) (lf 3391859)) (node (node (lf 828755251310133384) (lf 9150368770466037219352) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15034073288) (lf 130856649121902) (lf 15034073288) (lf 15034073288)) (node (lf 16712114389) (lf 1071977670881689670) (lf 16712114389) (lf 16712114389)) (lf 864777999202385950))) (node (node (node (lf 11074183301) (lf 102263910432826) (lf 11074183301) (lf 11074183301)) (node (lf 11363716797751741530148) (lf 1144006672785473576) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1826911) (lf 1062934183985119246) (lf 1826911) (lf 1826911)) (lf 70927023808609)) (node (node (lf 117110136316053) (lf 123154631360608) (lf 117110136316053) (lf 117110136316053)) (node (lf 864795044787683500) (lf 9150620998433449492552) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 131407143526599) (lf 1062957274131955780) (lf 131407143526599) (lf 131407143526599)) (lf 3375413)) (node (node (lf 29140078370853) (lf 1135001673762045996) (lf 29140078370853) (lf 29140078370853)) (node (lf 7896134315035445444742) (lf 108863664848966) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 140203773255855) (lf 990900780679086116) (lf 140203773255855) (lf 140203773255855)) (lf 3441023)) (node (node (lf 130304812916909) (lf 1143997876692451352) (lf 130304812916909) (lf 130304812916909)) (node (lf 14295916693) (lf 738671711876317192) (lf 14295916693) (lf 14295916693)) (lf 2023639) (lf 864783496760524840))) (node (node (node (lf 7305658333200028598407) (lf 105562445316160) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 2023609) (lf 9371846803936382615596) (lf 2023609) (lf 2023609)) (node (lf 140202699612319) (lf 7305793436785970806798) (lf 140202699612319) (lf 140202699612319)) (lf 141304359002361)) (node (node (lf 14429642887) (lf 1144039659006836836) (lf 14429642887) (lf 14429642887)) (node (lf 12819325103) (lf 1035953266137808996) (lf 12819325103) (lf 12819325103)) (node (lf 8121016361) (lf 1153052356423712878) (lf 8121016361) (lf 8121016361)) (lf 3293509)) (node (node (lf 6641602578041397330052) (lf 109960827371592) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13490495625) (lf 140754065506432) (lf 13490495625) (lf 13490495625)) (node (lf 8657969201) (lf 990900781484392496) (lf 8657969201) (lf 8657969201)) (lf 126456924602470)) (node (node (lf 131403519221903) (lf 8264952079822667284510) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134471) (lf 1062934183582466056) (lf 14430134471) (lf 14430134471)) (lf 17114816699) (lf 1134999474403246120))) (node (node (node (lf 7379382255801213173892) (lf 1035937878545055816) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4362543145) (lf 8486511175887282241582) (lf 4362543145) (lf 4362543145)) (node (lf 1843421) (lf 90170289455140) (lf 1843421) (lf 1843421)) (lf 3318163)) (node (node (lf 981886983952621706) (lf 1144050654123114616) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 106115557171377) (lf 135800021909512) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040960235) (lf 122058408411230) (lf 16040960235) (lf 16040960235)) (lf 3277151)) (node (node (lf 8486285992611741450374) (lf 138548129792112) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7449731143) (lf 1062957276212330564) (lf 7449731143) (lf 7449731143)) (node (lf 1859795) (lf 140752253845632) (lf 1859795) (lf 1859795)) (lf 954846693215076376)) (node (node (lf 62125695672361) (lf 8412490009113151242280) (lf 62125695672361) (lf 62125695672361)) (node (lf 15101239449) (lf 7305793433487435923464) (lf 15101239449) (lf 15101239449)) (lf 141304224719037) (lf 1135014320024813612))))) (node (node (node (node (node (lf 286727) (lf 1035935128356700206) (lf 286727) (lf 286727)) (node (lf 11216124835161333678124) (lf 8264925063722461151272) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 15101141145) (lf 9445615746041636225032) (lf 15101141145) (lf 15101141145)) (lf 139104664527037)) (node (node (lf 1171595) (lf 1135017066589290568) (lf 1171595) (lf 1171595)) (node (lf 12416622761) (lf 1008905280094470196) (lf 12416622761) (lf 12416622761)) (node (lf 15504023779) (lf 14765211796) (lf 15504023779) (lf 15504023779)) (lf 3211529)) (node (node (lf 87421577519247) (lf 83572548304920) (lf 87421577519247) (lf 87421577519247)) (node (lf 1153027620231151800) (lf 1112497968739041288) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1941613) (lf 120959433654340) (lf 1941613) (lf 1941613)) (lf 3195245)) (node (node (lf 2751766537) (lf 7084261376612771282968) (lf 2751766537) (lf 2751766537)) (node (lf 1695943) (lf 120959568076870) (lf 1695943) (lf 1695943)) (node (lf 8389599349) (lf 8781541999571487998020) (lf 8389599349) (lf 8389599349)) (lf 1035911486507892760))) (node (node (node (lf 1597603) (lf 98965375549492) (lf 1597603) (lf 1597603)) (node (lf 864788446778294416) (lf 1008898683024703528) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 14967070875) (lf 792714907807514638) (lf 14967070875) (lf 14967070875)) (lf 9445881521099734106334)) (node (node (lf 9731956873) (lf 1035945571368353878) (lf 9731956873) (lf 9731956873)) (node (lf 1126003273486450842) (lf 9298276011418640646208) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 134706081079461) (lf 1071953478270435376) (lf 134706081079461) (lf 134706081079461)) (lf 3227941)) (node (node (lf 6510092319) (lf 1134999474738790440) (lf 6510092319) (lf 6510092319)) (node (lf 954873085387358340) (lf 999897533097164814) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1957999) (lf 7305703376888051138596) (lf 1957999) (lf 1957999)) (lf 3187075)) (node (node (lf 1417261) (lf 8265006119719660945432) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 666610819303325704) (lf 5839167571) (lf 5839167571)) (node (lf 16443547861) (lf 9445795924111591833670) (lf 16443547861) (lf 16443547861)) (lf 1008893187278503966))) (node (node (node (lf 4764803079) (lf 900825487919087680) (lf 4764803079) (lf 4764803079)) (node (lf 134702859460757) (lf 8264925065921484406828) (lf 134702859460757) (lf 134702859460757)) (node (lf 69825364451359) (lf 8707601871202370748430) (lf 69825364451359) (lf 69825364451359)) (lf 70926889590897)) (node (node (lf 954862087049461892) (lf 1135030264486920288) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362592315) (lf 9372062992111659581512) (lf 4362592315) (lf 4362592315)) (node (lf 1108012517094375590) (lf 1062958373643583558) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3359031)) (node (node (lf 88255274414894044026257412) (lf 1008905282241953844) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4899528773) (lf 130853897404526) (lf 4899528773) (lf 4899528773)) (node (lf 1144045712428351662) (lf 1071977668599988260) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 107212988088350)) (node (node (lf 129754989961380) (lf 756691606333358110) (lf 129754989961380) (lf 129754989961380)) (node (lf 14832803989) (lf 120956212281352) (lf 14832803989) (lf 14832803989)) (lf 17249018041) (lf 963877533915988008))) (node (node (node (lf 9740205152083657170950) (lf 1135012668542779456) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1564823) (lf 8412724198492798189612) (lf 1564823) (lf 1564823)) (node (lf 9371954918371161129118) (lf 990900779202691086) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304358772929)) (node (node (lf 10268893333) (lf 1117019164512288870) (lf 10268893333) (lf 10268893333)) (node (lf 17114325151) (lf 1135033558256975974) (lf 17114325151) (lf 17114325151)) (node (lf 8121000009) (lf 1153011674896138276) (lf 8121000009) (lf 8121000009)) (lf 3293511)) (node (node (lf 8412526040113757855876) (lf 123154966904928) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1794255) (lf 882803945067020336) (lf 1794255) (lf 1794255)) (node (lf 2056437) (lf 1153042462698111024) (lf 2056437) (lf 2056437)) (lf 138548129915004)) (node (node (lf 1071953480082833550) (lf 1008893185466564638) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 15101255893) (lf 8707601867903835865096) (lf 15101255893) (lf 15101255893)) (lf 14020102025499227619436) (lf 900827139401121836)))) (node (node (node (node (lf 1204357) (lf 1135002772938129454) (lf 1204357) (lf 1204357)) (node (lf 97318524526737) (lf 864783494948585512) (lf 97318524526737) (lf 97318524526737)) (node (lf 1008923978503880856) (lf 8781541966586139164680) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 9445872513900345131196)) (node (node (lf 1216014782356905990) (lf 963886877818667092) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 12953526425) (lf 9298059838636526469184) (lf 12953526425) (lf 12953526425)) (node (lf 8634112179769926238370) (lf 140747824332928) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3195149)) (node (node (lf 122608365592719) (lf 1008893187614048286) (lf 122608365592719) (lf 122608365592719)) (node (lf 565315) (lf 1112518859460280328) (lf 565315) (lf 565315)) (node (lf 68726792429613) (lf 1153029267082182724) (lf 68726792429613) (lf 68726792429613)) (lf 3162479)) (node (node (lf 92919941079177) (lf 756688307798474776) (lf 92919941079177) (lf 92919941079177)) (node (lf 14966972615) (lf 1071965574978715718) (lf 14966972615) (lf 14966972615)) (node (lf 8389566549) (lf 1071977670747471940) (lf 8389566549) (lf 8389566549)) (lf 1116976279800709144))) (node (node (node (lf 4630585349) (lf 1144021519816441908) (lf 4630585349) (lf 4630585349)) (node (lf 1532083) (lf 8486529186987256873000) (lf 1532083) (lf 1532083)) (node (lf 139103053766869) (lf 120956212330510) (lf 139103053766869) (lf 139103053766869)) (lf 9408965512754617893054)) (node (node (lf 10134659219) (lf 1135024763170685014) (lf 10134659219) (lf 10134659219)) (node (lf 139101174472891) (lf 9371909869724328706120) (lf 139101174472891) (lf 139101174472891)) (node (lf 1099008066820260004) (lf 122058408362078) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3309867)) (node (node (lf 6510092313) (lf 900814493138354220) (lf 6510092313) (lf 6510092313)) (node (lf 1630279) (lf 1153019920428040206) (lf 1630279) (lf 1630279)) (node (lf 69826438291503) (lf 8781442902787499622436) (lf 69826438291503) (lf 69826438291503)) (lf 3416479)) (node (node (lf 368677) (lf 9371846792941266337816) (lf 368677) (lf 368677)) (node (lf 8043744303020015894674) (lf 7305550239107557474312) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 991351) (lf 1071986468451106924) (lf 991351) (lf 991351)) (lf 107212987826206))) (node (node (node (lf 11208302727) (lf 963875882702389312) (lf 11208302727) (lf 11208302727)) (node (lf 9002857885867424759956) (lf 8412553061706957799468) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 105785658228184424395685918) (lf 990888684574605326) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 70926889525313)) (node (node (lf 5838725143) (lf 1035953271707844708) (lf 5838725143) (lf 5838725143)) (node (lf 8523341883) (lf 9150621011627589025888) (lf 8523341883) (lf 8523341883)) (node (lf 8121016421) (lf 130856648867950) (lf 8121016421) (lf 8121016421)) (lf 3391803)) (node (node (lf 125906229436579) (lf 1035933477075992640) (lf 125906229436579) (lf 125906229436579)) (node (lf 13490512069) (lf 107764153270340) (lf 13490512069) (lf 13490512069)) (node (lf 62129856946225) (lf 120958896963632) (lf 62129856946225) (lf 62129856946225)) (lf 107215269789760)) (node (node (lf 61026184060943) (lf 7822194193255813709854) (lf 61026184060943) (lf 61026184060943)) (node (lf 121510330671253) (lf 738675010411200520) (lf 121510330671253) (lf 121510330671253)) (lf 8523833403) (lf 1026927928699289640))) (node (node (node (lf 110511187370119) (lf 954873085252239432) (lf 110511187370119) (lf 110511187370119)) (node (lf 2023575) (lf 9150611975841031946284) (lf 2023575) (lf 2023575)) (node (lf 8657838175) (lf 9445624756539425865742) (lf 8657838175) (lf 8657838175)) (lf 141303956119745)) (node (node (lf 12416393365) (lf 136352529055856) (lf 12416393365) (lf 12416393365)) (node (lf 8657575999) (lf 1144052852273938544) (lf 8657575999) (lf 8657575999)) (node (lf 8121098281) (lf 120958091477040) (lf 8121098281) (lf 8121098281)) (lf 3391829)) (node (node (lf 11745435815) (lf 1035953268285292644) (lf 11745435815) (lf 11745435815)) (node (lf 1925315) (lf 1112518862144634928) (lf 1925315) (lf 1925315)) (node (lf 2056439) (lf 120959433932868) (lf 2056439) (lf 2056439)) (lf 756688309610414104)) (node (node (lf 1450033) (lf 1116979577060458526) (lf 1450033) (lf 1450033)) (node (lf 16711950551) (lf 990888684171952136) (lf 16711950551) (lf 16711950551)) (lf 1711438235534524524) (lf 1026927928967725100)))) (node (node (node (node (lf 1204359) (lf 864790093830291508) (lf 1204359) (lf 1204359)) (node (lf 106114751766697) (lf 8412616109902717845544) (lf 106114751766697) (lf 106114751766697)) (node (lf 1117015867118911640) (lf 1071977666720940040) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 2089087)) (node (node (lf 96216999387271) (lf 116561319690324) (lf 96216999387271) (lf 96216999387271)) (node (lf 16711622809) (lf 9150593972437638709312) (lf 16711622809) (lf 16711622809)) (node (lf 7315693637) (lf 1062939681945911332) (lf 7315693637) (lf 7315693637)) (lf 3162383)) (node (node (lf 999903581552459918) (lf 783718703803252776) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1728707) (lf 98416223961102) (lf 1728707) (lf 1728707)) (node (lf 139104127639781) (lf 1153030366593810502) (lf 139104127639781) (lf 139104127639781)) (lf 3309935)) (node (node (lf 6789194545579406164104) (lf 7822194189957278826520) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14966972559) (lf 122060556099678) (lf 14966972559) (lf 14966972559)) (node (lf 7852433461) (lf 9445795923012080205892) (lf 7852433461) (lf 7852433461)) (lf 1144021517937393688))) (node (node (node (lf 10000343173) (lf 1008908580441292858) (lf 10000343173) (lf 10000343173)) (node (lf 1387139475112869924) (lf 9150620980841263448104) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 138553499295962) (lf 103364428939278) (lf 138553499295962) (lf 138553499295962)) (lf 70927023841377)) (node (node (lf 7748434236364146507923) (lf 1026943869671735392) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 139101174472885) (lf 9150611991234194735176) (lf 139101174472885) (lf 139101174472885)) (node (lf 1099008066820014244) (lf 891820488291565636) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3211569)) (node (node (lf 15235080355) (lf 1026915282704957484) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821732469624815622) (lf 12617932948) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 140203773485287) (lf 1071960076413943844) (lf 140203773485287) (lf 140203773485287)) (lf 3359103)) (node (node (lf 7315234853) (lf 9150620972045170425880) (lf 7315234853) (lf 7315234853)) (node (lf 186924762046532) (lf 8781289765007005958152) (lf 186924762046532) (lf 186924762046532)) (node (lf 2040055) (lf 9445804952201567518828) (lf 2040055) (lf 2040055)) (lf 1144001176099864606))) (node (node (node (lf 13355835527) (lf 1026926277485690944) (lf 13355835527) (lf 13355835527)) (node (lf 1564857) (lf 8412616112101741101100) (lf 1564857) (lf 1564857)) (node (lf 140202833862863) (lf 120958896685070) (lf 140202833862863) (lf 140202833862863)) (lf 70926620958785)) (node (node (lf 10671546515) (lf 1117018065000661092) (lf 10671546515) (lf 10671546515)) (node (lf 12953575599) (lf 9298276029010826690656) (lf 12953575599) (lf 12953575599)) (node (lf 7584145481) (lf 1153043560330690654) (lf 7584145481) (lf 7584145481)) (lf 3178821)) (node (node (lf 125906229469349) (lf 1144019868133081152) (lf 125906229469349) (lf 125906229469349)) (node (lf 13490512009) (lf 129754385825900) (lf 13490512009) (lf 13490512009)) (node (lf 8657969261) (lf 8707746005082144538672) (lf 8657969261) (lf 8657969261)) (lf 123154967126112)) (node (node (lf 131403519221927) (lf 9371720695450234617886) (lf 131403519221927) (lf 131403519221927)) (node (lf 12618104422856248672278) (lf 891797397742075912) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16980598971) (lf 107213658914856))) (node (node (node (lf 110511187435657) (lf 1026930675532202056) (lf 110511187435657) (lf 110511187435657)) (node (lf 3825639465) (lf 1144008871808729132) (lf 3825639465) (lf 3825639465)) (node (lf 1843423) (lf 1153042460416409614) (lf 1843423) (lf 1843423)) (lf 1157564758855778496)) (node (node (lf 120409073901723) (lf 139651063988336) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691421873) (lf 81372988235784) (lf 106115691421873) (lf 106115691421873)) (node (lf 7449976939) (lf 1153018271965904944) (lf 7449976939) (lf 7449976939)) (lf 3408215)) (node (node (lf 11745419399) (lf 1117019161089736806) (lf 11745419399) (lf 11745419399)) (node (lf 1053962173398139018) (lf 891820490371940420) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 2056419) (lf 122060556173406) (lf 2056419) (lf 2056419)) (lf 864774700667502616)) (node (node (lf 62125695688745) (lf 6862963506918730334248) (lf 62125695688745) (lf 62125695688745)) (node (lf 16711868569) (lf 120958896635912) (lf 16711868569) (lf 16711868569)) (lf 139105067180221) (lf 1116987274916986924)))) (node (node (node (node (lf 1335435) (lf 1008905281906409524) (lf 1335435) (lf 1335435)) (node (lf 864788446912544936) (lf 9298059825442386935848) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16846135515) (lf 9445795890026731372552) (lf 16846135515) (lf 16846135515)) (lf 115457138711701987074490430)) (node (node (lf 7600770206283894702214) (lf 1008923973604081750) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 138001394393243) (lf 1035933474928508992) (lf 138001394393243) (lf 138001394393243)) (node (lf 130307497681093) (lf 891809493175287856) (lf 130307497681093) (lf 130307497681093)) (lf 3293455)) (node (node (lf 532511) (lf 1026913083681701928) (lf 532511) (lf 532511)) (node (lf 11953868501719538221060) (lf 882803942785318926) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 130307833233580) (lf 140752253567104) (lf 130307833233580) (lf 130307833233580)) (lf 3252619)) (node (node (lf 828759099802173576) (lf 9297942723055982067736) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 123159128375440) (lf 135805659742318) (lf 123159128375440) (lf 123159128375440)) (node (lf 16712114357) (lf 1153042464174506054) (lf 16712114357) (lf 16712114357)) (lf 900806796221415454))) (node (node (node (lf 13221666949) (lf 107214866874426) (lf 13221666949) (lf 13221666949)) (node (lf 103916265447589) (lf 9298275998224501112872) (lf 103916265447589) (lf 103916265447589)) (node (lf 69825498701911) (lf 1071941383239876622) (lf 69825498701911) (lf 69825498701911)) (lf 70927023808577)) (node (node (lf 810731505810817156) (lf 123158389456992) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9298023808194401697964) (lf 1117002666804641864) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 131407143526567) (lf 1071964473386713156) (lf 131407143526567) (lf 131407143526567)) (lf 3391797)) (node (node (lf 55528357437477) (lf 1144008873016803372) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486430125394151096454) (lf 14765416596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1144045712696983758) (lf 8707755005684329529380) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3309953)) (node (node (lf 130304812884133) (lf 6420223629252828135454) (lf 130304812884133) (lf 130304812884133)) (node (lf 121510330785989) (lf 792714907404861448) (lf 121510330785989) (lf 121510330785989)) (lf 2039929) (lf 878307491728326696))) (node (node (node (lf 1122313) (lf 105560633008192) (lf 1122313) (lf 1122313)) (node (lf 1564851) (lf 8412670155297269645356) (lf 1564851) (lf 1564851)) (node (lf 140202699579551) (lf 990899679691046926) (lf 140202699579551) (lf 140202699579551)) (lf 141304359002337)) (node (node (lf 7895918115861830975622) (lf 1144039662764933220) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819325087) (lf 9150621013826612281444) (lf 12819325087) (lf 12819325087)) (node (lf 6912811049) (lf 792723704705843236) (lf 6912811049) (lf 6912811049)) (lf 3342661)) (node (node (lf 8412526040113757855906) (lf 1117002668415320136) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13490495625) (lf 882803944261713956) (lf 13490495625) (lf 13490495625)) (node (lf 1007733) (lf 8707755012281399296048) (lf 1007733) (lf 1007733)) (lf 9664815216)) (node (node (lf 131403384938639) (lf 8412526032412612132894) (lf 131403384938639) (lf 131403384938639)) (node (lf 14967038151) (lf 1071941382837223432) (lf 14967038151) (lf 14967038151)) (lf 16846250171) (lf 1135014319756378152))) (node (node (node (lf 7379454313395251101828) (lf 109960491827272) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3825541145) (lf 1008901981559586862) (lf 3825541145) (lf 3825541145)) (node (lf 17248821469) (lf 96767359221808) (lf 17248821469) (lf 17248821469)) (lf 3416479)) (node (node (lf 981886983751221386) (lf 1144050657881211000) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 141300197728433) (lf 806234502379896840) (lf 141300197728433) (lf 141300197728433)) (node (lf 15906726115) (lf 129754989805676) (lf 15906726115) (lf 15906726115)) (lf 3318163)) (node (node (lf 1384489) (lf 139647641436272) (lf 1384489) (lf 1384489)) (node (lf 5302181903) (lf 1071964475467087940) (lf 5302181903) (lf 5302181903)) (node (lf 1859763) (lf 1062971570467471454) (lf 1859763) (lf 1859763)) (lf 963853892469833752)) (node (node (lf 62126769446957) (lf 774711502401011752) (lf 62126769446957) (lf 62126769446957)) (node (lf 16711852233) (lf 990899679288393736) (lf 16711852233) (lf 16711852233)) (lf 141304224653533) (lf 1144008872681259052))))) (node (node (node (node (node (lf 548871) (lf 95666840666158) (lf 548871) (lf 548871)) (node (lf 11216124835161333661736) (lf 783718701655769128) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 16711950489) (lf 990900778800037896) (lf 16711950489) (lf 16711950489)) (lf 139104664395965)) (node (node (lf 1269899) (lf 1135017070347386952) (lf 1269899) (lf 1269899)) (node (lf 12416622745) (lf 9371846811632964010042) (lf 12416622745) (lf 12416622745)) (node (lf 15772459235) (lf 122056126660702) (lf 15772459235) (lf 15772459235)) (lf 3227913)) (node (node (lf 105014032031887) (lf 774706006990356510) (lf 105014032031887) (lf 105014032031887)) (node (lf 1153027620231151792) (lf 120958292656136) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 68727060930661) (lf 999906879751307332) (lf 68727060930661) (lf 68727060930661)) (lf 3244397)) (node (node (lf 3825606697) (lf 8264852997332330070040) (lf 3825606697) (lf 3825606697)) (node (lf 1827023) (lf 135804451602502) (lf 1827023) (lf 1827023)) (node (lf 8121131093) (lf 9445624786226239815748) (lf 8121131093) (lf 8121131093)) (lf 1035935126880305176))) (node (node (node (lf 7158066364012550996100) (lf 107214464221236) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 434227) (lf 9150593959243499175976) (lf 434227) (lf 434227)) (node (lf 14698569883) (lf 103364026286094) (lf 14698569883) (lf 14698569883)) (lf 9445881521099734106302)) (node (node (lf 11879456911) (lf 1035945575126450262) (lf 11879456911) (lf 11879456911)) (node (lf 1126004372998078618) (lf 9372062987713613070400) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 130307497435301) (lf 1153018271563251760) (lf 130307497435301) (lf 130307497435301)) (lf 3309861)) (node (node (lf 532505) (lf 1144006673993547816) (lf 532505) (lf 532505)) (node (lf 1026930679425286276) (lf 1062947927880466446) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 69826572574823) (lf 990888686051000356) (lf 69826572574823) (lf 69826572574823)) (lf 3219847)) (node (node (lf 3288703013) (lf 864774698855563288) (lf 3288703013) (lf 3288703013)) (node (lf 14698586323) (lf 693632417067548680) (lf 14698586323) (lf 14698586323)) (node (lf 16443547829) (lf 9445804931310846591046) (lf 16443547829) (lf 16443547829)) (lf 1008913529518686238))) (node (node (node (lf 4764852231) (lf 900827140743299136) (lf 4764852231) (lf 4764852231)) (node (lf 134702322458773) (lf 783720900679024684) (lf 134702322458773) (lf 134702322458773)) (node (lf 69825364418639) (lf 9445471634152094990350) (lf 69825364418639) (lf 69825364418639)) (lf 70926889590881)) (node (node (lf 954862087250813060) (lf 1144037459983581280) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4362592287) (lf 9372081006510169096264) (lf 4362592287) (lf 4362592287)) (node (lf 1108016365720617126) (lf 1071965572898340934) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3424567)) (node (node (lf 88255274414894044227608580) (lf 1116994971833925690) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 40136939708425) (lf 135805659152494) (lf 40136939708425) (lf 40136939708425)) (node (lf 9372022478413690945710) (lf 1153042461892804644) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 107213659177000)) (node (node (lf 1433647) (lf 9150341752166807830558) (lf 1433647) (lf 1433647)) (node (lf 14295802005) (lf 999880490264281096) (lf 14295802005) (lf 14295802005)) (lf 1153058410315284664) (lf 1008898684836642856))) (node (node (node (lf 9740205152083657170948) (lf 1135014321366990912) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 2023615) (lf 1008900882047959084) (lf 2023615) (lf 2023615)) (node (lf 9371954918370892693662) (lf 8191246159524894654478) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304224751841)) (node (node (lf 10268893321) (lf 1135033563021803622) (lf 10268893321) (lf 10268893321)) (node (lf 9371810785588751483038) (lf 1144040757645934694) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 8120999977) (lf 103365905432624) (lf 8120999977) (lf 8120999977)) (lf 3342663)) (node (node (lf 3154452519) (lf 1117015862554853472) (lf 3154452519) (lf 3154452519)) (node (lf 1925327) (lf 1112496871911751728) (lf 1925327) (lf 1925327)) (node (lf 2007267) (lf 8781650074967428808752) (lf 2007267) (lf 2007267)) (lf 138551552508028)) (node (node (lf 1071961176731410574) (lf 9150593953745941037086) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16711868629) (lf 8781388844198808289288) (lf 16711868629) (lf 16711868629)) (lf 1711438235534573684) (lf 1008900883859898412)))) (node (node (node (node (lf 1335429) (lf 1135014320159031342) (lf 1335429) (lf 1335429)) (node (lf 106114751783081) (lf 9150449844055423057960) (lf 106114751783081) (lf 106114751783081)) (node (lf 1117015867253227672) (lf 9445624753240890982408) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 9445872513900345000124)) (node (node (lf 1216014783430647814) (lf 1008922874092453972) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 16711688377) (lf 9371846814931498893376) (lf 16711688377) (lf 16711688377)) (node (lf 1876069) (lf 792723704303190052) (lf 1876069) (lf 1876069)) (lf 3244301)) (node (node (lf 855771350710796430) (lf 1035914785378320414) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 581699) (lf 1071955126732570632) (lf 581699) (lf 581699)) (node (lf 13429734148749317144620) (lf 120959567872070) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3211631)) (node (node (lf 101716705222821) (lf 9150341748868272947224) (lf 101716705222821) (lf 101716705222821)) (node (lf 16040714439) (lf 1112519963132674118) (lf 16040714439) (lf 16040714439)) (node (lf 8389566517) (lf 1153042464040288324) (lf 8389566517) (lf 8389566517)) (lf 1134990678310223896))) (node (node (node (lf 303109) (lf 864793392365174842) (lf 303109) (lf 303109)) (node (lf 1466531) (lf 1026913081534218280) (lf 1466531) (lf 1466531)) (node (lf 139103322218709) (lf 1062930885450235918) (lf 139103322218709) (lf 139103322218709)) (lf 2105473)) (node (node (lf 10403094675) (lf 1135024766928781398) (lf 10403094675) (lf 10403094675)) (node (lf 139100906021045) (lf 9371954905720602493000) (lf 139100906021045) (lf 139100906021045)) (node (lf 1062975421309026468) (lf 129754989756524) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3326251)) (node (node (lf 303139) (lf 954857688666898476) (lf 303139) (lf 303139)) (node (lf 56630687899719) (lf 12013748372) (lf 56630687899719) (lf 56630687899719)) (node (lf 110621361578709332567834702) (lf 882808892064038948) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3441021)) (node (node (lf 892973) (lf 1008889886931681304) (lf 892973) (lf 892973)) (node (lf 1744981) (lf 990869992474001416) (lf 1744981) (lf 1744981)) (node (lf 1040503) (lf 1153051261743923308) (lf 1040503) (lf 1040503)) (lf 1116979578335592478))) (node (node (node (lf 13355786375) (lf 963877535526600768) (lf 13355786375) (lf 13355786375)) (node (lf 9002839869819446395028) (lf 864785693971841068) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 105785658223678075989245982) (lf 8707655914397899292686) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 70926889394241)) (node (node (lf 10268893331) (lf 125353654616164) (lf 10268893331) (lf 10268893331)) (node (lf 4228243487) (lf 1117015860944175200) (lf 4228243487) (lf 4228243487)) (node (lf 6913040457) (lf 140752253517952) (lf 6913040457) (lf 6913040457)) (lf 3350935)) (node (node (lf 99517413531813) (lf 105562780860480) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490512069) (lf 135802840629316) (lf 13490512069) (lf 13490512069)) (node (lf 8657969263) (lf 7305793455477668479024) (lf 8657969263) (lf 8657969263)) (lf 109964250185800)) (node (node (lf 7449468943) (lf 7895981169550786134046) (lf 7449468943) (lf 7449468943)) (node (lf 134705007206549) (lf 792718205939744776) (lf 134705007206549) (lf 134705007206549)) (lf 17114833147) (lf 1035920282600914984))) (node (node (node (lf 84122371432581) (lf 963880280748900424) (lf 84122371432581) (lf 84122371432581)) (node (lf 9076653869361316282518) (lf 9298185928430976794668) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15101321437) (lf 999920073085534222) (lf 15101321437) (lf 15101321437)) (lf 1157564759124410592)) (node (node (lf 12416393353) (lf 138547794247792) (lf 12416393353) (lf 12416393353)) (node (lf 4362543153) (lf 9372081032898448162936) (lf 4362543153) (lf 4362543153)) (node (lf 7583899689) (lf 999895884635029552) (lf 7583899689) (lf 7583899689)) (lf 3424597)) (node (node (lf 11342766215) (lf 125353990160484) (lf 11342766215) (lf 11342766215)) (node (lf 1925339) (lf 107764757454916) (lf 1925339) (lf 1925339)) (node (lf 2023651) (lf 1062957276816310340) (lf 2023651) (lf 2023651)) (lf 878294296514854936)) (node (node (lf 35737416622125) (lf 1144001175227334686) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101255833) (lf 8707655911099364409352) (lf 15101255833) (lf 15101255833)) (lf 141304224768237) (lf 1035935128222482476)))) (node (node (node (node (lf 1335431) (lf 878307492533633076) (lf 1335431) (lf 1335431)) (node (lf 97318390276241) (lf 8486403086197690269736) (lf 97318390276241) (lf 97318390276241)) (node (lf 1794139) (lf 1153042460013756424) (lf 1794139) (lf 1794139)) (lf 70927023726687)) (node (node (lf 96217938927759) (lf 1117009268907638868) (lf 96217938927759) (lf 96217938927759)) (node (lf 9150449853405299277976) (lf 9298167925027583557696) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 7315693605) (lf 1071946881200668708) (lf 7315693605) (lf 7315693605)) (lf 3211535)) (node (node (lf 999903581552427150) (lf 864783497096069160) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1859779) (lf 135799619305486) (lf 1859779) (lf 1859779)) (node (lf 139104127639725) (lf 122060555894878) (lf 139104127639725) (lf 139104127639725)) (lf 3342703)) (node (node (lf 828759099802173604) (lf 9371720692151699734552) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 16040714383) (lf 129757137494124) (lf 16040714383) (lf 16040714383)) (node (lf 16980582645) (lf 9445804930211334963268) (lf 16980582645) (lf 16980582645)) (lf 756691608145297438))) (node (node (node (lf 11074084997) (lf 1008913531397734458) (lf 11074084997) (lf 11074084997)) (node (lf 11363716797751741530148) (lf 1116985074618597416) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 138553297944788) (lf 882790198889971726) (lf 138553297944788) (lf 138553297944788)) (lf 70927023841345)) (node (node (lf 99516071190675) (lf 1026943873429831776) (lf 99516071190675) (lf 99516071190675)) (node (lf 139101174472877) (lf 9371972920119112007752) (lf 139101174472877) (lf 139101174472877)) (node (lf 1892455) (lf 120959433605188) (lf 1892455) (lf 1892455)) (lf 3244337)) (node (node (lf 1017911383462019235) (lf 94567664582700) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 127007083520135) (lf 107764153221188) (lf 127007083520135) (lf 127007083520135)) (node (lf 140203773485231) (lf 990899681167441956) (lf 140203773485231) (lf 140203773485231)) (lf 3383707)) (node (node (lf 103915728511141) (lf 1116976278525575192) (lf 103915728511141) (lf 103915728511141)) (node (lf 14832804051) (lf 9445372551661757775880) (lf 14832804051) (lf 14832804051)) (lf 2089207) (lf 1144021518340046878))) (node (node (node (lf 13355901063) (lf 1026927930309902400) (lf 13355901063) (lf 13355901063)) (node (lf 1515687) (lf 900814490990870572) (lf 1515687) (lf 1515687)) (node (lf 140202833862815) (lf 1062952875682791438) (lf 140202833862815) (lf 140202833862815)) (lf 70926084087873)) (node (node (lf 14429642899) (lf 1135032459752079460) (lf 14429642899) (lf 14429642899)) (node (lf 12953575583) (lf 9372063005305799114848) (lf 12953575583) (lf 12953575583)) (node (lf 7584145449) (lf 1071986463619268716) (lf 7584145449) (lf 7584145449)) (lf 3195205)) (node (node (lf 125906229502117) (lf 1026930675867746376) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490512009) (lf 130853897453678) (lf 13490512009) (lf 13490512009)) (node (lf 7584194609) (lf 8781532981377116962864) (lf 7584194609) (lf 7584194609)) (lf 125353990381668)) (node (node (lf 105015240155279) (lf 7084333437505344225310) (lf 105015240155279) (lf 105015240155279)) (node (lf 12618104419007622332438) (lf 120956614934536) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 17114816747) (lf 1116985075893731368))) (node (node (node (lf 110512261177481) (lf 1026930679290298440) (lf 110512261177481) (lf 110512261177481)) (node (lf 3825639449) (lf 9372062976718496792620) (lf 3825639449) (lf 3825639449)) (node (lf 17248821471) (lf 8781713106670514438158) (lf 17248821471) (lf 17248821471)) (lf 1157563659344150720)) (node (node (lf 837756402512576650) (lf 1135043454868357240) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 141300197744829) (lf 135799619256328) (lf 141300197744829) (lf 141300197744829)) (node (lf 893035) (lf 107764757250116) (lf 893035) (lf 893035)) (lf 3490135)) (node (node (lf 15503581351) (lf 1144040758854008934) (lf 15503581351) (lf 15503581351)) (node (lf 1695823) (lf 1112497972765573188) (lf 1695823) (lf 1695823)) (node (lf 2056403) (lf 129757137567852) (lf 2056403) (lf 2056403)) (lf 878307490654584856)) (node (node (lf 62126769446959) (lf 7084324435803647606824) (lf 62126769446959) (lf 62126769446959)) (node (lf 15101239497) (lf 1062952875280138248) (lf 15101239497) (lf 15101239497)) (lf 139105067049149) (lf 1116999921515298860)))) (node (node (node (node (lf 1597579) (lf 1008913530995081268) (lf 1597579) (lf 1597579)) (node (lf 797232803100295312) (lf 9371846801737359360040) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14832853147) (lf 9445804897225986129928) (lf 14832853147) (lf 14832853147)) (lf 141304358985967)) (node (node (lf 7600842263877932630150) (lf 1008923977362178134) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 855787295844221082) (lf 1116998268758130752) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 130307497681061) (lf 120958091427888) (lf 130307497681061) (lf 130307497681061)) (lf 3375385)) (node (node (lf 794655) (lf 1035920282936459304) (lf 794655) (lf 794655)) (node (lf 11953940559313576148996) (lf 891811142040076302) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 138554371817644) (lf 1071978767440527454) (lf 138554371817644) (lf 138554371817644)) (lf 3408249)) (node (node (lf 828759099802157192) (lf 9371729699350954491928) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 13826064528) (lf 140752253771904) (lf 13826064528) (lf 13826064528)) (node (lf 16980549861) (lf 8707863110767084290118) (lf 16980549861) (lf 16980549861)) (lf 954849991749959710))) (node (node (node (lf 13221798021) (lf 1116999922454822970) (lf 13221798021) (lf 13221798021)) (node (lf 103916265447573) (lf 9372062974519473537064) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332690001951) (lf 1153006176532693006) (lf 53332690001951) (lf 53332690001951)) (lf 70927023743073)) (node (node (lf 954846693886673028) (lf 1117015862219309152) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1135012671898730676) (lf 1135017065582559304) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 131407143297191) (lf 1153029266679529540) (lf 131407143297191) (lf 131407143297191)) (lf 3424565)) (node (node (lf 55528894308389) (lf 864786795630952494) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486466154191170060422) (lf 16577691796) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1144045712696983726) (lf 8781541981979301953572) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 83572548526104)) (node (node (lf 103365905588388) (lf 7084306415907579953182) (lf 103365905588388) (lf 103365905588388)) (node (lf 121510330785941) (lf 103364026236936) (lf 121510330785941) (lf 121510330785941)) (lf 13872528070710259515448) (lf 900812293779554344))) (node (node (node (lf 40134926082057) (lf 107215269527616) (lf 40134926082057) (lf 40134926082057)) (node (lf 1466535) (lf 8265105209906579554348) (lf 1466535) (lf 1466535)) (node (lf 9371954918371161194702) (lf 8707745986390446866446) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304359002305)) (node (node (lf 1253401) (lf 126453166243942) (lf 1253401) (lf 1253401)) (node (lf 17114325179) (lf 1117018059967430756) (lf 17114325179) (lf 17114325179)) (node (lf 8121098341) (lf 120957286170660) (lf 8121098341) (lf 8121098341)) (lf 3162439)) (node (node (lf 8412490009117514285188) (lf 1144024266179592264) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646729) (lf 891811143516471332) (lf 1646729) (lf 1646729)) (node (lf 1007699) (lf 8781541988576371720240) (lf 1007699) (lf 1007699)) (lf 13087408240)) (node (node (lf 131404458745999) (lf 8265006123018195828766) (lf 131404458745999) (lf 131404458745999)) (node (lf 14967038103) (lf 1153006176130039816) (lf 14967038103) (lf 14967038103)) (lf 16846119099) (lf 1144006673658003496))) (node (node (node (lf 7379454317793297612932) (lf 109964249923656) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8120639529) (lf 9150593962542034059310) (lf 8120639529) (lf 8120639529)) (node (lf 17248821469) (lf 12617728148) (lf 17248821469) (lf 17248821469)) (lf 3547567)) (node (node (lf 8043618172539877081226) (lf 1144052853146370172) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 141300197695665) (lf 1112485874110955528) (lf 141300197695665) (lf 141300197695665)) (node (lf 16846266603) (lf 130854501433454) (lf 16846266603) (lf 16846266603)) (lf 3514795)) (node (node (lf 2751782921) (lf 1135043455203901560) (lf 2751782921) (lf 2751782921)) (node (lf 7449862223) (lf 1112519962998456388) (lf 7449862223) (lf 7449862223)) (node (lf 1728691) (lf 990900782826569796) (lf 1728691) (lf 1728691)) (lf 1008889888743620632)) (node (node (lf 62126769446953) (lf 9150359772062875484200) (lf 62126769446953) (lf 62126769446953)) (node (lf 14295834777) (lf 8191237149027105013768) (lf 14295834777) (lf 14295834777)) (lf 141304224653501) (lf 1144021519279570988))))))
set_option maxRecDepth 524288 in
private def p25769 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16542d987188efb021c15388350e330b140bf45618d021c642b0469f8de61a7a3bcc37106d2021c042877c858f0f9c1e9837102320ff42018295051e096412a8e3104ea16d41b48087010a1de4163877d9c2e1dfc32187930e7f173c7148628858f09d439f82c68ef321243ba873f874a165406580e30d4219f437683b282330a5414783e707a616d4718811907f21cfc3bc84dd06d2004c00f833b04ae1df23c2c48509891df627788df098a121427488ce8ef3211409688708e7f21e43ba411987ce0f4c009800b052a01fc2e1828f1c6208cc042801b0186103408c87750ef2388439f8475015611ec3c486411c461e4a3bdc72d0d790466005801f064a046416388488ee7176c31442c784b2095404380850242043c3cf411981960f4c1b48013003e0cec12c82550b66021c04285951c722114710847502321e74163817f84ea089c0c2817f1bb608ea22ec6810d8a09421f3c5b51c620da400f801b0026002c3c285c7052a0a241f383f907da100c06183250efa0cec437807f1c710f9e2da87850b8e0a5414783e707e21dea1f3c5b50f0a171c3b98295051e38c4009800b00fe11741f3884d113a195c454445d8b6a171c144829504b209540438085003e006c00580c3081a0c9422e877f10e2032402f8bc110021e9222ec5b50b8e0a542068289051e096412a87a10016007c192801b0b6a171c144829501860a3c12c8255010e021422e8775108a032402f881b0f352006400811888bb002c00f8325003616d42e38289052a030c12c82550cae190c4528087010a032422e88890f6a017c40dc119178220061ee8e3688bb173c314845d0f551e8600d800b01860dc404380851c2e10c406487a110ca1ec4321811908ba23fa3d0c64f0f4221123c2ce310b3216743c2881b10420fc427488188f0b00742ce800b0b3205842cd85971c620dc400d80130f0a0fc41f683f500fe10c40618c93027e1e0443a87a180be2f123c2c5971c6222b43c2889d0c9622a23c2c599114204fc2cd801d0b3a002c0b0801b0026101c20180c30efa01fc437805f17751dce14782950ee60f9c1fc877b909a1df4096889c8ee71dcc14a828f0f0a1dec446884907da04b4447477385120a541478773102a206c1f6812d10391e1600d800b05120a54061828f1c62004c3c288a50f420fc41f6807f15ea017c42288710cae21f23d0c25904aa021c042884d0242043c3d04785851e095c12a8e31010a1e14418884d106638cc0b3880103d614e44548641116120c6718828f07e220c442284ef10b520c60058013052a0fc403f83ed1c62229400d8289018604b471d88708f0b20c400d800b05120a540618784914b0a5414787750efa0fb443cc77f0cae1e22418c1691c6a38cc418883384aa094c0438833054e176c2ea88b10c6e22b23c2c01300161e1445283f100fe21e471dc05f1c4138e602f8bc11c6f0d145e1483184aa094c04383f107da137443888310c860a9c2ed88889c6b0a3c42683f109ba2112719c595044e09c416282510d8a1a0435d82389c6338c43eb471b874a1c6c6e44e318fa616d471887c708ea38cc3dd828f0b8e15942cb87010fb618cc3ef4e338b6a193432087db0fbe165c2e785c704aa18a2718c5b50cae192c3dd87db051e38be2cb85c690870b642e78811819e18a23fec8110ffa06844214e2d8af209ba715c5cf0b01033e1b88369010e021400f801d0026002c23080cf021d389e2d3824e9c4716dc3ba8e230c9a0874713878e9c53043c2304e278b9e182c0dd860e9c4b218432b88be9c471dd432686410f1e1e4c2e782e30c5138860438bb89c3f0cbc6634e1d88ba04626e1c22d1b85386e11685b70bb6160270cc22b0495093e115824e9c2f1dfc3c7864f0ee91cfe02f873e9c2b03ac03f4dc38bb6370a695c1af1a551bce39b86f283cf173c31341e583ca098c0f34e13883e03e2309c22d054215b4137424984560922308c6130aca1842708c22d0baa0a9225ac22d053d12be2dc81730916130a185c4af0ace12d2183c30b04aa0c1a707ca9915a6194c56b4e0d953e2ba431b8aea9c17169425547018cca0b6431442ff85fe0be413746d987ba0cea33dc67b0e011b1e38386b18e3a1b620e8c1d104a21ac439186c6867b0c4c19e419f82e2131a0ccc19904ae067a067c0d1019e11841b880269c13021404f4e0782ee12142614e058112380e1018e018d1a1c9c35a4de5869237926ffc5571bf537f61868495005a0c7a33cc0890d1e19e436c831e9bf712542874df985060c126fbc59f0b0137d6015818500c51ab633d86ac9be713ec1ba46db8db61a9e37e86a69be310842c04def89f61472355c7270d5537b60e6808e9bd7023c6e7cdcf0d5537a61c5839e9bcf10941ba46a5805e1a940444de5808a018a6f1c4f90396068a6f0c28d06111c6e2b086f50e5a1c6a36fc7250dbd377e2a6850e9bbb13dc2874ddb84a21aec39b86c49bb3064403e4dd78d521c943454dd5808e023a6e9c389073d371e17285cf1b8d374634586958e4a1a526e7c7270d2d373638486fd0d211a960a1868f0e3a1a926e5c38b013d37261d283d49b8f16dc22b865d0c5137162dc817104dd370e16f82a69b830e5c0514dbf8b6e14e46dec177099136ee6dd8ae309c628d26ddc4cb09a228da6dcc4cb099e2af26dbc1710985034e1f180d30829) (q (ReplayFast.packedGroup 6 0x1b1409f813b019e1f1c38c8831102a0fcc27888708e33033c09f881a8d8b033c09f87188d870b7c362467f8cfe1b0a11cc227047104fe09d8405019e04fc3b687ba8ddb16dc2e78624827f04fc4064469810e321c04380850206308209fc13b051a04fc1fd800b003e101419283ef06d2004c19d8371010e006c07580c5056a0c1416c82d708d21bb43df87c30fbe1e5c2248d071a220d1c5ec46ed8036002c09d83fb018a08ac14685a3056a092c18282d505b2099c1318307053e007c20283ef06d2004c19d80cf08f60da41b986110c1e06e42ba87fd0a8618e426484db11bd1a0639686ec827f033c09d8681080a1db209dc13b027e006c00580bf101b11ec3be480784560ad414185a3049904fe09f80cf02760fdc3b6413f827e033c3ef86390fa51db6276876c8fe316e43c247e78036002c05f47db88ea044209fc13b019e16dc09f85cf0fce11bc3b287010fb61fc43fcc11b0ee91fc632987f08fcf033c09d813f08ea1f9a3f8c1210f111f9e2e785b70e0218a416f82e30fce1eee3dd86530fa51f9e3f8859f0c1614643fc865310761f9c40347f989da216a3f8c4ed09ce233a3edc79b0ca61eaa09fc13b0fb611ec09f47e783421fc23edc0cf0e971d2c324864510b51d2e477865310c919f63c7886504ff04843b287b0827f033c13f813f0ff219143f8413f85b2033c3a5813f0cfa0214109877b8612095c0f0474b819e1d2c32284ed0fb51d2e09d874b07321f4c067876d89e221f23a5c2d90d8a06843a54765810e021422b81108d8b021c11685db054d09fe005801b04fe0acc176c0bd0ef909fe06782ed04fe1a063ed86450fa50bb63c786450f1109fe06782d90d0237e433e816704fe032c06488190c8a22a417687aa8d03021410581e104ae0c0a33ec8070c8a203213fc27f053e16b440e82290596094436286810d7613b447788250b0a08e209fc7650c8a1d7209dc0cf0eda04ec09f867d0fce20c42e7881b056e184430785a310461dea09fc0cf0ca218ec3e988f3019e04fc33e48198196032445682ed0f6104fe40c80cf0ca204ec3b6801d0016173c3f882b70c22183c28c85a302c2233c412813f1a6104ee067813b1032206a390c7230e41206640c80ce8277033c09d867d8cfa191432888c2903b2104322883a8277033c3b68833034a007400582b502b6210c005801b017a04ec40e8651104904ee09d8c929087033c3e386510fa520ce0d288330ca2191c31d837311e623bc30885cf0a3a20d62cf860e90671f1c27688ba8edb0dc43b68432905f20bc418c8c70c7222ea417c6510c7623ca414c1230f351db606783c507821db214fc087045a0a7a411c2190ea91dee00e800b037e14640b0476d8eda1dc60438c7e8edb1c6430487710eda04a43e347718ef61dc43bf87e7056e049c42847718caa208c15b81290ee1208e09487748ef71dec15a88191037214432988ba90331944400c65510b51dee0d2801d0016056c3bd84e7061622d23bdc4e7061604a43c047198e321f1c32387da8e3f1dec38f47798fce191c3fc471989da19f64778647117504661e28718822b0344172810e819f19f406781150036002c1e280c4822b046433e8e31010e02143bc83c1022a22fc094811f02561e343d7886101a20b5c087411586d2007c009800b07f60fdc1f2878d00fe220419d8e388223044413281148cfb1df408c8e31100219f240ac5b71085200640080cf0036002c408c3ff0179200606787a18036002c3cfc0c50ef91e4e2ba860a85db0b9417643e7810e006c00580bd18fd0b1e09087ae819f04641f38881058e38c41b880870036002c3c980bf01d610141f988bf08662f5c236812b0312345c4308cf919da0bd40674793858e0dc439f877d810e32121f3c11907ce38c23bcc3710e7f11ec219471988f610c235ec86111ee193447546a1890a12aa14fc2d3053d0b1e1638e3102320fdc33ec88107cf13bc47542ed810e021406c8e1c858f046447588bf0b5208ac325863f1c4a23dc47d8283056a173c12683c50c1d046608c83e71c620b1c0bf881d0b6a0bb42e3828f102a195c41242ed8b2e20a43258824858f05fc1e98369003e004c201833b10321374411823709d2208211bc5b50b321e1412b85c682ff16d42ce82890b8d04661f383d30b6a38c41b4801f0036004c00582330232171c2cc859b065605fc2038403018601fc19d82370f0238e443a423789d2138c43e417f9c620f9c2da81190b8e160c2cc85970b360074119800b02c208dc0bf8565058e235c32588ce858f0dc421883d30b6a13a41638409110a18d444482d910210b1e09f82330036002c163423786e210c40058233003622d409f84e90e3221c20bfc275044e16cc39f8779116a04fc11b86bd0cfa1a8427488710812385c06580e305da05fa3bcc73f0c9e235c0968e17081213a4442473f86e210c400f800b065608cc00d884910aa04fc69b831b108a1c6620482c78186324a08cce3104660f9c1e985b506e20da404380850036002c129825504b20a3c2e182950232100c1fe80c3058e1c6442488510eea16540658779105e1df4434873f06e2021c2188c848efb16cc166817e8ef3021c15385d50bb6219431a88688e330f4c00f801b06e20eb412c825504a616cc3bc80cb025a223c2ca877d0aea1c6441a85d51c36230c31b88c68e33) (ReplayFast.packedGroup 6 0xc441e0803f0649059602285fa82bb0594007815c813f021402981dd013d230e141828d017922fe082826e9177106c2c048b18042030a456c311064921be0428425021221ba454c18900c92296342868d8e4e1a3244ec1510331223e18a8374911b1a3439386851101222623a839a910b0c4401f8326910300a442247f9810e1fe243cc85310d618ec431487180b6009a437c0f9002a0272434c5d90c5121960148189011238041034861947a28a431d8a4090b7207421a42a3845a0b74151485192aa252c31d8950909b1604417831706e9212612b81e290830024420484583123792421c01702bd210600b815a907700c424a867880cf253c1cc8a8880cb019c00080649003010c400483382da078a150c22d054120c60428049014a0272417c5030a021602414c31100720d74193482580460dd2411c0df017d188e3118542903b1754150481b862e160240cc28b0605205623c83a08d271b3c349480d8d6a0812354c6a90e4a1aca400c18900c51ff604380af1c251fe6057842501f11f9e01480888fb716ec2db845e8f6b125424c8d4a8f63097c2be84c28f4b064c03f45fb8052018a2f8c5f10bf61602209c5c508251e6e3cd80888f430f1c05f479f846208bc013479b9b9a14423c7c0290312381235cc6fd0d711c2601e83cd0649119e37e870888c7119c1b284628eff0d9c1b784608ee716dc16f87728c5316dc314477580720d74194474b8526067230cc5c90b5e18cc29586188d7b1d2c35e4765825e1a923a1c2d906051cde03186878e3a1a1a382c1e102ee14f213fc27f0e0a1ebc335877e8e0b1c143a187ae8e0b1cdc043808502221ec213fc27f0f5d19f63938704827718bc09d427f8fb619f43d0867d0f0a09fc1b8836908ca1e7c3d2879b0c861ed233ec4810eea0b1a13fc7370fce09fc3b282c70cba19f213fc27f0ecb1d943d7427f8fce0b1c39b87f90efe09fc3c747f98f0a1cdc09d88648fcf1dd43b287370fce197423c87b18f3e1ec23f3c7750eca1e8639b877f0f421ec23bfc13b0f091dd61b4839b0742021403a80aa85db021c04282d701b2043a163c2ed10a20b1c3bf42ed8fce0bb43ba47e7825a20a239bc7370f5f0da4042839b07420d7c05547378f421cda3a1c4710fcd1cde3a187850fb61cdc3cd87ab0c6619143da87af05b20a3c184477b810a0b543bd479d84ae0c223a1c7db0e6e1d0c3cd84790f3d1d0e3ed866d08f21e7c3a187ab0f5e0e64275879c8fcf021c676429984520a623edc087010a1f6a39bc4810f0a193431b87370eca23ca39bc4810f0a19343d087aa8e6b1cdc39a47a188ea1e7e0438cef010e02140818c3284cb099418447978f1a022236bc7270dad1dae04380850ed51e3634986cf0db91e160438cf48ed70b840f08269021d1d56187837d008e0ccc04686cb8dc61c7434c46bf81d601ea234c7230d7d0f9e39b86ca85db04943b542c7824204b43d2424b82e2131209dc13b019e0b1c125885b05da0fe41fd88eb0f1218f44798dc702421eaa176c2c7019e04ec125885b010e02141f3846f02220bb21f3c2c7019e04ec125885b0036002c3be80bf080e23ac31e88f31b8e0bb608e87aa8497092c176830704361d72176c087010a006c00582b5018a1df4237811108d21eaa125c01b00160fec21782ed07f610bc2d083730036002c12542c78276033c1b9801b00160b1c3aa85a107f610bc3c2824b8c1e18442bc824b017a0f9a362c2d51019092e14586c50496053c28e43e7900e0f9a3c2c01b00160bb615a82ec8eab033c163828b0276006c00587550b6e173c16c870108de0c1415a879e8eab033c163828b02760dcc1b48087003e006c009800b0f761e1411585a3056a201c3628e11049602fc0a7840507de147419d8307060a1834107818b04ce15d426287fd0c721d523c2c087010a006c00580c50f4211bc08887850c7211a43da4785810e021408884690f5d1b162cf828b04560ad40aa824a858f0b1c09d80cf0f76218431c88691b8e1e6c3dd88610d8a13ac42246c5880a1fe2163c13b019e194c36285b70b9e1e5c3c283f7080a1e343f3862905ca0b1a3f3c46f0fce1df23c2c5b70f2e1d540b88755110216dc1b4801f00261d943d7878506760fbc090878c8f0b1e1427088d28eab220426a88e28d8b190432980cf0f7623ea09dc0cf02761eec3aa413b8d8a033c145813b0b3e04fc40088eb102a20ba400c0cf051604ec2cf813f0d8a20544178800902b167c15a837306d2021400f801b0026002c2db85cf05b218a40f3880d0a8205c424287850db20f741a78815095602f4304877c901b05b410781e082771b1406782b700160ad400e8163051620340cb821b0eba04ec3b0c5b51c5d04ee09d8760901b0dcc1b4826304d605b40b8854103ce20bc71788eb100323ec31f88be8fbf0f7423047c786be06723e1c3b70b011efe16b83088d8b033c36287bb8b6a1e5e1498e2e8edb0b8c2a047558eaa22ec40088ea8eab38943aa865110a11b1606787970eda22fc31f86c511f51db6067882f0eaa19443b688508f2f033c45d88eb0caa20bc42d876d85160b6418247558ca6195445d471984c609540ce46c591d6389414582d90606086c3b045c78b6a0a4c2e3413f8b6a171a09dc6510ea9033e06787190caa18ec32886c5027e04ec42d87d311e61db41f988148e33))) (q (q (ReplayFast.packedGroup 6 0xf2a77bc47d1ded3c161d68e769e070d9c3bfc77f08be0b943134f0189f6146a768ced11b953bfe1b7851c9dfb107c2194efb86de10ca73ac3b7078639da718ce310d050f2e291851d0ba239d21dec4ff09fa0f2c1de85808ecb06b43b24ef9830a06b43524ef78bfa10c277ac39508c13bce2878ef19b9a0222777c6950d651e9607487a49ddb0e0408180908d8f0c3424a85570d8d3bae00a807e9dd3109408b47f982121fe276ec5a71db9050e09781428db71b6c0a142cb83563b120e8c2cb03a13b9e04180629dcb12142c0449d8846108424e4ee3808e0df40464ee187c20cea76fc02d063a01841d788228bcb15842f24edd82ae386276dc1cd01213b6627b81a29daf013c18983570db137b61c18dec9dab07343ba86990dc6376a769c1cf0ee90b7e2ed82df0c4d3b4616e80fc9d9f10a4213849d893a128c2c04ecd8d063b2e36f8dda9d931c5434e434f869e22b2763c173091604da6efc46f086103be27a8dde81cf03bc073826e9d8b13dc6ff41d3813a074c7044ec3850e0932760c31b10ad3afe0ee81df04dd3af61df8e769d77106423784329d73042c086826e83a70b840e94eb7815e03f275ac37501fa17741504eb3835e1a4c04445e58e521792758c68f0d6236da757c14d004d3ab612a81129d5711f42184ea980a2014c13748bf820e22fa37ace7706e91a0620280be87ab0e941ea83b30d021bd2753c3c711593a9600b81609bcf20bc6f34ea381da03941374ea19b9e024274fc03b1c312f661898bd89d3b1a5474c483b81d620ea70ac0351c293a6e02c826e9d330e04081808c9d2f02bc01a83c501d602fa74ac3d907593a4e30183cf086d3a4627d8de7810e379a747c2dd0dfd3a3673385809d170d0c47b4e89808601825ecc4fb17b13a1e0d880889d0b0a2c0cb4e838292009a740c0bd0b5202fa73fc1b103061d9273ec031036239ee24c80891cf31e3418f4e7789fe39d627e85809ce700c40e48e610ee939c60ad815f094a0932737c333038e12dc2a04e6d835a381e27c812f1c0d39ae45d858109fe0dd2727ce4f110139a61a58e5a8f4300f43d04e6781620eb2732c02102bd23ee25388848d9723ec12640c786fa12e40e783330d961dd2060c0c7001a0302731c8a50bf5398634b8e5f8d1a39760d480889cb700a40c28e35190e17ea728c4a5093e394272cc5f30b01395e28a83749cab109c2c04e4f8d0a1a34727488f8c0617cc45d888f0b01394e01d815f004202fa728c8bb086a10cc2f987c29c97392c4404e4f83521f9a726c4fb03721472725c8a50fcd1c9e393868a9c930d147214e478bfa146a395c6910d161ab434a872a9c8b00140474e4389320c7a720c5d90c590cae01f84a7065538fe33b86750b9e18b23c7c1cb0aa21e3a71ec485098538ee32d860e91df0e0c4774ddb86f6376a71cc3670a39375e6eb81a29c3b0e0c70e4e3783120d2c0318c87063938d624c834b063d38ce027807a8547177c1514e318d2a0232717c5a507a138a600a807a9bcf0e4c6f34e2586ba22b2711c04f004d38861ee83389c3b010c6f64e178c5a19c2709c4e109c6018a703c1cf034538160988026895300f419544a1894212a42c04dfd866e009a6edc4b90665375619985310e2a1b926e5c0af01f137260d987e69b730e3c19d48ef8086073c047486f8396291a42dc39100aa028a41dc0af017d20762ed82df054114ce27a81cd0a651cf61c8805501391cb6021868b0d2a023a395c08f000a068a393c69503921dd2392c1c9011d1c8e116885a8cf300c433c40d38b76034a38ec30d10751c3618688ee8c470e4c31146d9871a1b6218ec30d06390c861868320863f0c3418f43d58b660f5230ec5b31b9116fe2d685be87af16cc1eb461b8b5e186a19ac5af0c390c3e187833486670c3c1994235899a36e2113c227046908ee113823a86630c3c19846ff845a2072377c39510dd1b3e39186ee8d5f1b3c35746a38e4e1a8a37bc6ff0ded1bc637f86f08dfb1cb439546cd8e5a1b3237cc6fd0e791b8e38e86e286c31c941b046e98e4a1c32364c7250df10d86374836084a31b241284dc1810e0214088477586fa375230cc3110ee90b461688618849716e412541e78b6e079a380c5b70e0136f62dc8e06833f16e40cf40fb810e03ea07bc08701ed03f604380fc81ff021c07f4db7869637f21a0c31306810ce618983388137021404d4d4b810a3702051c085014518962db8624854f08b415342a5845a0a92316c5b70c59189e2db862681f3021c07c43ad862a0eb2315c5b70c5502d611880b4849b08ac12644c58b721312688c5b91b7913262dc84c8898316e42604cef8b7236da261c5b90985131e2dc84c6867f0c4c19f433b86260cea246c31709190c8e188832286570c44195432986220ca2193c311064d04de117813681430214050409d810a02723d8c0851b950f8e2dd83e2813f0e5c04f45738ae61ec2384c3110e1120c61c58830819f18bc0674713875e10ca388c7110df71c4c37d4c878dae1a125ecc38f06e922ee20e88ba91ef0c3447b47df871a1f7a57ac3650865074e0e9826e8e2b1bf438a48ff8c2e14ca192c03906220f041ae832491f700ec0af48f7835e20ea477c031036a126c33c404b809623ba479c1af011123be026826e8d8f0c7c344c6c70a1d020e3678688810302040048082918f) (ReplayFast.packedGroup 6 0x3da179c31300b23812176c5370a760dd2168c5cb0bcd0a662c98238828b10fc30e41158b5202ec76140cf819e0a6442a40cf822a235c067865f11b60b4441c82cd028a1ce43668f1e85a3021c1568e1085330a6409588b4828b045446b80cf0c5e19ac32f82ed116a236c3d482cd1b810456067862f028a045442a866311a6233c2c282d10e5e1c8436785bf050213ac3c0887507fe0fcc4498f7511410b460a280cf022a215433188d30b0a1b0c41c85cb0c5e179a08ac299116a04540968780859301740cd4115853222d40a28087010a049408a87a8828b05142f180cf0ce60a6624080ce83e31bcc394414583e2051440141f185aa07c4109875683e30dcc1b480850e0a07920a2c8db0b92178c067862f06e6233c28d82d10e721bf40a2829904fe07c43ab87eb1f9a20842c785e68533033c10a82fd0fd60a7c7f44145819e1f2c0fa827f05fa0a7c41c81a10531033e1b9800b00260da400d8085028a033c09d88d70592236c31b86310c6a215446988b50d8a0a2c0bf840708060fe41f68803027e21d406188a10676159c12588cb0a8e14b470f42c9828a033c164828b05b20c240a280cf0592086c3ab42c9828a04ec46b88550c9a233a0a2c087010a30fc0a287850392200c3bd876b10aa04743d441459fd61fac0a281b9119e1d5c10b8fd51fde1f2a14cc2990fd505167f587eb028a215414cc2190ead05160a282c505923f8a0a2c2991fd61fac0438d0119ca06ec017812f1a46051435386911e1d0a660f68feb0fd609cc17986d30da211a41f38fe711ae3a8441c82990aba08e27f8c40101793fbe276817f11a53fb61f386ba9fd706941b9851d010e06bc6914fe9834220e27e6c2191f993f9e2c782389fcb021c67c4fe390721b0c46d4fe18b1208ea7efc2831fbb168c70c4e9b8b123a6a7edc19102bd3f66171862a9faf0b6c1534fd5803a002c7ea81b702c53f5600e800b02c63ddc0b04ea1810e0ac47084e0787063a847034fd385c63c523bcc2b3056a1de2176c087010a04441b8836905da19ac32f845e9fa3180421a461b8b9a186a7e7c2850b4e05541274fcd8566070a6e0c5cd0882186a163cdc1058d0a26144824c9cdf0a242ce8e188feb0df473747798ef21fd27e5c5ff0a3d3f260dd851e9f8f182428f4743851e198c3a14f3185c23cc27e2c3c508191afe01a86be9f8716642e34eef81223bbc1024fc1825e378a743c02f1d0d3efe30385809f7710641c38fba9f7b01540134fbb88e211927dcc7251dde080a0cac29103293ede0e4820284930a1c12447a5806e1e92710c38d1c413ed6027807c9f670db40134fb183b63c6a7d7c0eb010138c671880609e57076c79548438012210a38bc017095e0cf2357c6af0e2d3eb61c283551f57013c19e4fa9890a13027d3c6910d5a39b27cac3851f293e960d680889f4701243d84ecd808a0d247668de49f4309040ad4f7b89f23dea7cfc4a5093e160252bc10314ad3e761cb805509760cf2412c08708520a74412446186fa1182737c0470d2a1b7c737808e9edf11d47b74f9b80620c72230c6df0d2a011c198808d07a611827ccc47b0735396e1a580431cb53e5e1c2847b1f2b0d4c1ce4333808a0cca7c9c47107390dde666847b06ed38de0d9808886ef38dc1bb8f9186b20e6a71bce37198e0ddc6668f8f88f63e361a9839a9c6f333423d8cbd06ee0e84666847b06fa30c40528bcb005a01140538ca51f1a0ebc71b4f8d999a0de4669841908653e2e24083a29f1302cc1d6447988f20e6a7c3c0550db30c4c36c4f858bfe148a7c1c2fb031e089230ec0cd0c390ed62c683b49d3709e42df405780ae3a6a74fc0c1015e16741448e9f017d3e06039829101e13dfe1c2838707c53df608480fe9ef7185c2974819843620627bcc045068e01827bbc217038522c601d88b102c53dd61d283b29ee701541c8833a9ee30a341824825904a03f2752c0091d493dbe1c3839c9edb0e2c1d04f6b8e3e08ea7b4c0751e713d9e10c83069c6b1a3c35880331c693d9601081609ec70c1c14b4f618b0e16fa7afc42f0b42182a7aec4571eb70b943154f499e92310424a8c449e93126424b8c5e94373d2450d84d3142d29660dc8f1694af010c718806294ab295c52a84df14b13d6621f83d49e7702ec79d4f578062022248ec91d09da25ba7aac043008a2c7a7a9c60108713d466438de49e9f035c0134f3b8b52093a79ccf3b1e713d361b7851a9e9719fc3994f4989da135c55d4f4789aa13ac2778a349e8b00c43cb831c9e870dbc1b28f418b7216dc29e4f3f8086018a33cc03b01790c3618686789e7b125424b8b5c9e773cec79e84ef09c228c279ecf3b146e13a456f4f3b89d613c42728a2e9e733ce479d8ab309ce2af279dc4e309da2ad279cca191436137c50a4f378d16022279ac3890735118608084609e670b840f14f3180f601f40b680e69e5f0e2c1ce4331808e0cc2074c0e91e5b08fc05e4f2b872e3822794c35700fe0fd419d4f2782fe056a792c42501f53c8e2e885d306e93c86004801702c53bce01784971de53c7e2e682989e3b16342f34f1b80aa0e447044f199e32286c50b84cd14293c6678c84e709b62ac278ccabb09a22ad278bc4fb0a3d3c562e786289e2710641c983749e2300bc787c1b501113c3604480051cc53c2e24b86a49e130b943164f07875a)) (q (ReplayFast.packedGroup 6 0x1052167c3851f1909f61c3847120e909460188f3f04fa010c1be833106663b8c3ba85b3019605a416782511d321872746ce93086e17cc74650a38376148c30283caa14311c42d4509f86de10da833c4f920cd1f7e23a87de9c630e04718509d88f62bd47cc508d8dae4232699c1ad1a653c1e77f8f06a1370abc0625099835a350a84bc0eb202141ce018907302fa3cfa290c6090a4142560d68c44a12706440548fae91b7013c46d5091a10a087c11282d505fe3dc2111c26f03b2088c847c2d90a85423618f831d091e0ebc72941c5838a087a0ecc1d503b141561189054a1170d7c1cf5089836e0c6409950678062419a843c2fd04494216115822f02b522861af88a09f5f0d7c7d74fb586aa3ed2841c35f1edd07660ec826ea1030c7c18e848f075e42027c7c3851f1d420601d81b7048240ca747c7fd20063a3c46546c388ea1b0a76fc0af1dbd41261159048a0e700c4839824111ae123c010831f0cf21b7406f80831d1104ce01d824120e6235c01081331c16031283fc61510a218f43218966981f0d2c1a28c0ea0db00c4344c4f5092a152434448ff839e23fa289d06d0a2541f6836850ea06340c4348507b8aee182a1d6c5f70c0e22ec2c083b707b62bd41d68015067537ee2aa8dfa9c63010c7185077848241da83cc021001e031283bc6f711ad41d620c8460a0e706dc7a350718b6a16dc33a506f835e1f9a836c0311de141ae02b86d8861b06bc18650699d661b72833c3831db3073c395c72b0111391604486910d161ab434a8e451db1419636b8712a0c70d8c1d0506188621f0e1e187c2a0bf107c21a5011848240425c3c10b170d41760b6874aa07313d42a48dfa9f9300c424a8fc8815b02b481c4165868e059282dc1891d992236018888d1cb9407680e8690a0b306cc24a83450619415e18b8133004d415611580c2a0a700c4828ce37202b4054348504f883e03fa701ce031c6d41360759018a09703ac1e28414a0930a0c1375047878a3fba7a8c02d1b6e06247a850459ab612e46b146c789ee06ac36350438b7616dc23150418cbe079a81fc2d5060540f60c281428def008433c461d8dee187281dc2d90c553a561dd8e94a0330f1480c5039815e044a74ac0b11d2940de15c80c0a06b04cc24643418a720d02819c0c50042058a818c4670a2540be3558ed8a05b08ac11781609c8700cc721502b89ce25e2814c979204f136c4b95025845608bc2b5857d09560582811c4b92019408613181128327064c0c6826e9bbb123c6ee501f81a209ba805c0d52015407638a900ca03722fc3fe500d89f2403280cc2410181405e0ef885a82170e440854ff5872a04247fa80fe9bbb06ac6ee501588ce0b2a33ec513040e19f435a50138c2e2a8a808c0af0cf1403e20f80faa01b072c298500b85ba03cc089500985e2081a803d0050866181c45d5005886a10e41e188baa007107c75b422183ae028416b82209d5f05647574e65801a3992800c22b045e058a69ac96d12de134c4b843df86de147a0e9c05303a5042e2dc85bb00aa0d02072c1ad1a690376028810b07be02b407280dc9fd318247f48ec29fff126409786cc9ffb146c1b7843080cb0904458815d01be05f40324ffb8d1e1a1c34586df06f21dec0b24ff9845608b41604ff7846208b407e4ff5802a02727f9c609083e11ec21a4fef815e00ec7f5c241018939562148e548f1b1e3418f4fe986de10d23c6c78d1cb93f8e1b785209fc30f6c2c04fdf802200940ad423d847a05727edc5a71c313f562b2857509613f362ff8f1491ff0dfc47f4fc9868a0c7a7d1c4b90a9e185c5734fa18b3e12c27c8c2fb04493dee1c5835f1c213d1e120815c8d9b00cc3664f3b8b2a3dd2703c1cf1c0d295e1c08a569e670dfc7bd4f29809e3ca2779c1b51de514ce2a6853286630df41984a1b9e8e286a074c03501d139260198e488a8f02a42a3461b84f23f82166c2cd0c3511e61c384789e3f0b3478f4e9588423a52344c689063d3cc61ca810d05c6028a796c0a51f453c3e15a8fde9df30a1c79d4ee786ce147a76ac6090a453b0e3048fc89d6326044aa864913051b2e365815c9d4f0d146ed4ea1809e0d544504e9d870a384270fc0d1022d3846054839e9c0b18244654ddf8a9a14c26ecc6290a8537060768f2c914300dc4504d7b8b4e12aa680c1bd0a3920ee01a883a8edb1db429e4cb3806e3f6a38bc0350626021c0578717004d30fe2428cee91b70d5c70a48d780763e82389c7131f35234e23d8f2e919f10646ef48cb883e10da29fc0a50a7d1c8e2388722916b13ec2a048a1815237622a2c5451af5224e0238ed490eb0e1c7cc4831814a20c47998fa290ab00c472e4839870a0cea410c0b7004d206e0218e98900711ec1d04801825e126477c47eb8ac21ca42f347cb86961c760d9871c8f530c5440d4785805a06bc75880888ed70d2c3b54781869620023bdc4d106651dae0c485bf1b6d1d5e1a9839e8e731fd4341472181121c1674e868a8dfb00a444088a51c6d1bce2a0853b05ca140c36dc4570c511b4e1c384711f211b4601e83591d4d0a8e07a82a28d9b1b6c18f4331868e0cc2362c3c508651b0e1a983dd081917261c0808c8b7f3b9c36e45a9870e0e822c9c3491bb5151e1ad8dd28a8b11ec6598d01078a3bf229fc04910623cc47d1453b8a8a0d9c29f4537815e) (ReplayFast.packedGroup 6 0x20403e804d01cd3fd60ef8d4a9a570a147ee45e98bd215742f64ad985ae045a534c64115b1298e1c5839a94bf18f43208a3693a306b469549cf939e297c4e8844914d1273e53189cf087a2752531c43f0882298a706cfc11c1a42e4551435180720d44027807e9f83185485d4ef3807e3bca344c3450d1129ae1888a6a9f0706dc7c14533870614ca768c1a71f813ad60578ed099c30bf47fa473b8e76338273dc0871d691b962c984b91cf61b92709c6870d62384c18f50f1814e37a2877c5d706e943b61ac88c6a1d70d2c03250e989023cd2873ccaf1aee425467e4889870e2222872c34500c93f1623d8fc4a1c711d416750e186ae1afa86fc2f10ab6019a6efc4f506fe377a7c3c3531f0d34f62a88d3c83c31db40f050dd8a7a1db443450db8ab643661788864a1af0bc42a250d586be374a869c35f219d43462ad9008a19f12041cd50cd89020b3a6bac3470fe932b66568d74a18b0e241d04edba18a1b521a7c03d069d33ee1c18eda995b32b467d50cb808e1a643718ea691530d2c45450c987164232863c0a70f613b660d78ed8995b11ec6568efca18b1b7c7534cad878a32b2714c00d1c5135666ac8d950ab635526acc5570aaa3562861c59f0f2612ca860c1b10366350a85fd04f03c542f685c8e0d15df42e457750bba17a383485c90baa17b18e4320863315492bbe3268aeea173194c31e90b8a17718e43188aa0a1731924576503f841e0a2c81f4a518c72190452850b780b23b2a85ac46d0c2e24347ad896aa167107c83250b1814e0e825fbc0a517ed3bd62148ef4a11342244654e458366072472250af809e0cf461f807ca15b002402c8e3d064d3e4e1c38f9288cb042423250ab86b2374a854c5ff1e2d429e23884190c1210d21a0c4590681426e23a85a8a11b0d647cc448b82e6122c2625089815e426c80150879dce150a842c4a710512b5e8429087152a190456b50878c7e195c55350858ca6194431c8a98a10300ec1208162a0eb18c44a95073a0fe25aa246c4fd091940be8178696a09f3824170809c88ab1154228837481af0eac06b80b49fa311f47e845c98086172248ac921122e07dc48a504780aa0e4419e50398006378a819c3c501813efe0dc84b09f7b06a4833422f810a08bc11883131f793c4e27d8f129de7097c1298fbf1de606e40ce4ff5845a08ac0dd8ff4923f134c276891e95fb060c57e4ef3845e08ac25381609a7b378c0e586a98d52080a5b9c4f71de51cee0428d3c88d311a439d4b4b837a0af259ac22d16e62cd48018b4a9ff3146425949a58236047c4d24ff7845a08c48274ee984ba0984116823101ee3ba47fb4ff58bfe0af27dfc22f0456129c0b14fb58c123fe245ac1db072e22d2711c22f04620c4c7114f91878a3e427d0c4251fe934f60248d3c9f2300d407590549e93163c1684b4996923c3620f8ff69deb02bc14e80fc9d97122426146898d1240e40008ecb0e053b7e0cf8fa9095e057a297c52f0dc91dfe1b284368a23152428844438d16110c1b043d98212028a1b3c36708de0f643bf4e9d884a042477a4e898bfa148a2c9c0450b2539ee38a8f329c87109408480f89c5b00ac0c28ecc9bcf0d1447b45219cee14826bed085037240926a4c48f028534f618880390f3d34ce1af853e99c300e41ad853e98af06ec7c84b4396862d04137456f8ade12c2535c31706da147c7d0851c93f729ac4fd84db14d9311628f852309fa12c25fbc35f11a52d8e0dd90868a5f1c5429746cd878a3bda361c60920bd17de300905e882b17dc7df431d8ada38b2128c1af1a650236120808c8267286c55e8ab909b62862046c03b0d850196032808d11ee0ccc6bb408d811a019418e88f7195e04cc47b8bf7007600c4044868f0d621a1c47b80431dbe33f2099c03101121a3c3588e430d0e1a2c36f86951e8a23dc128408d80ca23dc62b4065863a10540db806501520d7c496406580ca10540db81330119019620a88f700ca06448448c2e80cb10540db831d11ee00c45d980891e8a1a3c1d786870d620c7c2478065185d105618e8031082a39ec36647239dd203f2366c8f70666350a20ac31d11ee00c420a80891e8a1a2c34786950dbe1a1c3588e4304a309445f24415863a23dc0188319176631147a481851e1a1b3218ec723063a2d8c47b8c891996107c0d68c95006e06440548fb5198a011c13e8cd11d321a5c23d906484fb09f423886d50e250c763918b63011b23dc5e4804300622d0c5a08c89199632bc20f84151d12046c23d843320be0ebc1e183b70bee0c743d486d50d2a3a640468cd10706379c66b4b638e4623dc617418f831e062c137472399c223dc3918319034a41d46bb8e9719f91c8e0d28e9d19c204cc47b8bf71aee23dc6708e9d034a00c40218cfd2006107c3fe82dd0e4635f408b8a571d3203440be908d0d2d04ce0998241007623dc0188c1320e61a1436b86c3863e0c7424783af206504ce47b80310632420409986dd02fa020c79f904717b509461d78b630062010c7448e9901be09446a486c31a7942961e28f5299c323dc0d68d4319c2425620f873f878a1cfa74ec8f71d3a31c283ac19102653a7647b83c5212a315c7f78c3a90730d5474e4775809e0d5441c461d87be10d220ac6850d061b5c34a87131d3211c4668433381520d7c23d83a28663013c1ab807f0b8e)))) (q (q (ReplayFast.packedGroup 6 0x93417c82ff0cd210e405b813319f203f414f814b86ca074a099c28700161674126817f01e6101c3348115087204ca0a4c3110955002e14381490016052c12680f10b4e3da20a5c00b01e602dc0a581c5048e062c0a480f3022a400c0ec831d1e721c24350431d8456045407981c50292062c123900303b216e4202843908660dc41b585d304a20bfc30641d9819e101421c84330ba6106430682f90226076418e833709ae271c08f8a26866f27b408f8ace863b27ac08f8acc83b3076427684db13d2047c56541d983b2134c512811f13890766511811f1385062e00582190292071408a8287063a02dc12381d9066e033c03a8405014e3e3c21c83f3031617f47b84337838a05240058219050e0c7405c81d9066e127c1238115045616e445d843307de3a3219bc2a302be37bc257431d849a201c2d3852283b3002c0798133816e052a067c0cf0266286c26c84f11465052e05381530295062e115826704c63c1c02d87f10316076210fc51f07be3c120a9c2d702a501b62db82d92091002e18e81c50292087c0058157123a01b218ec06d0292088c18e84ed204d0c7648f89208317062c18e84d30fa61f54757431d8fa21f3c859418b89da136c47088df216501b60a4806d0446062c151422385aa16e40bb9048831701b40a482870456062c49189790417135c4ba41d983b2082c26b87d70fb23aba105c8eb11da3aba0ecc8e311ca3aba0c5c5b903b236f2067c13314362b8c26e8a3680db03cc4a3806d019e24e20a9c29f021d052e29b8cf8819f06844a1406d8292002c0e282870456052c0ab80cf11aa3ce415185b902a60944410806d066e1314263805b0a020e5c1114153850e1bfa0a4c00b038a086c0aa8971043607140c881550292062c0a9800b063a25bc14380f1019e13ac3ac895710420cdc105431d838a086c0aa8d350017002c079820f038a05240c581530322086c14380f1016e0c7478d8477080a1b2c14f810f09c11b2e16b84e189c2259c08f891089c30c4c26684df0eba37f44b9447788ee139426f895a88ef25742708978863b0a1c07880b7041e086c115820b046a37140cf824b05b20c5c280854306d20e5c4384235846a1b2c55d84df1571082e14380f1016e101483183a106d20e2c438400b838a002c23b831d0415184e30c80f0863b123c143821900ea210c15182f301e220841a9848a841711dc005848f038a184c0a5820b054616e4179876b1042094403683372092016c16b90fa85e7123c18e82f28ed70a1c23b86ff86be03c2309c1c50c26003c01d8cb28c270714247815f0262184c7b882672121184e247822b05fe133e2dc82a288ef123c79c42498c6228aa00ec4cf1e31002e24781c5022a002c00e837102be08640dc82a308ee201c12444778b720dcc1b88369038a0454143822b048e3f9421984370cd63dc430682630aea088c26141c5822a3c3c0e28371049310dc7f241c5850e38642b382491cde3f6c0e284770c25133e37f84cf09d2139451a46ff8dfe136426e8a308dff28b42788adc88ef0a1c70c8567049239bc7ed821b033611dc03c86ff0e471c8c3b58adb09d62b723b5c4d909aa2b7a391cab51562134c55946ff846a2564365c4e109ca2b8a23bc287033601ac262831308ed184e15184c506263ce419b84779d8e20820e2c287049202dc05c8f0f1cde3f6c08a81c502de0944151429f8e4603da128c173053d07161b5836d086e071410a851b1a6209420e2c2a302ee0db428d81c504320bcc18e825184a21fb218ec4e709be1f52179c7d911da138c46a40f3850e0b4c07991051c310a8e87a8dbb15be43dc56e429f82f22082079c2d3053e0a1c7b8876b05461bfc40e82a1063a03cc00c900b08ee19bc1fa838708bd05d60ba82f30c2628cc2678a188c2713442748ab885e705d45178ab309ba2b6a0bac17505e6135c2778ab085e705d450a84d5145905d626584e309c2285a079c175053e0a1c16982a1063a0c043b584b501e6159412680b905e608ac2b6818f0bba15d440e8613104205ec1b18543098105d614382d305420c742b2824d04560c042b6818f0bba15d437f8613053e082c0ba86cb10420c44884c51f09551dae88482d30ed6372c25a476b86ca0dac3b5510b85a60a82884c28705a60934882c565054132ce143824d01e2169c659500b85a6184c08b900b0602014c7bd8027007603c2309c1310c2542ce7578fda904302e4410416f82de4412718c1031c6135360238345018d1c86018872099cf11ec8594c999a9a326423d83c51dfa339a13ec41904f91b962a786e49cf300b473c87e6916b13ec04f81db116a1fc405085431b8e146a883c0a71ed934ae0a78d2aa20b05ac01351038bae1892880c4190bfa10d26f9c085072e37ca0a3c359073d03563b982e50222045c43480d501f905060a38003028143fe87f8d2703122f8a87fc183030a2fb287ec3850ead34c687384971a6140f62bd8575085500ae015903ca1f70e2c05050f988ae044a87bc4d7146143d687a90f7145e133451950f789ce136c56d50f589da134c26f8a2c9acb0cbc606476b896a0a8405784291cf51bd6021802d0ed51276188849d0de91b1623884190d8933d62a1853d02ee1312653cd6508f6329c1e28efd19e93dbe1ac8f6e9c4b00e471250f3870e0e6a85dc38b1f3142e61e188ce81cf) (q (ReplayFast.packedGroup 6 0x39441f4825103e1088e0ac819186be01f204dc2870136002c0a28241003a056405d807105520ad4115830901ce0a7c00a88a081cf321421c83ff1662039a0c5c315062210d41e840d384ce0b5c80780fb07a210a4250407580e201bc0058075081616ec034801d02b205342d382a9056a08ac3d790f301a63abc1b984770171034e20583ab059e034a04dcf7b01360c220a2c01d050e03ac71340f384564124025817a817317843d44071828a00740798fcf017210140aa83fb00e1051600582b50566007407981551dce062c202839e81e70fec00582b3056a06440a98287003a09340c8800b05660ad41ef8405090203c403782a9190a03ec0678145063a088c76b80f31f5106461438481049a03c41278c85032211d418e4191880a00742d3800b055208ac07d8427085206442dc8ee4849f0a1c126801d01e2169c192824f095509460d78c88849f0074202806f090a033a126c40501720fec456800b048200742d382b3056a091e622830a843f18c449341938622147c259419180de033a0a9d09f1f8d052e16a82130611051616c8457063a18a40ec8ef501e102ee00e80eb1f9d02de0d481ad1a4d01c6456830a80df002c00e806f017602dc1fa82b50482169c2da82b304561b4410f830a80df0a1c005801d1c4e10242008407056a10e40378071196d045616c8663061101be00e8fcf050e389c0ac80f1028a002c2048401080e01bc05282b51e6a04520a2c3851e51045621c8ccd185a353466040f389f6421a038c159115901be0ac8fcf0b6a08ac0a280e680d717646f8401d80e2100403880bb1df2002c159828700d60bd4078806f03220ffc00e406f806e0452035c06b01e601bc0d486a080df01bc00582b300e20ffc123406f80e202ec77c806b01e6002c15982871f020fa407883fb00de04c40368c9f19962cfc0d9904905ae118c4e78cc880f3362c24b8d3680e301c403c814b02a63e0479c41538296002c1208153031701cc10d819882a701c403c8f3881370b5c16a809a829701e4038800b0566091c0d7806b01e6002c6658241213101e6143807901e2002c15a807100f2052c1fa806b01e60acc15480b904820ca40a9892d126224d449d8929125e16cc1d2858b0452172c18d83b51a6e362c37584930ac1054e005824100d603cc17c9099036a062a0a5c00b029601e4038840714c602aa0a5c2fd02fd01e62ce85b500e2002c159828701d6093c01b807900e604c4824814585ee05fa03cc2870b3a03ac12785b500160acc11582cd02fe0bdc0c94071881201c403c83f3080a0d7c0c5800b050e03c412080b705660bd403580f305520ad4115814500da41240f881b517310516135814b02a61bfc0a2415382a6044c1ca81d28317002c14380f1048202dc17a806b055208ac5b090490296337a03cc00b00e20bd417e83f3080a01ac07982b305520ad41438075043603c412084cf209201e42c3824d0316351a126c2b505520acc20283f30b0e125c2028daf03171de415182f304a101e614380f10016090403580f30d9501c60058071050e01d407882410c260fcc202806b01e60acc15482b52182161c0cc90ff13fa137c4ff407180160ad415482b3080a0fcc038806d03e2184c03580f3050e430412080f100f23994126904905ae118c0c580f71a2d09360d98b9883e324c449d8929126619ac168893d0e5210f4126407180160ad430983f300d603cc15982a9050e098c184862f00e2430449a8931127624a449782d10b660e942c582290b961cbc3f586cf09220ec2038c07100160acc1438241026201e40784145926224ec4948939125e24cc48385cb0c8e3c740f881448b0f29bc52e8a4d14da299453085cb0b0e3dd432385e70de21cc2309c06b01e6184c3918d268c2701c403580f300160acc143824101e2184c03c835702be122c6b08d51092a06bc4fd47238e461cd2038c287017201c4078473586b23542391c3430e1a3582365c6cb0dff06d484c46cb835e350a350c1af1ac119ae323863514ed0b4649d892912721614168437386e63eca23bc37106d6009a18ec2d715b23dec18442f983522742035c47b00d5007682485b9003901ae00582b5050e10e405d80f100160ad421c8ef9056600dc0358115831a04c2035c00b056a10e477c803701760acc1f483b708020ffc17c836506e20dac20f80b500d6045217cc00b056a10d208ac84320ae0cec08a406b806e01ac74140d781ae02d41d4840a859b00dc421807c83a709ac0e940f380160ad4159852280170a1c00580f304c60c0204dc0490135093639a82cc848f24b449c84e512690456262801c81e70be416b824700da002c0798287063a0c1c33681150a6e03dc07d824d07de00541b2836f0ace169c20285430676132411ac2350e45045618e800b060e19ac123806d022a0a1c67c909f0efe150c23b8e4709c33b7428f431d85f20b5c123806d001603cc08a8307063a14dc67c84391df62bd42fe854308ef070c67e8c99035633fc2a6886e866f0dc4219431d80160c1c0368807050e09342ce866e8317062c18e8913087a242a18ec43f0882258a17cc28700160c02123c00b050e0b5418041d985ae044a098c13102bd07161c184f51db1052e29b80fd0296054a0c5c96b12c2112448641338b6a16dc337400b81e60454143822b001616d42ce817f080e) (ReplayFast.packedGroup 6 0x16745418599156e09cc14c43d787ea2ab42ce8a83076b1b043788f3a819b16745418599156e2b1c2c689ad04ee08e4360867f0de21ccc1da83d7092a17aa064c0c9019a26b41fa8aac9143083c1844871857234aa437c28305660c02426ca1f0436257a418c419086920862cd84a0900f3aa405147eb84ee3f9a3ebc53d02ee150a3e9c48b098a0c5c013472586b23cba1dfc3bf079e21320d1c1b30392391427b80030002068c6e7872482873cb40b68830806700cc0a147cf89f60e5c7a087a9117637ca24bc16d092d1ebe0de85228eff00c471b472f95f62be45dc8bd717a21cbc3bf8bdb037a054e30481528eff1dfc3688bd3006223dc1a1909d075e41a4190477f8da22f4c1e2877e8a4306f4290477f891e1dfc24a8bda8e5f2ee45e886d117a62f3424c86d117a61cbc3cb8bdb036a1ebc1d780d28f5f0d0c84e47978c120f1423d84388e5f00c418f86dd0d261e5c57d8af911ee2f6c0dd8ec30d3e1cba3cfc41d1e4610da0a9cfc70d3e054a3cbce87179d1dfe12090790e451df65678ad10c922a4a1b0c35709763eaa003c69509ea0d840038dec8a5f185c1bf84b90a5e164a3bcc4ab05451dae8029007076e10521d6c3ad20091d761a380648eb316ec2dc83388e73321c45447359c6e37446f6472f8c12054a01ec03d079a4222396c38506aa42ba394c6ff0a3d1c8e0de90808d8f0d1436345f98bde17e43d447038806211a37fc5f50c0a1ea2375c1ad1c0d050e24c81428d9f06cc07787030e161a543498ded000238da07dc8ef0d3a1c5434c8029008613e40e78383069603ec7098530877b0ef472346af812e02aa354c38708420dd2350c35911f51a7e1b78e931d7911ce23991008cd70d3447d42cb80623bc416545a9806216a2309d04f0225179e2ab8ddc867b016425f833c8b93407472e45b38d5e378a2d4c7f51e6d161e3548ed08ae313ec76145618712441c05381db1e3622d22afc0450e72018a2aec47b220d133e0d490391cb91286147813e893b0b64434449785c2407a1ebc55d0abe0eca144c59d0511036e06d8f4e81c7032c1d283d70d3e038a249c58d04721b0433f86f10e660ecc2af85e689231494317854f0c2e1bb45608ae709b2137457585c71475118e0528f6c88b3016c07f822d166e2de48018b4c859b3efc28d40ff846208b41668365070e098412e838b022e03fc248847b16a10b36166847508c63e34127834b08b2019405382d110062d4222cc57d04be1314127834b00b616a48838f551cd2124c22c84a1092e2cec5af849d1719128602d824f16362c54594849d807613ec2a082111af9125e34a837d011e11840e3836f084a15045ab4493805a08ac34186d500c23e6c06f83af018211e67748b2e88b33d5434a86df11de376c58f42cd8afa097c23c8353098a118c22c857904ba1244240847b07320fdc20184050c522e14016825f04ba094c13082cd09262d1429e84fb1685124e11580c089231164127822d166a12445cb8b5520062d02248d1071dd23fa45a844799f32093c87884779dd22d42231c31d08c611ec5834463863a093c883829f84ba09841168231053e2be222cc8f7063a0d2c1a28b031f1e2c1a205c1ad20cd0ec60d68ffe875302a47c543738152420a1b8c355064d0da605490d4863b08ac118831d065300d407580bc863b0c7412743278152374a02dc24f00b61b4418ecf7b06663ba464242f785ee040c5908ff716310bde5ca8ff716a50b461168231084a3df206bcdd10b91016e168826104ba0c441ac80d7007e016c23a8117118e1b44116823101e303dc642405b84be0984167805b0735035e13082530da203c41ac825d0afe08b411880d707360d947bf8387081a045c1e080ff1909035e12f82530336035c1ac857d0af215ac12e857f04c208b4118847b090211d409f80cf1e7213142b984ad17b20a7c21540d78da20d641b48f990ef9016e02d80d685eb0ff41fb867685a30a1c12742cd89723b344ba84ed12e50a1e1ac90f084a3097c129819d2049093e5a48b68849b3f0485e8aa881f700b41a588ef0d2e1a6436b868701f60c7a111c359064d07c67368dcf11dd059639687e682b3078c050414d8052416a0a2c353208d039e01480e7011103ee2688f3e81e707341c18fb881cf22940b240d786d21e7a05dc04706fa07347dc40b585e227da059ce5f0d09026e1af847b073901a60c48afc803b128c24e400b850e002c15a82b3003a169c03480f104821b44123407588b221a2038c5410c4d01a600582a900ea0514120807100d20dc47e8877c80e30904011836b1fa201be07e8c8480d301a40058145048200740ac814d00e20ad4013806f0ae202d482f8b3e80df051400e814d02b201a4013835f001601d417b828705520074037807105fa0514120806902b205340aa85a7045601f406b80b3013615d405d80a521d2079204dc0d7016601f417b8581085203ec0528479022d01a60058145048200740ac815500ea0bdc03882a9056a08ac00a806900920a7c0734075813602a403a40d380621e5c19040bb8b4e08ac77280f280eb026c0348287001605141208071003a169c15482b504560c2416b82d9017601d41d480d3016902ee0ac814d01ee11dc21a8c848137002c0a28241017601c4037801d05660aa415a822b0136099c16b82d90446005407b8c850872))) (q (q (ReplayFast.packedGroup 6 0x18e4494493582460824232882306da147c2ea8313062e130447688e111ea20f431e885f03422024107892e88cb0c4c18b84c10622119428c85990f1a0854488893391da2384497c4db0fa90b36404880b0c8a203a104c20906c60db47a0831706220c4c0bf88c71216095c14985c3098a1ea448f853d0b9e0b3248fc31706220c547ef84b10795242e1b68761027e166428d48c784a615ac09f420986c60db47a088a50622231c25b85410a7a242c26b84d30996235410487d892170d8c46384b7114a0db429e85411e820c4447684cd09b623443ea820984123c5c5b7888e918f0d8c1b68f41114a048c18b8313118e238412584c505e6097c48548c7914a0c445b7836306da3d0409183170626247c12584c505e6095c13187d7125e231c46a491f86c60db47a0853d123e3c5c4478dee925f048c32284ed0f9a223c3ee490b84ae098c3eb88d1118f223c182878c911f0db418b801f06c6223c2e78834914b048c1b6831106c622944638f4116fd231e188831316ee16e445dc4b90a9e2382452c36d06223b0c5bc88de8f1b1e3447888ed0c92217a439c86d1182231432288bc90db21b4478865111f121b6325864711d9209643988870c9621fa411c7ff0fe618e43fb47e58fca190432988fc8fd31fa4320864d12011fa647a863711e11f96435863910c51e363c688670c8a218a3c6c6530c9a23e23a9c65311811d3e09187630c8a1d9a1e7c4d70fdd048e18883cf024636545c18b810e9d1d4653585cf1f3d14fe018848f0f190f3e1e78753194e00c41898c0f0ea214fc1b687e50a3a147c247831f0dba020c422854516262c4437f47e5879e1d4c65381230ea2223460e475386260f3c6078123062e00641b1875300ca029c863809d0ebe3cac1d08d111b6a3d7448547538ea207b407f87e5008a00c418983cf181e14fc1b6851d091e0c7c36a86df1bb6231c3a947e582460f3c5898c1d0ea7237c2a24123879e0c4c0918c0f11ed048e3a883cf0a7e0c446028349035e1f9418883cf0ea230141a4804500521d4c29f80890e921a2c3478399014e1a5434387e918c601840918ee28ea7329c1e7853f062206cc3a480ab0ea630144128dc88ea70f3c1898c0f0e3a329a3a8c3cf06220c4c6c38c0f0ea223dc6d2475186262e4c5c8874f8ea21bfc2a243cf86260f3c2a28b93172214fc3a787291b491d3e18983cf0e9e329c18890531b0d1d4629f836d0a3d0f3e3a78545079e0d7c29f8ca703520d143f2437d86fa068a3a7c35f06c63842394c36d0e51033614580cc8e4f224443683990ea114fe29f8823062a1c9c49a8313114a04141f18933062e004400c80a506be1d4c03e874f065e092c3ad48239046151418b8b131622305c23d876a90471c9c29f89351266069445d8f570d1e1ac434380310022008c1a38f791e8a0c7c06f83af017e3fec66a453f92661c9c45d81a5002214fc4978f45014a0ebc4118bde925f24cc39388bb0a8a0694008853f1e8a0ebc411892f194e1c7473e8d23037a3392411c933034a22ec7ab868f0d0e00c400880231ef2208c646453f96b62d641a183470a7e2f7a499c31311761c9c499834317262e44008853f181d24d608488a492670c4c5c98b91034a22ec2a2836b062e0c547a283af1b3a105421b472786261c9c6ce81a5117624cc7a283af06261c9c5c98b910a8a0c5c18a841511963452499c3130e4e0d0c1b18f991b391c9e45d85450e4e06ec8724727994e069445d8f570d1e1ac42a28727126606f47248c469267329c39381a511763d5c34786b11f9231e2393c1a511761c9c7ab48a586d62292497c545037622ec1b18f7b183a3a2c1cf48bb879e1512412c3110626361c3478687194e22046028b831702004469943cf86222e0c5c088251b1e343465f87a911760f3c465482586220db41b188251a19244618b8311125e1f4427184ed119a24444724931808e1c82497c3170622134c26b84cb0fb224443e6492d89a624a626b87d8923f0db41b1854111ca082448ec4ed0fa1244e1828257098924462cc8464921b092c3de44c982e21322485c75b0a4e1da2483c8570a0e217a47dcec1109523ae46887cd09da2352471c4ed0ec51dbe3b7812d0f911f8e0fd87e2918f0db41b188c691bf0db40dd8728918f3d045d148bb862e0c4418a8b811706105245ac59f0955099612c8264915b11d488348a5804603e2450c4fb109b0e242a1478f8372147a399cfc31e4d1cc60d4878e8e331f5c3f8853c8cff0e2429e45ed947610f451045eb88463e7a2f4cd57039231822c1c18914ad125e13184c50ed9119625881b909550fd62a681b301e607340008e0287af0dec6ea43b58522125a1d9c5cf0b2e196c306411f85d207fc48a40d1884a0e5423240c985ae0b54050400b8192002c25040cd85aa2282005c66d155e002c09489ac8017101c55780cd1506002c068811f13c503360668a1f04ea10041fa8aab155a16541da8238819b033406484a0819b0a3c066895f00e6086c38c8300819b19a4563858f0c5e2b041fa8401155a2aac1d283b30de21cc42f68f490a16033454342738cd2128211dc5e91e9608ea066c2ab14b503262cd8aab0b2e03342cd8aab04e6278c2038aaf07ea2ab42c180c91eb109ce2e085c30b3a2a0c2cd8aab0b060f5c1398a8f05ae0c2411c8275109909ce2cd8aab07ae) (ReplayFast.packedGroup 6 0x48c3f2885f024607543f2880b0c7a23d2405c12303aa1f9447647b986220c544f685a107a31ee41e847ff862e0c4400883150046273c2178415018a2ce2038c071062200440118611139e10bc0628ca88f3b075403881230022008c3ce880b10f21ffc2ea860d1ebe031448f4879824607543ce87e510bd202e4e188788f3b07540918317062a386c4858a170f3a218c4058866942f01c41b583110022008c30685a1018a10cc65b490b9b8623ae1b5802301fa23ac07c47ff9216192431e89008bd301c430681d5024608ac2d188a50fca217c011836b01fa0c4431e8cf70456168c4528311057209042f487fe92c303141e28011004603142d081d500e2048c30587b90b9e270c4b0885293f70c4459b491f862232dc1888ca9062e0c4418a8b39123d273e038831706220c54115860d139e2ce420a8ca88c1b168c2ea82af0c19273e1b58311004603f467b8311057209044e749ed8022008c4f5c0c513c70c4465b49c7938e23024e8c317062235ea4d6c9ad0cae190446449cf8bd21fda3a9c9c70ea622f24e3c6570caa23b24e1c9c3119218f446049c38caa190c47e49ad91ea190c45e4975918e10524b1c3fd0861258631d886a92bf07544abc78d024512ce18b83110b3212ca4a3c3110bd1052618b8148925f23b447a863111e124b631d88ec923f2cdc20a4913856a37e22f4c1af0bd11d3e1b683630d030b5484743cf8a0e1fb210ac7f70c8a1fca0eac3cf0ebe008c0ea821506d60ab407e807102460c442aa8d08842b048c10a887306d6008c34080fd01f21d3c47888ed0c6223d4475c4570ee51d3e10a83cf0e9d1a064978123042a21cc1e7801106c6008c1cf868106c60fdc1cf47b98022008c05e83fb018908561e78363042917a60d68d38842b418c201839e83ab0f3c038831706220d8c18985e90f72418c1cf81d50496085420189430fee134c3f741d5879e048c03883110f7217a418b83130aaa153c6c987c712260c140ea828f098a24b43ad47b9879e1d7a2f4c3cf00e20c446ac875e879f17a47b388eb0bd201c418b83110626247c109894712861ee448984c1079d244e1b6831706c60c4c3e389130a81251e18887f3128706bc6b7491f8bd20c1a475c5e904360c1a274c7dd110e13a446c450d91a2143447845e980e20dac18880110046247c2f482fb043624ec179817f09421d842cd80c5086e32da179c2f311d524ee18b8311004a004418584ab0486056a2f4c91f00e20c4400c83631ab224ec499830902960b5c3e385e9101124ce18b831304ae0a2c2628932927705fc147876105820b4c184491f80e20c4410c8d5900460dac15580fd056e0acc008891f11e224ec05e8c809277048c2038de111da0b6431888f4923f008c1b582ab01fa0adc10c82b30246004449780bd018a10046f082d9123d24be1888c80923f247c49788c90c622312497c63b0c8e240248fc8f911fa18d4460491d8b420f42488c86702460c4c3c6885f046e192c42c8853065e0fb4427479d8f3a23e432a88c4921b0db418b83110a3e146c0de8464921723f431b88f88bd3028c2f481cf039631223a8c88f0ea21f72447c7d50516217a405c64710a51e76324864f11811d4632287d88e530c5c189890d10b1170e18488628413098c3ce41a1862e0c4c466824b0f9901c6038820902460db418b831106c60c4c40581a10ab6153c5b28d570e52242c12b828f0b8613143d4853d10b2173c32688e68e530c4410481230342156c5b2880b00e20c5c18987290f1a1f9437f888f1176092c179875110ad22ee47284df11991ca61048311024606842ad854f1aae1f1c038831706261ca412b828b098a247447247c786da0c5c1b18313092d1ca61048308834301c410483170626238412584c504ae098c48582f30ea20c2442f4071923e244445d81231016247c4888929096e08241b6831106c601c42ad84d316ca208c43188d50eda1504145830302da1ca40a8819680e3048c405891f122224a425b820911a223b442f84d9051621fc03881a104be1f1a038c12306da0c441b1851f11e205443188fd5032e23d4131816d00e1202e1b683631e82202a0d0c5190fe6167c37f87a9207e175440481a1107924a6496892f11d924464858911051e217c26b87bc923f048c49485b502fe231c48589110b86247c49a893b09ae19343e685190fb924ee49a88d10faa146426e88f110fe193c20188bc926b132c26887d492531d4445dc4cd099623b23a8c2e90412048c45d875092230a4c485475186220c54476878d11aa156c3f2851916ca2d9c3a848bb85d2048c18a85bd0ca6195431e878d11a222f447a85190b6e173c5358f9f04ba11d431448a58b6e173c3d4483f834220fa411c3110626355c25c8d4e8e670c441898d6b097235c2232c5990961082645282090e660c4c18b84c106da119428e851b104622ec46884cd09a223b43dd87d49177132c48884d30f762352411c36d114a082439984650a3a146c18b831309822384466891109be1eec472473386222dba232c36d02460824232851f14d6202c45283151f3e223c399480b86260c5c260831116ee22ec5bf4733824608242328a6b10160094008873290170db4091820908ca147c2ea8313062e130441189350fca24ec40584d311f9202e31c8929107e083c0d0880a9277239431c88e89253)) (q (ReplayFast.packedGroup 6 0xc5435782f30b7207ec2cf8e2a841f18e432888c883f70c5c18986a9098107463af867109920b6410785cf0b6e07440be8317062a07ec2c0859f0b2e0bca0fdc0710ce2094c07f81ed03f60c0c15b87488993083c09186710ed21d7c31c82730ec5083e0e886710cd2238c3af41d18ce21d1c10781d109921da43ad875f0aee19a42d645778ce2048c31c87bb0ec5083e3a386a90e9e083c14586710cbe0c22107c36d062e0d8c189820f0b3514ae295857711e914ae295852d11c116362c684410f311bc6135825f0bf1163621d843d0b1a1f122cac43b087a163445344e186da138428d45898b121652360c0c519091abe49487d111c213b44724289851224a43e846a986da004400f801906c6008c18987d70fa614f2338c7670966002a30dc4d30fed09e641388ed112a09e430d871f1ec117a62da85b70ce1176e2ed88ed0bb6238426688d08bb722ec26584d311a916b6269876289930c5c18984c88b37092c2a0459584f23dac74d458d862a0c4c06c83e282d305a4005886684f7002c13d89008a1b125424c8c948a130db418b8311080216640a89108879f14243fd83cf0fe51426286850b0a1223622c2c5650c4d10fe21f88b28aef14a447444e78a4e2012259c48120c5119646884d71199100618b831108c90a26144892909da23820b3c41b02cd0d9e1b78f0286c311ac2f441439ef6050a11cc59504710cf618a86a8865f084c35742f782020bda14cc1bb1f9501ae2db806a84ef09dc14c42cd8c822bba140c031063d09d61c78360822b0a3c08a42738b2e09ca10ac38f0679074616c9040836f03fc5b2400b8bc6002a0b3c57706cd038e005816910ce038c109876681c7048c00588c510da23c41b683630626150411b88d901aa138c3ee40d5862e0c4c125400b8246002c43982750016038c13d8123003206dc1f582150b5a1914455832f03da1004413845d107a08a4202878b0502032c08d87ad1eba115c29280d501163cac0ed821b059a1f540b381d08803085413a81230c8a1004202878a8803085413a812307d6191445585850fd61b0437883f71eea2252197c1230c8a038c13d800b036e0b644998308842b038c091827b001606dc16c82150612095c1458289862e0c4c49484c511c9085600587630246002c14482cd04f606dc0718219042a0cbc41f42898016038c14482130ec50a2600580e3024609ec0db82d906120c4c18b8dbf11ca0a2c49442758016038c13d8169024606dc16c8275110623b41448309051613bc3a84289801609d4071836308020a243ec4401801609d447684ef11050cbe16c85db11d60a9a13ac1230c8a21fc13a84f10fa909d607181230c8a21fc13a83630513086c1cf427582461914071827b001606dc16c8169061213c444741b791fa191447a400b836e100c0db83f901c609ec038831308020a24005880b113620b47e1823707da101c3f088e911661e5413a832e8803038c0db84a10aca11d438041b781c62084091858d104a038c147827b09ce04542da82d9060a01c40f680ff11be0dac0128431080212cc0db8fc311ae16641b58317062a008c70d806e880301c409181d50c961004448458d88120ff4091858d02fe207c32588268b1b08cc071828f024609ec27381150b6a0b64182807103da03fc46f836b0022008c21880c30b1a22f42aa8cca8b1b163c32588950f161fac36086f107e23dd445540e382d2048c07188530c96217a071c95702d2163440b870302d20fb442783f9109601c418d88571f8624443de840704ea1ddc02f80e28b1b05fc4ab44e791ea192c46442c582a20c2a13dc1230c2a09ec162892e88bb0a0c16982a906090b1631c863311f109ee30a812304f60b141fc845d0512139c41584e980e20c4c1f68403080e22bc4438791063609dc46c8fc3046e1f7419788e685130fe4115828889cf048c31982c507f211740388313104e0fb42018407115621fc3c581d504ee3f0c11b87d511c20cbe02f832f01c5117644c863311290b1616286330c6a22f2162c8f10c7e2312144c5b506da0dac0088023080e16743d485e1055202fc144427b82d21ee409141698f1a05a4189827b1f8608dc3ee88e709ae23c213dc16911b201c413d88c50806221c18d83f9113109ee0b4827b110e1024096879084f723640388343063622642cd85c709d105a609184e70f1a0fe40b481230c9a01c40ea87fe82d3048c3268317062a0c4c7e18599046e101c3f488950faa1e2c47083ed1c36163413d85b102d222ac41e80cb04520b1422e86bb047205fc413480b9116237418d889a8fff100c43f478d82460ba43c646db85ca1b6a200c31b116d0756468831b112901c6091840100e21fa4038840103aa048c43587b990ce18cc42f45e9935a21ac31f885e80e31ee403885b5062e0c544ba85e9062232a23f2c9ad10a51ee64f185e98bd201c400880231fe20312200c40100e21e762cb8729918e2292200c07106d6004401185e90e52100421b89ea8e5301c42f48011004602f44f1836b086a0fe421b45e982fe01c2273c4e711e2195c46244e78c9a193c45e407183aa048c3c684e70f3a17a43f2802306d603f40918311138e01c45a688a50ffe168c3dc45e992be17a448f44e783aa048c3c681d510c61f942f489fb114a167c42b84e7099a1ca22f4c011004617a44b047e583aa) (ReplayFast.packedGroup 6 0x130412f861f0f51064e107893511c2138c3e8418b80d2002c0b483430229038e034800b02d207440718401032a0e6433b40e381c601a4005816382d203f6240867681c7058c201840900d2002c0b485c10292038c1b68317062a147c339890d02ae386c011801101860dac07e8c7e82c701a40058169022b0d8c86740e380d2002c0b4836305ea433a005c00b01c619841ff8069062e0c440088023022a16940c580bd0b5a058c2708e0a82c70db418b82b30482064a08ac0e30cc207541fe800a81c7002c1fc83f7032902e63c585070f05002e05c800b022a07e40e880e304360864091c31b03a9045616c828f0cc60c12071c00b01720b64008801f0032008c18987430602095c14582888017002c0088023018a002c0fc806906d60acc15489d1086e3adc1e78d18801702e4034836b0046038c332800b11320454415845d01fa10dc64241158cca002c03484e902c60742071c115017207e40718663032a01a41b5843103a20db41b180230246321407e80f9055624ec06a8077065e1502091c0b901c6198c0ea4115817207e407182fd0cc618bc034836b086204540ea831113a20c2c09c8278822b04546b085511b5904562ab85491ac5038e16c8069024621cc08a84a101c616120fcc06903f208760e8836d0432147a0fcc0b905b201a408a819503f207441b680770516066428f81bd060107e605c811505b201a41b6836b0a3e1d1c21881eb90de0dac18b801100460c4c35784c504ae0c0415580c500dd02e603481d104f602e433681638732065205cc363073601a41b5827b06da19bc2da81eb08120d7c2e081fb121a05240b1822b055202e20b1c069121a09ec17e85b506da0dac012801103f21d2c0cc825f02c61ea415585e083f307e4012801102c21434107c4650f9907e60088023017d07ae034827b0cde10240348023002202fc1b58431195501a603481eb0196075618b83130bb6092c17940cb862e0c4445a406984e612cc0e8836d002200641b1831300d2048c1b08399080e0fe41f6850903aa08dc7e1853d00fe032c0fc87bd0eee217c427885900be149c6b241f98c82238426e87d481971f8426e88e880d3032c2da81eb062e0c5433385f101fe07b412f825306c60e6c1b5831100220fc4204835f03f61aa40ce845f04a210bc03487d50fc2163422440cb8aee165c0f583630766083c0fc8667073605241fe83f10812032c464886b025a1e52065c6a903f6032c10e88b7099622e210ec36b06c6117c22483d1087a087426588a2889311242938859025a1e1a224cd670aae36ca065c5af117a20f446888950f1622ac47082290b9a164424180cb087a1c6a217c8bd10a607fc3e4420f841e1d840f581d1014e199c1b1839b0686019210ec5951171083e2e281f983d60ecc091836103d611ec30841eb83a20db41b18313041e0e640ca85b50b2e199c09183f9085e229437f844904ae0954147829303aa08dc28c853d03f2326410e80a703d511260e8820f073219c40ca41f98892217c3ea81f90fe5112622487e10c821ef2217c1d1041e0e640ca8667118d083e10784b3085e048c10785b703a21c0416c843f0e821bfc40c82f2885f083c2db83630cb61bc42fc839b01fe0d7c00880230032007c18987d303da094c0ce86ae841f00441b1820f0bde0e6c378842f0cd2135412980ff03da0d7c1fe84090e96415426c902d00d21dbc3de442f841e10bc3788363073607440fd85c30bf2094c27545c383f610bc1b1839b03a2096c275c6af00ee086c0ce420f8246083c27581228aef08b42ea84d489d709cc1b044d98b3e0c5c1888025002212ac25885ff0a3239c226ac5b50b2e1ea2264c2b71ecd0a263e982888967165c32d872883ab142447d81d50c82202a224c1ff0fc50c6e4e88311004a00443a84195863614240fd819511da1354472443f84a60974259420f8aee23f410788f4885f1c0433a812287a30f44464843f0f6d0f461e887a7087a1e8a1e8c4410892227a18dc661063614242408744863716dc18883150b9e170c330831b0b4210bc1e8431b8cc2197409184c909d614240ea86530635132626c84c88b870c5c18a871e899313ac18d886309920b6432f8253096513ae28481950e9a1d0407f81ed04ba094c47684eb0b86167c18b831103fe07f43ec87490fed13ae1b1865d073513662848195862e0c4c27884d909d61d3c3ea407380e606523a6c5090cc21d3424081688ea3056c185474f849623823a6c6650e8b002c3a247478cca002c0e882d90432378413288eb0f22046c87c87b283170dac0c5474591e213ac47c418b8b4a062a3a0c59f114919861b1839a8a130d8c1cd887f0cc2142444183170626134c125887a8a1319841498509110e19c633387608a13198406a887f10f6178c28484cb10ed198643f87c10ce2220c3a08887001619840fd84d710f51d06338888310fe199c091879d1116190413988468ce31f04276887e896703fc0f683088637225c441831b11a90746259812320c60744338874d0ebe1d1c3298dc70ec61d1420381210e811d260a88ff88e8f12cc09181d10e9a1d7c32087688e3f08ac2d185808e07173c2cb8e3a8e031d4c42988630ca2217a1b0c3610fc916362c687e08b5b004401188c28b37096c13383008aef15dc31f8639118115de49688bc899316844524303862e))))) (q (q (q (ReplayFast.packedGroup 6 0x272283c0050e4113ae1ab8db889d3013c87044e7806a1172270c1c902063bba26cc1bf0a4513562b1856e899f3f541ff86290e3105be0b78196847b06f411e44cb883e0842259c365093a150a250c1a901a50bce108841d05e6127c25287ce861f13441874483837a0904458416382c6146a232c0b1015e10aa22ec087015e009a22ac343111107860f085408893021c76781a0887b1204862420ba05213b410544378ab62a4a217c55b13f9100601685bf063d0ffe13187f10ed90f460d48bee878f13fc3e1435d81d60d741e38d6d1d2e33da1e3c0eb209a4044682435d86ba0f1c3d083d10c32055413c418b8326062a1ecc1010ffa34221e8c3c701d603021e7d0bf1c110f3630487ae87670f3401e8e8e858318240de824105820b0c16982a6874b13ec29e4187830e0bbc1034375801a3d92189c4ff06250db627e903486d7032c3e94363891e0a021b0c2e51fe90d466748c9b17d63a5c6a8433b883a068219ccc431ef62f8a197c41b08610c6e27d8622804b062401243178a021daa18ac18903062eea180c39306010c4e21181a086230e541ec4303837a3d1a180c4230a060682179c4fb1c8d07ae27e81ea85db435c64c42c588320e540d042b38c6e25f2087c26d04ce043c82142a99cea10c2144c603217109ee0578eb5036d09e60068eea84a30bc4549421d83ea290a10dc1d10855002e0058e56842f002c3cf40db8016036a0b7c00b02dd08460058df2841f002c74841fb801611520fcc00b1e2507ae0058e6a83ab002c17641d180163c8a0dbc00b1cf506860058374804f002c01341958d221ab476841938d1a1aac267418b8e1e40320c0c2d90cbe3c520bcceb9100d05ce0e58181034e161a0b4c2e30a72079a0b1c2b91fb9057e0af89bf13ae07d44f0415f82be26f40fb89c482bf07cc0ff89d8829304744d241238eea3eb44148e25187e0fa41a841158c6e18f44bf40e38876040c85a40d59c0a3a3a065c00b02e605e401340b9801621a4877862880ef40ac4b740719e721fc406740698226201a012c18317cd008e1ac90e8803f116c4344019870a0d3419d90ad067100461a98f728017006405c800b00e20744188801f0cb6008c0fd86a9002200945be4011803e00440058071003216d40e88317062a17e42f88f770032002c038865b03f6008c0c940118046006400580710b6a0db418b83150a3a01a42f8800b00e200641b680230a3a196c05c81d1062207ec35480111b2600960c980e300ee0842008c019001601c432d81fb004602e40e880250022032c0af80770422048a065c019001601c432d86a906da008c28e831103421fcc2a48d7080d3002c188801116f6400479e81a10fd9008e00c85970316052200fc01f045600642da859d0f5201a405c801907fa100c1b5843100160c446c680b900320ff42018317062613041b5843100160c4401184b91afd008e1b584310032002c18888e10a92362c4868d6c803f02e400c81d1073210241fe80230022030c1b584310016278a00cc01f0032058a00fc18b01950066065800b00e20c4c00c86f1003e03543f882f2803f074400f821b0d5d007e005807100320db432f83630a7a045447080cb0bfe0c442cd85f9036e15445be4019819602e40e8836d043a147c28d801904f21aba00cc1690196002c03881950cca16dc1b583170622004400f801900460c4c26087d30c3e097c3d4820f0862094465b419585060db428f82b309c105a605c800b00e207441cc866e82470db41b1853d00160c440718d70819705a40918169022a002c038836b062e0c44189824b11c21fbc0ea80cb1c16239c755850b1b1505a605c81d10732002c0388011003e0064011831302d203543e9825f032a08641818676832b0c4c0b4800b00e20c5c26080110046006400f87d304be1f1c18880b901aa07441cc836b03aa0c0c70586771d5607aa0b4c5db03f21aba0a8c55710c904560b48311022a0654494830b02a2186c3f94169832a02e40e881691252085c13cc0771139094605c8011004608a640880c4841f0db42d085a50a3507e618882c4835700a42af4115822a06520d0c00b128d065625b85da8317002c03885ff06222dbc5b885f8822b069408a8169801601c41b6831106c6147c2ff81691e822dbc2fc4169801601c42ff8732822b069425b80b9001601c40e8836d06220d8c18980cb063601dc24086770516086c0ce816d0a82208c0d58d830972364a071c52b101214ac27388128173002c08a807080d3002c038861f0d51002e0e88069001605a40c580b900ee045205cc069001605a408a818b00d2002c0b481d106da0d8c06a81f90cee08442a080b900d2002c0b4818b03f219dc1fe836b1d5605f41b680e30a3607441898dad1b36305424a83cf1ea2068410b9044817307440c58069001605a40fc867704220d0c06a83fd07e2083c20480e30452094405c812d032908a6034822911e10946034800b02d2062c0fc867707fa0dac755817d06da038c28d83131b32304c0168ecc8453239c294880e8423084482e420f862e002c03481690ce60c5433b85c11c36038c31788b7117a231445c8727113e20dc2c585070b62120c1d282290b9617920fcc39903a10656071800b120d062e071818b0a12065420182f2832b01a400581690bd2038c18b83130cee19cc2e08193098a) (q (ReplayFast.packedGroup 6 0x4392283c35f11110dc61af8f98862f0c5c3b4409b8152026a1aac78906aa1e2c65b435586aa1e2c66543558efa0dc41aa8ed70f1a324c64f8cc9036a141c32b478d871e3e623c5c38f06aa3e623bec78b0f1a1e446008beb06a622243be47919792414c5de478d8f160e3c1aa878d0f223e646c547918f223b5c0d1838119711e467c78d508f1b1e2c0188ed70f1a1e4466881c91cba374477647919f1e35823c6d0531f1e327a3c5cea10f130e3c1a98f9917891dc62ba85cf19e910b6304842d065606fa38cc38909f60ffe38c83ff0171133e1c484fb0ece1c641ff87710171125e1c484fb0d3e133c6f781bb092d1db61c484fb0a7a1db47e644978b9a33d424b8f148ad315a483d47878aaa13dc3c1c1af0f350efe1df8d508efb19745ff476f90aa010c3b74777810e1d34005476f8312398a3b5c281089706942254769810e107c0d04767871213ec36484cf037a3c5a258c59f090a12c210dc21b03411b2638c83ff1e291a7e1c484fb0f1e133c28d40d5883e021c0d0869f01a9112e2478dee81230e0434a86c90122112c0e3861511411d8e27d83891e820a640dd90a30bde3c5c2cf8ee48ebf06240d5446989f60e247a0844910510cd61bb81a286030d54719429d8206347a113c38904f506de1c4841f1e1a06dc14e830082df1ad4101407f844e11a419a404b809605bc03f42ab8556442a3adc987024e277a306c42508c10efe1be8d7e853b11c43ed41b78712021c20f80af0ffa400c75a81b7022e0a7470f826d077e1d6c06088cb08fe1832180c4710712021c180875b883e021c1df8efc8ea7066c1514751807a09ea2bbc57710a91c5e1c28355009e1c5a3a7c08f19451bfe1c386fe838b082c490408f8706073c0e281af00060004047474d884e10a47cf8efe8c47011c76d40e38c5e038a109c2130c4517be1b785ee8bd70dec2f543a587120e920e9c25703a51d2e2138f8881b7006c06d4749891e0a8a071c52501c505e61ca81788e87031c6bf467183a2182a218c6ed0c4a1764218453397d619c460040079c6e1a4434587150d2a0e0c299800719f618543a18bc68e8f0e64560474590fa187c560474382023eea2fbc47f0bed1d063c4861f13751cce23888308e57153c2d745f18c2e17c2063c047018d0e361c6841903411ca63328d528e4f03a40b7471f9dae31ba38dc12f1a751c06621812f830604ba003c695000d1bfe21281a0834f07b45f190ff025f04bc0d38d3c86830d040ea46f19fc610c223ec48f1cf109ee20f827a878f17f4744847d0a3e0f7c0998431090e0f1a357c2450b01177e67c808d190917760d6812f1bae3d5a22ec03b08b916ee27c88fe811f40bc047450984d2408219fc5bb067d12d62b38792894717742ef43e189460f82150c2a10bba12d21f0ce7708910e461c8805507c20f7428446ad805e3e9c7d245df8bbe0682334c6691b951aa60d980d28cf33ef46634671836615dc044466d8366439a31dc557092a18ea2bbc5310d21091612285768ccb07341c184f90352064c39586970cc903ce02385510362060c07944eb809e13aa19fc5b9067d14c638a85308cd33ad470f90108ccf12540694665800237b2222c67705b219ba003c0070a66111467d4663998e02bc689466183523eda32fca4703e6293a32ec3810345036e01080da8caf06cc0c18f0a8a9b11f485245318a9a13d40e683830d9e0fd426885308c7700c40d990311c6d09ce31d8a0d04e628da2f8c62f0be1161e2c38a69152d1946178863f839606a40c9880c8c7b18240dd8ec307be0aa2311c14b05aa212230fd1030c4a17640d041538376054a2f8cad320761bb42f8858c8a1706c428540d781ae1f9a30dc9ab00be284a30cc4d11595184e5068a5f1475180e538863d149d0b3656b82cd0c0619543218aea8c070b3456b8aa30c762a7a2f0ca89157a18f4560411f922a180c08f85e08c07253c0f989408bf30dbc20e841b1f3e146a295cabd158218c455f44b58a5612d404381a08be318ac31282550aca04fa2f7c36521b912ce1b784b28bd7154481141539f6a054a06dc00d01b5090e25282428b17192c2c545878c9a161a0e9c25f03a50db624f836c8bcb0f1421c458f807602fa248c43b092108ee2c7823a83a709a40e945e183ea24fa2edc4fb03c117561dd8e668b9b159c2ba860e8b57096c135819c8757256c4ae84d312b10dd61ba867881b70eac06d83e28487090c30285aa8b97341c0818c36884310842f5423d851608f22cdc64b0b35015e3ac80568b87218431a8647147d16fe428907f20e619544c045b182fe171c0ae45af92f225f4318897a8b5b2b4c56886371525015e02b8ee104dd169609d81d08567253c159897a8b3b0d2c73c44e389c616743298641130116764bc863d12f9166e3288657154916561c782e1202d16363be858d15aa194c54b458d8c9a192c3228a948b17195c31f8aa88b0f18cc3258a98822b3ac408a907512a1087e492821f124509264308249144d161617280b88aef0f24060456f820e3fd2272ca9f09ca2a6a271c94f12a218e44aa407780ee13b42718970899b2a7c2668a9c85c30b9417085428abf0eec7cf42cd95ae383c567863d152509367e0824d1c1a0b343228aa68a57177c150451d8a3a282a294c2e51e29147651486371455143625d8e548a1738d43f345098c26) (ReplayFast.packedGroup 6 0x1e14045850506aa2f5a09bc78501d20e3c1a9808b0a0a0d540258091026e43a460b41378aaa2fd420b8b7317c5012e02580e9026e3e3c6b6413781d202441ab804b04ea085409b809101d209d41c783570eb213ac1ed81b71a0904de0278e9709ce35b40759011026d012e074809109d206ac46d804b01523e3c76b838f19da434c68b808b0222040c68c8d1d05e2156c3d589e117b2033425941b788f63e4420a85e4835703a4048804b06ae43a407588db09d202a40c28e97010e0e3c1ab87591f5600d404590e709f612145ec4185815e021c01a83688097414c0c2824f012203a47c7808b1dae32640258cec830b03a404880a909d1058e1af80eb006a0f1423d904b1f8a05fc06d80c281d3024407484fb0712058c0f081b716ea2c041a481ab02fa06240c2824f16ba00ec6be41b783c206dc0748219041e340a10cc1b703c2058c5fd802901d20e240458d7f1b02200c2678103043108362108dee836f011c0f0816301d20e24048808b036e3a5423a90f3064e43141a186830156103c3628bfd1bea34da0dbc16303c203a41c484fb011608345fe8227036e02ac6e983430ebd089e07481e109f60e4c14c8d6c841b078407484fb07123d04048808b01aa200c2678f990b960d0c3aa84b70a8208346f78f17078e1b220f0c0e9071213ec045822704be15f407f84c503da0782113c22701d20244121820f0d8a343a121c22701d2058c048808b04860ca40558dd3218a10f420283f71ae60dc627d87671bde40dc28d432981d213ec1c982991ae5090e27d83891e82022c34f8f9908c20d0c32b8695103632b2113c22701d1058e074809104860e241b8835f111202440458d6d02c63412121c35f11120e241b882270116343c0b18d72844f13ec1c48345048503a60748329044e2dec5ba8b010dfa1162113c32901d203fc0f68226865303a41158231065202420dbc389011602ac4018d5081d303a40db808b0712133c6c5808b036e0e2426783bf01d306dc0748227811602ac1c48803044e115420e8c0b0ede357222ac08b015600c4048845508ea0c9c1d1868b0daa0d0c7ab8d77034a023405b44559ac20d140188da90b06304a113cde71ab61bd460340e9812206dc11380e91b3203a407580351a1e02bc0d7849501a6113e1d780be81d3379c8738de701d603a4193868b1eae3464808909881d3379c0458d1900970d7c1c480eb006a021c057841701b203a414d8f4100950da68088726844f06dc045841a836f06dc1b48227089e115434583271afd11566c5906f17f9113e0db86c501210da60db808b05c31154032422786e606de0db8369044e35fc6c5844f12860b8434586951dc6040c656444f9afe36241c48091008e3a6434b8d050d1a105c2274227811601941a2841d035e089a20ec34b1815089e7ab868b0d1e1a54358841d1b3e36dc60441b78122022c0db8355044e33da0dbc09101161534199838906aa11ec0db873f1f3217942e585ef0686178c25b875517f6360c6c380290f0d113e7888d36883b206c60342e18fce2fd214dc29b05c203da20dc389099d105e057803b048240447f7822907f60e6a207c4fb14b21dc42ea421990361a6c37d8381071202441e2857108f63e641a18e3101be086420b841b083a175424b8615089e0f4c2078e6f206517561c484fb1e823e7c72642199f1e11ec1e2838909f63bdc08c81a10d920b1c10c8dee892f0e2427d88a10a7a083424b426d805a1e046b040d99dd20dbc6e58eb5022e387c13680d9048a1754417469f88f618f42674485885202bc7748e811caa183c242851a82c703ac01a838921a613ec7a08087015e40440d08dc11d0202f477485ef1caa12140b18dee899f11ec1b8809b81560e82048c09101360e2427d8cb70ed23202048c09b099e024232bc68b0daa1dac3f344cf88ea22241a182cf041e321413e8c828123024402e809b071213ec04586570d3e02ac21e90fd099e37bc0d287e70d1635d4660469f83da03fc32b809b09f60e247a08cab037637bc78b876d09621ddc64246578122017404d84fb07123d04045876908f6200c05581ed01fe396c63d8e511c9916a60dc874c8123026c048820f11120d7c5dc42438b521fd40d286d506c637ba048c657178a321404d838906be384479a846b0d3e13ec04381a1082e3d0459e8cc9193e3304081877504ea024465583e507da395434582431d0e324a34fc09b09f60e2404381a11e822cf46648c9f126206940d8874d1925195e04d838909f61da41b88bb8892f37bc2588f1688c33e3c7cc876906be2f521c9c38909f6125c34f86c91c990c9e1c9832711120dbc3be409b81360e2459b8b39196e11ec64083171951026e04d86570f160d2c0458789005a010c031868308ea0e248718cc508c21094644478b8cae026c668802d0696022c52b8789869606240328ca28caf1e1404d4355871201941a18f988137026c5e0809b06aa1e2460586571ce62fba32bc09b06aa1e2432b8c0a8f1300c4828809b06aa2f0c32b8bbc864f11d41c4845508c1026e193809b19751df61a187f481370d54193809b06be1e246bf837d1935026e1938389013632da193c355064e1df4662905319391df63be8e7319451df63be9059193d1df63be8e73008e32840d787208f130e247cc477d868a09f2193c08b00ca0d0c19346578116))) (q (q (ReplayFast.packedGroup 6 0x43340918ca51942329c0e78eed0a9e3b242dd41238632012c7de837719b6334c2ad82f10352138206bc0d7003a0c6402581231ce619e2091c319009632946a68c9c81af0d7c00e80d71f7a036e0d48319009639cc0c388891b41035e64c835f1112035c1af80bb003a03ac0de8123075e120c2c784a504f2036c208840d0902171a091c2410246420424784a0824703ac37b40d781d640648088cec8177048c0d780d70176068c74b8d60834733c406bc0d702833ef400e4123803a419c06bc0d70352007418c804b01ae06bc6b440d7803a035c0c38f570d1e1ac418c804b0282048a0c3cf570d161a5418c804b12623bb40e48d5e8283035c00e8475070e3d5c3458319009605046d183450c1a34820a0cf570d1e1ac434884670632012c7e48ec51abd048e6d08fc91b65035e00e80d70632012c05d808b11b63b5c07987171a42044414e849501a6274c0be8f570d221ae418c804b19c633cc0a785570c7643444ee81870925035e00e8319009604e43da80bb01d600d400e83190096035c7ab80d30d4a1a4434783af000a1a9c3588721028208cc06180af1a3e3b5c724866281af05f405d80eb006a00747ab80d30d1e0ebc3588281068609e405f40bb803a0c6402580bb1f7a0c64025833519ad02ee3a78ca4803b02ec06b81230da220a471283b903460c746508b33070e09fc00e874e8347199406b412386be035c05d88890e51035e04880d702461b444149085194a123c73f8c968247035c0488cbd1b1a3a5c3cb8cf681af024405d80d71b22355c6c98ed706fa361206bc0910da20ddc65281a319ad02ee06b843b0352011c0f081f1048602446658cb7199a42140918c93198215440c180ba848707c41928cbb04863fcc6404243864a32a20f8c0910da207c46c98d710da202443cb8d8c83e31b4408186eb03e20d7469787971a6d07c63688d8b1d2e34220f0c381008e068c06b40f391b630fc7d640d780ba035c64d8325193d035e3688350808f090c06b80f303c2011c67890951ac1011e06b86d101e6011c04590eb1a1242546c540d783c2035c04581f118fa32840558c9f08f6107c21a8c9901c6180465341f183e203cc023808b0486325466590ed043343ac65d40f384321a84368804701ae0d9407941f181ae07c4023436586ca0efc10c436584321a84368804701ae07c463d407780ee3b32160cce9193642546a842198432011c07d80d68433078410c8ce9169e320467b81531a09086602380d701160864160833711de1a643718593196a3e3c65b43378cd20d9420b42c1808e035c1609095008e035c0f88d36858307c46484219995242546b641e181ae086402340f383e2324a023c0f3008e035c0f08bd7180e0e145fa84170d5a2f8a079c04701e5090e04780d683c3425423d82cf17a903ce5e18f8f1789011e07981e1008e30043688bc8808f078402386d1066d011e0f08bc71782011c74c86970d1a3c445dd90ed1789078606b80f301160784872834511262fba079c04701ae0b0434c86e31d4e090c079833797fa42545e942c19da6035a121c0f3008e035c5e38bc121963a6210bc47b0c7903ce06b86d10d422eec10b80f31779085e3688af715e62f1423d863d177d035e121809107520f1c06b81ad9b1a425468541378c12179206bc24301220ea41e380430116035c5cd8dab173a0e0409b8d630e42346c0d681af1af235146d685a90cd1035e121809107520f1c84a8d1f048602441d483c708f642541e2810301ae0cdc57a8217035a06bc6718d21058233fa1e3c04319a6333465e8721078e329423d8b47168a06bc66b863d19610f1e1bb8136875302441d486d1199a0efe23d83c11df90ea63688c8a848702445e58bdd212a3052009c6d90026090a1cec4990ec90e4e3a0838f80be28ea1c6c35f07510da605583a286530e1c2674327851239da14dcef706ca133a13ac4b90ea909161c181cf1bd639b2121ce210db242dc1c64227868e09f210cc0431bda1a7435c81890aa21982105c4f50a9214ba101c4c71f4501de03b8fa9041507863118fc883570d644424003831206ac0018d3c8357072c2a88189040634f435b80050e6d0246025835911120242074c35911110246025808b071203a406c81ab06b2078402580230da2327c6648381105202440d18cca81d3012c36883590712151c0748f99195608645e28ccb008600a4664870511e508660f6805b036e06ec6f741e181560e7a06cc35901b106de27d8f41089106ae368835901b23212074c3891f32321206cc32508f602ac1ce40918072021c38c8e2308d101961c4908c809703a487180e900963e3c682804b01d23e3c5bc83530122022c86680d91ad9012e02580e906a6019404580ab1ba504de0d481c902c9019607490e31f1e04dc0d5808b0696019432b86951036345a0d5c13701d23e3c0258bd681b302bc0438215071e1d6406c829b1d4602e40d082450a1a14f209bc1ab01d2438c7c78137071e0d4c3ac81b7010e07b407f8da917b2396c2d48d40836f06ac021809101d2022c8718f8f026e0d4c390881b0d2a078487e90e9036d07866bb834b0cad06de05780871f1e0e3c06c829b082e02e424b86ca835703a487181370096021c7c781ed01fe304c5ec8429084e1d8c5fa41378f0a03a4025808b026e02ac7cb8bed0cba304209bc04b026e) (ReplayFast.packedGroup 6 0x2eda06dc00118b9035e0008b2281a7000459540cf80022cb2063c001165102f618482cc8177005400480bc80f326e431889b6805f01e4063802f000202ec626402f8002031c7bd8c550002031c7bd80a9005e31c484d8c6f06be0e7c41c838d18ea14940dd8e391dce3ea43028490805f00040638f7b071a31d427a854b005e424c616402f80023dec19c8001005e31743688c2c805f000401781b50936143c38386b106420ebc616883b1871031e000807917da2ebc883800100f22fb45d7838b014e031c60381d3010a149423a8c110902305c30f8202818f00045d7838b00f22fb40538756813706a42d985ea8123149421d846d0be101e6048809b0352031c03c80370a4a012405281430321031e00081cb03261c3c2f58c651f5a12dc6ef871e80f3000438080490a0a07b4292838b014a3cb482781e304d605dc39d8fad06161c6c34484b900f225b204dc0910352026c05dc0a50716422a04dc0010aa231c404d8c5d210a1c0204dc00103da14940f284f90396291c2ee8c43037a3152048c5510122304c04d8be3032a3c4204dc091182606a405d869108ce03bc2478715013612545fe409b910a0d3404d40bb8efe2f143688bfc812306a404881cb040a1ad4359868d0d561ba47688be31eae2ff4335809b8bd6301a048c1a703522fd40de81390a0a0bbc1788c170bfe29cc11d8a4904822f12047c7110899022e2fe830680b3059c19e404f8f860cbc3e18f9f0de1013627f85f30a3d011e1c283530eb100ce2a68cfc803b013c1e280eb1c2a0cc42b38cee803715ec2b3849f0a41006621185d70341001e2a990128003007400380330da2000400d804708ea0e1c00c852501162224087834306a6013420c86cd0232016409d80c71b0d01661e284190d9a3a5418981a106ce002c28b84fd064e0fcc1f884c10456094c12f82a31162066a026c3530686001c01986d10e86006200ec00700661b44000801b008e0e1c00c8525010e4254212831316f2222400e83430e8500ce00d8047003222241a1835906a6001c0638cb4800f001c07d8018800f006c0238019000e22241a18353018e2f0a003c01b008e438c01980070002006c02390a711120d0c13e8bf28067006400d804711120d0c0638c06800f1b4400d8bfb0036011c00c88890686031a000c033000e000400d804701161b4c0268bef05c23002026c0010116006c0238007006611bc026822721d635740558f94809b0004045801b008e00640038033009a1b4c7c7888907b2360c1a18274809b1b4c5e482191945001e00080190706006c02381cd009a06cc0b280590da6001c0188bc080b3006c02386c500010136000801b00b2010e5e4909517b5000600c804d0002010c014808f0122387439a86990d0e1b441368d8a8123023c3688001009a006401980fb1aa9023e02680190e9e000402cc0290032398470e4001809a006400d800117922ef436783f50aee123c18a81ab1781000600c801b0da201640478001006237b460085310d39023e02c86d1009a006400d8fbd0a65016600d8bed009b006c04580331826332c36890eb1b15012e07f8b788067023c00cc0910036011c1c3808b08ea026c00d804721c6006200ec3530db201641c3875907ba11d43ef845f05ca189c8358ea308250066045801b008e00cc00c81ed009a012c74a801d008636145c78e6921d634fc01d81b91dbe0db46cd83c505123964467404d81fe2df2025c01b008e00cc8718cc680331b4466383dd003100ce00d804700660c64368804a806700740198505011601343ae81ad1979013600e80330dfa329467990951ac500ce00d804700660e1c02586d11d2a2dfc5be8d931b1a0f1420c86cd064e233c6cb813b0341012e65e86d3199900ce00e801b008e089c666801d0036011c11380431d2a2e746d68b9b1a36021c37f8e771cd20f246a28fef1af1007600d804717961b44601888906860d4c606827d1829004e1a980128037006c199801d0066006c1c680a906be02446c68ccd006a03ac7d784e91c52067c6cd8345017a05fc1d5401d803602a400e835f1072330484986bf1a760104122401d8066024400d838d01520d7c00e8cb7199e0d142a7895a803b12e4196838d01520d7c7d7819f12b20d1400e8d8e80670244368801b01523dbc666803910521cb47d4838d0066040c6608ccf0972038c30b890f1eba25da019c039015220a43968fa91986335425c801d8a9e25ca00dc01b01ae007401981410816323a019c01b0176007418c804b191633347f98cb08037006c07580d7003a01340be8033030a033c1a280d3018e0c640258ce281a70d141d840cf8632012c1ce8d3f0cca3492019c04d02fa006c1af80d7003a00cc7de8c9880670c6402580e51eae1a44353803301b634b2026c01d0632012c05d80d7003601341af80eb006a09e406980cf1cde02f2069c0d3091e05d2069c797089e02dc069404d86be067c263804d1c29006e02780d71f5a3b1c273877507b6236c0b88385003a0c6402580f301760d7c19f8ed701d600d40cb8e850ae633bc76582850ace048c3cb903d0342006c06183e5058d048e0df83ca81af02ec00e83190096022c06b804f06ae3b5c09188db0f4a07940c68717219a3eb40798385098604442b984af0e46015c2ba8307054a1894173412381ae3b5c00e83190096)) (q (ReplayFast.packedGroup 6 0x18145fa41ed871213ec1ff8def0a361324603834503d90a8e1508211010a0e2427d90fd1ba6431404f843d06b20fdc202847508f60ffc28d835106e22f12150c0d5015643f46e981ad06b2045c122428988fe17f404d4261810a0e2c0d040d581aa2f3a127c0590bfa098206acbed04d60e2c1278aff01aa2ef2130c47b20c105be150810705b60282087c1a9039605ba001c003021d05be0c9816e84bf00c4014824483d71b4c13c4059851202f41c38419034201640f5422381ae11dc0d281b11bde3e7c07241b78b2e182a04ac4c50a7500fe19c864f0c862902011c8f70489003600680231f1e1b446424023807e008c10884fb0ac2021438c8def085a146a01fc00d09f60e2c042835900461c6428d83230772086a006c4fb071642ac006800900aa014c04a85410fe2088a006d0ab0716003402581b6801b088c27d851b1bde15bc2b0800d007e06fc6f782b11f9a03dc04b88a0848b2f4c5fe9095178108c67d082df01a108be5318368813718740d28f57086a1a3c1b786b106c6146a002c09b000a0f5a086c627021a0d92116c481220d07b686f8c1683d30d1438e8e4f03d211ec60941e9822e393c1a2871d071602f458690e717b60c5c6094117868a1c7408b847b03d2223417041e9819e069c0dac34503d1033e01881b5019d062e1bd818a83d30624725844b0659045e0188117036b0dec25c85510b91045e0f680ab07420e24067ce4f058d031e85487671bdd02f612f857d00960e1c0748475019e0e8416780ff098a093c05e829f048a06d40c4802d1ea23b3418585db018d02f61c383a101fe43cc1a1808505a2093c05e8b0116f22dd40a686fd16fa07e45bd40bd849e1c7405e8b51049e1c742bc825d04a61064832868511022c2c0fc84730c4e231c18482cd162102f62bc825d04a62e2c5c281f908e6189c46380bd172103fe0f680a701fe0912067c5070095016e6ff8dcd1cb9012e02d81ed00960e2406784cf08ed033e12f857d045a0d4c262835f00b6012c1c481e9087a200c2f780cf0422045a0f4c04b04be094c02d81ed045a0d7c0ce857d06a613141a181e9045e08c41308b011c9e2dd2130c03104c21a3c72e426184be094c0f6819d0afa13143588281091e1a1c018871d0e92196c1308b8b108a2c2a130cf4d042108c6025805b03da07a412f857d045a0d4c262825306be06741cc83890ad633d41d2836f09560a8c1fe8433172e2e1437e8b06845f15f42b588c70bde08443bc422d83d2016c0f6804b071215e42b5825d04a615fc11682311f32374c87483090c52231c23b8085014a08bc126860b09f6228404b80f7043508be12f825303da06744638b1117023ce40d4834b08f907a602d804b07121b441ac80231f32374c0f480a508f107a60f680ab045a097c12981ed033a231c2bc825d0c5215f42b5857f046201c479c822f007e12b410888a10856025c07b4117971606a47258b0a819f094c0f6825d061215e412e86290afe09841f18b95173e0bc42ac885d15222c1c551844709ee110c6e4405b809615f412f805b049e03fc12280a703b63c6c262824f0096016c07f824503b6029c2bc825d0a7610f4314404b8096033c02d824f01fe441c12240cf8096045c231838b0ae605140678b8d161e22041cd868506b21a3442a8b7c819f097c0f6825d03c615cc08b81ed009609742bc862d04be094c796819d03d20b9c06781f51502149c53d42e7944a288c2938a2a83d3045c2b981451e5a07a4584814d171107a608b8f2d0afe09842b9814507c609742bc862d06fe097c12981ed033a15442f6818903162c0a08bc1ed04ba15e4316825f04c2031c0f481170ae6154417b89d913d214b44f740cf95962b4c2968a7c809709742bc862d04a6120402582e7018e033c30b8335048a016c0f682f10612001a025c38104ba15e431683830096120423d8b9e809711ec025847b0902097412981ed05e20c241be438388f62e521c0c47b090209742bc862d04a60d648788309172a016c5cf82f106fb001c5cd433581fe10fc1788334831712e40c541478716051a1bbc2e301710a9e7eb82a705ba028a1b3cf090c5a0d9617180a080f301e44dd435d947628dc3188a3882b30f3c028811302b10d5e0178c1486a310f42e684c50bdd06460e48e2d03210cfe1a3832c8673284c31a8a10866b154c551432f8e7236da196c04508010c9e717891d0a350c861e483bb1f3e0f2c2c0851b037a173218ec5930205022e291808b149d0b1604282c4800706a400140018002309a18ac00118a90c2e0008b2685cf000459242e180022eca163c00117690a960008c70853b000461c427d800231a213cc00118bd09d60008c4e84db0004626426b80022ea2122c0011639090e0008c2e84770004616423380023082115c0011849089e0008b16843300046354203800231620f8c001186907960008c3683c3000461e41cf800230ca0e6c001174d07260008c2a836b000458f41ad80022eb20d5c00118c9069e0008bae834700045d5419f80022bc20cac001188106460008c22831b000461d4187800231d20c2c001185105de0008c3082eb00046284167800231ca0b2c00118a5050e0008c6082830004633412380022ec208cc00118dd043e0008c4a8207000462d40fb800231b2079c00118ed03be0008ba481cb000462140e38002) (ReplayFast.packedGroup 6 0x436880db069600b406b80bd0356008c0228e69022e039413681b900ca059c2c986e10dae0c5419b85de80cb06e41c48a591c9a031c3bb8cf880b7017400086d101b602f41c38e950006438c0d58023008a06d4734826d081e039202cc2df0579008e15290e50dfa09b2006c54f0019000611d800100ca3e3c02c800500460004876819080b30c94000402380020c940114001830a016423d8001059e0722000c05b048600047f9823280b7416411540598666001423c822700b2085c0004059830a3e3c3ae81c88027004c20d404d8ab60bc430a861f0172196427d8f170d02069454484f121a1010e12686bd017100be0178166804b040c19980030282001423d821906960a2407d854f0121004e1c484fb0ed215c40f840038046001401480030026438c0d580450b260d247168ecd0dce03940be823b01061b4403080db01be43ac0dc90770629004e0018023000a1cc41364003804600140128013008602ac0018275029a09f2001cf9306860e1c23884190fb62054001814d04fe0162021c025000a013443a83430085013687581ea80871b4c8508005004611c420c83870fb6004c07f821702ca11cc832809b00b21b8409d859301f500963698023000a1e14837868b00261b7c18e4023800a008c0bb80f30da21e140a14023804605d4069817702ce054c1014023804a03cc0028dc90d1e1ac40218022804b009410140438da205da012c1e11fe6059a011cdb70285001601181a3004601340d3808b0086091401181a7004a09ac00282e101c61564178863f058e0e2406c404380460094135800520a60b82011c023004a00145f68c130086091480a8043048a03447ab40438da22f14011c0250086008c5de85572192091402184f7092a03ba011c04309ee0134074808b01a200940118ca70da2091412f8dfb1d661c2a011c04d01d2022c02d838b010a008c07a810b09520d3c38483ff07323bea085c04301a20b2c12240f581d2042c026808b0086009407a85b904b6099c2da85b70b562c4c184855905e216fc4a6891709ba019a085c023009503d602d809f0216095407a410b80b6027c751805b013e03a402680c1047e03d680d872e81d30134747872e80870014021405b800a016c60d802517de2f241c5804d025e2f9401d80e917b503be068907c80b7016c068838b004a03bc836824501ea2ef43a88bce81eb034402d80ef20da091409786d121da2eea077c549004a03bc5de90950e5d03be01181cb0326043c31f870f09ba0bc46ef8cad0546306202dc4f701a200945f880ef048a097c02d40ef97960e2c3a88bdc81d3422413d408b88fe3d4a026c08b075e042c12280e903663d14085804d068a0912074c00501d20f145e4404d81d20134045800501ea03bc605410b878203a207acf8f01d103be1d784950d51022e0458357004a0f145de408b8116069c1e280ee811703a405e838907820f0c1db824504be022c41781ec81d303441d780e901ea199c12240f58da22f12074c005182503562ac900881a3009400281af07a1022e0858025000a2c3458286c715fd013e16e80f5022501361e082448047008c002804d183600945f7855105c23e1c0c58c0a809b00140128bef05c203a47c3824503d2302a012c005004a0b842ae8c12804b009402680a7009e3ec41ab404f804a01340538357180e379c8558244809b1574012c1a7039a01340128244809b379c7c781ac804b0ecc077402381d222241a18022803713fc130400d8c2e1d1c04840078212034440e8f24800b00141ab8157034d001600280bd08f6441c0cf863d0345001606a800d000a0944012800705e2435c5888b13183e048c304801b08f60134027400781aa003400282510442091401281a900623d5c31f868f0d623e3c6068345063e123c00383cd01150096012821484430354006800504a20094876821597d219445f34005801a0354012847f0bfa08bc09983430442091410a80050656129c77983bc800b2f9c5f0855109f2072c25c8004844311fc1178343051100f60e985ff03760a6417e8b63044213fc0cd82931c2d009601281a7004a055c1ab402582720a7c0ab82a101aa0a5c5fc802503620a8c60f90d10d6a1a347ab872f048a00f45e542a38bee1cba14bc2970543157414fc1a3053e0b1c2b882a0853f068c304829f033e0a5c0dd8ee70d3d0a5e09780d4842b0e141a6839a82af15840064007801a001c0ab83870742085405542518ab6154460f421586ae0b1428b873282af11d4003c007001a055c006822f06860d64122809b06ad048e0de812f17d1001e00680d50dda085416380e3000e048a10ac517001a0e2c1ab81ed8ed21cba0abc47b06ad001e1788007056e0c1a03ac085017a3d041ff85ef09763f84008400d85420034265872e801b0354150800d1e6a0d64122808505460d0c29f8def09f6146c03a84c90e5e1bfc6088c1708da156c1284075801a3cd41ac824501aa0d0c29f84fb0a3617fc5fa400d85420a8c06a8211010a02f41c484fb1e820e6423a847b0902003412281ed042a3e747b9859507da0fbc1ed807500ae22840e382d105ce147c44e82971faa06f40ab8f62852f123c0d28f570d1e1ac414086910d7222741c484fb1e8203542c085a7052e0ba410284ef04010b9e0e88df685a311ec05e838909f63d0428d81d10b02)))) (q (q (ReplayFast.packedGroup 6 0x34646f38d0e80ef000400980a700e20e2c883839f08f6100c00080a70ac23dec0028029010601dc00085610026346a041c0131a1d01c60008391002101a6280809480cb40f4130405780d20002028c2591d59013e001862d0bae0cea025c52b00962b1c31c8ac2809718cc3228ac4804b16342cd80250c9e191c54f40258b362a8432a8ae8802f161c2d6401380e2000405380430002009404380a70026234c032804f00a2020c0008051014e004c469808500ca0094043804f0c56012c05e80170716074c0a2801100ae130c1f682fb0ace15d4305824c810f000405383a300270004028834306a60d6401280870025020e0008f7b01060012043c00106b20d4c7bd800508ea11ec0278083810a1e14043404b8002000c028838b014e005c012808306b2012c23a847b0806184404280b90aaa16ba025c00101060d641a9834300a2004e0538013009600041c580a71ef60014401808511ee021e6bf8d8904163632041c001014e0144469808300023dec00287851ad902160008f7b000a1e146c74083850e0002028c017004a020c0098001014e0e2c4018001004a005c04180bd0716029c01e81d3173202146d7806500a102160008f7b000a005c053802501061c946c5834b1b5a18bc025862b1b5211b430b86e5155e0d4c6cc40838002029c7bd800508d611d423d84811b5236bc0278dad0a9e1b9430b837f1b320514008873d096e0f4c080808f1e6501c6116800080cb000405386ee80a309bc17f85c51c7d013e000838b014e074c7d881db01421bcc26285750a023762025c00108ea08c2021c147000100f60008051020a0272018c031136e263426d89b2806300c44c584d3131d00c626b84ed1369005e00080030716029c00b8105007a010c0dd8561073e441c0e98f7b017a11ec1f583f70e9600c4025825b05f60a1485182c30016013c15d404b800205f400288bf03363fbc5a380291d9a2e1a018c001004a15841c580a703a643f42639107073e100c202835907ee11ec05e8017020a00f402180310376006c1b38c57044a22fc5d0804b122603045a3854f0389012e29184d51fde1cac5a340438002005c0828025014e0e2c1cf91070ac2074c7bd90fd08f60fdc1ac84050806131c021804b00ca4124038401b800210a400d40658002000c1c5803d0ac2441c240861f014e0e7c20184e300c901c60608caa80cb000488384810a89012e12d84d50ea5010e0009107014e0e2c1cf8403090211ec01e80250096096c2b1856d060a183c021404b800206e488380a707160e7c1f583f70e9602f400b8105004a074c2d4818f04c2089427f90491f3e057200bc001007a0e2c053809d002a005c0b780f68087010c5d0403d915a000200bc0010716029c04e8051004a074c00b8065007a3e0c025826e80cb1574000403d80020e2c053809d0376005401e800100ca005c1c580a7004a02740288031073e441c1f58f7b000a00a40dd8041002a0d0c0e9860500b608940be819b04a60fdc1ac8f07091e018c34286d70502363a032c0010716029c04e801500ca06ec01e40658002000c1c58561014e009404e80510062187c1cf9107002a016c026c40309c5005e000838b014e009404e8051006206ec00a856103a602847bd825b009a18245d080170336089402dc2ad01ed005e00080030b6a0e2c30f80170012138c066891302b50136000838b014e02740dd8015007b0f7c07c4031800215847bd803d19c22d8c2ff82fd0bd2063a012c001014e0e2c0eb81070141008e0008003058a13f41ca8313083211c43ed80bd049d00760008bf70009004e00083972161000e0428001804600c4009804d00b6000400e83730005000600083c50da20e340028f8f00ca3bdc2fe802506de1e3c1a48e2d05120652032c27921ca09f200ec05b00260004368801d000a0194875827880cb000484a847b026e07c202dc001212a073c0009095078a016c14d818c80b7004c19480010da20074055805b1f2e09e4067827c80b70ca400e80ab00020f1423d8431212a04443688137060e0bb47c7894b12aa242422085cb019e050200ec47b000200d41af8163003a3eb2009c0010da20e24009827906aa133a026c001212a0782018c0230002425401881e10a0a000484a86d108360d540f240318046000423d86d109ea00c42f285490bc6013412f8782809b000423d85e50c0e0f1475d808b006a03ac19881628063008c00083c508f606bc01885e3087100c600090950da200c438586931eae33da018c4f50a2100be0a4875b025204ac4c2402380021b4406d8023000a00bc01a835f071200c402d90d31c223cd427d818704da11ac23a855b05e20a7404380af034217bc21384290196088c04486910d721be4868820502fa060c0e388db00e203942a190970e06013202dc0230002001407580350da2036c152805b0152439418081aa80b7000436880db092a008c018800504da06cc2ab8e370e3a144c34883450bc61ae433d81ab11b63eb40be84b721a2081c279818705d216f407e402380021b4406d805d01ae02f402d8023070a0d4c04190cd00ca061c6e980ab01222004072409189f600ec52c8e4d0b4a167c307813b00160c842328fea81070d2c15290eb0e3a09b2032c16700460d4c1c2805b0232000436880db069643340c386170a9e1d12011c05b00ba) (q (ReplayFast.packedGroup 6 0x2f405481e108fe04cc3378445009e3c5c0cd80e28267078401581a308fe05bc05e81330bf2258a0d1c1a301c6166412341e38bf2038a0f0c5fd0332078423d81db1f1e01140778023195a11b421b41e18bfa15120efc16d00b9077602980491e42210c142805c835b0324074403f81f600fa067c0c9019d019627d8065035906be1068182831b023c02e406980d20b5c0cf410784a60974074409d835206340d780bd020e003401b407d8516017201bc0a90092029406881d1006e01f404e41db814a04be0e8812e839f073c0e441d7801a02920eac285029e0b220b8c171052601720e9c9a900be284208bca0d0c9e28e207fc3990599027e01e809f04dd034e12b825501fd03460548049014a045a03ec07d076a001202ec05d01a501ee02e80d0800b01ec002407d80fa0012040c081000907461af800481d703ac0024035806a0012052c0a5000900de01b8004809301240024075822201d20e1c5190eed06d60da800c80d3098c03441b18a061dc20d6c11119e9069e08881ac80e306a4038419790ca0032055c32f0019023604681aa80c302ac030417b9c9600320bbc8a90019058607d8ecc82b303ec6f240398a2a00e20a9c1110d01053608887d6827b0534006410f8152433a086c6fd0019042e029817a820b04442a0410381520e8203dc04900f501f6024807c803302ac00c40fd815e3c9207dc1890019033e14580e88197003c6e040839fde0fa4808400d80e20d2c022805500ba02a418c90e3028a0d4c06790cf095e06ac0ba80cb032e040422e808301a2003450f8499142a38f4258808b143a18dc50440cf808a00441ed804700aa02f425d84bf02ee033c0cb81a702023bd475186ae819f0d4c02380bd08f60eb2065cf8f00890036038834b01f2011405480cb21c60d4c86780cf02ea06ac00640f9a1fa0112073c16104820392070c4870955037e1fe8409017d036e1a58070811b0064086406188a2115c09880a0808b011403080db00e20d1c0848495061a01c2030c045020201c4022806102fa0232030c071008a0184046c08d068e039c19681a5091e37bc038802d1d9a040a06cc36f1cce39da046c04501b50186022805d032e006c05e8105010605dc181855f1fdd011602280d9212a043a022c071005a0d1c022808d0d0a1b84030806301be038407d909508f603ec1e2817d01f601c41a3810b091e03f47a281a5027a394c07c410b80e20a0436e8693018210e40bb8f57048218240c640fd80e20d1c07e83790ef503f62c8804500e20d1c1ea830e81f703f423d807101f61b743498f5702ee1b0c0d7810a81f7107c23d8071068e1c4a046c071068e023467380fc811b1b5c3468071068e00b484a8f570502069424781771daa023407d870d01f103567ad8fd9014101c601581c28047054c011403f807e147201cc487116900ae368802b00720402015c02b007302a4846402b81aa00ac1a68147008e01c405480bd0da20f6c1f08c8480571b4403880d5094e00e4002848f198200a442286850d46324c0d8802a81ab03543688cca81ab00e40028dc90d22119c2f380708027372470080d48007000c2c240018026056400041cf8006128a086c10d0001073600983cf000105160a280008397098400041c9854e000203ac0750001001e0038000838b000c1734019800600620e1c013058107060018670837f004c3df41bb8006086a0dcc311000106b600183408357000c30f41a78ade00020d1c01309b106867218000833f405c000419d86c200020cdc2f30001066600982ec8173000c05c4011802200020bcc1790001065e0098cec80e7004c0394195802620ca0c9d0bb0001064600982648017000c005418f80060daa0c6c01305f1062e4038000819303240004187802637820c2c003067902de00980b6830708440004177802632620bac013194d05be531800082cf3fd400041659d3a00020b1c00303f5056e823800082af413c0004153800607e20a4c7f90001051e7b9800082873afc0004141917e000206ec0dd000104ee42d8000826f3cc4000413180060752097cf2f000104a678d80008247000c0e8409f813e000208cc6ef0001045e70480008227352c00040a381460002029c053000104461cb8000821f004c675410b8026328a084c0131ac1041e0098b6c820b004c5b541038026358a080c013193d03fe00981e281fb004c63e40fb802633c207cc01319b903d60ef800081e7077400040ef80260c1a074c0130611039600981c281c7004c0df40db8026356a06cc0131939035e009819681a7004c0ce40a5814a0002024c049000103460098198819f004c69440cb802634b2013c003004d02860508000813b027400040c78f620002057c1090001024e0498000812f025c000409981320002055c395000102a61c5800080ab015400040a79206252402f8916812b37a4000403986b600e2048c001002604c442183ce811f0004029816d0f6101a616a82d900d21a02045c0130411022600180010b0a0ddc050406580021404032408793f2280432389fe8107004c87f407784ee3fb478f407180020d64191838b07360fe479c801306b2221441481988087004c0e04039800200e402480a51c4a3cbc1fd807a80270004053804300020e2c05388030002029c009807100ee020a042cd9b068e3632041c0131a0a) (ReplayFast.packedGroup 6 0xdc00f81890ab60d7201fc01d00320274174801f001a00ac01f8d8b1eae1a4435c817b1b3204ec0e3855b040900fe1748132807b02740bd4023808a084c09d401f814a000200cc001012e034401b80190006007c1ae80010732012c2ad80da803f006400180370002007c02f83990095007e001862f037e0a34000809700f2007c0fa800c803f266c4ce8631133d000e00080990c5e115c001401981f6007431782d7006e020400f81bf051a0a0c00080990056072c01c850109f6027404380430172006415580fd190a03047058374802f005c01140378c5e012401e80370b3202a409f847504aa02e201bc03700c2000403480a4807b00fc01b804900c20004052809f007a01a607d8068807b00040528399039614d40ad803c813f00fc01b804900c2000405280a90c5e0dbc2ec809f02c61b6c05c819f007b101c02282f10079027e01f8f01013a00dc0248061015218bc034817f013e293c54d80431d4a013c29c84d11539027e780809d015218bc04f864f14ce2b240218ea5009e14e430c409f9e020274539804315c23a94268804f0a722b92034c1171449013e0ce801f0145012601b80610046101c000802307320294024804f0c6e2b041c789ba806f00fc3178037015201a2048c2cf07da0042047cd99068e362a030c55b03ae0002026c9f913fa192c500403f800202a4317803f00c20fe4203804d04260b5c16980a3003a005405f80f0809b00041cc80a5015218bc23a840707da06ac0264061807e0004317806104260b6416b813b00020294022818900de28ec51c8635144901be00080b50149018601f8001014a018400b82e505c604ec05a4061803a00fc054862f004605bc0d5813707fa0054004840907e205fc06181651909005e2c58016807f0004052862f006e02a401c803f0c5e02a401c8001006e02941cc8475080e0fb4026c147008a0124026804f0c6e0e4c560404f93722afc02f8a38809b19340ff8641148101260008399014a00f4024861b0c66074a024ca8d0c662a3a01ec067134e017c5064039817200643134037851e03a2000c0a9006e0694000809d1e2e00e402480d102ae0654026803d080e076a026c039011e034201cc0f90c5e018400080a90072033c08c804e807303e43178061000200e408a806f0806101c03d8189014e249431b89268073013401c8009018e023e0008037034a02a4317809d1e2e018406981ad022900e601c8001006e0694054809d1e2e024404780d4809b00e401b81a50c5e05440bf815c807300dc04e84a5007218bc01b809d00c200040d28f170152023c2e381cd009206341458114807302a40008037034a027478b862f009a0734420817f00720a0c0d640398c5e00e2026c037013a12943178257027e0132000c62f0002095c3b0804d811600e603084e2800318bc0308001021a0132000c037013a02a4091862f034a027c06a802b0072167c03080bd1f3e070c05081850002032402640d59bde07740e640a1817a37bc0c181af09f601d204fc01d016e00da046ce770375022607d80818b86092201bc62f00c201343178061006e001407c808d0152033c08c8081009d018603080a90111025601d804281030adc077400583a2001201bc0eb015218bc0448037012a02a43178115035a033c146821f01f600f60e88080806f00740f085b501d602f4054862f190a00dc06a819b013d00de05481e10c5e04642da8095017a01bc2038403007a00dc040808f01ad00f600e80a9011a0794642803d03c218bc08c85b5012a02f40ec808f03aa050413782bf05b602820ecc0f90c5e02a408c809500de100c20381d883c30a54149862f0152046404a81e900de100c04080f903c2078a0f4c62f015203ac0444119851e06b2075c01d01d5025600e809501d704646424095815218bc04681e5056e03ac026c103009a02520f2c01d1955078e159892503fe254a0f0c2b30c9a18cc4aa41d985e2029a05fc015001202fa0d1c01d0ac615b4305419b85ca03d405040eb9fa614a4050406f80de25544a98635129501be03789830c9e25aa037c6370c8625a201ac01d00dd001607580350009064e528860282a3023c05e85b50526063401b80d6811b023449e81511256190449b4151811a24f4054862f035a0a3c49c8639126d0236054862f01120186054808d00c24312086c25b04ce03a2011c023002e193c3218aec806728ec512864304e5008e00b8aa30c6a2a8200ec01d001a04340198023013a436400e410d8ab600ca05ac55b008902ae0c480b4806702ac0198193003a04340a8802b1f1e340a0a8c02b0bee05420c9c03300560074055810d1f1e361a0a8cf8f1ad500ce01580ab004636540198cba8157064c055802302a232242fb8cae832700740c9835303360112055c01d03260d4c02280ab0337066c0d140ab804611ec1e284390bc6425400e80450066153405580fb092a155c093866d0cf900ce01190950065068e0118cd9212a348a0a8c15103371f2c00e4151801a0072099c1b302a102ae00e8023015633f204dc1d10129008e0118ff308f618242f2802b03260d0c04d8c8081c7064410981d90145013e0c4821e8047008c0f0804f01c611ec0b7813307fa04fc2cc8ffc826711ec02780ef03c200942a240e388f6096c05e81e101c6078c1ef40e384b602f415481ca809f))) (q (q (ReplayFast.packedGroup 6 0x74000802b1b1d000600e80030c5e001c30885cd000202a405280fb001a03bc091855b106a183c2cb8013001603fc54d8a0d099a33bc1258169030601540274013800e18bc0cc400b803a000c003862f0152048c3078597106a0004052800d0ab603bc2728a88800f00740058001000e0694052801321b60422009c001014a00a400185e30f0d001e00e800b000618bc00385a30c1617442e981ca800f001c00a8f21000618bc00c8013002e1bb2009c01d001602740548013000618bc00f4019803a002c04e80a9002618bc0018019003f048c0db80588033000405280a9000e005479080130c5e000c2e781370c4e3c840ae801900ba0a4400f8dc708a204c4051401f857600bc0578dc280330574790816d0372073c15d4017833a3c5200ac00b0006009401588b48027007400580250c5e000c0d18569000e0ad415b80a9017a004c0e28f2102ba03340514013803a02f40548003056e0ad400580250c5e068c2b48007037e0a2c0e2815c8017000c00582b5000e06f4009823d1e42008a009c00b0c5e022c083810d000e000c15a81bd0c0a17d400085151f3e004c05480a5030a070c071807d1081004e0c181af00e9002e00a8007037a000c31780a9017a002c00b80130b6a3f0c0bf87610386108442080d300a2028a009c01300020294006802b01fe00742ad80190bc230fc1a5834902b635fa00cc55b01f6184a00bc00b06de3404003400b800e06f400a8013000202a400186050c5e002c0e585b109fa03fc00b8cef0469005e00381bd000605741818e65055e00d2009c001014a02f405480030c5e16dc37681e7002600c442184210015005600381bd000618142fa862f030613ec6f780bd1e86108403a40098096013432f4007803a000405e802b000e0444001862f002e0ae41588037030613ec2fa86051e8600e41d383270b02007c010804f002a002404980bb01ee0fec00c4021803a001c0018017056200dc015818300720e9c27d83270c0a3d0c05e85f50b02007c28c862f1fa614e406e848d02860084065401f803a13ec000801f114219fc04b800d097614dc03d80fb00ca156c23a803280730074003803703063d0c00b80030a32181427d82b10572000405e802b003e00e401f88a1029a03d40248cb700f6003407d855b069600cc1cc8a18809302f475180c0807f00740c18111000618bc0278fd30a72083c0358c8520f2123201cc01d002a002404980f70d8100de0218017803a02dc003862f006e005c01c8059007e37bc27d8091046e19fa01fc01d007e001a01cc01d002e00ac00380030c5e173c3058049007101360ff821c809727f44f881f713ed01260c1801f08b6012c022807b0099005e00e80370002001c00f80030c5e15942d085a30b2e181415d804900b21dcc0d08149015e0054080811308ea03cc0178073002d01660c98a5314ee194c53a4049803a0444642805b039100de00e800700060ad401b8c8500b201242d080c1051a008c02dc0150012031202cc62f000e007c27d815301d20a2c006804d81f610ba024c01d007f18bc08881c1000500de00e8003000e00ac31782ad01fa00e40888037038100e66f784b10ed900de00e862f0056000c86182ad01fa0604045810d056a02f400f85a1006e0504138828b051a00e407d8a02807300e401f8995149601dc52e403f84721aec1f38f1f01f627d201cc0fb13e500de00182ad01fa060415a80070c5e016c00a81670046061c13880370072264408d89c8807300e44ca811b139900e611c86bb07ce3c7c4e5811b132500de4ea811b132d001e00080a5001a03ec015855b03520bc410386b50d1a001c015801d1eae3632019c0330005008e00080a90c5e008a012c01d000618bc25a4023837e052c0514019803a0ae40b782291909005e04e80aa800f00747ab81731a6d000e00c8003051618bc0748031003d000e0018001014a02a400c862f00aa001c1268013033a02e40248024802706ac09b8038800f05c40a240038002029400180190c5e01141788007002600dc1cc817f07e2005c01181651b860afa01bc001014a011417880070ab62a22009c001004a0e640338a8d0c8a2a2a003c037003a00ac00080a5008a00640be8013000e0bc478b80850aa6007478b8003003218bc2918a4f016e3f0c0aa8059049900de0158001014a011400c817d0026001c00181bd00f5004e0d98012800f00740474003803a33e400e8007006e000c12683f9080e3a7c6554037807e000431780a5017a02a400c8037049a16d414981df00ba098c0c54037815200da01fc475000f001c00b8019000218bc05480a5006f02e4018c26304aa0172011c2930b8e01742b282630c51006600080a5003200dc07d8023006228f43298a38806319243268a36804700dc5078a110c8a283200cc0370002007c00c802307320222011c8890045006601188890c5e000416c81870322022c036803f004602a400c801f006e0e6401c804b00be044c02685350061013608287f10a363a9404e80430099017e31780a905b200e40c38539003200fc00f8037006101360c4804c8063156c07d803102362712025c055034e04ea024c39908a6051a01fc01f0046438c0224023803200fc011862f2076007c01b8001042604ec037818906b9008e00f862f0046000201fc01f001a18bc01f8183093a) (ReplayFast.packedGroup 5 0x5846d840158012001c000801d02ea00140158d8f0a16351a007c01d000200240ba8007000a00ac6e4868f0d6236dc6c740098902001c00290cd008a002407685c5002e07dc00a800f050a00640968a7f004a29e200cc99b004a266200ac007000a43340228481001217140958019000e03b4002801513620a1401289a08033001c002812d024200541428019012e279c01289da8033259c0128944802f001c00480ed0902006400d812d0242005a00dc9af120a049404b89888033120417480090b8a19dc00380ed000a4334022800f00460a1409689a3004a26da004c007000a433402282e9090241c405e80a90012006400f80210cea05c4018805d00f6014c134816b08ba015c21d80270036049c09589ae804f04e417582ef03fa07dc09580011502291453d88710a4e01fc53c4021800e006400f8009000a433402284810cb60082011cacf14fa00940f78a8510e2299a010c02110e2008c0958a7d03de299a011c1fd03ee04ac5224021804607dc0108025025629fa011c023004a04ac54240258002162409c807a804704ac5674021825629e200fc1df000900660038005219a01142408019001f001c00290cd008a1204095800e803710240b74009800e001486680450012077c240801982560052002c0a50009005608e801503fe005e4b2809713c900564e080971235002624082e90ce64334068804500120b94018815f024a003e00781ff03ee2812007ca7d03e62892004d0cd01a20114240800903de07f40958a7c8013005405480bd05d21204838818b01a219dc2e08673000e002402e807b00a605ac01d845d004e1424058862108b616041b6801d000e01ec22e802b0396370c070800f210233e2007c07b05d2053c15f80e48013005424082e90cee17043399071000e02f40048e950c4205e42c081350215002600a848105d219dc2e0867320e2001c05e8009021e0bd41f880d9039604147204009815202f4174848120e2062c00380ad219a0344022811f0126002433b8017001e037c0b74017800e02540134015815202f4174848120e2062c86680d1008a19dc0b8848b0036005413487f1098e062478080170032002200dc2e9090219dc2e0867320e2001c05e8e950c42116c2c084890395006600380430076039a00ac01505d2120483880bd04de02a40c590cd01a2011433b8171023e024c24585c10ce6001c02b845d0312005c0048043021e006c17a8f090e9612f42c0401783de07f4503401585d2120433b83f1021d001e00e8007005632da003c007001a00b409380b302ed004e2408102800f02940038481025d002e052809a800f000400e8cce8007)) (q (ReplayFast.packedGroup 4 0x6a47ab859d00121a44347848f0aa21ae4343802d0042018c0c184fb1e02071c020803d06360414017801d0076063a003c0fb000600a4007800102c206d40bd833f034a123c7c28024800700a40078001219a007c07d813d02b200ac34286a30046001c2ff80191e0200e46a44001800600041a58e7d002a00040d4801b00220d4c1a58013001e1674004848f09be0b3c1f68f3914aa00dc01881bd1031006e00d800f000222341a580fb004e21540c184fb0d221a3c35c8687035200842fd81c7008200fc426401b8e620002009c013006603ec1a5803501f2223400d403582520d4c48c80cd006900ce038801302f643f4019403f8152013a002c005026500f605481b0803b00742324039803a02da000c00102e900de0028a8a806b00144a4402b803a00ac6c64033800200ac6c3402f803a3302016c01d1b35009e0008da6804b00746bc4023805600746b64021800a080200fc01d005635fa00dc001003a367200cc02b003a34da00bc01d1a75005600e80011a8d003e007801d000243346d7400f803a00f46cc4009800a065a003c1bd2151001600e8001000e0ba40048199001e00540028055008e004487183db010636bc00e80bd0152005c302808c802f09040e78b4a800b00740008007000a00a400780090056363c6d78d9d036a) (ReplayFast.packedGroup 0 0x5800d000a000c014800f0002043c1a190cd008a03ec73e8007002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25769 : (runProg 6 (evenMask 217) (s25769,get4 s25769 0) p25769).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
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
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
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
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h14 h16 h21 h38 h52 h70 h80 h85 h102 h104 h108 h120
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u13 := (R u16 (R u14 (R u6 Z673 6) 14) 16)
  have u10 := (R u16 (R u14 (R u6 Z682 6) 14) 16)
  have u30 := (R u16 (R u14 (R u6 Z685 6) 14) 16)
  have u46 := (R u16 (R u14 (R u6 Z686 6) 14) 16)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s25769 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4390,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1222 u8 8),Z5325,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2265 108),Z6845,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3200⟩,⟨⟨Z192,Z4578,Z192,Z192⟩,⟨(R u27 Z1404 27),Z5571,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 (R u104 Z2478 104) 108),(R (R Z7178 u10 10) u13 13),(R u108 (R u104 Z2478 104) 108),(R u108 (R u104 Z2478 104) 108)⟩,Z3341⟩,⟨⟨Z724,Z4732,Z724,Z724⟩,⟨(R Z1653 u80 80),Z5990,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u101 Z2738 101),(R (R Z7352 u13 13) u30 30),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3799⟩,⟨⟨Z1001,(R Z4902 u8 8),Z1001,Z1001⟩,⟨(R u37 Z1973 37),Z6566,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2945 121),Z7736,(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z4098⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4446,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1251 u120 120),(R Z5393 u120 120),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u101 Z2313 101),(R (R Z7037 u10 10) u13 13),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3240⟩,⟨⟨Z350,Z4626,Z350,Z350⟩,⟨(R Z1495 u85 85),(R Z5748 u120 120),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2577,(R Z7233 u10 10),Z2577,Z2577⟩,Z3433⟩,⟨⟨(R u16 Z783 16),(R (R Z4795 u8 8) u120 120),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1737 u38 38),(R Z6146 u46 46),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2804 u102 102),(R Z7395 u13 13),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3860⟩,⟨⟨(R u21 Z1044 21),Z4984,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R u104 (R Z2061 u102 102) 104) u120 120),(R Z6672 u46 46),(R (R u104 (R Z2061 u102 102) 104) u120 120),(R (R u104 (R Z2061 u102 102) 104) u120 120)⟩,⟨(R u121 Z2978 121),Z7789,(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z4222⟩⟩,⟨⟨⟨Z88,Z4506,Z88,Z88⟩,⟨Z1350,Z5417,Z1350,Z1350⟩,⟨Z2392,Z7085,Z2392,Z2392⟩,Z3273⟩,⟨⟨(R Z508 u78 78),Z4664,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1551 u78 78),(R Z5785 u120 120),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R Z2641 u116 116),(R (R Z7259 u10 10) u46 46),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3569⟩,⟨⟨Z905,(R (R Z4822 u8 8) u120 120),Z905,Z905⟩,⟨Z1817,(R Z6222 u10 10),Z1817,Z1817⟩,⟨(R Z2855 u120 120),(R Z7552 u46 46),(R Z2855 u120 120),(R Z2855 u120 120)⟩,(R Z3976 u8 8)⟩,⟨⟨(R (R Z1144 u70 70) u85 85),Z5201,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u108 Z2154 108),(R Z6754 u10 10),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u108 Z3090 108),Z4276⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4542,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u91 Z1385 91),Z5482,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2430,Z7135,Z2430,Z2430⟩,Z3296⟩,⟨⟨(R u16 Z570 16),(R Z4696 u120 120),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u91 Z1596 91),(R Z5858 u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2659 52),(R Z7317 u13 13),(R u52 Z2659 52),(R u52 Z2659 52)⟩,Z3644⟩,⟨⟨Z933,(R Z4876 u8 8),Z933,Z933⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z6380 u46 46),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u57 Z2929 57),(R Z7675 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4038 u8 8)⟩,⟨⟨(R Z1195 u85 85),(R Z5264 u120 120),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2205 108),Z6797,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3155,Z4312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4408 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1228,Z5363,Z1228,Z1228⟩,⟨(R u108 Z2269 108),Z6851,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3204⟩,⟨⟨(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),Z4586,(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38)⟩,⟨(R u91 Z1424 91),(R Z5713 u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u121 Z2525 121),(R (R Z7185 u10 10) u13 13),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3359⟩,⟨⟨Z765,(R Z4773 u8 8),Z765,Z765⟩,⟨(R Z1657 u80 80),Z6010,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2766,(R Z7359 u13 13),Z2766,Z2766⟩,Z3816⟩,⟨⟨(R u52 Z1008 52),(R Z4933 u120 120),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u104 (R u101 Z1987 101) 104),Z6582,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u57 Z2950 57),(R Z7754 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R Z4106 u120 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4462,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5401,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2322 101),(R Z7043 u10 10),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3260⟩,⟨⟨(R u104 Z398 104),(R Z4634 u120 120),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1527,Z5752,Z1527,Z1527⟩,⟨Z2587,(R (R Z7238 u10 10) u30 30),Z2587,Z2587⟩,Z3517⟩,⟨⟨(R u16 (R u14 Z790 14) 16),(R Z4801 u8 8),(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨Z1762,Z6162,Z1762,Z1762⟩,⟨Z2813,Z7507,Z2813,Z2813⟩,Z3873⟩,⟨⟨(R u21 (R u6 Z1098 6) 21),Z5010,(R u21 (R u6 Z1098 6) 21),(R u21 (R u6 Z1098 6) 21)⟩,⟨(R u121 Z2100 121),Z6736,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2982 121),(R Z7834 u46 46),(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z4230⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4518,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1354,(R Z5439 u120 120),Z1354,Z1354⟩,⟨Z2401,Z7108,Z2401,Z2401⟩,Z3277⟩,⟨⟨(R u27 Z518 27),Z4672,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1560 27),(R Z5839 u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2646,(R (R Z7278 u10 10) u46 46),Z2646,Z2646⟩,Z3578⟩,⟨⟨Z911,(R Z4849 u8 8),Z911,Z911⟩,⟨(R u52 Z1828 52),(R Z6246 u13 13),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2860 52),Z7558,(R u52 Z2860 52),(R u52 Z2860 52)⟩,(R Z3992 u8 8)⟩,⟨⟨(R u21 Z1151 21),Z5209,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u108 Z2159 108),(R Z6761 u10 10),(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u57 Z3106 57),Z4288⟩⟩,⟨⟨⟨Z172,Z4550,Z172,Z172⟩,⟨(R u91 Z1390 91),Z5493,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2434,Z7142,Z2434,Z2434⟩,Z3303⟩,⟨⟨Z605,Z4708,Z605,Z605⟩,⟨Z1606,(R Z5869 u120 120),Z1606,Z1606⟩,⟨(R u52 Z2663 52),(R Z7333 u13 13),(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3661⟩,⟨⟨(R u27 Z945 27),(R Z4887 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1897 101),(R Z6470 u46 46),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u121 Z2933 121),Z7685,(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4048 u8 8)⟩,⟨⟨Z1199,(R Z5303 u120 120),Z1199,Z1199⟩,⟨(R u108 Z2253 108),Z6805,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R (R Z3182 u30 30) u46 46),Z4344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4418,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1233,Z5371,Z1233,Z1233⟩,⟨(R u108 Z2273 108),(R Z6869 u46 46),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3208⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4596,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1428 91),(R Z5728 u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u52 Z2544 52),(R Z7205 u10 10),(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3378⟩,⟨⟨(R Z772 u80 80),(R Z4781 u8 8),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6026,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2777 u38 38),(R Z7365 u13 13),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3822⟩,⟨⟨Z1027,Z4953,Z1027,Z1027⟩,⟨(R u101 Z1997 101),Z6598,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2954 57),Z7761,(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z4116⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4474,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5405,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2376 u102 102),(R Z7051 u10 10),(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3265⟩,⟨⟨(R u65 Z441 65),Z4646,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1535,Z5774,Z1535,Z1535⟩,⟨(R Z2591 u116 116),(R (R Z7246 u10 10) u30 30),(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3539⟩,⟨⟨(R u65 Z859 65),(R Z4805 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1787,(R (R Z6172 u10 10) u13 13),Z1787,Z1787⟩,⟨Z2829,(R (R Z7516 u30 30) u46 46),Z2829,Z2829⟩,Z3878⟩,⟨⟨(R u6 Z1107 6),Z5039,(R u6 Z1107 6),(R u6 Z1107 6)⟩,⟨(R (R Z2138 u44 44) u46 46),Z6743,(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7842 u46 46),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,Z4246⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4526,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u27 Z1377 27),Z5461,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2411,Z7116,Z2411,Z2411⟩,Z3281⟩,⟨⟨(R u91 Z544 91),(R Z4680 u120 120),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1571 27),(R Z5848 u120 120),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u52 Z2651 52),(R Z7284 u10 10),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3614⟩,⟨⟨Z922,(R Z4856 u8 8),Z922,Z922⟩,⟨Z1848,(R (R Z6270 u13 13) u46 46),Z1848,Z1848⟩,⟨(R u52 Z2866 52),(R Z7646 u46 46),(R u52 Z2866 52),(R u52 Z2866 52)⟩,(R Z4016 u8 8)⟩,⟨⟨Z1173,Z5215,Z1173,Z1173⟩,⟨Z2168,(R (R Z6768 u13 13) u30 30),Z2168,Z2168⟩,(R u121 Z3136 121),Z4296⟩⟩,⟨⟨⟨Z182,Z4562,Z182,Z182⟩,⟨Z1394,(R Z5503 u120 120),Z1394,Z1394⟩,⟨(R u104 Z2463 104),(R Z7160 u46 46),(R u104 Z2463 104),(R u104 Z2463 104)⟩,(R Z3312 u120 120)⟩,⟨⟨(R Z612 u80 80),(R Z4716 u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u16 Z1626 16),Z5960,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u52 Z2667 52),(R Z7340 u13 13),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3713⟩,⟨⟨(R u91 Z971 91),(R Z4891 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1902 101),(R Z6496 u30 30),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2937 121),(R Z7695 u30 30),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z4062⟩,⟨⟨Z1205,Z5313,Z1205,Z1205⟩,⟨(R u108 Z2257 108),Z6827,(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3188,(R Z4354 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4430,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1241,(R Z5378 u120 120),Z1241,Z1241⟩,⟨(R u101 Z2304 101),Z6877,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3233⟩,⟨⟨Z335,Z4616,Z335,Z335⟩,⟨(R (R Z1470 u13 13) u30 30),Z5737,(R (R Z1470 u13 13) u30 30),(R (R Z1470 u13 13) u30 30)⟩,⟨(R u52 Z2557 52),(R (R Z7227 u10 10) u30 30),(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3385⟩,⟨⟨Z776,(R Z4789 u8 8),Z776,Z776⟩,⟨Z1712,(R Z6106 u13 13),Z1712,Z1712⟩,⟨Z2797,(R (R Z7385 u13 13) u46 46),Z2797,Z2797⟩,Z3833⟩,⟨⟨(R Z1038 u116 116),Z4966,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u104 Z2055 104),(R Z6664 u46 46),(R u104 Z2055 104),(R u104 Z2055 104)⟩,⟨(R u121 Z2974 121),(R Z7784 u46 46),(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z4192⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4490,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1330 u10 10) u30 30),(R Z5413 u120 120),(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,⟨(R (R Z2381 u78 78) u102 102),(R (R Z7062 u13 13) u46 46),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,Z3269⟩,⟨⟨Z499,Z4656,Z499,Z499⟩,⟨Z1544,(R Z5779 u120 120),Z1544,Z1544⟩,⟨(R u52 Z2600 52),(R Z7252 u10 10),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3550⟩,⟨⟨Z883,(R Z4810 u8 8),Z883,Z883⟩,⟨Z1812,(R Z6196 u10 10),Z1812,Z1812⟩,⟨Z2850,Z7528,Z2850,Z2850⟩,Z3882⟩,⟨⟨Z1134,(R Z5052 u120 120),Z1134,Z1134⟩,⟨(R u108 Z2145 108),(R (R Z6748 u10 10) u13 13),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 (R u91 Z3040 91) 121),Z4256⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4536,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1381 91),Z5470,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2420,(R Z7126 u30 30),Z2420,Z2420⟩,Z3289⟩,⟨⟨(R u91 Z557 91),Z4688,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1586 91),Z5852,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2655 52),(R Z7291 u10 10),(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3635⟩,⟨⟨Z929,(R Z4863 u8 8),Z929,Z929⟩,⟨(R u108 (R u104 Z1855 104) 108),(R Z6290 u13 13),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨Z2874,Z7651,Z2874,Z2874⟩,(R Z4028 u8 8)⟩,⟨⟨Z1183,(R Z5231 u120 120),Z1183,Z1183⟩,⟨(R u108 Z2197 108),(R Z6774 u13 13),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 Z3143 121),Z4304⟩⟩,⟨⟨⟨Z187,Z4570,Z187,Z187⟩,⟨(R u27 Z1398 27),Z5514,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u104 Z2469 104),Z7171,(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3322⟩,⟨⟨(R Z666 u78 78),Z4724,(R Z666 u78 78),(R Z666 u78 78)⟩,⟨Z1641,(R Z5966 u13 13),Z1641,Z1641⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R (R Z7347 u13 13) u30 30) u46 46),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3750⟩,⟨⟨(R u91 Z982 91),(R (R Z4898 u8 8) u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1969 37),(R Z6546 u46 46),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2941 121),(R (R Z7721 u30 30) u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z4082⟩,⟨⟨Z1212,Z5320,Z1212,Z1212⟩,⟨(R u108 Z2261 108),(R Z6837 u30 30),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3195,Z4362⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4398,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1224 u8 8),Z5326,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u108 Z2266 108),Z6846,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3201⟩,⟨⟨Z193,Z4580,Z193,Z193⟩,⟨(R u91 Z1421 91),Z5616,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u57 Z2490 57),(R (R Z7179 u10 10) u13 13),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3351⟩,⟨⟨(R u16 Z733 16),(R Z4740 u8 8),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1654,Z5994,Z1654,Z1654⟩,⟨(R u101 Z2740 101),(R Z7353 u13 13),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3810⟩,⟨⟨(R u52 Z1002 52),(R Z4903 u8 8),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u37 Z1974 37),Z6568,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2946,Z7738,Z2946,Z2946⟩,Z4100⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4450,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1252 u120 120),Z5398,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u101 Z2316 101),(R Z7039 u10 10),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3245⟩,⟨⟨Z352,Z4628,Z352,Z352⟩,⟨Z1496,(R Z5749 u120 120),Z1496,Z1496⟩,⟨Z2584,(R Z7235 u10 10),Z2584,Z2584⟩,Z3489⟩,⟨⟨(R u16 Z784 16),(R Z4796 u8 8),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R Z1759 u102 102),(R Z6148 u46 46),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R (R Z2805 u102 102) u120 120),(R Z7396 u13 13),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,Z3861⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R Z4987 u120 120),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R (R u104 (R Z2063 u102 102) 104) u120 120),Z6712,(R (R u104 (R Z2063 u102 102) 104) u120 120),(R (R u104 (R Z2063 u102 102) 104) u120 120)⟩,⟨(R u121 Z2979 121),Z7794,(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z4224⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4510,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1351,Z5420,Z1351,Z1351⟩,⟨Z2394,(R Z7089 u46 46),Z2394,Z2394⟩,Z3274⟩,⟨⟨Z509,Z4666,Z509,Z509⟩,⟨(R Z1552 u78 78),Z5786,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R Z2642 u116 116),(R Z7260 u10 10),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3570⟩,⟨⟨Z906,(R Z4823 u8 8),Z906,Z906⟩,⟨Z1818,(R Z6224 u10 10),Z1818,Z1818⟩,⟨(R Z2856 u120 120),(R Z7554 u46 46),(R Z2856 u120 120),(R Z2856 u120 120)⟩,(R Z3982 u8 8)⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z5203,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u108 Z2155 108),(R Z6755 u10 10),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u108 Z3094 108),Z4282⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4544,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u91 Z1387 91),Z5487,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2431,Z7136,Z2431,Z2431⟩,Z3297⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4698,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u91 Z1597 91),(R Z5863 u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2660 52),(R Z7318 u13 13),(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3645⟩,⟨⟨Z934,(R Z4882 u8 8),Z934,Z934⟩,⟨(R u101 Z1894 101),Z6389,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2930 121),(R Z7676 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4040 u8 8)⟩,⟨⟨(R Z1196 u85 85),Z5276,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2222,(R Z6800 u46 46),Z2222,Z2222⟩,Z3158,Z4328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4412,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1229,Z5366,Z1229,Z1229⟩,⟨(R u108 Z2270 108),Z6853,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3205⟩,⟨⟨Z300,Z4588,Z300,Z300⟩,⟨(R u91 Z1425 91),Z5714,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u121 Z2529 121),(R (R Z7186 u10 10) u13 13),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3372⟩,⟨⟨Z768,(R Z4776 u8 8),Z768,Z768⟩,⟨(R Z1658 u80 80),Z6018,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2768,(R Z7360 u13 13),Z2768,Z2768⟩,Z3817⟩,⟨⟨Z1016,Z4947,Z1016,Z1016⟩,⟨(R u104 (R u101 Z1988 101) 104),Z6590,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u57 Z2951 57),(R Z7756 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4108 u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4464,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5402,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2325,(R Z7044 u10 10),Z2325,Z2325⟩,Z3262⟩,⟨⟨(R (R Z400 u70 70) u80 80),(R Z4636 u120 120),(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨Z1528,Z5760,Z1528,Z1528⟩,⟨(R Z2588 u116 116),(R (R (R Z7242 u10 10) u30 30) u46 46),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3519⟩,⟨⟨(R u16 (R u14 Z793 14) 16),(R Z4802 u8 8),(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R Z1763 u102 102),Z6164,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2815,Z7509,Z2815,Z2815⟩,Z3874⟩,⟨⟨(R u21 Z1099 21),Z5011,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u121 Z2106 121),(R Z6737 u30 30),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2998,(R Z7835 u46 46),Z2998,Z2998⟩,(R Z4238 u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4520,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1355,Z5445,Z1355,Z1355⟩,⟨Z2406,Z7109,Z2406,Z2406⟩,Z3278⟩,⟨⟨(R u27 Z522 27),Z4674,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1564 27),(R Z5843 u120 120),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u52 Z2648 52),(R (R Z7280 u10 10) u46 46),(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3589⟩,⟨⟨Z914,(R Z4852 u8 8),Z914,Z914⟩,⟨(R u52 Z1834 52),(R (R Z6250 u13 13) u30 30),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2861,Z7564,Z2861,Z2861⟩,(R Z4002 u8 8)⟩,⟨⟨(R u21 Z1152 21),Z5210,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2160,(R Z6762 u10 10),Z2160,Z2160⟩,(R u57 Z3112 57),Z4290⟩⟩,⟨⟨⟨Z175,Z4552,Z175,Z175⟩,⟨(R u91 Z1391 91),Z5494,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2435,Z7143,Z2435,Z2435⟩,Z3306⟩,⟨⟨(R u108 Z606 108),(R Z4710 u120 120),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u16 Z1614 16),(R Z5870 u120 120),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u52 Z2664 52),(R Z7334 u13 13),(R u52 Z2664 52),(R u52 Z2664 52)⟩,Z3707⟩,⟨⟨(R u91 Z964 91),(R Z4888 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1898 101),(R Z6472 u46 46),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2934 121),(R Z7688 u30 30),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4054⟩,⟨⟨(R Z1200 u85 85),Z5304,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2254 108),Z6819,(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R (R Z3183 u30 30) u46 46),Z4346⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4420,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1235,Z5372,Z1235,Z1235⟩,⟨(R u108 Z2274 108),(R Z6871 u46 46),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3210⟩,⟨⟨Z331,Z4598,Z331,Z331⟩,⟨(R u91 Z1429 91),(R Z5734 u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2548,(R (R Z7209 u10 10) u46 46),Z2548,Z2548⟩,Z3380⟩,⟨⟨(R Z773 u80 80),(R Z4783 u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6028,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2779 u38 38),(R Z7368 u13 13),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3823⟩,⟨⟨Z1029,Z4954,Z1029,Z1029⟩,⟨(R u101 Z1998 101),Z6600,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2955 57),Z7766,(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z4118⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4482,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1307,(R Z5408 u120 120),Z1307,Z1307⟩,⟨(R (R Z2377 u78 78) u102 102),(R Z7056 u13 13),(R (R Z2377 u78 78) u102 102),(R (R Z2377 u78 78) u102 102)⟩,Z3266⟩,⟨⟨(R u65 Z450 65),Z4648,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1537,(R Z5775 u120 120),Z1537,Z1537⟩,⟨Z2592,(R (R Z7247 u10 10) u30 30),Z2592,Z2592⟩,Z3545⟩,⟨⟨(R u65 Z866 65),(R Z4806 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1788,(R Z6188 u10 10),Z1788,Z1788⟩,⟨Z2830,(R Z7519 u30 30),Z2830,Z2830⟩,Z3879⟩,⟨⟨(R u6 Z1111 6),(R Z5047 u120 120),(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨(R (R (R Z2140 u10 10) u44 44) u46 46),Z6745,(R (R (R Z2140 u10 10) u44 44) u46 46),(R (R (R Z2140 u10 10) u44 44) u46 46)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7846,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4528,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z1378 91),Z5463,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2414,(R Z7118 u30 30),Z2414,Z2414⟩,Z3282⟩,⟨⟨(R u91 Z548 91),Z4682,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1580 91),(R Z5849 u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2652 52),(R Z7285 u10 10),(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3616⟩,⟨⟨Z923,(R Z4857 u8 8),Z923,Z923⟩,⟨(R u108 (R u104 Z1849 104) 108),(R Z6274 u13 13),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨Z2868,Z7647,Z2868,Z2868⟩,(R Z4020 u8 8)⟩,⟨⟨Z1180,Z5216,Z1180,Z1180⟩,⟨Z2170,(R Z6769 u13 13),Z2170,Z2170⟩,(R u121 Z3137 121),(R Z4298 u120 120)⟩⟩,⟨⟨⟨Z184,Z4564,Z184,Z184⟩,⟨(R u27 Z1395 27),(R Z5504 u120 120),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2464,(R Z7161 u46 46),Z2464,Z2464⟩,(R Z3314 u120 120)⟩,⟨⟨Z656,(R Z4718 u120 120),Z656,Z656⟩,⟨(R Z1628 u30 30),(R Z5962 u10 10),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u52 Z2669 52),(R Z7341 u13 13),(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3716⟩,⟨⟨(R u91 Z977 91),(R (R Z4894 u8 8) u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1903 101),(R (R Z6510 u30 30) u46 46),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2938 121),(R (R Z7699 u30 30) u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z4070⟩,⟨⟨Z1206,Z5314,Z1206,Z1206⟩,⟨(R u108 Z2258 108),(R Z6830 u30 30),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3192,(R Z4356 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4438,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1244,Z5379,Z1244,Z1244⟩,⟨(R u101 Z2307 101),Z6881,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3234⟩,⟨⟨Z347,Z4620,Z347,Z347⟩,⟨Z1476,(R Z5739 u120 120),Z1476,Z1476⟩,⟨Z2560,(R Z7228 u10 10),Z2560,Z2560⟩,Z3386⟩,⟨⟨(R u16 (R u14 Z778 14) 16),(R Z4792 u8 8),(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨Z1726,Z6114,Z1726,Z1726⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z7386 u13 13) u46 46),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3835⟩,⟨⟨(R Z1039 u116 116),Z4976,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R (R u104 (R Z2058 u102 102) 104) u120 120),(R Z6666 u46 46),(R (R u104 (R Z2058 u102 102) 104) u120 120),(R (R u104 (R Z2058 u102 102) 104) u120 120)⟩,⟨(R u121 Z2975 121),(R Z7785 u46 46),(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z4210⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4498 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1331 u10 10),(R Z5414 u120 120),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2382,(R Z7065 u13 13),Z2382,Z2382⟩,Z3270⟩,⟨⟨Z501,(R Z4658 u120 120),Z501,Z501⟩,⟨(R Z1547 u78 78),Z5780,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2632,(R Z7254 u10 10),Z2632,Z2632⟩,Z3563⟩,⟨⟨Z894,(R Z4811 u8 8),Z894,Z894⟩,⟨Z1813,(R Z6198 u10 10),Z1813,Z1813⟩,⟨Z2852,(R Z7533 u46 46),Z2852,Z2852⟩,Z3883⟩,⟨⟨Z1136,(R Z5053 u120 120),Z1136,Z1136⟩,⟨(R u108 Z2147 108),(R Z6750 u10 10),(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u121 (R u91 Z3041 91) 121),Z4270⟩⟩,⟨⟨⟨Z139,(R Z4538 u120 120),Z139,Z139⟩,⟨(R u91 Z1382 91),Z5472,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2424,Z7128,Z2424,Z2424⟩,Z3291⟩,⟨⟨(R u91 Z558 91),Z4690,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1590 91),(R Z5853 u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2656 52),(R Z7292 u10 10),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3639⟩,⟨⟨Z930,(R (R Z4864 u8 8) u120 120),Z930,Z930⟩,⟨(R u104 Z1857 104),(R Z6292 u13 13),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u52 Z2877 52),(R Z7654 u46 46),(R u52 Z2877 52),(R u52 Z2877 52)⟩,(R Z4032 u8 8)⟩,⟨⟨Z1184,Z5240,Z1184,Z1184⟩,⟨(R u108 Z2198 108),(R Z6776 u13 13),(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u121 Z3144 121),Z4306⟩⟩,⟨⟨⟨Z189,Z4572,Z189,Z189⟩,⟨(R u27 Z1399 27),Z5567,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 (R u104 Z2472 104) 108),(R (R Z7174 u10 10) u13 13),(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩,Z3326⟩,⟨⟨(R Z668 u78 78),Z4726,(R Z668 u78 78),(R Z668 u78 78)⟩,⟨Z1643,(R Z5968 u13 13),Z1643,Z1643⟩,⟨(R u101 Z2729 101),(R (R Z7348 u13 13) u30 30),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3754⟩,⟨⟨Z985,(R (R Z4899 u8 8) u120 120),Z985,Z985⟩,⟨(R u37 Z1970 37),Z6558,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2942 121),(R (R Z7722 u30 30) u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z4086⟩,⟨⟨Z1214,Z5321,Z1214,Z1214⟩,⟨(R u108 Z2262 108),Z6839,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3197,Z4364⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4404,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1225 u8 8),Z5333,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u108 Z2267 108),Z6847,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3202⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4582,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1422 91),(R Z5634 u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u121 Z2516 121),(R (R (R Z7182 u10 10) u13 13) u46 46),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3352⟩,⟨⟨Z761,(R (R Z4747 u8 8) u120 120),Z761,Z761⟩,⟨(R Z1655 u80 80),Z5996,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2753,(R (R Z7356 u13 13) u46 46),Z2753,Z2753⟩,Z3811⟩,⟨⟨(R u52 Z1005 52),Z4926,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u104 (R u101 Z1985 101) 104),(R Z6578 u46 46),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u57 Z2947 57),Z7739,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4102⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4454 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1253 u120 120),(R Z5399 u120 120),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u101 Z2317 101),(R Z7041 u10 10),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3258⟩,⟨⟨(R u104 Z386 104),Z4630,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1498 u85 85),Z5750,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2585,(R Z7236 u10 10),Z2585,Z2585⟩,Z3491⟩,⟨⟨(R u16 Z787 16),(R Z4797 u8 8),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1760 u102 102),Z6150,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2806,Z7503,Z2806,Z2806⟩,Z3866⟩,⟨⟨Z1095,Z5005,Z1095,Z1095⟩,⟨(R u57 Z2067 57),(R Z6731 u10 10),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2980 121),Z7795,(R u121 Z2980 121),(R u121 Z2980 121)⟩,Z4226⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4514,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1352,Z5424,Z1352,Z1352⟩,⟨Z2398,Z7092,Z2398,Z2398⟩,Z3275⟩,⟨⟨(R Z510 u78 78),Z4668,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u27 Z1554 27),Z5787,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2644 u116 116),(R Z7262 u10 10),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3572⟩,⟨⟨Z908,(R Z4831 u8 8),Z908,Z908⟩,⟨(R u52 Z1821 52),(R Z6226 u10 10),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R Z2857 u120 120),(R Z7555 u46 46),(R Z2857 u120 120),(R Z2857 u120 120)⟩,(R Z3984 u8 8)⟩,⟨⟨(R (R Z1146 u70 70) u85 85),(R Z5204 u120 120),(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u108 Z2156 108),(R (R Z6758 u10 10) u46 46),(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u108 Z3097 108),Z4284⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4546,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u91 Z1388 91),Z5488,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2432,(R Z7139 u46 46),Z2432,Z2432⟩,Z3300⟩,⟨⟨(R u108 Z595 108),Z4700,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1598 91),(R Z5864 u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2661 52),(R Z7319 u13 13),(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3649⟩,⟨⟨Z935,(R (R Z4885 u8 8) u120 120),Z935,Z935⟩,⟨(R u101 Z1895 101),Z6454,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2931 121),(R Z7677 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R Z4042 u8 8)⟩,⟨⟨(R Z1197 u85 85),(R Z5294 u120 120),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u108 Z2250 108),Z6803,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R Z3180 u30 30),Z4332⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4414,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1230,(R Z5369 u120 120),Z1230,Z1230⟩,⟨(R u108 Z2271 108),Z6854,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3206⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4590,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1426 91),Z5715,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2537,(R (R Z7187 u10 10) u13 13),Z2537,Z2537⟩,Z3373⟩,⟨⟨Z770,(R Z4777 u8 8),Z770,Z770⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6020,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2771,(R Z7361 u13 13),Z2771,Z2771⟩,Z3818⟩,⟨⟨Z1018,(R Z4948 u120 120),Z1018,Z1018⟩,⟨(R u101 Z1995 101),Z6594,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2952 57),(R Z7757 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z4110⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4468,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5403,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2361,(R (R Z7047 u10 10) u46 46),Z2361,Z2361⟩,Z3263⟩,⟨⟨(R u65 Z434 65),Z4642,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1530,Z5767,Z1530,Z1530⟩,⟨(R Z2589 u116 116),(R (R Z7243 u10 10) u30 30),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3524⟩,⟨⟨(R u16 Z796 16),(R Z4803 u8 8),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1765,Z6166,Z1765,Z1765⟩,⟨Z2824,Z7510,Z2824,Z2824⟩,Z3875⟩,⟨⟨(R u21 (R u6 Z1101 6) 21),Z5020,(R u21 (R u6 Z1101 6) 21),(R u21 (R u6 Z1101 6) 21)⟩,⟨Z2112,Z6739,Z2112,Z2112⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7840 u46 46),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,(R Z4240 u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4522,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1356,Z5448,Z1356,Z1356⟩,⟨Z2407,(R Z7112 u46 46),Z2407,Z2407⟩,Z3279⟩,⟨⟨(R u27 Z531 27),Z4676,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1566 27),Z5844,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u52 Z2649 52),(R (R Z7281 u10 10) u46 46),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3591⟩,⟨⟨Z918,(R Z4854 u8 8),Z918,Z918⟩,⟨(R u104 Z1845 104),(R Z6254 u13 13),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2863,(R (R Z7637 u30 30) u46 46),Z2863,Z2863⟩,(R Z4008 u8 8)⟩,⟨⟨Z1158,Z5213,Z1158,Z1158⟩,⟨Z2161,(R Z6765 u13 13),Z2161,Z2161⟩,(R u57 Z3118 57),Z4292⟩⟩,⟨⟨⟨Z176,Z4556,Z176,Z176⟩,⟨(R u91 Z1392 91),Z5496,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u16 Z2445 16),Z7144,(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3309⟩,⟨⟨(R u108 Z607 108),(R Z4712 u120 120),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u16 Z1616 16),(R Z5871 u120 120),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u52 Z2665 52),(R (R Z7337 u13 13) u46 46),(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3708⟩,⟨⟨(R u91 Z967 91),(R Z4889 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1899 101),Z6484,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2935 121),(R (R Z7691 u30 30) u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z4058⟩,⟨⟨Z1201,(R Z5307 u120 120),Z1201,Z1201⟩,⟨(R u108 Z2255 108),(R Z6823 u46 46),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R (R Z3184 u30 30) u46 46),Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4426,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1238,Z5376,Z1238,Z1238⟩,⟨(R u108 Z2275 108),(R Z6872 u46 46),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3211⟩,⟨⟨Z332,(R Z4608 u120 120),Z332,Z332⟩,⟨(R u91 Z1430 91),Z5735,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u52 Z2553 52),(R Z7212 u10 10),(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3382⟩,⟨⟨(R Z774 u80 80),(R Z4785 u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6102 u10 10),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2784,(R Z7369 u13 13),Z2784,Z2784⟩,Z3824⟩,⟨⟨Z1036,Z4957,Z1036,Z1036⟩,⟨(R u101 Z1999 101),(R Z6654 u46 46),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2956 57),Z7767,(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z4120⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4486,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1328 u10 10) u30 30),Z5409,(R (R Z1328 u10 10) u30 30),(R (R Z1328 u10 10) u30 30)⟩,⟨(R (R Z2379 u78 78) u102 102),(R (R Z7057 u13 13) u30 30),(R (R Z2379 u78 78) u102 102),(R (R Z2379 u78 78) u102 102)⟩,Z3267⟩,⟨⟨Z455,Z4650,Z455,Z455⟩,⟨Z1539,Z5776,Z1539,Z1539⟩,⟨(R Z2593 u116 116),(R Z7248 u10 10),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3546⟩,⟨⟨(R u65 Z872 65),(R Z4807 u8 8),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1789,(R (R Z6190 u10 10) u30 30),Z1789,Z1789⟩,⟨Z2843,(R Z7520 u30 30),Z2843,Z2843⟩,Z3880⟩,⟨⟨(R u6 Z1114 6),Z5048,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R (R (R Z2143 u10 10) u44 44) u46 46),Z6746,(R (R (R Z2143 u10 10) u44 44) u46 46),(R (R (R Z2143 u10 10) u44 44) u46 46)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7852,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,Z4250⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4530,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z1379 91),Z5467,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2416,(R (R Z7122 u30 30) u46 46),Z2416,Z2416⟩,Z3283⟩,⟨⟨(R u91 Z550 91),Z4684,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1584 91),Z5850,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2653 52),(R Z7286 u10 10),(R u52 Z2653 52),(R u52 Z2653 52)⟩,Z3632⟩,⟨⟨Z924,(R Z4858 u8 8),Z924,Z924⟩,⟨(R u104 Z1851 104),(R Z6282 u13 13),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u52 Z2870 52),Z7649,(R u52 Z2870 52),(R u52 Z2870 52)⟩,(R Z4022 u8 8)⟩,⟨⟨Z1181,Z5221,Z1181,Z1181⟩,⟨(R Z2193 u44 44),(R Z6770 u13 13),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z3138 121),(R Z4300 u120 120)⟩⟩,⟨⟨⟨Z185,Z4566,Z185,Z185⟩,⟨(R u27 Z1396 27),(R Z5505 u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 (R u104 Z2466 104) 108),(R Z7162 u46 46),(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,(R Z3315 u120 120)⟩,⟨⟨Z660,(R Z4720 u120 120),Z660,Z660⟩,⟨Z1634,(R Z5963 u10 10),Z1634,Z1634⟩,⟨(R u37 Z2703 37),(R Z7342 u13 13),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3718⟩,⟨⟨(R u91 Z979 91),(R Z4895 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R u101 Z1904 101) u102 102),Z6534,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R u121 Z2939 121),(R (R Z7718 u30 30) u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z4078⟩,⟨⟨Z1208,Z5315,Z1208,Z1208⟩,⟨(R u108 Z2259 108),(R (R Z6833 u30 30) u46 46),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3193,Z4358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4442,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1249 u120 120),Z5380,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u101 Z2310 101),Z6882,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3236⟩,⟨⟨Z348,Z4622,Z348,Z348⟩,⟨Z1483,(R Z5743 u120 120),Z1483,Z1483⟩,⟨Z2573,(R Z7229 u10 10),Z2573,Z2573⟩,Z3388⟩,⟨⟨(R u16 (R u14 Z780 14) 16),(R Z4793 u8 8),(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨(R Z1734 u38 38),Z6130,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2802 u102 102) u120 120),(R (R Z7387 u13 13) u46 46),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,Z3854⟩,⟨⟨(R Z1040 u116 116),Z4977,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u104 (R Z2059 u102 102) 104),(R Z6668 u46 46),(R u104 (R Z2059 u102 102) 104),(R u104 (R Z2059 u102 102) 104)⟩,⟨(R u121 Z2976 121),(R Z7786 u46 46),(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z4214⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4500 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1344,Z5415,Z1344,Z1344⟩,⟨Z2388,(R Z7066 u13 13),Z2388,Z2388⟩,Z3271⟩,⟨⟨(R Z506 u78 78),(R Z4660 u120 120),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1548,(R Z5783 u120 120),Z1548,Z1548⟩,⟨Z2633,(R Z7255 u10 10),Z2633,Z2633⟩,Z3564⟩,⟨⟨Z896,(R Z4812 u8 8),Z896,Z896⟩,⟨Z1814,(R (R Z6210 u10 10) u46 46),Z1814,Z1814⟩,⟨(R Z2853 u120 120),Z7536,(R Z2853 u120 120),(R Z2853 u120 120)⟩,Z3891⟩,⟨⟨Z1139,Z5194,Z1139,Z1139⟩,⟨Z2148,(R Z6752 u10 10),Z2148,Z2148⟩,Z3052,Z4272⟩⟩,⟨⟨⟨Z141,(R Z4539 u120 120),Z141,Z141⟩,⟨(R u91 Z1383 91),Z5475,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2427,(R Z7131 u46 46),Z2427,Z2427⟩,Z3293⟩,⟨⟨Z560,Z4692,Z560,Z560⟩,⟨(R u91 Z1591 91),Z5854,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2657 52),(R Z7308 u13 13),(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3641⟩,⟨⟨Z931,(R Z4865 u8 8),Z931,Z931⟩,⟨(R u108 Z1859 108),Z6362,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z2915 57),Z7657,(R u57 Z2915 57),(R u57 Z2915 57)⟩,(R (R Z4034 u8 8) u120 120)⟩,⟨⟨Z1193,Z5241,Z1193,Z1193⟩,⟨(R u108 Z2201 108),(R Z6777 u13 13),(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u121 Z3149 121),Z4308⟩⟩,⟨⟨⟨Z190,(R Z4574 u120 120),Z190,Z190⟩,⟨(R u27 Z1402 27),(R Z5568 u120 120),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2473 108),(R (R Z7176 u10 10) u13 13),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3331⟩,⟨⟨(R Z669 u78 78),Z4728,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1647,Z5974,Z1647,Z1647⟩,⟨(R u101 Z2732 101),(R (R Z7350 u13 13) u30 30),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3756⟩,⟨⟨Z989,(R (R Z4900 u8 8) u120 120),Z989,Z989⟩,⟨(R u37 Z1971 37),Z6562,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2943 121),(R Z7724 u30 30),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4090⟩,⟨⟨Z1216,(R Z5323 u120 120),Z1216,Z1216⟩,⟨(R u108 Z2263 108),(R Z6842 u46 46),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3198,Z4366⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4406 u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1227 u8 8),(R Z5336 u120 120),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u108 Z2268 108),(R Z6850 u46 46),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3203⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4584,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1423 91),Z5671,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u121 Z2519 121),(R (R Z7183 u10 10) u13 13),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3353⟩,⟨⟨Z764,(R Z4769 u8 8),Z764,Z764⟩,⟨(R Z1656 u80 80),(R Z6006 u46 46),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2764,(R Z7357 u13 13),Z2764,Z2764⟩,Z3813⟩,⟨⟨(R u52 Z1007 52),Z4930,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R u104 (R u101 Z1986 101) 104),(R Z6580 u46 46),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u57 Z2949 57),Z7740,(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z4104⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4456 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5400,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2320 101),(R (R Z7042 u10 10) u30 30),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3259⟩,⟨⟨(R u104 Z389 104),Z4632,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R Z1499 u85 85),Z5751,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2586,(R Z7237 u10 10),Z2586,Z2586⟩,Z3495⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(R Z4798 u8 8),(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R Z1761 u102 102),Z6158,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2811,(R Z7506 u46 46),Z2811,Z2811⟩,Z3868⟩,⟨⟨(R u21 Z1096 21),(R Z5008 u120 120),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u121 Z2096 121),(R Z6732 u13 13),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2981 121),Z7796,(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z4228⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4516,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1353,(R Z5427 u120 120),Z1353,Z1353⟩,⟨Z2399,Z7094,Z2399,Z2399⟩,Z3276⟩,⟨⟨(R Z511 u78 78),Z4670,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u27 Z1559 27),Z5788,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2645 u116 116),(R Z7263 u10 10),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3575⟩,⟨⟨Z909,(R Z4846 u8 8),Z909,Z909⟩,⟨Z1822,(R Z6228 u10 10),Z1822,Z1822⟩,⟨Z2858,(R Z7556 u46 46),Z2858,Z2858⟩,(R Z3988 u8 8)⟩,⟨⟨Z1148,Z5205,Z1148,Z1148⟩,⟨(R u108 Z2158 108),(R Z6759 u10 10),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R Z3100 u116 116),Z4286⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4548,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u91 Z1389 91),(R Z5490 u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2433,Z7140,Z2433,Z2433⟩,Z3302⟩,⟨⟨(R u108 Z600 108),Z4704,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1603,(R Z5865 u120 120),Z1603,Z1603⟩,⟨(R u52 Z2662 52),(R (R Z7332 u13 13) u30 30),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3651⟩,⟨⟨(R u27 Z941 27),(R Z4886 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1896 101),Z6456,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2932 121),Z7680,(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4044 u8 8)⟩,⟨⟨(R Z1198 u85 85),Z5295,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 Z2252 108),Z6804,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R (R Z3181 u30 30) u46 46),Z4342⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4416,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1232,Z5370,Z1232,Z1232⟩,⟨(R u108 Z2272 108),Z6855,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3207⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4594,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1427 91),Z5716,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2541,(R Z7203 u10 10),Z2541,Z2541⟩,Z3375⟩,⟨⟨(R Z771 u80 80),(R Z4779 u8 8),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6022,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2776 u38 38),(R (R Z7364 u13 13) u46 46),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3820⟩,⟨⟨Z1026,Z4949,Z1026,Z1026⟩,⟨(R u101 Z1996 101),Z6596,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2953 57),(R Z7758 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4114⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4470,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5404 u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2367,(R Z7050 u10 10),Z2367,Z2367⟩,Z3264⟩,⟨⟨(R u65 Z437 65),Z4644,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1533,Z5773,Z1533,Z1533⟩,⟨(R Z2590 u116 116),(R (R Z7245 u10 10) u30 30),(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3525⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4804 u8 8),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1773,(R (R Z6170 u10 10) u13 13),Z1773,Z1773⟩,⟨Z2827,(R Z7512 u30 30),Z2827,Z2827⟩,Z3876⟩,⟨⟨(R u21 (R u6 Z1105 6) 21),(R Z5038 u120 120),(R u21 (R u6 Z1105 6) 21),(R u21 (R u6 Z1105 6) 21)⟩,⟨Z2117,(R Z6742 u46 46),Z2117,Z2117⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7841 u46 46),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,Z4242⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4524,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1357,(R Z5460 u120 120),Z1357,Z1357⟩,⟨Z2408,Z7115,Z2408,Z2408⟩,Z3280⟩,⟨⟨(R u91 Z541 91),(R Z4678 u120 120),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1570 27),(R Z5847 u120 120),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u52 Z2650 52),(R (R Z7282 u10 10) u46 46),(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3613⟩,⟨⟨Z920,(R (R Z4855 u8 8) u120 120),Z920,Z920⟩,⟨(R u108 Z1846 108),(R Z6256 u13 13),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u52 Z2864 52),Z7643,(R u52 Z2864 52),(R u52 Z2864 52)⟩,(R Z4012 u8 8)⟩,⟨⟨(R u21 Z1164 21),Z5214,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2162,(R Z6767 u13 13),Z2162,Z2162⟩,(R u121 Z3132 121),Z4294⟩⟩,⟨⟨⟨Z178,Z4558,Z178,Z178⟩,⟨(R u91 Z1393 91),Z5497,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2462 108),(R Z7158 u46 46),(R u108 Z2462 108),(R u108 Z2462 108)⟩,(R Z3311 u120 120)⟩,⟨⟨(R u108 Z611 108),(R Z4714 u120 120),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u16 Z1623 16),Z5872,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u52 Z2666 52),(R Z7338 u13 13),(R u52 Z2666 52),(R u52 Z2666 52)⟩,Z3710⟩,⟨⟨(R u91 Z970 91),(R (R Z4890 u8 8) u120 120),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1901 101),(R Z6494 u30 30),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2936 121),(R Z7694 u30 30),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z4060⟩,⟨⟨Z1203,(R Z5309 u120 120),Z1203,Z1203⟩,⟨(R u108 Z2256 108),Z6826,(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3186,Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4428,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1239,Z5377,Z1239,Z1239⟩,⟨Z2276,(R Z6873 u46 46),Z2276,Z2276⟩,Z3219⟩,⟨⟨Z334,Z4612,Z334,Z334⟩,⟨Z1446,Z5736,Z1446,Z1446⟩,⟨(R u52 Z2554 52),(R Z7213 u10 10),(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3384⟩,⟨⟨(R Z775 u80 80),(R Z4788 u8 8),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6104 u10 10),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2788,(R (R Z7383 u13 13) u46 46),Z2788,Z2788⟩,Z3825⟩,⟨⟨(R Z1037 u116 116),Z4965,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z2000 101),(R Z6662 u46 46),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2973 121),Z7768,(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z4190⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4488,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1329 u30 30),(R Z5412 u120 120),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R (R Z2380 u78 78) u102 102),(R Z7058 u13 13),(R (R Z2380 u78 78) u102 102),(R (R Z2380 u78 78) u102 102)⟩,Z3268⟩,⟨⟨Z488,Z4652,Z488,Z488⟩,⟨Z1541,Z5778,Z1541,Z1541⟩,⟨Z2594,(R (R Z7251 u10 10) u46 46),Z2594,Z2594⟩,Z3547⟩,⟨⟨(R Z878 u85 85),(R (R Z4809 u8 8) u120 120),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1801,(R Z6194 u10 10),Z1801,Z1801⟩,⟨Z2847,(R Z7525 u46 46),Z2847,Z2847⟩,Z3881⟩,⟨⟨Z1132,(R Z5051 u120 120),Z1132,Z1132⟩,⟨(R u108 Z2144 108),Z6747,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 (R u91 Z3038 91) 121),Z4252⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4532,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1380 91),(R Z5469 u120 120),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2418,(R Z7125 u30 30),Z2418,Z2418⟩,Z3284⟩,⟨⟨(R u91 Z554 91),Z4686,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1585 91),Z5851,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u52 Z2654 52),(R Z7290 u10 10),(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3633⟩,⟨⟨Z927,(R Z4862 u8 8),Z927,Z927⟩,⟨(R u108 Z1853 108),(R Z6286 u13 13),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u52 Z2872 52),Z7650,(R u52 Z2872 52),(R u52 Z2872 52)⟩,(R Z4026 u8 8)⟩,⟨⟨Z1182,Z5224,Z1182,Z1182⟩,⟨(R Z2194 u44 44),(R (R Z6773 u13 13) u46 46),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u121 Z3142 121),Z4302⟩⟩,⟨⟨⟨Z186,Z4568,Z186,Z186⟩,⟨(R u27 Z1397 27),Z5507,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2467 108),Z7170,(R u108 Z2467 108),(R u108 Z2467 108)⟩,(R Z3316 u120 120)⟩,⟨⟨(R Z665 u78 78),Z4722,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1636,(R Z5964 u10 10),Z1636,Z1636⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7343 u13 13) u30 30),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3722⟩,⟨⟨(R u91 Z980 91),(R Z4897 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1958,Z6536,Z1958,Z1958⟩,⟨(R u121 Z2940 121),(R (R Z7720 u30 30) u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z4080⟩,⟨⟨Z1210,Z5316,Z1210,Z1210⟩,⟨(R u108 Z2260 108),(R Z6836 u30 30),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3194,Z4360⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4444,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1250 u120 120),Z5381,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u101 Z2311 101),Z6883,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3239⟩,⟨⟨Z349,Z4624,Z349,Z349⟩,⟨(R Z1494 u85 85),(R Z5747 u120 120),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2574,(R (R Z7232 u10 10) u46 46),Z2574,Z2574⟩,Z3432⟩,⟨⟨(R u16 (R u14 Z781 14) 16),(R Z4794 u8 8),(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨(R Z1735 u38 38),Z6134,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2803 u102 102) u120 120),(R Z7390 u13 13),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,Z3859⟩,⟨⟨(R Z1041 u116 116),Z4978,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R u104 (R Z2060 u102 102) 104) u120 120),(R Z6670 u46 46),(R (R u104 (R Z2060 u102 102) 104) u120 120),(R (R u104 (R Z2060 u102 102) 104) u120 120)⟩,⟨(R u121 Z2977 121),Z7788,(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z4218⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4504,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1345,Z5416,Z1345,Z1345⟩,⟨Z2389,(R Z7067 u13 13),Z2389,Z2389⟩,Z3272⟩,⟨⟨(R Z507 u78 78),Z4662,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1549 u78 78),(R Z5784 u120 120),(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨Z2639,(R Z7256 u10 10),Z2639,Z2639⟩,Z3566⟩,⟨⟨Z898,(R Z4815 u8 8),Z898,Z898⟩,⟨Z1815,(R (R Z6212 u10 10) u46 46),Z1815,Z1815⟩,⟨(R Z2854 u120 120),Z7537,(R Z2854 u120 120),(R Z2854 u120 120)⟩,(R Z3974 u8 8)⟩,⟨⟨(R (R Z1142 u70 70) u85 85),Z5197,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨Z2150,(R (R Z6753 u10 10) u30 30),Z2150,Z2150⟩,(R Z3075 u44 44),Z4274⟩⟩,⟨⟨⟨Z161,(R Z4540 u120 120),Z161,Z161⟩,⟨(R u91 Z1384 91),Z5481,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2429,Z7134,Z2429,Z2429⟩,Z3294⟩,⟨⟨Z565,(R Z4694 u120 120),Z565,Z565⟩,⟨(R u91 Z1592 91),(R Z5857 u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2658 52),(R (R Z7314 u13 13) u46 46),(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3642⟩,⟨⟨Z932,(R Z4867 u8 8),Z932,Z932⟩,⟨(R u108 (R u104 Z1862 104) 108),Z6366,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u57 Z2924 57),Z7658,(R u57 Z2924 57),(R u57 Z2924 57)⟩,(R (R Z4036 u8 8) u120 120)⟩,⟨⟨Z1194,Z5261,Z1194,Z1194⟩,⟨(R u108 Z2203 108),(R Z6778 u13 13),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u121 Z3150 121),Z4310⟩⟩,⟨⟨⟨Z191,(R Z4576 u120 120),Z191,Z191⟩,⟨(R u27 Z1403 27),Z5569,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u104 Z2475 104),(R (R (R Z7177 u10 10) u13 13) u30 30),(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3339⟩,⟨⟨Z670,Z4730,Z670,Z670⟩,⟨Z1650,Z5984,Z1650,Z1650⟩,⟨(R u101 Z2734 101),(R (R Z7351 u13 13) u30 30),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3763⟩,⟨⟨(R u52 Z999 52),(R Z4901 u8 8),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u37 Z1972 37),Z6564,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2944 121),(R Z7735 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z4094⟩,⟨⟨Z1219,Z5324,Z1219,Z1219⟩,⟨(R u108 Z2264 108),Z6843,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3199,Z4368⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25769 ok25769)
