import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s30737 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244381) (lf 57349) (lf 57349)) (node (lf 8412526040113556504708) (lf 9298167925027583557696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197744801) (lf 74774039199752) (lf 141300197744801) (lf 141300197744801)) (node (lf 7584194609) (lf 130849266434128) (lf 7584194609) (lf 7584194609))) (node (node (lf 900812294652502148) (lf 1080969471201927232) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 33538124849165) (lf 135800692178956) (lf 33538124849165) (lf 33538124849165)) (node (lf 14430134419) (lf 999907975236206604) (lf 14430134419) (lf 14430134419)) (lf 8523849851)) (node (node (lf 32437673631771) (lf 138554572243056) (lf 32437673631771) (lf 32437673631771)) (node (lf 7852171301) (lf 98417028759584) (lf 7852171301) (lf 7852171301)) (node (lf 53332690001951) (lf 8781370839695903424538) (lf 53332690001951) (lf 53332690001951)) (lf 141304359002353)) (node (node (lf 122608365609119) (lf 9150666010240467468316) (lf 122608365609119) (lf 122608365609119)) (node (lf 33539064438813) (lf 130853897093228) (lf 33539064438813) (lf 33539064438813)) (node (lf 61029808365607) (lf 8191246171619522560036) (lf 61029808365607) (lf 61029808365607)) (lf 3326241))) (node (node (node (lf 1335443) (lf 3309929) (lf 1335443) (lf 1335443)) (node (lf 2751782949) (lf 1117019164847833190) (lf 2751782949) (lf 2751782949)) (node (lf 680003) (lf 1071934784021839884) (lf 680003) (lf 680003)) (lf 2007267)) (node (node (lf 1204243) (lf 98966515908636) (lf 1204243) (lf 1204243)) (node (lf 3154436111) (lf 122052099334156) (lf 3154436111) (lf 3154436111)) (node (lf 122609976631495) (lf 130849266565132) (lf 122609976631495) (lf 122609976631495)) (lf 68727329366109)) (node (node (lf 102265185853586) (lf 1035937875659374616) (lf 102265185853586) (lf 102265185853586)) (node (lf 1564851) (lf 1071955128611618852) (lf 1564851) (lf 1564851)) (node (lf 139652943757470) (lf 1071941381092147226) (lf 139652943757470) (lf 139652943757470)) (lf 3162371)) (node (node (lf 53330676293661) (lf 9150620980841263448104) (lf 53330676293661) (lf 53330676293661)) (node (lf 103916399599773) (lf 5903597689503081414664) (lf 103916399599773) (lf 103916399599773)) (node (lf 7584129065) (lf 891809489417191472) (lf 7584129065) (lf 7584129065)) (lf 3244337))) (node (node (node (lf 4764803079) (lf 3506547) (lf 4764803079) (lf 4764803079)) (node (lf 101716705222793) (lf 9150666047623862812768) (lf 101716705222793) (lf 101716705222793)) (node (lf 1035945575462789254) (lf 87966299193356) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 8389566517)) (node (node (lf 2080579607) (lf 105564659515436) (lf 2080579607) (lf 2080579607)) (node (lf 1071961176731410574) (lf 806234502782550030) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8120967193) (lf 7305703364793423233038) (lf 8120967193) (lf 8120967193)) (lf 141304358985967)) (node (node (lf 51129505521677) (lf 6641602571436743295004) (lf 51129505521677) (lf 51129505521677)) (node (lf 8120705081) (lf 108863664291910) (lf 8120705081) (lf 8120705081)) (node (lf 53332555735073) (lf 846764696245076000) (lf 53332555735073) (lf 53332555735073)) (lf 3244301)) (node (node (lf 1008911880453079192) (lf 8265096202707324796972) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8523358271) (lf 8781343808202534502408) (lf 8523358271) (lf 8523358271)) (node (lf 13429734148749317144620) (lf 891816086486958140) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3375425))) (node (node (node (lf 22541666164743) (lf 3539327) (lf 22541666164743) (lf 22541666164743)) (node (lf 3288703013) (lf 806234502379896840) (lf 3288703013) (lf 3288703013)) (node (lf 5302181903) (lf 891809487940616204) (lf 5302181903) (lf 5302181903)) (lf 1040503)) (node (node (lf 1677910025) (lf 131953475846196) (lf 1677910025) (lf 1677910025)) (node (lf 1080969475564880044) (lf 1153019920428040206) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 104576584825608357357961242) (lf 999877188910710798) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 70927023743073)) (node (node (lf 52229017165839) (lf 9150449837458353291292) (lf 52229017165839) (lf 52229017165839)) (node (lf 94905178124558541550665754) (lf 135804584968272) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876069) (lf 1071944679627128864) (lf 1876069) (lf 1876069)) (lf 3277079)) (node (node (lf 88255274414894044227608580) (lf 1080973873409556526) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1581121) (lf 7305757404690416893960) (lf 1581121) (lf 1581121)) (node (lf 140203773452463) (lf 108857825820742) (lf 140203773452463) (lf 140203773452463)) (lf 3293515)))) (node (node (node (node (lf 155655) (lf 3162463) (lf 155655) (lf 155655)) (node (lf 2751782919) (lf 1117009269243183188) (lf 2751782919) (lf 2751782919)) (node (lf 106115557105825) (lf 1071931485487726600) (lf 106115557105825) (lf 106115557105825)) (node (lf 8657969233) (lf 1153043558988234832) (lf 8657969233) (lf 8657969233))) (node (node (lf 1206988891270258692) (lf 1080987063388209219) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 103915728511141) (lf 108856349188108) (lf 103915728511141) (lf 103915728511141)) (node (lf 696403) (lf 6174670860) (lf 696403) (lf 696403)) (lf 8523833403)) (node (node (lf 32437673615379) (lf 7822122132363240767512) (lf 32437673615379) (lf 32437673615379)) (node (lf 134702859460773) (lf 999887086193197088) (lf 134702859460773) (lf 134702859460773)) (node (lf 105785658228184424664186958) (lf 792718202181648410) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304358904001)) (node (node (lf 122606218043535) (lf 8412490009113151242280) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723839311925) (lf 693629111150673928) (lf 68723839311925) (lf 68723839311925)) (node (lf 131407143297191) (lf 999889283538616356) (lf 131407143297191) (lf 131407143297191)) (lf 3326245))) (node (node (node (lf 73733) (lf 3260781) (lf 73733) (lf 73733)) (node (lf 3825541157) (lf 8855401042256591503444) (lf 3825541157) (lf 3825541157)) (node (lf 15369674953) (lf 792718200033984524) (lf 15369674953) (lf 15369674953)) (lf 2023651)) (node (node (lf 5570256915) (lf 123155772080156) (lf 5570256915) (lf 5570256915)) (node (lf 7449468943) (lf 7248175116) (lf 7449468943) (lf 7449468943)) (node (lf 1108003719927611542) (lf 693632414114856974) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 141304224768189)) (node (node (lf 33537319477275) (lf 8265096191712208519192) (lf 33537319477275) (lf 33537319477275)) (node (lf 1564823) (lf 98418102501424) (lf 1564823) (lf 1564823)) (node (lf 70925010329693) (lf 1071941381092245530) (lf 70925010329693) (lf 70925010329693)) (lf 3318163)) (node (node (lf 10625756967207516225564) (lf 9297969755648862617644) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139101174472877) (lf 639585919246123016) (lf 139101174472877) (lf 139101174472877)) (node (lf 1621357445350457384) (lf 96763197915184) (lf 1621357445350457384) (lf 1621357445350457384)) (lf 3424565))) (node (node (node (lf 4765048839) (lf 3449251) (lf 4765048839) (lf 4765048839)) (node (lf 828755251310133384) (lf 9150621013826612281444) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 745551) (lf 1071944679626637324) (lf 745551) (lf 745551)) (lf 16712114405)) (node (node (lf 10268893331) (lf 138550008840236) (lf 10268893331) (lf 10268893331)) (node (lf 11215908654132681343016) (lf 891811142040076302) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1549304248285167640) (lf 8781442890692871716878) (lf 1549304248285167640) (lf 1549304248285167640)) (lf 140204578824415)) (node (node (lf 6241624093) (lf 7822194192156302082076) (lf 6241624093) (lf 6241624093)) (node (lf 12416622745) (lf 1112511167039520838) (lf 12416622745) (lf 12416622745)) (node (lf 8657838113) (lf 891800692518862880) (lf 8657838113) (lf 8657838113)) (lf 3162383)) (node (node (lf 6644080675) (lf 8855401020266358947884) (lf 6644080675) (lf 6644080675)) (node (lf 4228243487) (lf 720650712538939400) (lf 4228243487) (lf 4228243487)) (node (lf 1957999) (lf 9445624781828193304636) (lf 1957999) (lf 1957999)) (lf 3522881))) (node (node (node (lf 9740061028098481635332) (lf 15033172035) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 4094009381) (lf 135798813491208) (lf 4094009381) (lf 4094009381)) (node (lf 62128917192783) (lf 96764271394828) (lf 62128917192783) (lf 62128917192783)) (lf 2089207)) (node (node (lf 466969) (lf 131954281152576) (lf 466969) (lf 466969)) (node (lf 434227) (lf 1112497969947000858) (lf 434227) (lf 434227)) (node (lf 68725987057693) (lf 999877188910809102) (lf 68725987057693) (lf 68725987057693)) (lf 70926889590849)) (node (node (lf 52231030431759) (lf 8265096193911231774748) (lf 52231030431759) (lf 52231030431759)) (node (lf 855787295844221082) (lf 130853897093200) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 7852630117) (lf 9445732852826087604256) (lf 7852630117) (lf 7852630117)) (lf 3277083)) (node (node (lf 99517413499043) (lf 8855274923874838855732) (lf 99517413499043) (lf 99517413499043)) (node (lf 35737953509409) (lf 891787498379329544) (lf 35737953509409) (lf 35737953509409)) (node (lf 1144046262788341934) (lf 1153030364848586822) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3244369)))) (node (node (node (node (lf 548883) (lf 3318163) (lf 548883) (lf 548883)) (node (lf 15503532199) (lf 1117010368754810966) (lf 15503532199) (lf 15503532199)) (node (lf 141300197695665) (lf 738668406630367244) (lf 141300197695665) (lf 141300197695665)) (node (lf 141303419363505) (lf 122053039210588) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1216014783430647814) (lf 94568200896536) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 103365905588388) (lf 5369126924) (lf 103365905588388) (lf 103365905588388)) (node (lf 958549) (lf 140746078945292) (lf 958549) (lf 958549)) (lf 139654890217658)) (node (node (lf 10404368998033204142098) (lf 7895981166252251250712) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1098981675319574692) (lf 891811143516471332) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 140202833862871) (lf 846761398515499034) (lf 140202833862871) (lf 140202833862871)) (lf 141303956250849)) (node (node (lf 8191210140627843072142) (lf 1035937876733116456) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 68723570810909) (lf 846751500762972168) (lf 68723570810909) (lf 68723570810909)) (node (lf 1108016365720617126) (lf 1071946878650384420) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3244331))) (node (node (node (lf 303109) (lf 3211631) (lf 303109) (lf 303109)) (node (lf 3288670217) (lf 9150593983432754987092) (lf 3288670217) (lf 3288670217)) (node (lf 12027736550504854511682) (lf 84668569567244) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 2056403)) (node (node (lf 1946361875) (lf 139648446742556) (lf 1946361875) (lf 1946361875)) (node (lf 105015240155279) (lf 130849266098188) (lf 105015240155279) (lf 105015240155279)) (node (lf 8120885333) (lf 720654011879129102) (lf 8120885333) (lf 8120885333)) (lf 140754468946108)) (node (node (lf 6241361947) (lf 8855446045267516456984) (lf 6241361947) (lf 6241361947)) (node (lf 2023575) (lf 98418102730800) (lf 2023575) (lf 2023575)) (node (lf 6510338081) (lf 738678305187987488) (lf 6510338081) (lf 6510338081)) (lf 3178761)) (node (node (lf 106113677910169) (lf 9298023798844391161900) (lf 106113677910169) (lf 106113677910169)) (node (lf 7084401006900703232156) (lf 8781289765007005958152) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 7315742819) (lf 1153018270220681264) (lf 7315742819) (lf 7315742819)) (lf 3424567))) (node (node (node (lf 13355786375) (lf 3391869) (lf 13355786375) (lf 13355786375)) (node (lf 7181017123) (lf 12013461516) (lf 7181017123) (lf 7181017123)) (node (lf 876635) (lf 891802890870751244) (lf 876635) (lf 876635)) (lf 16980549845)) (node (node (lf 10671546515) (lf 105564793733166) (lf 10671546515) (lf 10671546515)) (node (lf 132503030849709) (lf 98415820800014) (lf 132503030849709) (lf 132503030849709)) (node (lf 6241869907) (lf 9445579720543152078862) (lf 6241869907) (lf 6241869907)) (lf 9445881521099733975230)) (node (node (lf 103364831715482) (lf 9297933718055750565916) (lf 103364831715482) (lf 103364831715482)) (node (lf 12416524441) (lf 1112519963132674118) (lf 12416524441) (lf 12416524441)) (node (lf 15101313184) (lf 8781541979780278698016) (lf 15101313184) (lf 15101313184)) (lf 3293455)) (node (node (lf 15235063971) (lf 8486529189186280128556) (lf 15235063971) (lf 15235063971)) (node (lf 12953575583) (lf 8781370829800298774536) (lf 12953575583) (lf 12953575583)) (node (lf 110621361578709332567834702) (lf 1071960072789819452) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3227975))) (node (node (node (lf 110512261111943) (lf 864776894858919964) (lf 110512261111943) (lf 110512261111943)) (node (lf 7315365933) (lf 78068748238860) (lf 7315365933) (lf 7315365933)) (node (lf 1513271053890756686) (lf 103359462211596) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 991349)) (node (node (lf 101715631349897) (lf 131955757547606) (lf 101715631349897) (lf 101715631349897)) (node (lf 1482931) (lf 98416626335770) (lf 1482931) (lf 1482931)) (node (lf 12839492374438441861148) (lf 999877189850349582) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 70926621089889)) (node (node (lf 86441664369572064459407374) (lf 8855446047466539712540) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1548349) (lf 122057803939932) (lf 1548349) (lf 1548349)) (node (lf 16443547813) (lf 792723699739787300) (lf 16443547813) (lf 16443547813)) (lf 3440927)) (node (node (lf 125905692598437) (lf 9298276004821570879540) (lf 125905692598437) (lf 125905692598437)) (node (lf 96718788228421268288241696) (lf 8781541966586139164680) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 62129856946257) (lf 1153030364848685126) (lf 62129856946257) (lf 62129856946257)) (lf 3277139)))) (node (node (node (node (lf 1204357) (lf 3359079) (lf 1204357) (lf 1204357)) (node (lf 15503515783) (lf 1035953272043389028) (lf 15503515783) (lf 15503515783)) (node (lf 9445602264933595480224) (lf 78070694395916) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 17181843632) (lf 140746079174748) (lf 17181843632) (lf 17181843632))) (node (node (lf 10604372102) (lf 125354526933016) (lf 10604372102) (lf 10604372102)) (node (lf 3288719375) (lf 6174433292) (lf 3288719375) (lf 3288719375)) (node (lf 5839151175) (lf 140746079043596) (lf 5839151175) (lf 5839151175)) (lf 70926889558109)) (node (node (lf 837756402579759250) (lf 8264925054926368129048) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564857) (lf 90167940087844) (lf 1564857) (lf 1564857)) (node (lf 139653010940118) (lf 891797395863027738) (lf 139653010940118) (lf 139653010940118)) (lf 9482770506747171569856)) (node (node (lf 53328528793629) (lf 8486529186987256873000) (lf 53328528793629) (lf 53328528793629)) (node (lf 95509714830349899516968988) (lf 999873890375270408) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8121098343) (lf 846773493143404592) (lf 8121098343) (lf 8121098343)) (lf 3359023))) (node (node (node (lf 1105927) (lf 3342703) (lf 1105927) (lf 1105927)) (node (lf 97318121824393) (lf 9150593984532266614870) (lf 97318121824393) (lf 97318121824393)) (node (lf 127008023060679) (lf 738678302235164684) (lf 127008023060679) (lf 127008023060679)) (lf 1728691)) (node (node (lf 10182981059645553180690) (lf 131952670539816) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 131404458745999) (lf 140749501890572) (lf 131404458745999) (lf 131404458745999)) (node (lf 8120885273) (lf 7305649321597894688782) (lf 8120885273) (lf 8120885273)) (lf 70927023726687)) (node (node (lf 2214830093) (lf 8412471988117571960860) (lf 2214830093) (lf 2214830093)) (node (lf 3825639449) (lf 103362079621180) (lf 3825639449) (lf 3825639449)) (node (lf 6510321745) (lf 792721500716531744) (lf 6510321745) (lf 6510321745)) (lf 3293449)) (node (node (lf 864779649745649816) (lf 1035937877001551916) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 9298023808193998979228) (lf 693629114774667272) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1007723) (lf 1153018270220779568) (lf 1007723) (lf 1007723)) (lf 3522875))) (node (node (node (lf 13355901063) (lf 3383707) (lf 13355901063) (lf 13355901063)) (node (lf 1342130966965370924) (lf 74774776741896) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 7449747535) (lf 90167201529868) (lf 7449747535) (lf 7449747535)) (lf 16443416757)) (node (node (lf 14429642887) (lf 138550143057966) (lf 14429642887) (lf 14429642887)) (node (lf 132504104607917) (lf 135799216242702) (lf 132504104607917) (lf 132504104607917)) (node (lf 8255168603) (lf 891790798793261070) (lf 8255168603) (lf 8255168603)) (lf 70927023841345)) (node (node (lf 18144022454287) (lf 7084360458003596869660) (lf 18144022454287) (lf 18144022454287)) (node (lf 1531963) (lf 16576643152) (lf 1531963) (lf 1531963)) (node (lf 106993846205060452603936802) (lf 1071944679627030560) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3227925)) (node (node (lf 88253503491431971867082756) (lf 9298276000423524368428) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325179) (lf 792708306576998408) (lf 17114325179) (lf 17114325179)) (node (lf 110621361578709332299202606) (lf 1153024867290546236) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3162443))) (node (node (node (lf 900803497552822404) (lf 1080958476085649452) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 59926672416805) (lf 98416625664012) (lf 59926672416805) (lf 59926672416805)) (node (lf 6107619411) (lf 1071960072789655564) (lf 6107619411) (lf 6107619411)) (lf 140754200477940)) (node (node (lf 101165338640520) (lf 131956697071716) (lf 101165338640520) (lf 101165338640520)) (node (lf 1482805) (lf 846775146974248992) (lf 1482805) (lf 1482805)) (node (lf 53332690034775) (lf 720660608143589402) (lf 53332690034775) (lf 53332690034775)) (lf 116061638510497148659695712)) (node (node (lf 122606352326811) (lf 8855464061865049227292) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723839311931) (lf 16576774236) (lf 68723839311931) (lf 68723839311931)) (node (lf 6913024071) (lf 846766896073637924) (lf 6913024071) (lf 6913024071)) (lf 3211553)) (node (node (lf 6641602578041397330052) (lf 9298276008120105762874) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115691421873) (lf 74774039101448) (lf 106115691421873) (lf 106115691421873)) (node (lf 70926084202577) (lf 1071965570348187718) (lf 70926084202577) (lf 70926084202577)) (lf 3342681))))) (node (node (node (node (node (lf 155653) (lf 3277149) (lf 155653) (lf 155653)) (node (lf 8412526040113757855876) (lf 9298276011418640646208) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115557171377) (lf 1071931485487595528) (lf 106115557171377) (lf 106115557171377)) (node (lf 70926084186193) (lf 140746079043664) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 147336437276676) (lf 123158724870211) (lf 147336437276676) (lf 147336437276676)) (node (lf 59927477723173) (lf 98418102239244) (lf 59927477723173) (lf 59927477723173)) (node (lf 117661972979858) (lf 108858899480588) (lf 117661972979858) (lf 117661972979858)) (lf 8389615723)) (node (node (lf 50029859676187) (lf 139654083887216) (lf 50029859676187) (lf 50029859676187)) (node (lf 93091568025198314593337380) (lf 87968916832288) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 69825364451415) (lf 7305649328194964455450) (lf 69825364451415) (lf 69825364451415)) (lf 141304359002337)) (node (node (lf 87421577519247) (lf 9298239962830412316700) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570860061) (lf 135805658841196) (lf 68723570860061) (lf 68723570860061)) (node (lf 108203214782563297027211302) (lf 891802893421166628) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3195173))) (node (node (node (lf 89070240841860) (lf 3178861) (lf 89070240841860) (lf 89070240841860)) (node (lf 2751782921) (lf 1117024662405972080) (lf 2751782921) (lf 2751782921)) (node (lf 811075) (lf 1152999578522468364) (lf 811075) (lf 811075)) (lf 2007251)) (node (node (lf 188435) (lf 102265050841116) (lf 188435) (lf 188435)) (node (lf 7449468967) (lf 122057803939852) (lf 7449468967) (lf 7449468967)) (node (lf 122609976533143) (lf 140746079174668) (lf 122609976533143) (lf 122609976533143)) (lf 68726792364093)) (node (node (lf 1286173) (lf 1080973871933161496) (lf 1286173) (lf 1286173)) (node (lf 1466535) (lf 1112519960850972708) (lf 1466535) (lf 1466535)) (node (lf 1843297) (lf 1153006175592775706) (lf 1843297) (lf 1843297)) (lf 3195139)) (node (node (lf 53330676293657) (lf 9150666016837537234984) (lf 53330676293657) (lf 53330676293657)) (node (lf 139100906021021) (lf 6051171642093026263048) (lf 139100906021021) (lf 139100906021021)) (node (lf 8120999977) (lf 8191246178216592326704) (lf 8120999977) (lf 8120999977)) (lf 3309873))) (node (node (node (lf 1543626759) (lf 3539315) (lf 1543626759) (lf 1543626759)) (node (lf 6789194545579406164104) (lf 9298240000213807661152) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 126458200121478) (lf 87967104499724) (lf 126458200121478) (lf 126458200121478)) (lf 7852433461)) (node (node (lf 1677910023) (lf 13423181868) (lf 1677910023) (lf 1677910023)) (node (lf 8781505959783715618958) (lf 806241099852414990) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1549304248956272724) (lf 792711605111881742) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 141304358887647)) (node (node (lf 51131384602653) (lf 6862963500321660567580) (lf 51131384602653) (lf 51131384602653)) (node (lf 3825541145) (lf 108859637760070) (lf 3825541145) (lf 3825541145)) (node (lf 70925010313249) (lf 846764697050382368) (lf 70925010313249) (lf 70925010313249)) (lf 3260685)) (node (node (lf 1008911880453062808) (lf 8855392013067104190508) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 4228341807) (lf 6051252706886319079432) (lf 4228341807) (lf 4228341807)) (node (lf 13429788193594314407980) (lf 8191246184813662093372) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3408193))) (node (node (node (lf 9740061028098481635332) (lf 3309953) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 4094042157) (lf 806241099449761800) (lf 4094042157) (lf 4094042157)) (node (lf 7449862223) (lf 96762392346636) (lf 7449862223) (lf 7449862223)) (lf 974951)) (node (node (lf 2214797321) (lf 138550545711156) (lf 2214797321) (lf 2214797321)) (node (lf 1080969475564880040) (lf 1153057303823384590) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 68725718605853) (lf 78072573984782) (lf 68725718605853) (lf 68725718605853)) (lf 70927023743041)) (node (node (lf 17044242358287) (lf 1026930676673052700) (lf 17044242358287) (lf 17044242358287)) (node (lf 105016045559963) (lf 12013371472) (lf 105016045559963) (lf 105016045559963)) (node (lf 7315693667) (lf 1153009474127757344) (lf 7315693667) (lf 7315693667)) (lf 3162395)) (node (node (lf 95119098552483) (lf 8855446057362144362542) (lf 95119098552483) (lf 95119098552483)) (node (lf 35738356162593) (lf 846751502105542664) (lf 35738356162593) (lf 35738356162593)) (node (lf 139654084813030) (lf 999907975236288582) (lf 139654084813030) (lf 139654084813030)) (lf 3342667)))) (node (node (node (node (lf 286727) (lf 3211615) (lf 286727) (lf 286727)) (node (lf 6912548903) (lf 1008923977697722454) (lf 6912548903) (lf 6912548903)) (node (lf 141300197728433) (lf 1152996279988355080) (lf 141300197728433) (lf 141300197728433)) (node (lf 8657969201) (lf 130849266565200) (lf 8657969201) (lf 8657969201))) (node (node (lf 1171471) (lf 1117024657037197379) (lf 1171471) (lf 1171471)) (node (lf 11812577444) (lf 108863664209932) (lf 11812577444) (lf 11812577444)) (node (lf 6241820755) (lf 122052099571724) (lf 6241820755) (lf 6241820755)) (lf 17114833147)) (node (node (lf 50031738740763) (lf 8264843990133075312664) (lf 50031738740763) (lf 50031738740763)) (node (lf 846777897163571364) (lf 98417028988960) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 105784551419033653416149022) (lf 792718202986954778) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304224751857)) (node (node (lf 122608365592719) (lf 8855211866882985787432) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738221912093) (lf 720650709317550088) (lf 35738221912093) (lf 35738221912093)) (node (lf 1108016365720846534) (lf 90167201890340) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3162407))) (node (node (node (lf 2483101701) (lf 3309933) (lf 2483101701) (lf 2483101701)) (node (lf 2751766537) (lf 9150548947436481200212) (lf 2751766537) (lf 2751766537)) (node (lf 15369576581) (lf 846761396367736844) (lf 15369576581) (lf 15369576581)) (lf 2023635)) (node (node (lf 10403111059) (lf 131951865233436) (lf 10403111059) (lf 10403111059)) (node (lf 91277957943850287122137102) (lf 12013371404) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1108007568553853078) (lf 693632415188598798) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 141304224719037)) (node (node (lf 51129505521691) (lf 9150539907251877609496) (lf 51129505521691) (lf 51129505521691)) (node (lf 2023615) (lf 96765009854512) (lf 2023615) (lf 2023615)) (node (lf 53332690051105) (lf 999883786920116250) (lf 53332690051105) (lf 53332690051105)) (lf 3326211)) (node (node (lf 10625756967207516225560) (lf 7084387488397454164012) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 103915996946589) (lf 639585920051429384) (lf 103915996946589) (lf 103915996946589)) (node (lf 1621361844068073512) (lf 999895880608383024) (lf 1621361844068073512) (lf 1621361844068073512)) (lf 3522869))) (node (node (node (lf 9597689991) (lf 3187075) (lf 9597689991) (lf 9597689991)) (node (lf 828759099802173576) (lf 9150666049822886068324) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 876623) (lf 1153009474127265804) (lf 876623) (lf 876623)) (lf 16712114389)) (node (node (lf 10671562903) (lf 139649520484396) (lf 10671562903) (lf 10671562903)) (node (lf 11216124826914795126824) (lf 891790799531458574) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1549304248956272664) (lf 7305757407988951777294) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 140203773386943)) (node (node (lf 51131384569869) (lf 7895981168451274506268) (lf 51131384569869) (lf 51131384569869)) (node (lf 16711622837) (lf 108863664521286) (lf 16711622837) (lf 16711622837)) (node (lf 70925010214945) (lf 891800693324169248) (lf 70925010214945) (lf 70925010214945)) (lf 3211535)) (node (node (lf 319523) (lf 9150548925446248644652) (lf 319523) (lf 319523)) (node (lf 8523341871) (lf 720650713344245768) (lf 8523341871) (lf 8523341871)) (node (lf 62129856929895) (lf 103360267681852) (lf 62129856929895) (lf 62129856929895)) (lf 3547567))) (node (node (node (lf 1188972293469052932) (lf 16107044931) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 3020201997) (lf 98415418245128) (lf 3020201997) (lf 3020201997)) (node (lf 1513271053890756686) (lf 1071953475719790604) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 2023655)) (node (node (lf 2214797321) (lf 15034024032) (lf 2214797321) (lf 2214797321)) (node (lf 483379) (lf 135800021450778) (lf 483379) (lf 483379)) (node (lf 68725718556701) (lf 78072574083086) (lf 68725718556701) (lf 68725718556701)) (lf 70926889525345)) (node (node (lf 86440483642843358226989070) (lf 8412670146501176623132) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1126004373065261234) (lf 135805658841168) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 7315693605) (lf 1071944679627259936) (lf 7315693605) (lf 7315693605)) (lf 3293467)) (node (node (lf 125905692565667) (lf 9298023803242437673012) (lf 125905692565667) (lf 125905692565667)) (node (lf 70922862534689) (lf 891787499184635912) (lf 70922862534689) (lf 70922862534689)) (node (lf 139654017630382) (lf 999907975236386886) (lf 139654017630382) (lf 139654017630382)) (lf 3260753)))) (node (node (node (node (lf 548899) (lf 3342687) (lf 548899) (lf 548899)) (node (lf 11745419427) (lf 1080987069293920352) (lf 11745419427) (lf 11745419427)) (node (lf 141300197695649) (lf 792711602964119564) (lf 141300197695649) (lf 141300197695649)) (node (lf 17181843694) (lf 1071978764487606364) (lf 17181843694) (lf 17181843694))) (node (node (lf 1216014783430770703) (lf 13423018008) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1433647) (lf 12013142028) (lf 1433647) (lf 1433647)) (node (lf 7852499029) (lf 122052099670028) (lf 7852499029) (lf 7852499029)) (lf 2072701)) (node (node (lf 10404369013426501156891) (lf 8264916047727113371672) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 516153) (lf 1112497970618089508) (lf 516153) (lf 516153)) (node (lf 123710025162911) (lf 891797393983979546) (lf 123710025162911) (lf 123710025162911)) (lf 141303956250817)) (node (node (lf 1318945) (lf 1080973873006903336) (lf 1318945) (lf 1318945)) (node (lf 68723570745373) (lf 891787497707765768) (lf 68723570745373) (lf 68723570745373)) (node (lf 7584145509) (lf 999889284478255140) (lf 7584145509) (lf 7584145509)) (lf 3260715))) (node (node (node (lf 11074084997) (lf 3244399) (lf 11074084997) (lf 11074084997)) (node (lf 3825541129) (lf 9298185950421209350228) (lf 3825541129) (lf 3825541129)) (node (lf 12027664488512300269574) (lf 999883785980035084) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 2056371)) (node (node (lf 5704491033) (lf 95668115193886) (lf 5704491033) (lf 5704491033)) (node (lf 131404458762415) (lf 130853897093132) (lf 131404458762415) (lf 131404458762415)) (node (lf 5839167513) (lf 720654012952870926) (lf 5839167513) (lf 5839167513)) (lf 139105000128700)) (node (node (lf 33537051025421) (lf 9150593950447406153752) (lf 33537051025421) (lf 33537051025421)) (node (lf 9076653869361316282518) (lf 135801498075184) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 70925010329681) (lf 738678307067035680) (lf 70925010329681) (lf 70925010329681)) (lf 3211529)) (node (node (lf 123705863954585) (lf 9371810775139363586092) (lf 123705863954585) (lf 123705863954585)) (node (lf 9298023808194401697964) (lf 9445372551661757775880) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8255283307) (lf 999895880608481328) (lf 8255283307) (lf 8255283307)) (lf 3522871))) (node (node (node (lf 10134610055) (lf 3416479) (lf 10134610055) (lf 10134610055)) (node (lf 7181131821) (lf 135805658841139) (lf 7181131821) (lf 7181131821)) (node (lf 1486246157188972610) (lf 90165322481676) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 16980549813)) (node (node (lf 14429642899) (lf 123156980039726) (lf 14429642899) (lf 14429642899)) (node (lf 106114751783081) (lf 78073312182286) (lf 106114751783081) (lf 106114751783081)) (node (lf 8255152219) (lf 891790796914212878) (lf 8255152219) (lf 8255152219)) (lf 2105473)) (node (node (lf 12617752730) (lf 9371720694350722990108) (lf 12617752730) (lf 12617752730)) (node (lf 16711622825) (lf 6174670899) (lf 16711622825) (lf 16711622825)) (node (lf 140752589668512) (lf 87967104892960) (lf 140752589668512) (lf 140752589668512)) (lf 3326223)) (node (node (lf 1017911383462019235) (lf 8855464070661142249516) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 17114341567) (lf 9445453616455050592264) (lf 17114341567) (lf 17114341567)) (node (lf 110621361578709332567834670) (lf 1153024867290447932) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3260743))) (node (node (node (lf 110511187370117) (lf 1144000075715338268) (lf 110511187370117) (lf 110511187370117)) (node (lf 7315234829) (lf 98415820259340) (lf 7315234829) (lf 7315234829)) (node (lf 1513271053890756686) (lf 103360267517964) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 1056889)) (node (node (lf 828750302635278472) (lf 131956428636256) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1532083) (lf 1071955127940530202) (lf 1532083) (lf 1532083)) (node (lf 12839492372788973043740) (lf 1071934784022609934) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70926621089857)) (node (node (lf 88521357615255) (lf 9150593952646429409308) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738222026805) (lf 122053777408092) (lf 35738222026805) (lf 35738222026805)) (node (lf 134155788370084) (lf 792723700545093668) (lf 134155788370084) (lf 134155788370084)) (lf 3490079)) (node (node (lf 125906229469349) (lf 8855301948771138011194) (lf 125906229469349) (lf 125906229469349)) (node (lf 96718788228421268288176160) (lf 9445624753240890982408) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 62129856946225) (lf 999907976175927366) (lf 62129856946225) (lf 62129856946225)) (lf 3211609)))) (node (node (node (node (lf 1335429) (lf 3539303) (lf 1335429) (lf 1335429)) (node (lf 8486285992611741450374) (lf 1080989268317175908) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9445602264933327044768) (lf 78071499702284) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 111830139851395718072385586) (lf 1071978764487721054) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11678113926) (lf 131951596797976) (lf 11678113926) (lf 11678113926)) (node (lf 7449485359) (lf 12013240332) (lf 7449485359) (lf 7449485359)) (node (lf 6376054855) (lf 122053039210508) (lf 6376054855) (lf 6376054855)) (lf 70926889492573)) (node (node (lf 86871888846994) (lf 963880281621315608) (lf 86871888846994) (lf 86871888846994)) (node (lf 1515687) (lf 135800692539428) (lf 1515687) (lf 1515687)) (node (lf 123160269340830) (lf 84668570009626) (lf 123160269340830) (lf 123160269340830)) (lf 9482770506746634698944)) (node (node (lf 53328528793625) (lf 8855464068462118993960) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557187765) (lf 74774038544392) (lf 106115557187765) (lf 106115557187765)) (node (lf 7584145449) (lf 846773494217146416) (lf 7584145449) (lf 7584145449)) (lf 3440943))) (node (node (node (lf 1006706695) (lf 3359091) (lf 1006706695) (lf 1006706695)) (node (lf 101716705222821) (lf 8855464093750886432854) (lf 101716705222821) (lf 101716705222821)) (node (lf 127008023044231) (lf 792721498568917004) (lf 127008023044231) (lf 127008023044231)) (lf 9224480056518695862450)) (node (node (lf 10182981059645284696068) (lf 95669054717996) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 855780697969049742) (lf 140754065293324) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8120967253) (lf 738668409583337486) (lf 8120967253) (lf 8120967253)) (lf 115457138711704186634747998)) (node (node (lf 4093911069) (lf 8486258964412544385052) (lf 4093911069) (lf 4093911069)) (node (lf 8120639541) (lf 135802303152188) (lf 8120639541) (lf 8120639541)) (node (lf 8657838173) (lf 792721501521838112) (lf 8657838173) (lf 8657838173)) (lf 3326217)) (node (node (lf 1008894837821505688) (lf 1080973873275338796) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 4362592315) (lf 693629115579973640) (lf 4362592315) (lf 4362592315)) (node (lf 68727060930661) (lf 999895881548021808) (lf 68727060930661) (lf 68727060930661)) (lf 3277117))) (node (node (node (lf 13356032135) (lf 3408255) (lf 13356032135) (lf 13356032135)) (node (lf 1342130966965354530) (lf 806222407751811080) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 5436465167) (lf 1071946878649925644) (lf 5436465167) (lf 5436465167)) (lf 9298276040562678857908)) (node (node (lf 7895918115861830975622) (lf 139649654702126) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 864788446912544936) (lf 999897533097164814) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6376087579) (lf 8781541969884674048014) (lf 6376087579) (lf 6376087579)) (lf 70927023808625)) (node (node (lf 52229017165851) (lf 7084387479601361141788) (lf 52229017165851) (lf 52229017165851)) (node (lf 4094124059) (lf 122052099571763) (lf 4094124059) (lf 4094124059)) (node (lf 15504023779) (lf 1153009474127659040) (lf 15504023779) (lf 15504023779)) (lf 3277077)) (node (node (lf 88255274414894044227608610) (lf 9372062976718496792620) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12819226783) (lf 792708307382304776) (lf 12819226783) (lf 12819226783)) (node (lf 140203907735783) (lf 9445732868219250393148) (lf 140203907735783) (lf 140203907735783)) (lf 3195211))) (node (node (node (lf 900812293645844612) (lf 1080962874132160564) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 33538393350157) (lf 135800021008396) (lf 33538393350157) (lf 33538393350157)) (node (lf 102157552558725185994768402) (lf 1153024867290284044) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 1153058410315284664)) (node (node (lf 828750302635278472) (lf 131956831289446) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3825639461) (lf 891811143248035872) (lf 3825639461) (lf 3825639461)) (node (lf 69825498701915) (lf 720660608948895770) (lf 69825498701915) (lf 69825498701915)) (lf 116061638510497148122693696)) (node (node (lf 88521357582479) (lf 9150611967044938924060) (lf 88521357582479) (lf 88521357582479)) (node (lf 33539064504365) (lf 122057804054622) (lf 33539064504365) (lf 33539064504365)) (node (lf 7449927751) (lf 846766897147379748) (lf 7449927751) (lf 7449927751)) (lf 3244321)) (node (node (lf 8412526040113757855906) (lf 1035937878343729216) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115691421857) (lf 1071931485487497224) (lf 106115691421857) (lf 106115691421857)) (node (lf 62129856716849) (lf 1153030364848816198) (lf 62129856716849) (lf 62129856716849)) (lf 3490139))))) (node (node (node (node (node (lf 286725) (lf 3293533) (lf 286725) (lf 286725)) (node (lf 2751782947) (lf 1035944475950366804) (lf 2751782947) (lf 2751782947)) (node (lf 106115557171361) (lf 999873891315466248) (lf 106115557171361) (lf 106115557171361)) (node (lf 70926084186161) (lf 122053039210576) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 147337511018500) (lf 131954818023491) (lf 147337511018500) (lf 147337511018500)) (node (lf 59926403915789) (lf 135801497583628) (lf 59926403915789) (lf 59926403915789)) (node (lf 1744981) (lf 1071965570347876364) (lf 1744981) (lf 1744981)) (lf 8389615707)) (node (node (lf 32437539397651) (lf 139654620758136) (lf 32437539397651) (lf 32437539397651)) (node (lf 103916265447589) (lf 135800424103968) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232909938719) (lf 738675006653104154) (lf 52232909938719) (lf 52232909938719)) (lf 141304358969585)) (node (node (lf 105014032031887) (lf 9298275991627431346204) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738221977645) (lf 140749501890668) (lf 35738221977645) (lf 35738221977645)) (node (lf 131407143526599) (lf 8781541981979301953572) (lf 131407143526599) (lf 131407143526599)) (lf 3227941))) (node (node (node (lf 1089541) (lf 3195245) (lf 1089541) (lf 1089541)) (node (lf 26940786647049) (lf 1135039060915486832) (lf 26940786647049) (lf 26940786647049)) (node (lf 1876169) (lf 720660604922314764) (lf 1876169) (lf 1876169)) (lf 2007219)) (node (node (lf 221203) (lf 105563585773596) (lf 221203) (lf 221203)) (node (lf 4228243471) (lf 122053777408012) (lf 4228243471) (lf 4228243471)) (node (lf 1108007568553951430) (lf 7305604285601620901902) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 114852675792889672658419772)) (node (node (lf 2214830107) (lf 1117002668952191000) (lf 2214830107) (lf 2214830107)) (node (lf 1466519) (lf 891811144321777712) (lf 1466519) (lf 1466519)) (node (lf 6510338141) (lf 999883785980575770) (lf 6510338141) (lf 6510338141)) (lf 3227907)) (node (node (lf 10625612834976808796184) (lf 6862999537914772619308) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115557138605) (lf 6936615357632695353352) (lf 106115557138605) (lf 106115557138605)) (node (lf 8121098281) (lf 891809490490933296) (lf 8121098281) (lf 8121098281)) (lf 3375413))) (node (node (node (lf 4764852231) (lf 3195253) (lf 4764852231) (lf 4764852231)) (node (lf 828759099802173604) (lf 9298276029010826690656) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 13490512009) (lf 999887084514967564) (lf 13490512009) (lf 13490512009)) (lf 112434676557187076642734132)) (node (node (lf 5838725143) (lf 126455380754476) (lf 5838725143) (lf 5838725143)) (node (lf 1450033) (lf 846775145766289422) (lf 1450033) (lf 1450033)) (node (lf 1549291054145634328) (lf 792711605917188110) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 141304358887615)) (node (node (lf 4093878285) (lf 7084324429206577840156) (lf 4093878285) (lf 4093878285)) (node (lf 12953526453) (lf 135802974240838) (lf 12953526453) (lf 12953526453)) (node (lf 8657838161) (lf 8781496943784004911136) (lf 8657838161) (lf 8657838161)) (lf 3293453)) (node (node (lf 1335331) (lf 9150539918246993887276) (lf 1335331) (lf 1335331)) (node (lf 4228341791) (lf 6936696422425988169736) (lf 4228341791) (lf 4228341791)) (node (lf 13429788191944845590572) (lf 891816087560699964) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3440961))) (node (node (node (lf 1188963496369373188) (lf 10469531676) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 3288702989) (lf 891811141637423112) (lf 3288702989) (lf 3288702989)) (node (lf 6375989263) (lf 96763197653004) (lf 6375989263) (lf 6375989263)) (lf 974935)) (node (node (lf 270361) (lf 105565599039546) (lf 270361) (lf 270361)) (node (lf 1080969475564863656) (lf 806234503587856410) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 68725987057749) (lf 1071934784022380558) (lf 68725987057749) (lf 68725987057749)) (lf 70926889590897)) (node (node (lf 52228882915343) (lf 1080973872201596956) (lf 52228882915343) (lf 52228882915343)) (node (lf 138001394393243) (lf 7986839632) (lf 138001394393243) (lf 138001394393243)) (node (lf 6778806309) (lf 999887085454999584) (lf 6778806309) (lf 6778806309)) (lf 3195163)) (node (node (lf 99517145063587) (lf 9150593962542034059310) (lf 99517145063587) (lf 99517145063587)) (node (lf 35738221944865) (lf 8781496930589865377800) (lf 35738221944865) (lf 35738221944865)) (node (lf 131957436235950) (lf 108858899562566) (lf 131957436235950) (lf 131957436235950)) (lf 3178833)))) (node (node (node (node (lf 548871) (lf 3277151) (lf 548871) (lf 548871)) (node (lf 88859811084653856798556166) (lf 1035945575461994582) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 141300197728417) (lf 693632409685573644) (lf 141300197728417) (lf 141300197728417)) (node (lf 7583965233) (lf 140746079174736) (lf 7583965233) (lf 7583965233))) (node (node (lf 1215997190170861574) (lf 85772107743256) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 12617908397) (lf 108859637678092) (lf 12617908397) (lf 12617908397)) (node (lf 7852499029) (lf 7248412684) (lf 7852499029) (lf 7852499029)) (lf 16980598971)) (node (node (lf 50031738707987) (lf 900812294651707416) (lf 50031738707987) (lf 50031738707987)) (node (lf 1098981675520925874) (lf 1112519960582537248) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 105785658228184424664121374) (lf 7305757414586021543962) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304224686305)) (node (node (lf 7010483411371519295630) (lf 954873083440300072) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723839311901) (lf 738665108095467528) (lf 68723839311901) (lf 68723839311901)) (node (lf 1108016365720846502) (lf 1071946878650286116) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3162411))) (node (node (node (lf 106501) (lf 3342701) (lf 106501) (lf 106501)) (node (lf 31339370061833) (lf 8412724220483030745172) (lf 31339370061833) (lf 31339370061833)) (node (lf 125358554284164) (lf 891797393312530444) (lf 125358554284164) (lf 125358554284164)) (lf 2023603)) (node (node (lf 14161240211) (lf 136349911810076) (lf 14161240211) (lf 14161240211)) (node (lf 97318524477583) (lf 7986839564) (lf 97318524477583) (lf 97318524477583)) (node (lf 9076798001593970114710) (lf 7305631307199385174030) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 140754468946164)) (node (node (lf 1946378253) (lf 8265105198911463276568) (lf 1946378253) (lf 1946378253)) (node (lf 1368215) (lf 135801497845808) (lf 1368215) (lf 1368215)) (node (lf 6510338129) (lf 8781650062872800903194) (lf 6510338129) (lf 6510338129)) (lf 3547567)) (node (node (lf 10625756967207516209176) (lf 8855301941074556616748) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139100905971885) (lf 8190993954647226564616) (lf 139100905971885) (lf 139100905971885)) (node (lf 1621361844068057128) (lf 96764271657008) (lf 1621361844068057128) (lf 1621361844068057128)) (lf 3359031))) (node (node (node (lf 10134560903) (lf 3219847) (lf 10134560903) (lf 10134560903)) (node (lf 828759099802157192) (lf 9150666050922397696102) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 745539) (lf 792723697592205324) (lf 745539) (lf 745539)) (lf 16712114357)) (node (node (lf 10268893319) (lf 98967723868206) (lf 10268893319) (lf 10268893319)) (node (lf 11216124835161333678124) (lf 1112497969141694478) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1549304248956256280) (lf 846754800640425998) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 9445881521099734106334)) (node (node (lf 103914654638235) (lf 8855211860285916020764) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953526425) (lf 135802974470214) (lf 12953526425) (lf 12953526425)) (node (lf 141302345490593) (lf 8191246169420499304480) (lf 141302345490593) (lf 141302345490593)) (lf 3244303)) (node (node (lf 811043) (lf 8855446056262632734764) (lf 811043) (lf 811043)) (node (lf 8523341855) (lf 8191075019440519381000) (lf 8523341855) (lf 8523341855)) (node (lf 69826572574827) (lf 999902477678149692) (lf 69826572574827) (lf 69826572574827)) (lf 3162439))) (node (node (node (lf 92919001325703) (lf 1008889885857701912) (lf 92919001325703) (lf 92919001325703)) (node (lf 7315234853) (lf 98415418376200) (lf 7315234853) (lf 7315234853)) (node (lf 184724396580942) (lf 1153018270220419084) (lf 184724396580942) (lf 184724396580942)) (lf 2023639)) (node (node (lf 3825410057) (lf 16107765872) (lf 3825410057) (lf 3825410057)) (node (lf 417827) (lf 98416626204698) (lf 417827) (lf 417827)) (node (lf 12839492374438441861204) (lf 1071934784022478862) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 70926889525313)) (node (node (lf 86441664369572614550798358) (lf 8855392004271011168284) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 9224227824150620029082) (lf 140749501890640) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852564517) (lf 6936768495413189017636) (lf 7852564517) (lf 7852564517)) (lf 3326235)) (node (node (lf 99517413531813) (lf 1035937877538422836) (lf 99517413531813) (lf 99517413531813)) (node (lf 70922862469153) (lf 8191246156226359771144) (lf 70922862469153) (lf 70922862469153)) (node (lf 1974385) (lf 108858899660870) (lf 1974385) (lf 1974385)) (lf 3293521)))) (node (node (node (node (lf 9518817198302440767492) (lf 3514795) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15503515811) (lf 1117015866312949856) (lf 15503515811) (lf 15503515811)) (node (lf 141300197630113) (lf 846754799297871884) (lf 141300197630113) (lf 141300197630113)) (node (lf 16175186096) (lf 1153043558988234844) (lf 16175186096) (lf 16175186096))) (node (node (lf 9961593105864873598982) (lf 116558433779736) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 3288719399) (lf 7986610188) (lf 3288719399) (lf 3288719399)) (node (lf 16376307922) (lf 7248510988) (lf 16376307922) (lf 16376307922)) (lf 70926889607261)) (node (node (lf 10404369013426366930962) (lf 8855211858086892765208) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 93696104730989123072213014) (lf 90165322604580) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202833862815) (lf 891797394789285914) (lf 140202833862815) (lf 140202833862815)) (lf 141303419248833)) (node (node (lf 18144022470681) (lf 1117002670025932840) (lf 18144022470681) (lf 18144022470681)) (node (lf 95509714830349899919622172) (lf 74772159496200) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 8121016421) (lf 8781650068370359042084) (lf 8121016421) (lf 8121016421)) (lf 3309867))) (node (node (node (lf 1122437) (lf 3285391) (lf 1122437) (lf 1122437)) (node (lf 97318121824421) (lf 9298276022413756923988) (lf 97318121824421) (lf 97318121824421)) (node (lf 12027736546106338197510) (lf 84669643309068) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1859795)) (node (node (lf 10182836931263069306884) (lf 94569274638376) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 131403519221903) (lf 130849870561292) (lf 131403519221903) (lf 131403519221903)) (node (lf 8120967255) (lf 6493992582353198022670) (lf 8120967255) (lf 8120967255)) (lf 140754468896956)) (node (node (lf 51129237069837) (lf 8855464059666025971736) (lf 51129237069837) (lf 51129237069837)) (node (lf 1515577) (lf 103359462211635) (lf 1515577) (lf 1515577)) (node (lf 53332689952801) (lf 8781388857392947822624) (lf 53332689952801) (lf 53332689952801)) (lf 3227913)) (node (node (lf 123705863938201) (lf 963880282963492908) (lf 123705863938201) (lf 123705863938201)) (node (lf 9298023808194401697948) (lf 6936669400828223897608) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 893035) (lf 96764271755312) (lf 893035) (lf 893035)) (lf 3359035))) (node (node (node (lf 11208351879) (lf 3539325) (lf 11208351879) (lf 11208351879)) (node (lf 1342104577880981538) (lf 74770213339144) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 5436465223) (lf 90166127788044) (lf 5436465223) (lf 5436465223)) (lf 16443547861)) (node (node (lf 10671546503) (lf 131953073193006) (lf 10671546503) (lf 10671546503)) (node (lf 132503030849705) (lf 135799216144398) (lf 132503030849705) (lf 132503030849705)) (node (lf 6241869851) (lf 891790797719519246) (lf 6241869851) (lf 6241869851)) (lf 70927023841401)) (node (node (lf 12617777309) (lf 8855220867485170778140) (lf 12617777309) (lf 12617777309)) (node (lf 16711622809) (lf 12013240400) (lf 16711622809) (lf 16711622809)) (node (lf 17181712544) (lf 999887084515360800) (lf 17181712544) (lf 17181712544)) (lf 3178773)) (node (node (lf 1351717) (lf 9150611975841031946284) (lf 1351717) (lf 1351717)) (node (lf 12819325103) (lf 738665111048454152) (lf 12819325103) (lf 12819325103)) (node (lf 110620845065368920025317422) (lf 999902477678247996) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3293511))) (node (node (node (lf 110512261243017) (lf 1080950779504255006) (lf 110512261243017) (lf 110512261243017)) (node (lf 33538393350181) (lf 78073311641612) (lf 33538393350181) (lf 33538393350181)) (node (lf 184725470445649) (lf 999902477677985804) (lf 184725470445649) (lf 184725470445649)) (lf 991289)) (node (node (lf 87971199107208) (lf 136354475212896) (lf 87971199107208) (lf 87971199107208)) (node (lf 1466531) (lf 806234503990509600) (lf 1466531) (lf 1466531)) (node (lf 12839492374438441811996) (lf 1152999578523238414) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 70926620958785)) (node (node (lf 88521357615247) (lf 9298167905236374257692) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738222026797) (lf 135804584968284) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892455) (lf 792723701618835492) (lf 1892455) (lf 1892455)) (lf 3522847)) (node (node (lf 125905424130181) (lf 1035937877941076026) (lf 125905424130181) (lf 125905424130181)) (node (lf 96718788228421268019740704) (lf 74772965359624) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7584211025) (lf 8781650087062056714310) (lf 7584211025) (lf 7584211025)) (lf 3227993)))) (node (node (node (node (lf 1204359) (lf 3211625) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 1117018065336205412) (lf 1384489) (lf 1384489)) (node (lf 9445602263833815416992) (lf 999877188910170124) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 2023669) (lf 1153043558988349534) (lf 2023669) (lf 2023669))) (node (node (lf 11678236815) (lf 94568469331996) (lf 11678236815) (lf 11678236815)) (node (lf 26941189316623) (lf 7986708492) (lf 26941189316623) (lf 26941189316623)) (node (lf 6376054807) (lf 1071978764487606284) (lf 6376054807) (lf 6376054807)) (lf 70926889492541)) (node (node (lf 102265185861787) (lf 1008916277895102488) (lf 102265185861787) (lf 102265185861787)) (node (lf 1515671) (lf 1112511164757819428) (lf 1515671) (lf 1515671)) (node (lf 139653010940062) (lf 999883785980477466) (lf 139653010940062) (lf 139653010940062)) (lf 9482770504547611443392)) (node (node (lf 53330676293663) (lf 9150611973642008690728) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557187741) (lf 1071931485486940168) (lf 106115557187741) (lf 106115557187741)) (node (lf 8121016361) (lf 9445579739234849751088) (lf 8121016361) (lf 8121016361)) (lf 3178801))) (node (node (node (lf 1543577607) (lf 3391859) (lf 1543577607) (lf 1543577607)) (node (lf 97318121808009) (lf 8855464099248444571744) (lf 97318121808009) (lf 97318121808009)) (node (lf 117661167575174) (lf 846764694902669324) (lf 117661167575174) (lf 117661167575174)) (lf 8121131061)) (node (node (lf 10182981059645553131524) (lf 98967589650476) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 1071961176731410598) (lf 806229005224329230) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6510256153) (lf 738668410388643854) (lf 6510256153) (lf 6510256153)) (lf 115457138711704186634747966)) (node (node (lf 6241394717) (lf 8855193845887406506012) (lf 6241394717) (lf 6241394717)) (node (lf 4362543145) (lf 103366106382396) (lf 4362543145) (lf 4362543145)) (node (lf 6510321697) (lf 8191147090228696973344) (lf 6510321697) (lf 6510321697)) (lf 3178765)) (node (node (lf 8265006124671624773784) (lf 1117002670294368300) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 4362592303) (lf 8191047997842755108872) (lf 4362592303) (lf 4362592303)) (node (lf 68727060930605) (lf 1071953475720282160) (lf 68727060930605) (lf 68727060930605)) (lf 3309885))) (node (node (node (lf 7305658333200028598407) (lf 3441023) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1342130966965370914) (lf 806229004821676040) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 6375989319) (lf 1153011673150554124) (lf 6375989319) (lf 6375989319)) (lf 2023543)) (node (node (lf 1253401) (lf 102266661453876) (lf 1253401) (lf 1253401)) (node (lf 8855301943827497320616) (lf 98415821029390) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6107586587) (lf 9445624756539425865742) (lf 6107586587) (lf 6107586587)) (lf 70927023808609)) (node (node (lf 18144022421519) (lf 8265006121918684200988) (lf 18144022421519) (lf 18144022421519)) (node (lf 4228341787) (lf 122057803939920) (lf 4228341787) (lf 4228341787)) (node (lf 15504007331) (lf 999887084515459104) (lf 15504007331) (lf 15504007331)) (lf 3293461)) (node (node (lf 88255274378863047984037892) (lf 9372080991117006307372) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325167) (lf 8191147077034557440008) (lf 17114325167) (lf 17114325167)) (node (lf 132507192058031) (lf 1153024867290677308) (lf 132507192058031) (lf 132507192058031)) (lf 3244363))) (node (node (node (lf 7379454317793297612932) (lf 1080966172667043898) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59927477755949) (lf 98417028366348) (lf 59927477755949) (lf 59927477755949)) (node (lf 14430150867) (lf 108857020432396) (lf 14430150867) (lf 14430150867)) (lf 136905708437688)) (node (node (lf 101165808427144) (lf 136354877866086) (lf 101165808427144) (lf 101165808427144)) (node (lf 7852204085) (lf 1112497970349654048) (lf 7852204085) (lf 7852204085)) (node (lf 53332690034719) (lf 8191075029336124031002) (lf 53332690034719) (lf 53332690034719)) (lf 116061638510494949099438144)) (node (node (lf 105014166282383) (lf 9298185919634883772444) (lf 105014166282383) (lf 105014166282383)) (node (lf 33539064504349) (lf 135804585082974) (lf 33539064504349) (lf 33539064504349)) (node (lf 7449927719) (lf 891802891542118436) (lf 7449927719) (lf 7449927719)) (lf 3277089)) (node (node (lf 8412490009117514285188) (lf 8855446067257749012544) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115691323553) (lf 1152996279988125704) (lf 106115691323553) (lf 106115691323553)) (node (lf 8657969261) (lf 122052099670096) (lf 8657969261) (lf 8657969261)) (lf 3178845))))) (node (node (node (node (node (lf 548869) (lf 3342685) (lf 548869) (lf 548869)) (node (lf 3154452519) (lf 1080980472224153684) (lf 3154452519) (lf 3154452519)) (node (lf 141300197728441) (lf 8781650052977196253192) (lf 141300197728441) (lf 141300197728441)) (node (lf 62129722499121) (lf 1071978764487606352) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 147337511141389) (lf 138551887888451) (lf 147337511141389) (lf 147337511141389)) (node (lf 59927477723149) (lf 103366105989132) (lf 59927477723149) (lf 59927477723149)) (node (lf 6241820755) (lf 1153030364848504844) (lf 6241820755) (lf 6241820755)) (lf 8389615675)) (node (node (lf 50031738724379) (lf 6346382606463792283672) (lf 50031738724379) (lf 50031738724379)) (node (lf 134702591025317) (lf 999887084515123232) (lf 134702591025317) (lf 134702591025317)) (node (lf 69825364451359) (lf 8781388854094412939290) (lf 69825364451359) (lf 69825364451359)) (lf 141304358904033)) (node (node (lf 122606218076303) (lf 9372062967922403770396) (lf 122606218076303) (lf 122606218076303)) (node (lf 35738221977629) (lf 639585914816921608) (lf 35738221977629) (lf 35738221977629)) (node (lf 131407143526567) (lf 90166128148516) (lf 131407143526567) (lf 131407143526567)) (lf 3309861))) (node (node (node (lf 872488965) (lf 3244397) (lf 872488965) (lf 872488965)) (node (lf 3288670245) (lf 8265105231896812109908) (lf 3288670245) (lf 3288670245)) (node (lf 1646725) (lf 738675003700232204) (lf 1646725) (lf 1646725)) (lf 2056439)) (node (node (lf 1812127763) (lf 116558702215196) (lf 1812127763) (lf 1812127763)) (node (lf 7449600047) (lf 135804584968204) (lf 7449600047) (lf 7449600047)) (node (lf 1108007568553951382) (lf 693632413309550606) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 114852675792889672658288700)) (node (node (lf 18143888236557) (lf 7896161310237346398232) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564839) (lf 96762392371248) (lf 1564839) (lf 1564839)) (node (lf 53332690051153) (lf 84669643849754) (lf 53332690051153) (lf 53332690051153)) (lf 3293443)) (node (node (lf 10625756950164884652056) (lf 7084360466799689891884) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115557073053) (lf 7305550239107557474312) (lf 106115557073053) (lf 106115557073053)) (node (lf 1621361844068073572) (lf 8781541988576371720240) (lf 1621361844068073572) (lf 1621361844068073572)) (lf 3391797))) (node (node (node (lf 4764917767) (lf 3252619) (lf 4764917767) (lf 4764917767)) (node (lf 792726454291169416) (lf 8855473108646722584676) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 13490503816) (lf 87968178241548) (lf 13490503816) (lf 13490503816)) (lf 16980582645)) (node (node (lf 84023517438318590189256710) (lf 131952938975276) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35737416622121) (lf 891790796242968590) (lf 35737416622121) (lf 35737416622121)) (node (lf 12691900407449786155032) (lf 792711606990929934) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 141304358756543)) (node (node (lf 6241361933) (lf 900814493943431196) (lf 6241361933) (lf 6241361933)) (node (lf 12416622761) (lf 135802974339142) (lf 12416622761) (lf 12416622761)) (node (lf 6510223393) (lf 9445579730438756728864) (lf 6510223393) (lf 6510223393)) (lf 3326221)) (node (node (lf 303139) (lf 8265105209906579554348) (lf 303139) (lf 303139)) (node (lf 8523341883) (lf 7305631303900850290696) (lf 8523341883) (lf 8523341883)) (node (lf 13429788193594314358828) (lf 8781541995173441486908) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3506497))) (node (node (node (lf 1188972292462395396) (lf 12885450816) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 7315267629) (lf 98415418146824) (lf 7315267629) (lf 7315267629)) (node (lf 7449731087) (lf 999895880608120844) (lf 7449731087) (lf 7449731087)) (lf 2040055)) (node (node (lf 204809) (lf 123158187999296) (lf 204809) (lf 204809)) (node (lf 1466419) (lf 846775146571595802) (lf 1466419) (lf 1466419)) (node (lf 53332555767837) (lf 1152999578523009038) (lf 53332555767837) (lf 53332555767837)) (lf 70926889590881)) (node (node (lf 52228882882575) (lf 1117002669220626460) (lf 52228882882575) (lf 52228882882575)) (node (lf 138001528610971) (lf 16576774224) (lf 138001528610971) (lf 138001528610971)) (node (lf 59930162520101) (lf 8781650066171335786528) (lf 59930162520101) (lf 59930162520101)) (lf 3244315)) (node (node (lf 125905424130211) (lf 7084387492795500675124) (lf 125905424130211) (lf 125905424130211)) (node (lf 70922862567473) (lf 9445579717244617195528) (lf 70922862567473) (lf 70922862567473)) (node (lf 139654084812974) (lf 1071965570347958342) (lf 139654084812974) (lf 139654084812974)) (lf 3211601)))) (node (node (node (node (lf 286739) (lf 3293535) (lf 286739) (lf 286739)) (node (lf 11745435815) (lf 1080981571735781462) (lf 11745435815) (lf 11745435815)) (node (lf 106115288670369) (lf 720654007852449804) (lf 106115288670369) (lf 106115288670369)) (node (lf 70926083956785) (lf 1153052355081388112) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 1216014782356905990) (lf 92369177608216) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 12617883812) (lf 135802974158860) (lf 12617883812) (lf 12617883812)) (node (lf 761941) (lf 130849266335756) (lf 761941) (lf 761941)) (lf 17114816699)) (node (node (lf 10404224882845128286226) (lf 7822194189957278826520) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1098979476296319140) (lf 806241101328810020) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 105785658228184424395685918) (lf 846761397710192666) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 141304224686273)) (node (node (lf 8191210140627843104918) (lf 1026930677478359080) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 33538661785629) (lf 792708304429219848) (lf 33538661785629) (lf 33538661785629)) (node (lf 1108012517094375590) (lf 90167201988644) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3195179))) (node (node (node (lf 2483134469) (lf 3162479) (lf 2483134469) (lf 2483134469)) (node (lf 3825606697) (lf 8855446078252865290324) (lf 3825606697) (lf 3825606697)) (node (lf 1630279) (lf 84667764260876) (lf 1630279) (lf 1630279)) (lf 2056419)) (node (node (lf 945853788618670227) (lf 138548935098396) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 131403519221927) (lf 16576774156) (lf 131403519221927) (lf 131403519221927)) (node (lf 6510272597) (lf 720654011073822734) (lf 6510272597) (lf 6510272597)) (lf 1153060609606975676)) (node (node (lf 4093878299) (lf 9150548914451132366872) (lf 4093878299) (lf 4093878299)) (node (lf 2023591) (lf 98418102599728) (lf 2023591) (lf 2023591)) (node (lf 8657838175) (lf 7305649331493499338784) (lf 8657838175) (lf 8657838175)) (lf 3383707)) (node (node (lf 88521357631641) (lf 9150449846254446313516) (lf 88521357631641) (lf 88521357631641)) (node (lf 139100905906333) (lf 639585921125171208) (lf 139100905906333) (lf 139100905906333)) (node (lf 7449976939) (lf 1071953475720052784) (lf 7449976939) (lf 7449976939)) (lf 3408183))) (node (node (node (lf 11208302727) (lf 3375485) (lf 11208302727) (lf 11208302727)) (node (lf 3154485283) (lf 9298276037806919712880) (lf 3154485283) (lf 3154485283)) (node (lf 876611) (lf 846766893925957644) (lf 876611) (lf 876611)) (lf 16980549861)) (node (node (lf 14429659287) (lf 102266258800686) (lf 14429659287) (lf 14429659287)) (node (lf 11216124835161333661736) (lf 78070694699022) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 6376104027) (lf 846754801445732366) (lf 6376104027) (lf 6376104027)) (lf 9445881521099734106302)) (node (node (lf 10738704538) (lf 9150359765465805717532) (lf 10738704538) (lf 10738704538)) (node (lf 16711688377) (lf 1071965574978715718) (lf 16711688377) (lf 16711688377)) (node (lf 17181712606) (lf 891800694397911072) (lf 17181712606) (lf 17181712606)) (lf 3260687)) (node (node (lf 11208532131) (lf 9150593961442522431532) (lf 11208532131) (lf 11208532131)) (node (lf 12953575599) (lf 720650714417987592) (lf 12953575599) (lf 12953575599)) (node (lf 69826438324327) (lf 103361341423676) (lf 69826438324327) (lf 69826438324327)) (lf 3211591))) (node (node (node (lf 110511187370119) (lf 711654507528044572) (lf 110511187370119) (lf 110511187370119)) (node (lf 4094009357) (lf 1071955126732570632) (lf 4094009357) (lf 4094009357)) (node (lf 184725470322766) (lf 891816085010481164) (lf 184725470322766) (lf 184725470322766)) (lf 2039929)) (node (node (lf 88520954929289) (lf 126458199326806) (lf 88520954929289) (lf 88520954929289)) (node (lf 417811) (lf 1112511164086730778) (lf 417811) (lf 417811)) (node (lf 12839366271999406669852) (lf 1152999578523107342) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 70926889394241)) (node (node (lf 86441664369572614550765582) (lf 8412724189696705167388) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1126004372998078618) (lf 122052099670067) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15369789605) (lf 7305703376888051138596) (lf 15369789605) (lf 15369789605)) (lf 3359007)) (node (node (lf 95119098552453) (lf 8855446060660679245876) (lf 95119098552453) (lf 95119098552453)) (node (lf 96718788228421268288241712) (lf 891787500258377736) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7584211053) (lf 1071965570348056646) (lf 7584211053) (lf 7584211053)) (lf 3342673)))) (node (node (node (node (lf 1106053) (lf 3342691) (lf 1106053) (lf 1106053)) (node (lf 15503581351) (lf 1135030264822464608) (lf 15503581351) (lf 15503581351)) (node (lf 7121298999747529801888) (lf 891790796242665484) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 140753663541424) (lf 130849266565212) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 95668115988614) (lf 123155503644696) (lf 95668115988614) (lf 95668115988614)) (node (lf 4228259887) (lf 16576544780) (lf 4228259887) (lf 4228259887)) (node (lf 1761367) (lf 130849266434060) (lf 1761367) (lf 1761367)) (lf 68727732019293)) (node (node (lf 10404369013426501148690) (lf 9150359763266782461976) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1515699) (lf 98417297195044) (lf 1515699) (lf 1515699)) (node (lf 140202699579551) (lf 8191246166121964421146) (lf 140202699579551) (lf 140202699579551)) (lf 9482770506747171700928)) (node (node (lf 35736342749213) (lf 8855401018067335692328) (lf 35736342749213) (lf 35736342749213)) (node (lf 95509714816837451367415836) (lf 74772964802568) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 6913040425) (lf 846773492338098224) (lf 6913040425) (lf 6913040425)) (lf 3326251))) (node (node (node (lf 1351813) (lf 3309935) (lf 1351813) (lf 1351813)) (node (lf 92919941079177) (lf 8855446079352376918102) (lf 92919941079177) (lf 92919941079177)) (node (lf 98531217821735768159698950) (lf 1071941381091704844) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1859763)) (node (node (lf 10182981046451145162756) (lf 13423149096) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 131403384938639) (lf 135805658841100) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510272537) (lf 6936714440123032567822) (lf 6510272537) (lf 6510272537)) (lf 2089087)) (node (node (lf 51131384569883) (lf 900812294920142876) (lf 51131384569883) (lf 51131384569883)) (node (lf 4362543157) (lf 103366106153020) (lf 4362543157) (lf 4362543157)) (node (lf 70925010329633) (lf 7305703374689027883040) (lf 70925010329633) (lf 70925010329633)) (lf 3260681)) (node (node (lf 123708011454617) (lf 1008916279237279788) (lf 123708011454617) (lf 123708011454617)) (node (lf 9298010295745849426076) (lf 7305604282303086018568) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 909419) (lf 1071953475720151088) (lf 909419) (lf 909419)) (lf 3391803))) (node (node (node (lf 13355835527) (lf 3359103) (lf 13355835527) (lf 13355835527)) (node (lf 1342130966160048162) (lf 98415417589768) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 6376005711) (lf 999889283538255884) (lf 6376005711) (lf 6376005711)) (lf 16443547829)) (node (node (lf 14429708439) (lf 136351119769646) (lf 14429708439) (lf 14429708439)) (node (lf 132503030833321) (lf 98415820898318) (lf 132503030833321) (lf 132503030833321)) (node (lf 6376087635) (lf 8191246159524894654478) (lf 6376087635) (lf 6376087635)) (lf 70927023841377)) (node (node (lf 1302559) (lf 6862999529118679597084) (lf 1302559) (lf 1302559)) (node (lf 9150449853405299277976) (lf 7986708560) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6913040483) (lf 87968178634784) (lf 6913040483) (lf 6913040483)) (lf 3195157)) (node (node (lf 55528894308389) (lf 9150666019036560490540) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819325087) (lf 738665111853760520) (lf 12819325087) (lf 12819325087)) (node (lf 110621361578709332567638062) (lf 103361341521980) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3342663))) (node (node (node (lf 756688309476966532) (lf 837764093187670060) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 26941055082509) (lf 135799215603724) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 103361341259788) (lf 6107603027) (lf 6107603027)) (lf 141303956283577)) (node (node (lf 101165808427158) (lf 139653010145376) (lf 101165808427158) (lf 101165808427158)) (node (lf 1466515) (lf 806241101060374560) (lf 1466515) (lf 1466515)) (node (lf 1826911) (lf 7305631313796454940698) (lf 1826911) (lf 1826911)) (lf 70926084087873)) (node (node (lf 105014166282395) (lf 8486529180390187106332) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738222026781) (lf 12013371484) (lf 35738222026781) (lf 35738222026781)) (node (lf 7449927779) (lf 846766895268331556) (lf 7449927779) (lf 7449927779)) (lf 3178785)) (node (node (lf 99517413499013) (lf 8855446063959214129210) (lf 99517413499013) (lf 99517413499013)) (node (lf 96718788228420168508112928) (lf 999873890375827464) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 7584210993) (lf 9445732873716808532038) (lf 7584210993) (lf 7584210993)) (lf 3277145)))) (node (node (node (node (lf 1335431) (lf 3228009) (lf 1335431) (lf 1335431)) (node (lf 26940786663461) (lf 1080990367828803686) (lf 26940786663461) (lf 26940786663461)) (node (lf 581699) (lf 78072573444108) (lf 581699) (lf 581699)) (lf 2056437)) (node (node (lf 95668115988614) (lf 95667980976156) (lf 95668115988614) (lf 95668115988614)) (node (lf 61026184060943) (lf 16576643084) (lf 61026184060943) (lf 61026184060943)) (node (lf 52232641372183) (lf 1153043558988234764) (lf 52232641372183) (lf 52232641372183)) (lf 70926889361469)) (node (node (lf 102265051635858) (lf 1026930676404617240) (lf 102265051635858) (lf 102265051635858)) (node (lf 2023609) (lf 98417297424420) (lf 2023609) (lf 2023609)) (node (lf 1144037465621446814) (lf 84669643751450) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 9482761497348356702400)) (node (node (lf 53328528777241) (lf 8855473075661373751336) (lf 53328528777241) (lf 53328528777241)) (node (lf 103916399665309) (lf 1152996279987568648) (lf 103916399665309) (lf 103916399665309)) (node (lf 8121098341) (lf 891809488611885104) (lf 8121098341) (lf 8121098341)) (lf 3211569))) (node (node (node (lf 2617319431) (lf 3424627) (lf 2617319431) (lf 2617319431)) (node (lf 101716168319113) (lf 9298185957018279116896) (lf 101716168319113) (lf 101716168319113)) (node (lf 126457260597382) (lf 891800691847462924) (lf 126457260597382) (lf 126457260597382)) (lf 8389566565)) (node (node (lf 10182981059645553180676) (lf 102266124582956) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 1071953480082833550) (lf 806232303759261710) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8120868889) (lf 738668411462385678) (lf 8120868889) (lf 8120868889)) (lf 115457138711704186634616894)) (node (node (lf 33537319477261) (lf 9150341751067296202780) (lf 33537319477261) (lf 33537319477261)) (node (lf 4362543129) (lf 108857020432435) (lf 4362543129) (lf 4362543129)) (node (lf 70925010313297) (lf 7305757417884556427296) (lf 70925010313297) (lf 70925010313297)) (lf 3195149)) (node (node (lf 1008911880453079196) (lf 7896161321232462676012) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4362592287) (lf 693629116653715464) (lf 4362592287) (lf 4362592287)) (node (lf 13429788193594314408036) (lf 891816085681651772) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3350935))) (node (node (node (lf 1122313) (lf 3506559) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 806232303356608520) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 846773490995822604) (lf 7449731143) (lf 7449731143)) (lf 991351)) (node (node (lf 204823) (lf 105565196386356) (lf 204823) (lf 204823)) (node (lf 1080961229026328744) (lf 1071955127135223822) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 8255135771) (lf 78071500242958) (lf 8255135771) (lf 8255135771)) (lf 70927023808577)) (node (node (lf 34636831121423) (lf 8855301932278463594524) (lf 34636831121423) (lf 34636831121423)) (node (lf 8254873627) (lf 122053777408080) (lf 8254873627) (lf 8254873627)) (node (lf 126459139874978) (lf 87968178733088) (lf 126459139874978) (lf 126459139874978)) (lf 3326229)) (node (node (lf 88255274414894044026257412) (lf 1035937877135769646) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325151) (lf 792708308456046600) (lf 17114325151) (lf 17114325151)) (node (lf 140203907735727) (lf 9445804925813288452156) (lf 140203907735727) (lf 140203907735727)) (lf 3260747))) (node (node (node (lf 900812294652502150) (lf 109964048228416) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 59926672416781) (lf 98417296834572) (lf 59926672416781) (lf 59926672416781)) (node (lf 14295916691) (lf 108857825738764) (lf 14295916691) (lf 14295916691)) (lf 140754200477880)) (node (node (lf 1269787) (lf 136355548954736) (lf 1269787) (lf 1269787)) (node (lf 4094074917) (lf 87966299349024) (lf 4094074917) (lf 4094074917)) (node (lf 69825498701911) (lf 720660610022637594) (lf 69825498701911) (lf 69825498701911)) (lf 141304359002361)) (node (node (lf 122606352326799) (lf 9150620974244193681436) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723570860085) (lf 1112519964743286878) (lf 68723570860085) (lf 68723570860085)) (node (lf 6912794663) (lf 891802892347424804) (lf 6912794663) (lf 6912794663)) (lf 3293473)) (node (node (lf 8412526037914533249156) (lf 9150593972437638709312) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197744817) (lf 999873890375925768) (lf 141300197744817) (lf 141300197744817)) (node (lf 7584194641) (lf 7248511056) (lf 7584194641) (lf 7584194641)) (lf 3195229))))))
set_option maxRecDepth 524288 in
private def p30737 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x87404f8017003e012c5f78027044a02146c1874510221ef41cc814b1bd90e661cc82f9051a07e2785c54508e93bfe77f8f0980960262783c13f010d3c1604387470f7e1fbc23a4dc79b921b0c6e34f01889637cc7808dc29e07112c6a78d3f1e0309f42e14eff8e7e209422585c317de320c77ec02701093bee23a82cf1df33b543f64ef788963b7228cc66d0cd21482234c66d0cd2146207ec3230c6e1632061c54708d2116c07e80c30a723bdc23480571dc215146b14ef78a7211a422a85451be13bae013806688d3030c2348eea9deb353c76c8c3e9dd714e47754eed82fe061c67b4eeb88aa116422d85231bde3354361851d02fe151c6a54ea5824e3a947674ee3906a1da2234c54701863b8c234845908b63bac776853919da3bce02b80989ddb116422d853919da05fc6b04eeb88b6148c361851d1dda14e477881331dd53bc67788cb1030e33ea778c17f02f232a2776c539199e05fc6a14eeb8892148c361851d02ae116c29c8eeb1dd93bbe30885e69ddb357c0bf8cea9dd70a1c774c0871dcf1cf442587631dcb0d6c0894ee38186116422d8523103614e464b85470d86310c0bf851c90431b0c28e481b8a72306a234c0c308d2116422d85230a72206c67686c30a3a146433680d70942151c6588ad719d610340c08ee3087616142c4843906661aa438c871b06a60d547728611175620846624ee5806a01f2354c6a90d5618ea771c5eb0bc60a4c3088cc504fe39b45d58e6f80a2111421f481b8a46030c29c84691dc61b0c28e851902fe151c40d48b7844e39ba40dc0571abe22dc21c881a916f015c21f85eb088a0a4c15a8bcb116e34ea771c05708b2030c29c85471ac23b860bf80989dbb2dbc0424edb85120b6a76cc6a3050e052c5bac5c31c5a021a5b9c5c308273b1440244018802104c1994b7185ee0bd40114b6f9c5a170a45bc27f1cd9208611888b69037026c2ee88ec8187115c06187b38a72151c6ae40c388ae16ac76e8edb1dc2015c04d8099056a0adc76c805708ae14e40618b7516e22ffc7658035088a03c403c45ab8a72324a061c0270462115422b846908b2112c29c8e1116de2dcc13f80851cda1d1439f8811109a20ac3d188210e661704167806700d6158c1de80c3007e03b426083150b561ecc40d85829dc3115c22d8edf8a7233a276ec45508ae14e46f54edb88ae116429c8e129db314e46d94e6d804e08c47364ed78e3e177c38c4ed590221e8a769c7ef100e11b422484ee9da3389c21f4ecf805a04e40414ecd80f601e41a880f69d9705ec0be83329d93150423a4ec7805a022471685c09d8b20444154ec3806e10b2760c35101f53afe06984a68da319a4368436985e60da275ec1c71c551d2603287491d77212c3984eb980763ade042873f109a1ccc03247e38fc6114a75ac0851d6711b4758c7470f7e1fba1b4c3d706d13abe042874100ce3ab64238734869f199c1a7467f8cce19fa384c84d10490f4e1e9870908350d861758360831b032c0c6831901ed215e42c88569d571f0c1f7467b8cce0d4c33d4ea989b605940884ea78652106a752c73d10961d8c751c0a502213a863e688229d3f044474ece310e793a6e23e84a89d331f44423874c9d2f202442587e48f5321243d447b590b21ed274ac2110b1d3a4e333867a87bb0f742f2493382da0c5449987708f570524618472d8e5a1eaa745c66b1d150c4617883109d2304c46124e8f834e1cfc746c84d0ef118be31786ac8f931cb43e4483b8cce19341a5867a8e5f1cbc41d861a9d17156c2c747c38f861e9e42987a68f5b1cbc3d6831490331f0442c881890371cb440d430f85e20c3a744c26b04da31a2743cd7504e63132742c273058316d42e142bf857e0c9c16044bb922e12ec487475b839e086a35ac8350eb50c2e178830a8d631ad430f86b09d0719b4067847d094d3a063338649125539fe31785729cfb0bcc1b44e778cce39da73dc6510d650fd61de83f51c870c5472187c0925b199c4964e798cd608542ae858c883b187c318849481fb1074677853919cd03d607e831d01e910762a2853b19bd106620e8319083139de1a9864b0cf939d61a8824a882310441ff83328e531ca4410434f869e19fa3cdc2ab062a1e6c499c8490f6124be33383530cfd2076412884d103909361088590848f091c18d824c92570d4c33e4929925224ac49784af126539ce1aa867e925b0d5433e4929924e24b42588928924f12d425d89269ce3192433c4e6f805e09dc736c0851cd70b2c734c73f109a1e7a733c099013601ec03c80d707b60d447134e6590961e32731c231059539863a18e5f906a200a72ec02b0456019a72dc7290f291e1e40887868f1f21343c74e59853e024272bc0911c5f38bc3c74e2b805e38ac0424e558082019a729c5b70536095a728c07b00f2393e1a882449c9b214c41e47cd90961f32725c5f30b8139262da85c09c8f0c0c722c3150f4a390e42c87ac9c8308f403d4e3f81c6069a71ec78d10961cf271dc045012126e62bd89b89c73112c12b4e378e7a38d642587489c6703bc1994e3190961d8a717c84d0e9538b641588110e8938ae0ee8e298e821e1642387849c4f19ac1088332949b0e8c0aa41f583ce07d401149a19c4a29342d089a09c4b164c2cb89a29c47164c5114e218422163270fc0cf094d07be0f181ef0045) (ReplayFast.packedGroup 6 0x106408b80a91056115413183e7135a3b9c77a8e0c9dcf02a408b84551e1e3bd464849ad88aa3b9c35189ad19193b9e22a8c89135b009c043873f109a1ccc1ca495381ba02da415c44b08aa117c7ab8e0a8f2b11f431d46bb9e3e170a1cac2311ca902a608b8455072a35046388139022e11541ca8c711b9e09fc22f8dd1166a11746e68461199a2ce4162844b0892021c3a2873d1022212c41587630b86170431f879502ae061c6878111022602a43438dcb02a21a6c6e986c3051a254c35d885b10a6158c41ec83d0c351e562258dcf18e209fc41585c10ac21e543d182c5013a0a4c165828d043a095c0e281c71aee3c8c0fe47938f260452410c01f03f91c5600f81f8872b045c22e845508960e5420ccdfd19163b647024395822e118422a844b072a306466f8ed919c50e5608b84551dda0f944d6811708aa3bb4225827d072a055c0c384190d46170c411882b109620443b187451ea510666448ee71a350e5608b84551dda09f47ad83e5058a0a341ca871508321ac44d8869d0d46380a38ac155128a1c544a64773902a1dca1cac45508be3bb47ac882107293d6e09f814319113d662258f579c023b646474eed8896355c6a98ed918811e4e007825a825304a4617476982ae0a4c77687691e3220d43c949ad991a09ec783874510221e8c1668293013a055c0c38ee71a3d0e561f28455089609f44d68157030e3d5c34e85c3105220ac41a88110f761d147838c2f02520e527abcc911dce348a4d6c27d07ca0b1422f84550896027428e8293135a1a742e18825109a3c6a4d6c419135a383a7aac69d0b8620ac40887451e893b9e094844904f63b9c7834f539e0e30bc0948eec9ea315842e04f4f891e13ba7a6c23101d601aa78ac4ef1b873c743f34d3f904a21343f34117822e36fc63784571b86116c6658f151a7e05fc7848be1004e021439f884d0e6608c47368067052600e404f4d3f98de370469f8f058a8205047824f4b892e13127a4c2cd0f3e3d1e426873f1e8b05140434757909a1d5a39ac8470e6a01aa7a1c2931cd93ca63a1877d03593c0607280b68eb3211c3ac4ee5814a045274dc20f057937ee1188df181ce01ae014806a86d70bcc1b54cdd8ec6212c3bb47818f7e1e020d4c66d1d35045e08b8f4319ba116c22c845703523d147808ee51be23bd42258dfa9deb05fc7924ee58d3a1a7c6f64cdd9bca1a8c6f041a9822e3d0c66e844908b63bd41f2813f1e0e1d1439e873f1022212c42687a30ec61de416682931e8a3ca404e8157030e06a42a08ee51a293d1666c86a319a93d0e6418f418d4631fa0d4c3e503513ca666e845b08ae353466b8c8107ca3c1c09f87450e7e204442687a30ef20b34149809b013a012c0ab8f2917d93cfe6e28de708c6378a6e2c45908ae37d24d6c5df051a26b208bc1171b8a36fa79ec2670b853cee0718029014a02d26e2ccdd022e371279cc6cb0a3937ee6f98ed91bd537c62258c871bf63b646f84f378d86179a79ac6470d65371663e81451b893aee346836a8f1b3aec3c64f33869a105a798c52909e13c662258f189e5f39944114803906a200c24784f29e5b0a344634f01889637e46428ed91bdd398e14982569b8b112c6f28b7518f9337613e827b19050e561ad8394994b1efc3a341178896116c78a8cdd022e336466585c31046212c3b1845b08ae335c6e28cad02f23294097845b08ae335c0bc8ca502ae11247724dc78266021a6e2c13b07ca2094426877902ae371a08bccdd02ae115c6e2817f02ea370c7808d171046212c3b18449022d371666e81571e2a115c7318dc31b8a34fc0c38d0d0896170c411884b0ec63cae0928eed88923a8a731cf1508ae398c6a68f0107ca2094426879f059a0a4c7768bed1e23012c04d4eed9cc6115c6a68f0107ca2094426877919ba055c795477d906a1df2731cf111e2a33740ab81871dda0f9479681291cc53cb62258d19176e170c0258825013621341498f1b8f3e0b32731c3e50896398c2e18bef0096026c1498f1b059a3c0e3c6884b0f39398e1f28e629ddb3c5466e8f03178e3bb4411804b10961e3478d809a9e3b21343ff4f1199ba061c78a81570896112478885c31e0634641f281291e3a1e7c42687651d453c460ab8823104a212c42687791e220f94795c13b1e53038c0d24f118ec6055c2248eed022f0d6c05281169e1b005c00f83989cc7209442687791b8f151c0d44cdd88b6116478a845708963c346e38cdb19b2335c66e8ccb0d86170c66a8829106a200c7318f2919593bfe10e80769cc711247884dc788b23c5478684570896398c6e18dc91b8a371c2e188291b8220d44018eff1a7e3ca62a6851c9dff11242a0813d09e1398e22c8f151e1a115c77f8f091cc62fb45f88bf31e4b15344104e639e2a115c7948f251e022094426879f013a0a4c7314f29858a1ac430c89009e4b3c5477f854d1e4912a633684a89e4b11644108f249e4f08c40334f259bf23c3c6424f23802e026277fcf151dfd3c862a384749e2315047884f1f9052397c2784f1d84620b3a78dc44b05263c661ad82589dff3bd41f28eff109a1e7c1668f178526027277ac44b1dea352a78ac26304ce3712789c53f08e93c460a184f09e1b112c78685c3104a21343f38f0a9e1f009c77b4f0d88b633646e283e71b8a0b146418eff109a1e7c16682cf0526)) (q (ReplayFast.packedGroup 6 0xefc19e86bf00860c5442e486f9b9e37446e589751f2621bc0a38f7890df0b142d78193166a2ce43a2873d1d8a09cc2e085c30c7e1a6c34b8dd3082a15346e684cf0ec2108c210861b0f92051c437887102d20fca7eace3109aa04547e9c0110ec13f46291854d1ba61a6c7e7c48f09e93f3626a8ee49f27373c0918f931ef13f2e2bd84349f9310d42ea8fc5906e1f527c9c1230a46373c6e885af1b961d143a18ec51cbe3e4c2e1869b1ba615346e684cf1e9d3f0e0198fc492eb372c6e78fc312e93f1e01d80649f87373c0918fc31ef13f1611e80769f87048c6e88dcf0b5e372c3a287411d8a396c3ac8f930b861a6c6e98415038203740a9802d091e02dc050800f1f8304847dfc35904b525d60df84151ba61ac40a3869b0a7625d27dec02701053eee24b851e9f7318046cb4fb7856a026a7dac49b10c5216642c8dce9ed73dac6cb4fb389b620fa7d8c01304ad3ebe5f18fad8076023a7d5c27f1df93ea613f8f9a9f4f0ad404e4fa580763e8e15480909f4300ec0484f9f80ae027a7cecf531f3700b40424f99810a00040484f6b8532024a79ac5b51d770a6412c4e9f8e7a38d43a288370b5e0a7c49380910126141c00687609ccf1a3c1ec836a9c4b0a7c71d4e2382ca3aa46e2c009011d249e2d7829f0bad08e611c82410665218e022843290b317bc6e848538ac20a3412b81c5006e07f2428c091109b002c12b484b853238ea424c51b092e10ca423c03b108b0a640484843813a026415a80571ba2117c6df48418096399a41fc02d1d3d20f622a8f6a906b1154237482f84c23a2240fc4c1124d160e33185828d7f198435f46bd8cc21af221bc41f086d10c620f8430886b107c21a48178b2a389240ac5951c450c0e17483028867107c219481185e63aea3eccf350f9711546e247b98f961ee23bac7cb0ee91efe42487d8862b212418a472b8f7e1caa3cbc7bf0f2d1e263df87888edb1efc3b6475f8f7e1d7a3a9c7bf0ea5191642686448f5f21343d74015909a00523c1c84d0f05138640a84e09013214c41e47fb90a621423dbc8530f6d1e6642c87988edf21643b747f79022218a3dec8110f7911ee41a847a818f20d406347f5906a1fda392c8470e491fc6423881e8fc3211c3fa47d1908e1f423b0c84b0ec10836425820c8e43212c39047df909620ba3eec84b1011191642286448c37210c30d47db9082186a3ecc83f0c35156640b855889c31fec270447b8fe211ea229c7df08a51ec63ee84528f5f1f6c229478b8fc2114a3b0c7d908a50c563d883148e471ebc18a420d8f160832063c761018d005639180148e571cac00a47278e4e0052392c72500291c8639080149c77118471d47138e260d3a74ac66b1d293afe2408ebe9ce7199c7394e718cce39c2495c66712550936335824c8d9b19a4366436f85e60dba367c6690d9d19f6333867c8cf3199c33c40af85ee02ba186c2f10619163e335858e8b1719ac2c54e218cd638822c6c66b0b191646335859083a70bd40e94e1f8cda387a252c66d094912b633684ac894f19b425344ab8cda12aa07ec62d01f9203641a880c9d3f04b40528e9f01113e5e0288033047a3e56222807a9f2709cc6e74f9181ce3e3e013803b00ca1cfc3994f8d8ce623fa7c5c0f1048201da7c4c49b08a610cc3ed884d0f9d1d6e156875a9f0f0ab41994837902220da7c2c5611f0716d41398ec69f031ae42eb4f7f8ad6171a7b8cf710f9d1cfe426873f1ef93dee0268f7a9efb09cc04243fd87fa0acc1714f7b809e0cca7bcc273010d3dde39e8f6e9eeb16bc2eb4f738af6169a7b8c84d0e7e3dbe1398088810300a40404f6b804e3daa7b6c0e70fde019439dc7bf0e753dae04187478e8e1efc3f7846e9ed31f9c7a980829ecf009c7b2c0830e7e2134399808181ce019203fc07f002e02027b1c6a309e13d860208eea9ebf03ac29e81ac9c9b01043dd4203862a186c72687ae83f70a3400dc203003607ea7aec055056e026a7adc18306653cfe00781149e6b3cfc22e845f1c0d04a679a813f02513cd6620813319f13a3638d8f350e391d9642687648fff3a343ff4f0d830e3c327acc23100d53d5e3998f53909a1cfa791c1f1048d3c7e0148e549e1f00a43dd4395804e0e52786c11b1ddb007404c4ee98d46170a773c0270462021473482ce935b123c05b482b8ac207fa1b6c2f307ae0db2412c0410833009c20c80848f7703ac03246bb8896112435186ba8f47150c2784763800a095a1ccc763016e212c3aa411787ca0b32054c11708aa0e640548c7108aa051c6e540a9822e11541cc80a91b9e31c422a8461199a11746e6817f1e122f8c020827f004e021c20cc73f109a1ccc7934399822e118422a839919c630642258ed919bd0e66054811708ba11541cc815702fe05d468e8263191604cc2248ee88733045c22a839907cf05140a48c8887333c2408b84550896106408b845504c611741cc8dfd191638143518f0e8733045c1f3845504c60b143dd8c8d010e1d1440887a30f7a0b341678293043a089404f8d8b002e007c4d683988f77045c05483e708aa20ac13182c5089620943dd4715802e1c52412c4550d3a1a8c77a8e028f773c3c2e188251052213441a879f0f760b341678293043a089404f8f0d18a50f9e784811708aa112c1f38419972a2fd476c8bf887cf045c22a845d0896) (ReplayFast.packedGroup 6 0x117c2bd8430a0533d4c042500f8532403c71d5027814a04b47545025853238ec3a58f5304ca21c2811c7d11001408676a82caa03f126c219501d84d6082e2db81c70415406e2db87aea03319cc37c4fff88ca3ffa80bc02103f9405621a8e991c75404e2dc8258a0233bf47ab8eeaa01f1d2c7a9900d84ca0212804c2310bee4022805c175013d4026073806b0e723b54132829b0595401e0ab8ea3825a3a8a802c2651df9400e0208f65804e051c7b250019eae020a7ffc165011d3ff639e8fa59c6a3e927fdc80b0a153fe67a980888f4f00d43d34ff7801610d27fac23900ed21463a2873d1cb638d44284ff3805e071c0448e3d1ca53fc6425874b1ea6021a7f7c7211fdb1cf40444feb8ab616327d2c4671f493fa614982ca9fcf026402983329fcb1d047f1cead1be108b6233822c9fc3136c3f1876d02213f7e26784ee9c6703c47194dcd899e37327eecca501053f6e2858fd3901a1f4a42fc77310be1afa7e8c7cd0e6102360468c708f4f111402880788c871e9c05b80b50c860c0a393cec50e4d3ee605281310221035606880d500453ebe71a808e9ef73b8c3a7808e9ed717b410e82e29e871a4c2e24e638e12374634d86050b8d373e0e382569b9b14942774dbf8caa15ca6cbc051004535de0578022999b15842f685c097c71a6c30285c296733a0c21e4b3784ce0a6459a874b01212cd63c785b505323ec43d7472b8b6a071c39587e290df1cc43e6843290cf0a6472b8f3490b31f8440048538aae095a421c7fd09dd1f267bd80768aaf1e5c3f1422d80763962046cdcf1b9602341168557108637443e48ccd02fe373422e8dbf00ae3edc7dc47c990863744139844b089211842328dbf1b9a05e46878135010e1f247dc484388c6119c6e6817f1999155e6e58dcf04e621c46e7808d045a155c6e88dcb1086214c66648438aae3744225844908c211946df8dcd0c02365c0a387c98e86397c3a08ead0e8a3b141398f6b0b8a13cc24287c90ac215ac6bb84451d851f265f18027007621622abc5f308ce365c4218ccc845b373c6e5827310e2155c0ab873d166e33340ba822d1a1d155e0468dcf0aae1f24429cfa71f711f266e78dcb04e621c46e785b50f91212620a81c08f931d0c72f87411d5a1d14762873d199a155c6e78dcb011a09cc4248dbf10a61d84003800d0f92171442c8485028e13ca42cc5610ad635dc761844517c6168403347c99b9e1cf46e585570e86397c66688491b7e214c3b0800700261d143c3808d04e616ec42c87c917c521660288445006a18046cb807b043a08f40ee8d768f93373c046873d1b96155c3a18e5f199a214c3b08e3500be3e847d783c91f722ce459a842108461a5c350861b0f921a6c6e98193058a10541f9886690a721bc6e9869b028e14ec7e748499b9e372c39e87431cbe1f3420f80450ec2133c6e681471fa221222abc8590119082e1548256811b372c6e7808d199a09cc10584490896155c0bf81751b9a343c22e81351b7e015c04381751a1e055c3a2873d1cb638c4088800f1cc6026a40cc33f1c851f1640c83f08aaf373c105808d199a210c6cb8f0917c602a402b809f052609cc77e87451daa0b2c1128d77043a112c76285c11cb6214a105cdcf011a33341398dcb0416055c0ba8d0f026a08b439e8086845b372c09a8dcf0b6a25d2105c08d199a372c6e7820b1b2e09fc4388dcf1b960234666820b1b2e09fc3a2873d1d8a08b46e88f0917c6155c2da87c4886f17ac28f8575092e10da3e2c5c30ec21a6c4378dd28aaf107c6df80571e86027a116c7451d8a33341058d9704fe064c2d785c30b821a6c34b86a11e122f8c39e8745106e3b5459a8b39013a026414980570bae175416582cd1b7e155c11683c1083e0fc43b087c509a21efa105cfa71ba209cc43885af166a2ce43a28ca51d8a20dc72d85c30b821a5c350809d0526175c2ea855704ae096400983c70fc6134430d84d50f720d82046cdcb1b9e082c224844b08ce11946e88dcd04e63f4c6cb8fdb02ae05e46878135010e1cf471a8e310222002414c808c9fb709cc438844b08ce37442328dcd04e61d1476285c30d363c946e94fd384e63dac2e1882d194a21c27b5c69b1fa615346e9420b9b96373c139820b166e21c259dc1cf00452cde0ab8dcf0e7a38d47b581571c6a3ebc6e58b3b026a343c2da8b369677055c71a8faf0b6a2cea7ecc4150c220b8a105cdcf04e6372c105887090eb170c22884f0841721d46cb8dcf04fe1d1476282c11b9e16d4105456f8ade15c431d4e439c860fc2105cdcb0416373c34d8dd310de21d46cb873d1c6a32943f1800d108921d61058dcb1b9e09cc2da88749faf1f2430d4fd38d261a6c6e984150c223e56361871a9f271b147bcc0ef047121d616287451d8a32940c98b35167217042e1863f0d361a5c6e984150c2221bc3f18423084221d4440861b077e1f241f9486f899e3c946e6420b9b96373c6e8886f028e082c7bc4b3b82ae25d459b8d0e8417055c2d78b3516721cf41058e351b2e3ebc59b8d0f026a25d259bcb37167605e40bb81731b9a08e42678761083e36fc74fc03500a23e524bace3109aa3f4c088486f9b9e37446e58b35167221bc6cb827f041621c60a3808684170a7c13f85af0e8a1cf474f8ec51daa20dc71a85c305960b3449385d50122024c34d86970416))) (q (q (ReplayFast.packedGroup 6 0x246e48d8d9b050235d248dc27b04ee35ea3fdc68122621a9c396c7fb10b5186e30d872d123a12d4492472d897212dc50a461b9416246c2608a10858f1cb430d4207858e081c1fa409388b6024a8c6c45b19b1462e022846101294626296918788ae11ca8c2c45b08dd21563968854a3071ed442751818b4a166c5104a3988b63302518c66b0cd2178a515c03b00cd24a601d9126903f24a440f8a2b096e12cc5184a2b945612f451c481f897e207c25c8a26a2ff2b7471d8b4aa2fb45f48bf8a1b0b46288a8bfc5a10b4a28728bec993132a167c4c7517b8936319a8bcc60d106945de247916aa2eb16bc22c8760a2e7181c2384eef8d863bba287c157092e143a872d0e508e145c613f85f30b8545be0ab851aa2db055c0e0516b828e44fc8b4ce6109dd459e3f3846ea2cb133c22b87aea2c7011421a51618a7211b28afc12704fe021a8a4cf531c6a4524041515d80f201ec1078e4ea2b71df40d35159994a20e25b7cb6f0111455e0bc851aa2ab09cc7d94841806a11144204fb989aa3ee28a9c48f1b9945461ad87e30f2e09628a7c097055a38ca8a6ceb108e1452e3f2846ca293000404751478b6a096a8a2c46d22871f9c8a0cf53227f00b40a38082a27b0104219458d842e1632109c02316e2084c199513b802e007c1005139857205f404e51378536096289ace811cee10b2495c71d0e36191c49550c9805e15ac86447038d161c0c356513380ae026a898c6810d7944be1e083f0a25b187c3118511094e0ca4368512b877e0fc2894c6071069449e22d846f21ce0242798c4cf1e61449601782850109448e22585c0a24311642fa846ea23f1824237511d850a15ac71550db883e436a88dc6c30bd1446602091179f9617d488851158b52444e39487d4a223434c41a4f6982823da486f510f80720262886c7611046170a885c5e5052638ea81fd03f0fcd442609184f08f77151c87d87baa20f440c75890dea20b32947695103804e44060a08082a1ff3ab472650fd8a8e393487dd0cf08d943e675680809f5f3ebc3984fbf8f1e3d4c2da8273010a00147df811e820f1e3c7a985b504e61ebc0438085020e001412d50f788a643d672f84ec9fdf09ac0e38feea1e700b409680a501061cf43a087cd0eb243c62199083096e02da877cdcd099e4212875cf5321d61f9c23650eb80821cf43a087cd1d5a43aa7b6c0291ed943b607380b6a1d7019425b8432a1d3105417250e388b6438c23650e78ea61fba872c7610fc9438e3f28e351f59438605284d50e55437613690dca1bf150423650dd8bfe16d42b585c1219a1e263c4882ca1af17fc86b50db9f9616bc85250d98fca11aa86bc02b1caa20d4867c73b0fdd20f622a90cf10793af61358ebca003009c80050d58e8a1cf43c387cd086a166c2c981dca19b071c0ee502988aa009c86390292199434e3e887e8a19b010439987cf219943466e184f4a17b3edc02a90bca19f0104041873d0e821f3475690cd886a166c7b050cb8b6a170469f8834a19317047168084a18f009c862c83521873ac404250c189aa1eba7f0c0a51fc142fe0bf8fa6a17b3e9c15a8ecb081e08ec16d503d805240f285dc46f1f3b3e743f350b99c6a1e7285bc00b213942d671a90a690cf099c2308866a167126c28550ad8b6a1f8c3b6879721590b7e10e82dea037117c80d50b19f0e42be0c48098a15b426408850ab8426074a854c5b50ec1429e0228461011d42963e887b0a1471d4c82350a18b6a1eba84fc50b092e10f284ec5b504ce095a84dc5b504ad0f5e08f83d7023521060288840a133003c12b4e5988ce396284bc69b0a8613d284ac2a91c75424e0ab8110a12302dc0048064a11f0294832468f8d1e0f64367508d8fea1f4a845c47d0929413e0b0852b209d422624b86c30a41421e05289ac9fa301040148fcb1fa21eea842ce5f08a53fee3b28ffaa10712bc21950818936283a3b3c7d10ecd41fe10a855d03a5210621e8841087d41f624d89c6a0f7035c2554e4b8b5e392a421ce31108531c63278572811b31c4016808c9e973d2c221507989b641de23187609f0f02647c3809aa0eb120c31d50738ebe201a838c021014207fc17c80b4a0df0adc15c8332a0db012c7e150578312062c1994f8787b63e1a7efc033009639026e5c481095135060ab80989a1f14ac7ef408d98e2372c0468d410282020c3a18e5f0efa1d043ac853d091e039427781a709aa055c82b8d0ea0d70a4c04d506982ae3bca833d0671c9921be726804108ba126c43750678e663d4c7de5041804e410472647b986c21ee430d506582b6136c0885001827240043dd50638b6e095a830c05300aa0cca7e5c45f1f953d6e0c28f5aa0bf399c0904cdd89aa05640888cdd034d3dee26a81591ef6044282bcc71011a35046e5814102aa415a82ec01f03fd416e290851b20b31b0c2aa5057823641560508f01891e3c02829c26b011141460b08531209f411c3a7c1a70efa1d3a826c03300f1412e02d8332a08f11948235049814a02da823c161011d4116022846102b2049c71bc08f1c6e020a408c0a102410f5e1eb8810a08703d4071888c9cab08ac72a50418e6640fe7a98ecea07b3ab43dd503b8a5213b281cc35d06be080a81bc6b50e8540d63ac8766a06709dc0425031893640aa1b6c68d06d940be0bf8f08a05b3d747658f08a057) (ReplayFast.packedGroup 6 0x1fa6e9c179029a046a5f3cbe71ba53766267916a9b93201c652913e9b3b00243bc8757016d351e298849b08ba142a668c0331c8131ee9248eb124b52f9e6ce8d471b922f9c63d87e71bb637646684ddb98f61f9c8c285ff1bb937660258ee11bb531ee63d8dd89bbf116c8b04c7ba28231ea6cecc7b207e4acc6ce92b51bbe11648d652b59b922f9c91d8cd108b646b481f8c7aa56731ec958c547207e47da957c547247d4ab62aa88eaa16f1f9471a87e70f1e0a6485b8844a55717c48ba90d8a5531e143c852a7a1421f9a952c4570a4e11b26edcd6d1bb546a622b91a8a547125c26552a1899e13c2353c72f109e1a9a847c125211d4a7e769873b0ebe4242824c12520914a5601592949eaf11642f8846e9b93377463d808d1eae372494cc27320513d5e0468ddd004e17fc7ab8d9d2532377c94ec459253711bc39fc73f0fcd0b7e14982dea53309cc0428f530fce46149198cd09eaf17fc13f8e6d23de0a4c8998cd0872b009c1ca8f5723c54476115911ca52f107c267845d0ec14a5611590dca527010480f50f9a1f21d02948d1f7251f433c6f8528d811a441629c913f028e123c882509f88ca427a8e2c4570a5a4712945c22b00564862944c45b21bd38e614c8e391089493601d924d1cb14a1e02290daa50b11f42525283899e41da940c5af0bde170288ec1c7223949fe2ff88349677016c59d501f88ba407a93ec6870d4d49ee0968131192938a671490cca4f318f418147278b6a071c39385c0a4ef08f40fe52758c8e19e2939c68706c1438636c86bf8d021afa3e1c3d506dd0fc618187c307e13cfe01890e084ab3994718825904aa114479f522788ce489a938c8370fda11c2937ce2903bd482e35487188caf13549058e9d010d0c3e34486be83e70d1c32b81f3061d49ae1d5828c8c9b3ac4043434b8c9a0d2a088d26b022149b605280bc9cf7107473d434b869619f2935c449011d49a67568062a4cf148c2385265801a02427f8c2651fe1498e2fd8474a4c33d4c92fc139010d39a61678e69010d4976325892c8587085c16146c78d8e060428e435186a20cca859c4cf2165496e0a08086a4b300cc182823f03f1495e2db85d4a4ab0b2c19e82cca4a709ec0a58086a4a314e4238524f838e394a819c02f206547be22d803b04624852053c0a7018204423d6c03d0f5942e602b802284eb09d48f7422d845a0a7c85c524da1f21d32925c845217342e416552498a8211c2923c3e10765491609e8e3ea26f16dc89b52178082485c41a524385320b2a185c349061549062a39230a47f03940d3523d8b6e071c13585d51072095a2ecc0570fda176441b84510ba1489e9138090a4770ad47885239808a3f2a91bc54708d548d624784c4a41b13549064dc39b8613c2919c2b5226548c681f8474a45f1f843f4522da07e11ba915c04302ba023a7d7cfaf00c948a601d8f0e9043005c41052278ea220dc2eb5225803e39e421f4e5580563952911c45f23c920e63cb8838a443014421f521f8ab6162a90ec26b203a38f4438521b8fce3d4c907521988b600ec2379217a19e019a90ac46f219e3baa7b0c835219e3d82909c835207b40f43f45211805e483e13580848f370ef43cd4fa38e6238d47d1444f9cd6021a226c44d0022113c906835b0ed6396c12d520d86b604dc08a4173815605cc08d520b826a0442904c4f1240f39840435205a29a44fa2ecc7ed0fca20dc3ee850d0a12055c24b809f08860a4c2ba85d8a407149c8c3520188de030c23a51ff806a10b28fec6a30b5e2dba8fdc0570b0a10fa8fcc4590be211c28fbc60d08e9218e2308862a3eb151c07591baa3e7116423751f183fa006c0e883090c75114e2da827106b6114c3c58ee31cb604540079146a3df0f9416750a39f6a011485187d69fb7010424d8fdb086547b626a812b022147ae0a1852b099e3d8a8f4c2670c0e16d48f3c4711a7e170284fc4cf0fba38d4295904702c200e484f48638f9a38d40228863011e125c8b751e5808210d28f1c27f0109470e1f691c2a3c3112c14285c0a0cf009c0a09066a3bf02640e0805300aa10028eec1751de5476e0678ecca3b313c47eecfdd100d120e05684828ca3194424a51bf8a8e03ac8df8474a3af05fc7795169a2d2021a8eac60d1cd9412e01391ba80b3016482551d3805a020c7588834a3a3061c09051cf8c1211d28e6c03b2001472e17f8275128147260998e228f5b00fc3d651c7939e12fc4e051c58bda11c28e1c54903593ace759808288e702048678472a38300ec04051bfa19e01aa8dec057087946ee01d845b21f743ec03251b9802e417247ec5a30b2e23f28dbc4590bf611ba8dac03b1d6f009c75b51b3886a434c23751b182ae027a8d7c455235b151c23651ab804207fa8d4c53508d9469e82e8076a34b039444a51a388c2218a8d0c45b08d9467e0a2919d850202228cdc6510d59460621f84a893cf0e2c1c7838113cd250e4a1837d12820dcc4a2437d92860ddc1be89a6932b46044ca8599132135b622b852d08d926ae052802d1ada04524d2c4a70885250e4a189a5070e26aa8bdd17b18c1032606680c90045466622d8090a32f116c3a4c03b0e9202428cac2271335388e7188e3508ca388a8c9c045224d46460698022a31f07fc310830c9adb3b8c50ac7430111284633586690bd5282e14382851ad9)) (q (ReplayFast.packedGroup 6 0xd3407b4995932a288c50f859d132522c645588a50dc622c29f1c10f0226003c228825aa7c347b480b52d38a8a4b4a6bdc26f1af54ece29d92d2904308f4410801b1f860be49d953df8142374a170c41505c147b611d8235066537160ac8dc523d9076622b8ce880c30764004806101694f760a28dd6a317055c8c54e23826a388a9edc44908961e4a566cac9159a18ea875c45521d54f663f391ac9af709ac6bd53d782b247b20cfc26b1b0506660cc819f1f5d0b7e8c285ed14560b7c7d0534989324d229eac161214d4f4e1aa80f6a7a348ec6fa8b5121614f2e15793caa5773d4c95d42e588160b929e7c2f105ea07e29e6c157214d4f2e1598332a79308ac86653c788220b8a1a2c2f106893ae602b82350b121d6a0cdc0851ea61f9c39e8e3508b63ae47d6819b23414f162b092caa78709cc96742dd88160b729e0d03f1ead065622d87e70fca1fa47a98e351d5a3ef47d681951f8d4efe0a681b8a77b054c0e153bb829604cc68d53b98d260eca965c28925953b6e2048edaa76f0a2416e53b59cbe13ca327c64f0d59462e149918aa767037405f53b18bfe46127d7c03b1f5d4ebe33485e8a75b133c2764cb7850a0a1c65b53ab88a213b29d4c5450c0611aa9d3cefd0e8a3b1474253a58fce1c249cd539188124e429d1cb711c654e8622d90c2a73f1a4c9cec6b70e354e6e2d785f10b854e662d785f10b814e5e154885190a202129b4c0850e8a1cf472d8e3526d202429cac15723154e4e71987c8a7230a2417250a38296428a7f6c35b026609547f6538f863603e29c6c1410f471a6c3d146618cc2198c2e8538ba5da2d1a9c4c12d01054b3e2f892cea70f04b483c8fec82fb012c96c8033205e4bb497c817ca3d7118c8f54fe9843a3fa29c2c127034d4a8629592a0a707012c96c902ca703071412b41bd881a05340de537f828e4df634d8b6ea6f3055c0ba9378a6f7346c7d98dfca6f3344c7d98de2a6334c643a2537787da06b29bac1d100454af630292bca6e70a349b8c305066525e62d189789cd739ac8f1536388b24d8a9b7c37905994db613b8d82868b0d14199536b881a07029b4c00b21354d9e0738131016d4d961ac869307694d8e2d785d4a6c312a4290535f947643662f8845921b14d76869901ea6b734fc235535984fa1a8c2e34853853616dc0e38852a6af1f9c95251098d4644229aac6a3026e13c29a9c7e9231105f68998ef302fa3b2c10982171d7e110a96cc03301e24b62832c76520c94d462d7845f0ec14d3e2d7845f0f5d4c161f280e526094d3626a90a0a6970a4c84e534989c21f6a9a3c2712625157e0e8855ea68b16d479e5343843a07fa8d8c03923614d0629c8474979b149c5e6533f9cb6373a99ec5af0b854cee13e86a310eb050c43a53398d921a4299bc4cf1a8d4cd61d581fe947713548ba4935926a292c25c8a3aa6671e3c84d533187da152c0d5532f85e20bd40ff532d88aa115c6d1532b8a8236ca994c00323d94c9e2378ef99df20b2a992c32d063603da991c57b25f94c8611f823706654c7e24d91ea822f09f408b531d8b6a09b46e7531b8fda4c6641b92fca62f17fc790445389aa04dc22942bd87aa0af297ec5b725f9062e0c582b91f3d4c5613e8ee89ddb061c7768120a6271a742e153119d7e008a724c2671c914c2e26a930aa61f0a4c89947ff835a1ffc27a45d78536175a986c00f01794c2e09584eea6130ae40c5809ea60f02ac0905305827606b2981cf2f1b9d47ae0ad84db0a152dce8f586a316e54c06384879ea5ff1edc39152fd8536175297dc3ed059d4be6025803316e14bde0968139028e33ea80bc019202d4bd617882f504014bce09f814b1aa542be02990aea5e3135409a84f0a5df10241dc4f8780ae3bcc0bd8f86a5db19ac336805708854bae0a381451a854ba6158817d012d2ef626a84cf17794b9e22c845517e1430e861846e97a72f4c29f8bca9ad3149c29f8d68a5cb19ac2215063838e418a687c1411a1d4b8e22c85f508d544ee00d913b05aa026a83bc4cf0b6e41da970c0411f954b2e11d92caa5bf13542678d1ca163012c85852dd85ee0bcc08f4e158a6a152c70a47998132060c7c342ab8f320aaa96dc18701314b6611f8076a30f14d48c352d79ea64b563f39202a5a719cc266430d8ca60c32968d14d01054b3e04284590e8d4b360bf809ca5970c1400d52c9a07e4482963d28708853f9e7658fe6a58b00e483552878cda035c1994f8188c63e0293cd2970fc947f622f9286a1470a1c8fe4207867a081a7f7c02f1fdd3dee0958f7a99bb04ac66e4b3584ce2cd27ccc45b1f31195e09a86569fb711747ed49e788c2428a1bec9e706f926ae09689aa907b009c41e50c9850a4322433c04510cd3fce1328ff2924f17cc49351ef8c1a47ba363c54d0d8d1136009844c9f6b11847da4dc7850e371a505c27f14151566211855888f7108423d4f3584ce3cd28b1c33b24f143861e090e0878f11848b1430f878e0c3a961c1791e493f360988fcc8353033c0d44ebf8cda3afa33dc6490cf54b062db825aa57f102417252bd87da0b3295dc7e72573151c8d052b7899e142a95ac1570241143674b850c87bb0f742f15277806649da959c55b1c413de62ff846e9c83038c05a4ddd88aa47926edc14d06c605dc08c407f80fe01e47bc807a80ff013c0268e330472) (q (ReplayFast.packedGroup 6 0x90601a804b038218ac314832f06622bac1208ae9154e4b6c0e98d7695d34bb4a0d8a8e84832bac02581c125da341c5898afd005e17d46958b4925b63c441208ae89a5700bc90d91869a0f2bac22c857b0bea3c4441a82931a552bae0e08a9703822c1458d804b005e341c5b092db1e2209045754d0783824bb45a281c1163641e458242418526049c13593ee8383012c68181c12476341c12088411909090668381c12476090481788411b0a37d413590531bdd09066968d070382012c91d8035108236146a8802f1b2a37d49e892db048202649f4807702ae456a6cac02f243635b2696cd07038248ec694c8411bcd341e0e08d071b2a40bc91d8c9d006a34b4025922d247610bc81787d9186e136c24d8d290131365668381c12476316c6968455247631242a38ca11a6b09b48a74d2da476323a683cd071a6934a6296804b25d2055c0bd850b1fea08e440694090fd64712683c04b245a48ec217902f0fb207046948d8d1b2a341c296849b1a823fea694c02d009648b491d902f038234a4696826b025a02243a2873d1cb638c48f3809705264c7470d51e7a05e48ec0ab8fb91c2534a60e0804b245a09ac6948d411f6534a6135923b20a634a27fdc4db1ff63a8a8ced0531c0134d60e0923b233a36348d78d34a33b07048ce91e6a2b7020c06e87430a8e456a8f3c02f009648ec92b8d6725b63c4404c8d010526055c09691e6a4af04e492b91af9d9e3d4c3f391aea4af00bc025923b1c0e4b6c78880991a420a4c0ab91e784d6022441f874508a24cfa8cec26b038241e491d8d5908ba14b46b5914f8b6a15ac2ff91e6a0f309ac09c802f01121d1439e87410f0e1f343f0845d01ca14c424d8431099616742ca90cca0a7051c4388d2fa7ba1d0a0e0c04b0382340e01a8b7091df00bc8ce47b1a836117c20f8d53206216dc26790a485a715ec24d88ee83831ec469781c1282e17d4169884118a10b4ea0b902f005a21049168d811a06462409687e71ea6067c04441c19a5e1ec48a785f500964ba481781c105a644cc04b8c8102f605d401a85b7231214b46168ff50fca06cc434907885a7012c97482ad1c6600d47fa831d1fcd0706025809b0062012c69792e9055a38cc01a8ff500ee05ec16981b90382048c29192e30fce3d4c829514f8062012c81792710b6e071c135914f01121d1472d8257052644cc9bc8096a29f0514096808d229e210468947b18f62012c01a809b0bea15ec22f804b1a5e4ba49f64d2b8fda20dc92b47b19a56117c20f8d2f205e36242db9031245a1f4468284db0f6134ae0258d2f006a48b48178d2b270e026c2fa804b25d215ec22f93ed85260ab471985b71fea01dc2ea817b05a620dc0e087ed24cd4e1e22f841f185e322c2db84db214a40c2695c04b013200c40258d2f25d248b422f902f247605ec11c8ff501ba38cca0481b1055a17b416d825f270e4fb4a0d8d2b014a04b4044873d0e823d4c3e687590fce40ac05b84af08d54fb62bd845f0b5e15ac2e08823104e3b143e687f10fda40ac2d384b508d54e1e12f85ed0062107c9c385af0ad617049f88823025a1f348188d1ca607055c7d945cb8862172c8c4522d80964fd247dc03121b9164612f923b055a164447d4d2f908234bc9169303190549c64208c7ca45b3c449818d2f188e0a4c6468d338bea15ec22f85b70a8e49c42ea48138eda204a697d3ed1a66505c22c85f5108248b46975417908235f2699d3ed2606505c9fc8d32a82f4fb49818d8aa7db09ac9f64eb19d6244829f6c04b10824fb422c941f282e31442fa809b0af60a4c2db941d0ba9505ea0f93ed0096026c420923b05260ab42c89417187e16dc6e785471cb61fb497154178bea505aa0fd3ed08b217d485d5159907e04b42289158a83717d4a0cd35320614fb69f6930319194fb6025809b27da21046be8d31027200b41498089282b16dc3a2873d1cb61f34a0a53ed9e22012c149802f10824fb46a485b71b9e1e4472d87d10e8a40c40448d55025a4b6c67c53ed85264fb2a0bc57b11f723ec16888c4a607012c2d78841260609b4a0b84590be209cc6288c390af6151c97187ed106e5062a0bc27318a548de3f69236a7cb01dc9f282daa607210402593032836505c628809b0af617bc2d7829326c6507641888330f1e1f44a0ad41504ad4d4e3e89352a837314c6988d7d005a04e40448745106e17bc2d7845f0af6506683585d4a82f00b4967541580163f2a981c04b01360a4c2b585ef0b5e4c0c2e05159811245642ea54138ad62622a08c56b27e1503e2b5813927e15036018813b05fe02d2a05c49b146d4e8e06784aaa29f102402592e902ea453c9d152c1838e4b02a04c04b25d238cc15693fea80f0bfc0ef53d99ea64f62a02d03f235949be0a282ff24de0222a01cd3f2731500613690cca7bb397c8a949d594f629e419949d180664f3a4c4c9d1131216744ea4d11825a34429dfc14727b94e8e0ba93be934b18e407e89a480e701cc9d153ff8096025c0d882e29057071441553fd84d62c7a9fdc8370ba14fe609c93f78bea474a9fac17501314fce090811b029a0daa9c3ce0b1c0a347c2db9386a7e30a142d785ef1d8d4fb69f68ecea7df02249f6ce3d20c5067e139819e9c2b150470a53eb8a8637f29f4c139025a33da4a8c38912a14f9e8a680849af709cc6bd53e58196) (ReplayFast.packedGroup 6 0x197601390fc8ca7011c88c8bcf005a4f0a321d353252518a604090cf1ead164687580848b1702947f7455986b2048226cc35902ae204226bc359258112be13590628923135409587a2839307242ac435d80820d2622f90da866b107c267832fa14a4a4a188c57b0bde08ac2b5911524450c2e7e58ea10b810b4e94187fc855b241c18589408383052427a410f8292025e35184f48093194c1884047a476070483680dd008e012432e92ed16a2294c5b58097205e2dfc29682d31705025e1568049808e07047ef923b012e01242228df88093043c04b8049008e07047ef923b088a354464281b18bfe4902087c097008e012c91d8d031a51025e02480472476025c650810f0092025c023923b235e35aa087c049012e011c91d8e0a812f025c22a80472476012c0e081b10bfe31242a3846b0fce1e3c3b287090b6a2ac455a8d0320da037411e803305a6327496d90b11e22026461b834d06920a4c0ab80a5024a043c1ad8c79051212ba169c4550bfe11ac3f487e10fca1f3420f87e721421c242da916509b2135c24d8431098a132c2bc84910b2a19cc2e085bf04e21a9a0d8c1c10096340c04b8047247609cc0d892db21623c4414991af1a0217fc016812d1fda3e0c9e28d44836309cc2da81c1012e011c83680dd247646bc22a8d670bfe126c29691890fce1f943f487090f9a1f842e084310b2a132a04bc0470382012c91d8d031ab2323c2da809725b642c47888d21052604e45744097808e48ec0e08c8f04e610bc83680dd1c0e1f64298849b0272497c39e87410f9a1f8421884cb0b3216547c14047808e4bb4197902f012e2d245478b4d04e6414c9c54097865e40bc023809705a6506c5be4097865e40bc02382d30c52012c16985f10b5e117c20f81c1047a0cbc836902f008e19a4333923b0af609cc1208293012e4ffc0ba81b30362184c38c86931d0a208c41687cd0fbe4d446528fcb2056174400085031ede04b457742d3865e40bc02392ed05a50cbe02382ad863e0cc40e080f720d909062d7845f0baa20c4419878f0fa23fdc84d417d800a426a023c0470093070483680ef02fa012c96c92e9047a00cc7ef923b00e61d6c15681cf243e162c76d918e808f09040248c470482070402485b7008e012c2fa8fdf088a30fc2bd8d03047a00cc836941b188a42c4788834d06920a4c9b188310e121e3c3d8825f04e212bc61e404983823f7c22282410092320c0e08fdf088a012c023823d00660cd419782931a66011a19ac04b013617d42bd8590809307047ef8445048201240258047047a00cc19a832f038241b47ef8241008e012c22280491a060cd42a392e30fce1e3c38485f10b5e08f4019829306ba3204858834d06921ec4257827118dd0d7614981c120da3f7c1208047009611140248d03066a151c97187ed106e1f9c3c787650e1217c42d7823d0066423c7c08c2d190e0d7420584af06921e62257c1f9003607142b0825d0b7e0d649dc435d8be216bc637827116e631fa19ac54725c61f9c384825f05124e6c7a08c6e809307047ef84450096011c11e803300922adc023857b0be211649b18837246d01262bd804b013617c42c84047848231041208c8d0482012c68192710096090468185ef0b5e011c2578c8a808f15ec22f8a951522070483680dd03aa012c96d90b11e22026461783350526055c05281250baa20c441987570eca1f440878fcb06ba0d6c0008049008e190c39144af8482107c81887cf269e133c644424183823f7c25784450fb6353c0e08fdf088a12bc3ed82730482012c2fa8d0308b208f4836802d1056353496d90b11e22026467b93e906920d54149815722b23e0c40b856105a244ea415d0531a951ec6384878f27321386415909a895f090422c81c120da037402584e10fb61ec42bd85f51aca4b6c788829319fe16dc2ea8831106620dc3ab87d10fda40ac97180a5025a12bc01680b68fb74b2412044e195fa09042f8845928361384025809902ae3c441498273011600b42bd941522b221c477844e1883e00b42708cfd025a3dbc39e8a3b1ab913865838b0901fe13840a38d5c89c300b42bd82730be216bc20f84591f063dbc5b785630ad21cf47a987cd22ea1f9c218868525c612643ed853909c12bf69e0824183823f7c12084451bca07047ef84450482012c68185b715fa378c96d90b11e22344c9f4829315d300b45744afd83823f7c222824104e62bae8298de0848309040e0804b1a062bac6aa85b725b642c47888cf9052604b40168ae91aad2bae575824115fa07047ef804b1a0609bc0468e052162109496548218e821d644104afd84e62bae025925f20d65052574c2731ede3fb43a2808d1cb60a249c0925884831ec420f90310f9e090480d8273099e37fa55bc293065f4f9404b4241a06249843e741c1a4760704976824116a22dac1978b0d205e2dfc2968455164634d45c1432f8382090491d8ab716d64bb45a8845516464f64908424183824bb4120902f05a60cbc5478629a8362a9a197c1c125da012c120902f05a62ba45a485f523121f9c3c78b13006a18ac314832f0662074c011826b15d6418a574c1c125da090481782d324761f6401a8ae90bea15ec8178b1d0c5618a419783310096074c011923d15d70a4c04b8175015d2ba612081c125da40bca0d82d38cd619b45a282d316c1))))) (q (q (q (ReplayFast.packedGroup 6 0x64636985c9032a0bcc46782cd07760dc445d82f1119a0c8419281a10a8222cc44f8191075e1b0c46c88db0c821fea459c2cd033a22ca513c49b144d223e24387be81e703cc11280eb111d2976014860d0462485a1c1c60d0532464a124c45109e5065657b82490706065453981950c6e18e4312863314ba2b9c5668add15ca1f9c93f4ae5832a18dc31c86250c6629745738acd08aa107c56e8f53224a2b04257825f020e2b92573c0511a0529760ca8add14e6296c013877784e6021416fcf530fce4c5a0cdc0270bfe430a0cac45b0eee06540ac812725721f9c8a487e4832b1ddc5738045032a2bb40cd82df14b92bb60ca877725762b96572808702464b7216fc45b05e60bdc96e8123010e1cf471a8af4832b1ddc12f819504e629b425793fc832b116c013819505be11b40cc8fbc95cf1ddc5738aed15f22972576c77725ba048c76787430efa2bb40ab92ae95db0bcc17b81208337009c0cd4ae78eee2bb439e8ae525ba048c0418087004a00bc12f8b3f095e2c42572caf1224a2b94257828904be3c1c5734b8384e6426a576ce3508b62e0c047815719ee2bb43bb8d0788b63406139925b19fb3d4c2834cf785e60bdc0908af098f300c4a03477799fa116c53c8cf725ba048c63c8777255d33f622d8a9b19fa1f949444c799c6a31e267ece351c62371267bc15705e60bdc0908a7898f33eb40478a57170700e46814b7fa5763b3a5b9d0b50e792be601391f495eb4ad40474aed85e60bdc0908aec94d71f948b049d18ad617fc2e0438384922afc57b8a7d14d62c2c01a82f505e217fc9d887e71ea61c243c7912515ea08f425781ff13a2097c1448561000a021c57c85c70706451a535ca7d14be009c1248abf007629ac57a8b51845609ac7574a6b804e274410e92190bfe2c2a4e8c037279e097c58585ff27410b7e013845b0e7a1d047a98e351d5a1f9c16f44af847a2742124caf7095e011c52f8a7d004e092402b8afb21d63df45854249808e297c18b832501f60bd417b8023006e2bd40738248895f2bdc02382f505ee29ac5a88057004600dc5bf8a5714c204e476787450e86151c0728e5b0efa069c0ab8f9f05260ad42578a6e849300dc191831704922dca5bfc2f505ee2d4402b802301d6011c192831701e600dc191824916e629fc0d88b1e96e708ac4474b5185ea0bdc5a88b7315163b3c07190010e8200e4756802300d600dc1158b1096e72d4432980410cba2a8c5598f0f056a1cc475687cd0fd22aac6ee88350c0615d42f6911b1571197622a865c96a3011c52b91af14c92d36223889294d729ac95287e71e3a04f48a94b43805a3aca535caf7008e29ac29a84f7062e0c9407180f30aa2225a59fc2f505ee365a597c455008240f486f4af7965e2bdc31283170c720c9424a80f7163b123c8d24b0d8096340a584c64124f92c1e1398b3095fb1a1c3e087b5135b0d8407f814e90db1c2474247c79c624832330c22b00d5122e9129310867b00348ba423580ae4bb411a823b06790f2e41187fd0b8213bc1ccc561090a10b204bc143012d0cf682b809885a7194c023833d05a60e649e08b9287330b4c19e84590ca64f0407180290a8e18a423680090fce1d5c63f813d13590b4e19e839905a64f0407283cb0a8e47e43f7878115dd0f2e02381251de6061c5c442d387320cf42d7804701ea4f042a38b9901ca2e5c2a8813d05a50e6619e93c10796151c1cc813d024a3bcc0c38c3087970cf49e080e300ae17c422c85af008e0b1407a854723f21fb43f287e90fde20dc75687e10f0219841cc813d0aa2324c54c886d0c5237c41199175079615d42ce92a308850e668fc87ef0f02038c577433d8ca61724023833d172a2fa4016813900ae3b3ca08874117aa1d643f0803701ca2fd4247853d016e02840118e791e950cf62d7865300520e645a18c7d167e04e42f78ecf21921cf46f090a3067a378c5848e31160e2bf219ececf0e86397c3be87410eb23ab439e81390052038c2d78d0f0a564a0c950848b092606b4211800d00221a5c3978063016a1e9419e8302873300a40718b0d191204f43e3848f1de6055c0c38c2f014a0e647dc47c7991204f42d78047191614ac3e342d3a2a621b41694b0d81c604e45868b1d1de52c8e05b800f21352c7602380f5030e2c4e0a7888c961b038c02380f50aa2225c298853d1bf91f1e23184cf01ea1544436908522a51dce0b883ef0ee61f1a584d10f20012c1e0ab81871e56344a57ec157030e25d46894aefa0d2069a3d6ce030a563822283c7e71ef10f2e29a80e30be211642d793630ba20f2c28386b90f5a069c0d587c102760fba574d01702352ade76287ed24a1294e2f89250924b398427a4921804e4b3a48fc00101110936126921f1cf207f248ed3fb0fa920ce1388832921b459496a48338be2150435193a508d51f6e02092128ca7011c32987db18823f445ca47db8ca6011c3ed8bc9008e2fd40238bf9008e3b3c2f785af0af6117c20f87450e7a20dc3e69351250617547e584d517ee0a4c01c8bb91057061c04f47db8082194c3ed9001004e354c97081471ee11f6e3298fd11aad1ec602080e71d6d1e660c3851a8ca710bc2e480470ca615ec2fa80f5088e151c072891d1242248c126921f0c261c44486891f0b462492329c653008e44645c54653a7f2194a3adc5412409) (ReplayFast.packedGroup 6 0x3bb402a82bd013927ce2d785f3262927a60c3851c92b715347ca495984ca021a4abd0b708dd254e2a0860724921f9c78e87092675250e13f925b0e8a1d0c7628e5f17c611449c648e384ce0a645f19301257903e61a680f891bf04d47de48dd88b24582429c0270111157610a855d0b1d0e16130885286fb192c845437b826a3fc2066c94306fa03344ab837512b103361c2837b12b5032e06580cd0131236e639813118552366196938e91af4ccc3a543db81360f6c04c48d38066417403e48d1826a020a466c455220d22ee2a193768903120406980ae8f27099492d476d8eda1e5c3c948b3805e4e82100d1111bb906861398920820706844598ac1032200dc0818adf0b6a234417a82f105ee09cc4908a5b047a07fc2b085c110461f347cb8ac91f9600e401141a1820623440c8827308b60bdc8c281a10fce0aa4466810715e5040e459810311760802468c5ff032108060c885b515c22b043018195158a1a740a2819104e62dd20cac0f30c66189417982f108120a2435683b2820722cc079819105ea0bc420a8611117616d456080370bfe040c55e88d1158a065414481231f0a0802468c27305e60bc41ad813313e627a41c485579d0a2dbc41180051cca451a081c19101e622cc56085ff04e616d43168ad715b6480c3f3870922ca3a1443c86a305122b12080c45b020e1d2c2da82731efa021c0028001000e023c08081030aae451a45dc8bb0fce3d4c0c888cf84e63e6a466cf5304e6021c0918fbe820f3d4c7be8007020d22ee9d88190916706443fdc5ff005e0a14864844b21851f6e02b843e8f3b3bcc545472da36e17ec3f390c30f1e1c1e0028e528d03116c7d0462d85e60bdc31645918fda47ca2c5c2651cd90eee17a82f72171065617982f108120a241d84191832a0eec5988299011606445bb858b14da2aac89f873d1c6a2cfc8bf458b832a0eec59882990052039c8cb43bb96ee123c5bb858b15e22aac89f87410eb200b409880a512a606541dd87a714da00ec2c58af116ee135422d80f3227e45ac39e85230a7e38d45c2808f082a45b22c5c3bb0b16064459f8a6d05ea0bdc011803902463d9c555458b83220bd417b80230072065422d80f305e604640ab817916ee023c5bd8e350a4e452a1ddc0f305e20eec2c58af115561644450814716ed164617882f311ba18cc312814d167a2ddc35988e306f21a7c46f84151709162e55582f105e60eec46e8323064a0654045819105ea0bdc011805d0b162c7c5a58045083e116c01785910e7a483a2c8ce35011e04040848fee8b1712bc144835b16790eee0ca8b4b008a107c22d808b032203cc19182f5064a0bdc011805d0776097c2c5828915562c7c0e3802f010a1cf471a8721011e055c20d80a515e1106e17982f70835162e5558b3d0776097c0ca804508b603cc17f8f9b028a2c7c39e823d1c6a024484a82931702474c7ec860917090eee0ca80f3095e2aac58f83bb008a107c17982f108120ec4091814d0b162bc2170c08521aa43120cac19515ba064417a82f7004600e45868a6d16620b8458f802b044a019c3998f5320662aaa1ddc2ff16790b860c882f505ee008c02b8b4b161a29b4170825f20522aaa170c323062e0bd417883ba832b064407982f505e20bdc56e80470046015c5368b4b032a2c7c55580270b22097c0fc821d1ec217b42fa860917022e1415a82e0832b011c0c88a6d0056075417a82f70046015c5a58195155506460c88add006a2aac536803b006e2c7c0128b508c5b05e40904061801601820c8c035032229b220dc14d0231090e729829b1e060b2a109c5271bb1064601b8025002e03cc5558ee116f606445a58195a7fa16420c8cef327fa055c0ba8fb315e103ce1918317064a0654162819108362c2c5868a6d04262dc401b8b1f048603ca109c41b03222c345368b0b0426015c32e8b4a88370654109827f1f3a0654303920087a70a2c45a43bb849607e2109caab032a181c0c88a7d042644cc04d8a8b00961f6c52b4213955616d40ca82670c0e0b1453e82f305e20a4c1dd821314fe0a2c6e78e6510461e749a28117059a1a4c9238a86842706540c88aab06420c5c316832505ee00dc109912900ae2a2a1ddc5b504ce0bd417887e70fda1c243c78ed50b824c74165856114fe087401b81fe832306540c883bb053229ca1ddc19507762afc56e827f07a61f9c7a9808722be048c96e8abc87a706541dd8add0c0e3c8455f43bb832a0a640c843a98fce1f947a98e351f3106868938001274106460ca819104ce06761328aaa832306543068195058a0c8c19082bb11760a3446a81911daa1fb41dd86d308ea1c1c1b88195058a22ec17988cf05e2233418b85410a6a067446883a907a6236446d8b090e5a0c3a0cec7070f3a38d43cf8f5303420674043809314e50eee0c887070f3e3d4c0ca82c506460c8415d83170836234434083ba8e0f1e7471a879f1ea629f47cc8abe8d0306541f681a1010e2ae20c8c195058a0c8c19082bb11aa06440ca82c50c310eee0ca868107da2c2c1dd8abe8d0306545c28ae10777116c85b847083230654162832306420aec17888cd11760a341b8828b03aa235416686150b920bcc46783bb05961b4c11887fb0322234c38387110e1a236c46b88d90d021af48b1889f8f5221723fdcabf14be464c0198b3f15f5)) (q (ReplayFast.packedGroup 6 0x2c3a319c0f30c6e18cc19183210c220ad485f91330da2163c2f5503787a62d8c2f68a6715262ca401385b50c2202148648edd16da280e3a28b170d3a3b1401b808d0b820a242b092f4883341ac16543d38bda2d8c58686370c4a0f4c2b08573006e0eec5b8803908322a4c8658a8a883310645328a6713f3392469f927e87a70c5c19182c504960f4c4f8c037265d0f4e18b8323058a092c81b83d28d5f2db45b186330c4a0bcc17884af05120b64357808d0d3a19cc4f889f906e6280a823c5b51572151469a846b14fe40f63f381950e124c4c54350398322299a81bc231044e2982343c0e70d0d255e22d89569fdb298c22d8d969d2300b48624e87964a431c5314dc58a8a26a24b3c29915a104363c781c721420054086914692cb013c03d493792ce24dc2d28964902b34f440a8d3a9a23326c1338c6699ff051c139897e946709cc096813919fd13964b6897109ca260a092d2f7146630c40928c4298db18143018da8947f31b434d8c688c5718ac24a4237806608da471c5b511c528ce09e8e90945b04c461449a184ce3a1a4b5c02d12d525fe09c8d5e92fb49ec693468788b63712273c4e70d0d25de1328e86846f08dc46d496f80aa02624b5c147227e40dc05f468792fa25ac272896e87e71a1c1f9927c92c724ec4bf897a9277258c49c85951275258e2ce85a312ed1b9e62f826718ed1b5e37386d7130d098e63b826318d1205629585271a711ece4d089628b3320542cc44eb8a5a1eca273c4eb09ce13a451944eb945a13ac51f4a4b98be052c09b8c288577026415d4a4984de3fb246dc1cf03f91eae3d588db028e344246dc7ab11b5288623385af1a8904a6094808c943b1a4431d4815902a28842cf8a1e8f57051409787aa934324dc2d189669337188c0574599943a28642cc8a1a92ff25fc2cb893e933326644d08a4b13362922818c9930b2e287a4c7d031131e166c50c498f931e40c62c985a1132110e621c84a8a03700a424793669b33051c41e4c5f811a366462f5015906a434c8d14ffb809601da754c4db15f1210e26a8ea90a4e210a7fbc5ff18ed3fd622491769fbf14ec34d92f09fa71a6c7984fd180823db27e5cf6d1ef136760b090511b3a2d2a6ccd1051b313f1e71a916f011d36c60228fcb0bea36c2759c4611d653ca688181411e513f1622d90b722e53efe3c790a10536004c84e435180963d7403c807b07b6032c1a84fada14e468c280846c9f4b461473fc7e7119f3d4c4674b7b893614bc2614af78a82434486f41e19de6026402984aa83b7078400281da90170aa45bd415b8a62136c0ad845d263e2bdc405800920c9291e30f8e7e933f00ac9e4433588ba0cd24cec92b05c5266e2cd899c93332664523899b0b2a267a523c5a30b3a291a4ccc5a50b32167c4cc443b9d7e008c21d80d9095503ee02f80fa8edb1db44164fa1a8021e247244f9d8bce178c10b858e9f371fb48b04f079ea64d5a6dcd17521b136c68699184935336e44d48db09d13408c8a948139f72204c95b4d77814a13540148f068f8f1f1c3aa49eba80647e24d4d10518d9269e09e8abe8ee701046bb43f7877e1dca105c26d04150e4e0b08b4a87230ae404f438f8e820e3675687591ecd0e1e1c3838d07260e3c4f5438d870e26c41c889a6870f0e2c1c6838713510fce8c18360868f0bc41a3833286270fdc18983f29d0f3a247434f9998ee35ec1368c4e9f2b46a487390469f0f00d4222805100f9366e1378d9a96130dfc5844d698a8235a27c2d2ed1f0d24a62ff8928924f119c4934dcb84c2493a420cb0d1081034e0698dca960303cc5804b6383222d8a7b8c2eb20713b4602c8ed08bb3118c2ec4f67805242427abd32f23e13d3e00c90709e9716dc85292e09e831ca439c473584621cd2795c53d22d13c8607284cc98ef31dc0464f07891e3c0c83993669e0714e47a74ef19ea61f9c8fb4dd7805214e407391ba98ef31dc8828dd69d6f0aa48cc4eb3808a1b0c2f385e3052615d480a4af188b62bc2757c45d00822bee2968afa9d3b0a642328165166a42b43a5800d01293a667ae91391fcd39862f893629c73107c9a84d9b84e609946cd4dd58002001471c4c759baa4a3463a4e1b8bf611642bd931b1069122e245843c96732ce48ff4dd984ca430a562c00115892af63f38abd0fc936161188d849b8b11bc8678fc69b2f009c8614d95a2423e943f24d858c1a46fa6bbc45521f52afe014853901ce2afa6b5c6350ae5090e2fb82429acf23fc49788b89aa316bc8b84d4d8c6a188424a4d47853639b22c5d1330526162a6a2c273272d06ee91c87d70ea6425207cc1bb01f206fa499c3c9126534ce13f936c9a5f18d40574d2d828e4822695c4b9124534a63398a2299ef09cc8294b859d32468a5c0c49b0c0228da5bdd2391f8a2dde2f7857b0b5e117c2ea4a0ba66a07f248dca0b12352d460a39410969714c491f4b3d805221ba58fc13d209d2c4689f81471a5d2c2e267852d22ed2bee9ae846c95f300b47518e9d27112bde80f8fd31a8d2bd60728af382723a3c7674af18a5a11b4576d0d31f692b963e387fc95c30ad47ec4adf8bd61794361861895bb0d6489b4adb84fe0a649b44ad785520244566c001027a2b160048f00957f123c94f4abd8eca38d46e24aab80964b6a53ec051087e4acc03d4a6d8eda1f8a52fd2db030e) (ReplayFast.packedGroup 6 0x11c08142f589aa45aa179c4d522ed0bc60ba8fa685cf16d42ba84590be2175216cc2f305ee4742081c103002d0b56013820791a207e63a081958eb20466052901a81e7067407980170206299c5aa8ad1021b00ec7b240f3833a05f431b832301e60ad4899858f0bc903f6223861a81e7067407e80f316d20c445b140fd81fa10ac22340fd885603f40be8b63021a2d045b4857b0bde287a086c17d00b9042e0ab915480bb17fc47640179526005c0798a8b00ba015c7db842a80bb005c5458ae714ae29cc01d805d0e66020202eca9b0a720c5c1908325064629cc02e89d509aa00ec22d8a51032205f431282f305e2438c0b1846d0fca38d404885ff0cfa4284150888b0846108443e887b0c7a0cec7b8405d8076116c079862d15362a8c02e8f1d0216055c0478e350fca4a92085c0f3153618b455184cf0a4e064417982f7083604648848a8680bb03cc3168aa326ae2a6a00bc19101e6107c22a801714f218b454d8aa3004b4a9426792a6802f017400b8a73006a295c020803714fe009422a841f0322029413681c70e560434392874b0f22023c0859146802f017401a8a57002e06440798fb71dc22acc1038aa280bb115420f819101e60bcc0fc805d16e200e453f8a9b032a29e4776817515463e9c29384cf25562aca0cac455083e3cfc0c8405d83f210bc0c8817d0c6e18941918317064a29fc5b8805d0b1e15cc2ff856b143601c40ca41f983f22dc40c885ff0c6e10bc191858f08aa05f431283170c720c9402e84af047a097c3198561095219f42da85c1132a3b1403784290fda499c40f41f996e200e454d80f303f2133c26a8aa30c5a29e20fcc1910b6a17fc22a841f01e60d248728ab30a4e42fc551419d950606745878b2905aa298c16c8b2506460c5c125902904be07e216ccb2903220674587831706460b5412581f904be17fc5318a83004e4e84561803707750b565948191150609cc2ff9036840f17c4321419d833a0754145419d966215ac0ea86250c6e15cc0be8b290bfe09b44e941958cfa26620bec207032a05f4583820702fa09fc0ce420796c606540be8267150507e617a82f1006e07e20cac19516c605f4103827314fd081e0be826d16c506565b1820705b218440ca817d05aa09c454342d98c260b9c5b182d905aa2aca173cb6302fa097c257827314ad0b665b1820701e6105422c85af02fa097c2f6832306420c5c19282f305e200dc4f893cf0ac2087416a8271150e0ecc1d88a9b0d26048c0a685bf13aa00a4411897509aa48640ab835d0f3a29ca16ac27302f9081e5b1817d04e62a4a0becb630b220f4c16a82d1226605f455c8b4082fb05f430986d30b220f4c16a82d122660b5c16c80fd008e280c07992cd137226942bd8639064a12b4079819305ce0bcc178892113f6264450689df13da27d41448665040e0dcc24f8c749243189431b8573124226942bd8a1893730f4c2c8804705aa0b448998446934b2994545492194c22484560431185a62c0216ac17d0b220b54079842b07a6011c50189a514ae2a2c97083110f9e29fc38489f10ac24e624d2c17d01fa0f4c2c88047140626944dc8a65924229924d2c3d30b22011c223442b864a015c8eb89a485ab0f4c2c8817d01fa189418b8ab916820eec89987db006e0b542158b170cfa504a55cc3d30b22011c5338a030b5e17b497083110f9e2c5c3848f5113e129be20f845f1e9516462c88a930b222b445378a0307a617b41548ab9162e407472d8745224a2d8a55cc5b7047a12bc5b186330512158404685c11046399412b800521462d52537ca030b222b445498a67004e119c5b185af272d296e01d82a9224d164652d8a0303220f4c2f6810314de15842c8939894df29fc4f8c03713e20b5c97a4a5b87a6040c2f68a5b14ae4a2c5394a5b8322280c1e98a5b15ce040c5398a8b0ad648e4750939894b7040c0c88a7314fe3e5c4058a8a940705f452d8a0314dd296e0be8b6903220f4c2f68ab31dfa1d147a98e5b0fce20d45a78103077644cc01b8293263a2c82501c17d16d20f4c5868103156524a622f841f09aa3d2a45bc56b1f411abe14f84672495070e1d781c28c6700cc99745919d8a16421e9c61502fb17b41e986af0c6624a40be8ad11d222b9c5644507820e141a0bec3d30d5e24a414c8a03116e2d04425874b1ea61e3c5b1817d23c522de35785ed07a618cc49488b714070a640c8845b0b6a2b6c002800104ae259e7179198916f0a6445b8b1700662cfa494ca9314e6064422d90b71ef20642319c6af07a618cc5498a5714e6064414c89288c671abc1e985ed0c66064481c89671cd918ce35783d30bda18cc4b38e6d14cd18ce2f683d30d5e0c5c19182c5049618cc52d8a611ba918ce7d5802723de1d1486186331d8a448a357c3d30bda1abc5018b2915863fb45414a038d5e2d8c1e985ed0c22280c55c8a9314ae29cc94a845b0b6a29fc81e846e94072d8c0818b6d14ce16d40138efd2192280c76e46af87a617b481b86110d5e2d8c5498a7308b6411a357cb630b6a0c5c31286111d262d8c1e985ed020643243578b16a06f2ca45418ae71d222c92743c02d1dee2b6a6eace49104620b471a8e65194a37548f14ac18ad629fa530c5610ad627c453046338ac215ac4f88ac087a72c341e98b630bda40dc3198a6315063a1c94a83bb006e))) (q (q (ReplayFast.packedGroup 6 0x4eba56dc26b20512b46280913c80cf1f943f487cd1d5a019a564d0590a412b0e30885548e0f099c3834ac1a20a34ea55ed10518752ae60a58f629567180c7894aa38d46170c35d935a94fb055c0c38fb908350e262e381db07120b3a532d2c52021291e01f82971c8527b602f80f501ce2d324e9c1fd0036074432c863a85df0bb41778720937b084474547958eb24c3232ac6550f2926de26a8ea48e4f1f9c39349b58aa223ca4c3d205089245aa05fc48523fd02e605f80030171086602284611ef6000c8224215842a0864011498588aa46ca4a8d17d1d1626524a6c02d12ae02224a2c41f099e3e224a0c9d30e3d215622a821d2312126c29687e50fd21f343f0901f086200e42ce807701ba132a3b3c29323250b9e02b913305260b9c2214749888a46f2393c5ff1d911c0e1c4832a8dcf1804773413f827e0a1c04346df8dbe36d42fb8e168dbf18042f78db68db3135459b432b8c820d7442a86a4863f0c7c19584168d9f0a6c1548cc284970c74196824a8c9700c432546cb850e3d52088c12702210c8630883208623107c188468b80a210f233dc1311aed0dfe1bf8afc80e709b4393406180020182037c06f00e5192e140926e8c8f00b49bf4511827a3c0223fc0291c810b4e0c982d287b3107c9a743d58c8e1a2c356435d866e0d721dac46110890e1e1ad93e286cf181c501434989aa38e217bc0270e910b5e2a089ec855b409c3b38fb48223003c0058e311c6a04420fbc1e903ee008a107c31d1d4d07ce1548092836f423426241b595da46220d9cc2f02623222077c017047101ee07780dd006a007428881b5036606dc2a6807b041e08740f9842d08fe10746a6919b092a196432580af023a0f641b183d50a420d2471085e714ca334416b82ad1af61b3a156c6df17ce0e1c4a28951055907ce01a801d00f608740f9867b05ee02bc24086230c6a148438186cb07b20ed43d5807b0ae6184c66881f1019a31dc3738c5f0c02253217bc32b05ee0474056836707b20d8c2b7828f0d621b3c6bd86df17ce05144a0895112891b3e3678c5d194623ec64846cf851e1b7c7cc8673070e261c4c286d912c1144600e80350a22060479c851b01a610fc03d8a7d085a3534710451188d20bdc00e80ef01e200d403d8ed12642034c8ab80af0c4618d423f85730859083e17b801d01de03c401a807b1c4e083c290922101a5083e07782f701e200d400e807b1c4e153433485111c6601fc990820f15be26d43678a47085926d628d85210a9a107436744b5936e26d425a89bc951713540988f02943305340bc811c8223056408844bd8c1226a209dc4bd02762862543cdc909e52a0e2ff8200943740c450d4a7985663bba539c465099e2cda357c5f304fe1abc14f80011cd5299689686190bcd298e22a84c5245e11b2530c7091e3a14fc34d93ab17c528b622f8fc88983255c5168c64897b4bac50c8149188512ee25d84bd0982271252bcd3b0a7234e2528c13d18c929061338c3a943f09cc6ab4a19943204e409e8c7294334bac61e476384e61d8c7be43d1888a163a1e7c3d1079e0272506c33703ae0d72501c747010d27ee830809e93eb00bc8cf49f18aba008a4f6c45b157a11c24efc3e5027e39a2422c27f05322b6c2da80050002095c717884492ef16d4864482f934225dc4178c589243136c74e46df8dbe24824eec1c5268521b622d93e68dd3290452186e913f914be43687e6816719cc5bd80b30a5d276e8a6903293b300b413280851ea61f9c8bc49d38bb61c624dcc60704fe430a4d9c4570a5a26961398eb4923b15ec48e92e08a5f19cc29784ca92af255c09681471a3508b613b822c932309dc8614957828e25f42ff812d028e00b44be81390836255c654896784e64e824abc273218a430c68a845723ae349239ac0e7005a099404287350e811b7e36f89b10daa26ba36fc6df0db22762490c9dd13661ba44ed488b8b6a09b42e0487d899e1a6c81d4319864e0c64125487b88b6023c8739288902f149c26790e480cf0104033859b1bb920362d7845b04e60aa442880050002259c84d44ad8b5e12b23e8c27f1c96208c4168e35194a396400091e28f3b149c902472ba14e439c93f47259e2a45ca383c265188d08b62fb8231045918f694990231b9916264dd8f231325016e02d8589087d18e678a846a8c6f183474842418af60a6c12046338c1a255a316d319201918a622a849b0a5a142a312d0f51051186e29c8d348b9f116c2ff929a8193032407b441b883630922e6c5b504e23ba22e5c03b0c51164620587168837106c67c430b8b5e17bc18544af850a3bf2256c5ef2191127e80e87910fa248e2215c53f239d106e8828cfa87a70994383900c877702ac9f042e985d20efc722835d8c820e2418140d981b246421a4c47d23010cee00280888647126c228844b0a5a0c8c40685090b9a173c8c490d308610c8e24d844b0fa61fac2e54321882a256a18bc5af06690c462db845f0fc5040e0528cdc81e70aa4017826b10a101c60ce80f3002f2d8c31283170cfa05f431b8323002e2b9c2c7831100e226642b98289095d005e081808d15ce005c081802d050e0514044873d0f9a1d147628625062e19f40238ad102fa18dc1918b410b1e0f1c2da831100e2205c2e286a316a901c60388d02862305f431b8625132a166411e85728207) (ReplayFast.packedGroup 6 0x316c3318c57205e30443959015078e055c24b85210d6e1b0c62a8c5d0a7e1a6c37c85950b6a16fa331c067045219c462d8c5924fe1fb476a85ff006a198c62c8a8114fe011c025902d189a03c404d807713423fa2338c0670452316493f87e50f9a03b491c8c57205e3042331c1b51821197685f8a5d189918a611480671ec608a403392a50fca1f743e68e908bd308a4033845518b615ec2fa9119222e44845c680450fda304441b804725fa3132114c22908aa395475687e921ae019c8b08c948b731824785456d891e3c82101c6750ce2080a2b2c4d30b71140e566911687d714b43148e9708e909d62fa860d18d508a60338455045239045cd8275008e307c02291171942377c57887e5193638d43e690a71c76468c1e38157018a0f2424b84990af215fc29086b70d86328c3398609008e307c6ef87ed0fee14e45568aa90df21bf434c869510121c8c1f58539155a2aa437c86950f7e1dc459f816c85df1534431427580ce31a413a8383183d09d60338c6922f21f9c3c1822704ea20bc0e3803103b909d60338c690c1a45e43f68ed5044e10bc22a87e50fba14e4177881704ea1f9c78e8aad1552107c2b2856d105e0b2c149809d02ae4cdc64d8187186a1a0c98542ef9e1240bc0ab90b319350bae34d901885c32e740238c208453019c7208c9484032e148534107845219d42d640eda4fe1f943e687ed106e17fc22a857b0b5e445c81585d10a060cf2033c2eb020e0b8441e8135119a009c0208455083e3abc29c91610ee61f9403380ed01c238d41778f610402464c85382230cc624ca170c2eb05c23abc2f4410785d636641758e9d16fa10bc17582e12232364432e88171d5e42fc0838cbe96fb0bac17090291d5e09cc6c94adb8f9a468c24b8e35214e055c61242eba20a0bac17085e9820e363a175caf105d510ce22a874b0f9e1f9c7d642eb8bd20b845eb410788aa107c2ff927f04e616d43f387e521861ebc384878f020e1f3400280011d0a17048a3843508661a142b4856305d6198c9a445e985c2115441785e91aea18de2ff90ba8bd320bc31b45018fce3d4c7d442e195b644143fd8f7b1802011c1708cea810b064422a80851d6a30ec39e85231c6a1f3471d90a7078e468c14981570a0215d470e8b7d1e7e17a27c4c92b21d13dee22a89910ff636d2170c04505c13de626a8af8932300bc30689909ecb0f7c1c84f6395e23042097c0a5025e02f27aacc23258630327a8c54d23bd2b4671a87cd15a2429a7a5c54f11e52f5e65e804717ad3cfe7ec8f9310913cbe00a80b100c93c4e4ab92d09e032bc45cc4ee9a28647ca769c53922893b4635182491db123c624d88f086470c8c22a853908da1f9420f92829d4f1c2478e86a3262a05241244e9d905e40a2749c02d13713a4626792930c522e340ab8f0890230d64408427784ee00bc307853f10d910de0228e350f9a024421b90a6817f158405f436784fe0d9a73fc4cf0a4e370c90149b58c1a26d2735c21507a139a62ff8e2e9c8b16d413689d095fb15ec57e4739a0421ce2721c149157d39062ff927f1c5f15ac3f387091115389e2ff85f51b7937762a08816967f2cfc8b04dd5967e11ba341c4870d052bee22a8afa9b9349e49524db78d464eac98a4d7b90c638ec1e38555052615d46bbc6112235358e3f787810fda3b5495e93311a9f055c78b484b909631aa6a5c547183a126c0728a629a7711443d14c25984a1482692cd25024134de05085109a4b034c2904cfba1521ff243ac6a30a8249243f38f1d0e1221d2594cb29249133e620f934c98f3003c63c46658a82123c0728ed30ebe02e2218c6630cca10c2656c0f501ca226a3dcc4d10f7130fe175825a978f0a6c84e45b98b721eba5bdc2ff017127b607280b88d4b41fc01146839e3a04ac26a90c109e21a0c397884f0d4a098497d4817902e353c40b8c3f16f609cc2ff89ed178e011c656845b217532ce22d9204988b183485d4b7b902e352c40b8d371a9e30fc29c8ff5102e181c9028c3e96e314e4902452fa7521a742974b6981ba4b4a172c28905c92bf60228b68902f205c67c8c45008e2dc45bd8c4b1abe2bc46ef8d650fca38d471d82931dde2bf25bdc455196617fc13990ba96e32dec6d88b7085bb0a2416e4c45808e115420f8c0f19f6311c2ff927f0e5616d480a87e702ae1ebc24b850520b6311267dc047189236c46074cf993da2e2c5e78c4b8bfe09cc74842e1805e11540e3826b05c130ee22a80851d6a1cf429188629583180c5604049915e01244504c258d862bf62aa8862958314fc96849d99cfe4ec221bc157052610da40bc9d91582205a4ecc9d9102d1cb6132872c902f30ec62388170c66303a520c5b5263a3cbc4e84817988627b45c58c3b188e2bf4520927f0fce1e3c384804b0c0e00d422a841f0b6a428440b8be309aa3114625841b0d86061c04e85210526034c612825699bb1b0c2a84afd989215ec61d860d08aa4bf441b8afc995335a46b14c25838a008a1e9cf530f1e0f4a5bdd10519612dc68828d6096d30aa42db8a2c969f0a4c7774b4d88b62d062ff8ab6967f1f9c59bcf1d15152cc63198c7696531f9c38485cc964b212c71a87e51bbd0e262b5822707112ade55b85cc9643181c8509166962f11342294b0f8c0e2c1e133824095fb1fb48db4aed90021d6405c4ae78cd6)) (q (ReplayFast.packedGroup 6 0x55c8448c2282f700940c9845502f6151c0e08c970bea194c23a8c650fda20dc99141c1804a05ec2a3842f032607045cb84470082361463282b5192a2bec5418c930aea35dc95641c1804a05ec22a841f008e32542a38c6523ee1fbc3c087e90fc21f9c384860d153a2a6498280e5214247a413393450d0a158c2b48d630d4e11dc23c84c482f705ec597802482f700940c981c1054a09d40bd802508aa437c3f3875718d62944562911682f7115401290df0fca1f3421887ed106e3b543f387091e3a150403381d5083e15941179323267642842da91e904ce4d1455884d1040205ea152c65305c108be012845521be1fbc3c087e90fc21f9c3ab854100ce075420f856501ca123c09e92d3035a02e43818af683830094217819308aa437c3f487e10382011c5cd844701ea17fc072848f12464b4c3088b9e838300940c9845521be1fbc3c087e90fc21f9c78e85410382154409e80e5091e15b4957915325a606b457b866f02ae327c1f086931dae02720e0c1c1004a115486f87ef0f021f9c78e854118d22944072848f255e425c5318157211226a20e0c02508aa437c3f38f1d0a82107c033860d03aa08bc384933b0fca1f3421887ed1daa1e3c2b290a10b6a47a4133934509a208040e0817b8ac605ec271872f0f4a0c0c332422fa1be1fbc3c087e90fc21f9c3ab8f1d0a82039409e848f260a4b4c0d680b91e062bdc269832a84031a842b485be83830bb461f417b845e0fa41674025838249fc7e8802481db03b48d087e51c6a1f348538505234503b627e84f90401009601281c100ce05ec217881708aa0f2402282a5047a03b41758c990b6a4ea430187e7224e1c241498edb268e31ca175c45500ce10bc40b817b03820f2402282a5047a009407682ef1bbe14e43f687e50fee38d43e68e3b214e468c1498157092e3b6c29086b70682180c1754341838211545a08be685df324c64f8603224e2adc1498edb18e903b60bd80ed085e205c3088fd9052638ec71a87e51d66377c64942a5879200940e0842f102e115420f8a5914aa2e5c78085b50a72377c3f387ed0fca43043fb8e350f9a0bbc5c48e3b214e468c5cf817905420a9424b80c50c061a6c290816d0d6e1dc437c86fb06820c521e4c025038205ec162807100ce03b4217881708aa107c1e483eb008e08f424c85b50a7211b43f38f1d0e12430460681792586175c24786030d3613d42df85c30246158412f8ae887d72e1c85f8b98804b070403380ed085e205c22a841f15e200941e441c187d607046eb8c9483830fac0bd842f102e019c5cd8c95047a2bc429c8ddf19361f9c3f282ef1e3a38d46518e3b05263b6c63b869f091e07021f5c17b058a01c403380ed085e205c60f8aaf217e0ad47db8fa71eba44e464d805302ae05d476591ed186a103c17184db0bda0faa24ccc1d154e4e0a0bdc17b008212647b6927e89332974634417b82f61654076842f093218cc93f872b0bfe405429c87ed02ae125c8bd87f70a421adc36189a9147e406224ccb2518d105ee076842f102e019c321817b033a2a146099383171d05ee3038067085e205c07683c908aa107c23787e70e1212640bd85b504ce24345f190c11eaa30720bdc04b1e1248b47ae913925b205ec9a689d48933181c23787e709322e1a321c067085e205c0768191183e2e6c55793828baf308c55d93828ba3149c9d64595870631921e4ca9f15360f2224cc7090b6a099c2ca8be31dea2e7a1e4cc1b27062e5a17ec4d526a903b60768c970ba203b4650927f0fca1f343f385ff156a2ac4217881708aa107c29c85d718420114395912723460f1c57880c5079212642bc857f0b6a1594860820302da1dc418a87bf091e1a842b482fd0c89175e65085ff085e022c02382e1088e190c47688eb193a153430945d181da328493f87e51c6a17444258c208ba303b464b80ed18d61854650927f0fd23ab43f287cd0bfe10bc40b85d1205e32742da8dc88ba3019c01b8455085e2e742238231227a264c03591350972288a2cacb9722ca2e62191c14d06ca0472076c42f102e0c8c2ca806708aa107c2bd85f5222e448488c8039008a1fb43f287e90bae307c60d88370f9a28ec3f085af01da17448158c0d1f86123c60e86b7092e05e406e851f25a615346114595808e445c88c803917363b840768b98864736c41918c1f161e1652191c32322321972191d02f0cc60c8c64a86df160e3192331cc9b161e319a32ecb8f161e2e6a314cedb0bda1d9a2f4c5451931175e6d88b868b2b36c46094019803246aa0cbc5b70bad019e1148067032e2e340208c5924fe1fa47568f0f0cb9146e2ff8642832f1974033822918b249fc3f287cd0fda1fdc3f387091e3a17fc2f4862918ae198c608872b202a0f1c0ab84970a42146c35b86c30a46317462a869b0df21bec2ca81971a7616fa331c22900ce31541148067008e31343148c570cba316493f87e90fc21fb476a87e70bfe11542a086630ce2309c0c3809d052627e42b685a3059519c667c8c588cc7011c417462980ce08a43148c548cbb019c1148c5924fe1f943e687ed0fee17fc22a842f102e198c5c69119227a316c24b867118ae1974608872b02ae148462a86b70d86317429f82ea8ce308a40338c590bfe198c3218b8c8cc7019c1148c5924fe1f943e687ed0fee1f9c38485ff0ce2) (q (ReplayFast.packedGroup 6 0x1ed43979273090e4c2a460cc8b0dbb15ac1138601005e3e822fcce051b1215ac6d582271d7a322a2ecc29b04ca0f4c78d438784de0e1a287c0570d72115c29987e50bf217643ee82930aea3e7c28784428cc711248ec45f980ae17e429984630d721fb43f285d9106e1f742ba8f810886114433146a589021a922a5c2bf11a913e663284c109f112ee25d854a8db70994829411d829a04721c5c6db071623fc36e89028db723dc47a86db11e5223e01a8e6a8adb14f42b6487b88be2472425c17f14f9090613382408def39c437b46558cda1952421c26d148120f697c938289871154261422983aa08a241ac27b13bd09062f9824085d30cdc174481584ce24823b1c5b50ec5204e2618de308ca334a395c1470e5504de409814b026e30b2409cc6f1a1a04d46e047c9902e352232dc17f26c10f6e00c865b26ea41d20f1c04b01320f6c019831d0662032c06a81e30f910cae630832b1b411eb64ab872b98fe04c461642139b3e31841098da08deb015c395454ba38e244a29bc6f50a9614dc9f58d548dfb01443b3805b1c6601f21abc23f060a101407883568def20ec497801a8deb1bf43d68d5a8a6f14dc2948d528a97152c6b485331ab90ea640983a913021bd44af43a98dee0ea2409c97312e21bcc4ae46f182ea046a371c8150a6a4caa36ac8ff12061b5448046e191ce23cc37188f687171bc437089048703033404643778e3e337438b437586ea0ddc1c5838111c90dde45f837711810dd6451889d06ea2292395c09907b61caa3fbc3e70119016602d80588f2b120401146e982ee0162372c6e90dca29143798a008dcb1bb437586e513fd1b5e45786d711511dce0c283908ecf19b4972472b82fa44cc7ae85dd258d1c8e48a89d70972272238ec60d11d90f2604693bb079232222d0c6c30a9a1c72058c0b10b4216944bc45a1930216844bd4059a50e016421e46fd9c2a32a227ec48f09f91bee11892908df315045e946dfa51e11d2246c48d25491a663068efa8d2b15045e646858da6153a341c7411d5a28aa33ac02d1e2519c6073904a8ccb1f9c7a981391f79143622b850d08d9198e24b85088cbb19ec616464d97da4b0c5f9464b80763972322c4570c87149c409462987c24e722ebc60d25ae40ca2cfc673192116560048e3682f7116c0bd457f81ca13122bcc0e5020508be23a8265045d12f630684bc87730be41dc451f805a09949d0450584f64e82281cf87048a0c7425344fd8a4e133c78a920289f3304c6338c29014a210a109c2131b45138e22287a71d3e016c7274115822a1f9a218c02f0296123c2184433814a10ca261c45708b6335a1ffc2b30d8a0ffc4ce448d8fce3c742e844798c6202ba23bc48d111d10ce5728a8a88630bfc4fa864b0f2a1d021f5c293272a147a1eed0f109dd0f2609b8c2e87531bc44b043838efa2d2a1a0c35b13550bbe0c08f3885db2c446d542a58b46130a127ce891f6906660a08f2a8323263c50d40eda06a3ee2058c93d1272167c49f4085810a2f641138bd4810b08c41158d7080cf0c9c74583dc804b00940429299010a0094033824f1f7a0bbc4be8efd08aa02c4237842f004e11b40cc88170116010420f82ed0c12385c70c92c301da3842033c2a505de0214012842f2082205c6da819105de02140338cea84a720346014085810a49fc3f38085119e0092042c08508aa094c3f3846d0a723002129c085004a450460041158eca3d4c09a84d521822344043825300060452076c43301da2b443d7873104a23cba127c0250082115439e87411ea61f3475687e723ca3bac2cd846e8163009477e8fbd004e010420f87e50fd238d47568e3b00ca093c058872080cf2de40128067223240a470b825f21790bae11e8eda810b0214625802484eb1d6417c80b8810b0bac0238085004a09d4176cdb106810bae1758085004a10bc17681390bea36c4a0c8817198e40bc6dd4341828e33aa195c14b18bd0bb670d808485d7021413ad3f700490216042802504ea051c70b4275885e009417680850272205c03393bf047a3b6c1498289257e17b441a87e51c6a38ec1754085810a009401680831ea61f9c70b82ed008e377c679408580ce0bb4023823d004a11542178275102e0cac1a08c77005a474c04185ed1ea61f9c88f826f01090d06033862927210cae033802508aa00b45a191d30a5a15142f68cf119ea4e447ec92c318ee0a4c5248caa85df441401242ed804a0bbc17681471b690bb61c182ec85df0bb41778db5004a11545a1913f0a46149c39e88631b750bbe0128ff105db0a946de8cc7085e019c0c88b33270609d440b42eb832204e40a3881719d62de49c142e18c9a11b2152c455004a09946224275a35e0092117c299075107060a28a0282f700b47b4415d84de280a012c02502f601140e09117194217fc4c2857f0af2115464b90df0fd21f8443d815f02ba1f9c2a08ab1156a107c13a41c182f6011401281931f2a08bc64a8c93038249fa117c02502f6115486f87e50f9a0f1c2bf857908621fa43f087e7008a21ec0af815d0a823e5420f822f19362a8413ac56521421344101856c845f00940c9817b08aa437c0e0cadb0fc905ee012845502f6306c86f87e70eae07042818c20838305ec60d8c1f004a115486f87ef0f021fa43f087e71e3a151c09e80e5091e4abc84b84c51a96) (ReplayFast.packedGroup 6 0x2c44646401f8c02007a042c84d0101007e0708199003e02140f381eb011a09f479641eb84ce07ac118837103aa064c10888c7117207b479188e111f215a410a8c190076263a10acee71cda0cdc1de83f0842307ac899829303e103b6076811883e308c43d041eb92f22e520f3c0e1003e021401b844703ce08c44c9824b226a12ac50781eb04fe15ca0f5ca23132616242cc82111cea34aa0f3cb9517d22fd413f895d10e10216300801f048e021445c419185fe361a00fc601003d05de0a58190803f007c036844500a2099c0bb91ff087a3afc7418f8703de26ea0bbc44500a210f40288ebf03ea3a7a036c44500a200d421e8e6f1d7e0854036847d009e47fa036ce1f0a0501366f08b171a25007e070801f00da01340bb4191a40e2ae20bbc17704ce231a0bbc25f11e201e65758c7c809b00d494284a509563afc9d186230c6a0c74196804d0cfa0f4403c8267133207bc47b89c280f34a1424b826703d61a62036c01f01c2162c036817700f201d40c88e7711e235f42b589348323162c14589c3122a12cc4e44177806a12942558ebf0c460c74196804d13e219f4122899880db007c070804f094a01b403a817680db038402784a500da05de2c580798516262c4e48227124101b62c58e810e45013e3118d6a803f03840278177003e47fc0c888d3069645f200fc0e1009e05dc00f8571125a00d41b1401f806a01e403e801f00da24fc396848682ef00d489a817703e2079c036848704fe26ea243d08118f901b606c84aa809f00d403691ff090e013c0c8d25d22f9013e03e804f032235342c74487806a44d40368177a3fe16646a68e9480db05dc310855b00da121c4968994890f05dc31a84a501c2156c6a6803500f224fc2b0858b090e281c40c802d0fa2478c39e8e3522164672036c1770ab600d407085e51a9a01b22f2c035226a05dc31a84a50b161c8a2b9c49b18f905de01a8dbf0ae6188c32484a502ee0d8e4b2899482ef162c07089bd0e4601b610e81770b1601b48ae8a070bca1abc40c41778096457404d411d82ee0d8c08e49cd808a263e6448a73183125864b08c88927f24fc50749858ad646520ccc1990c0203d444d80e501ce2f220ccc601033211140708551142614c42928d5283d71294311863503d615ca498c31d095507ae9d184ab063a036433e81eb11ef275c25f89148d33270c51481eb2621066607086990aa24a1447b852503322e0463e4199a50a23dc29284850aa209fc3008a370332126c3e448f78c0223da34cc0e10aa21a642928601091e28ba34cc5511aa6180434c853101ca4e8c49849659d1626f44b2438187620e024bdc11920e6454a4bcc27f12f10666267819892f3414c5fa49738be616bc435928292e31a4c9784961908a337a4aec73d0b6a4a5a49fc49b19a5248624d8d7c91ef154434c4079809601e2357c8ed0d5e4672476d05319bd121e2438de09027204c4224819891e3222391c28b0e451cb623288448d33354c6f085312815162e13c827f18a5121e63e8d3320a5038624380e11b76162c2ff8db317ba319c013873f2681162e6dd85ff004a23b46d1429581360a4c42140e1890e03843968c050c1a00946f98c9b23de162c67840e18e5a121c07088f7052a18cc60e4295a3de3b7c48e40e1890e1cb44908193127e2e646888231154a2a843038c930b564d0434c87e70fda1fa43848ed51d5a1734165806b052e0a540708818927f121c396802512ba181c49f8bff0a7211d43f38f530f1e4c3c3b1495f9fca3eaa4aecc8117da24fe013891d018626e2396c487004a24843968df3193624f64208cf10a3f183428f472d927a1cb43198607006a009460e8cd704fe014422289bb127e3afc01181ef03d63e1c8be925d23fd24fe012843d19ad1cb6012884119022d2441e872c927b00d44998051088a39bc49cc43d20fe10ea499c02519021fec6c04923888a23d2490c4871242183464d92411ac924863e58486923b3bc47d548d588b621123e5c60711a91cb63e5872d1be9241601a8051088a1e9c8ed843c91db111447648f78c662eb20edd3590f12076a47ac60711d923ae261884519ad239e63c940c91cb09cc63d48d58aa213ac47948cf8be616bc14f84670fa21abc2cb85d4919b087474f482584620a643d0c2cb1fc61e823c2ce5b1daa09fc2da88c105324dbc75d4487890e38146458dab0f0a338423388448f0b36ac645827f0c021e146a38bf68f0b21041208de2890f121c7038dfd1c0a1a4c6d58601104a362413c856b0b8e208c4138e650f0a36242b58dab04f223344cf8bf6919b09e42da8dcf05320a4c7888ce0904b1a4c6d5860116c2209464588cd17ee20f44608ce0919b09fc30093a6918309fc74348259b5618046aa8c8b04fe496c3a2872f9d8a4d12243ce071c12121c7028dfd18ea1a8c6d586011201121e7028dab090e23046c44487890e148c7028dfd1b5618042a88c8b04fe1cbc362cc8b16c220f467085f99fea2112243ce051bfa36ac30085f9090e1034645827f0d8a1cbe5fb88251cda378c149829922663382362c03716c22d7441e86c519c20ed46f146c58e361b1438f8445226a1bf2243ce051b56322c13f8d5524b61d0c72f87451d8a05040ea860116b62d7c72493450c7e158c34b853d12e2273429e8371074e0e841d589fd13ee27bc1f1835d0f4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40bc60c8c7d08c201149618181185d085613e82cd07c21c6c349933c83031b64644404d803e40bc0268e0d19ce06040a2847b0119060600f902f009a339c706827f010e1d1476a8837119e383c10a82bf006a1114701848f060604740c08f391a46148c17a43039c1a18048178ce716da1bf410e81e6857f007c026902f0f890856026801f205e339c706827f010e200c3a2404d803e013410a8e0b205e214a10ac04d003e40bc15f830319be007c02682bf042a0dec23dc9570f0a1d147d4437b881a0c0c13f854d010e1d147628837100e380210ac08d028a0afc181827f0a9a021c3a28ec51daa20dc70085f3053e3544493821505990c0e81787d119ca0dec0a38302867305e40dfc14d037d0c0e046840d0be640bc5678ad304fe153427b8193010e1d1439e87410e863b1471887591aa2392c34986a10d2e1c7c2728ca709aa00b424780a51f723f348bb80bd016e0f1419c84b701be05bc23d87710f521efc2b3830289cb05348ab837d09c91f460a3837b011a103413f854d010e1d1476288370f0a1f44403cd51273e249a3e8c27f010e1d0c72f87410eb20dec046840d0a9a348426a802d091e029427980b70d26037438f8035088a44d47c347859cb628641ac8f3486f709fc0a580870e86397c24786011da10afe81787cb06f6051c2a6902f0f0a0afc2f9884c8f0b09fc043840d100e213215fc14d057e2134367895486f740bc046814b04fe1f44043404d809a37fc026801f0d8615343c2837b003e01348178cdf003e09fc96188030e8a2532401c34101191e1681788030f0a337a401d2c312ad1e1613f88b91bc10d063008784809b007c361854d009a0d041bdc40d0b42256c49586ab125a3e1a1a0c08d04f6007c026828d088a230a026d2c3205e01346718de506f6347a026d2c304fe0134206895b0d260d041da8d1309aa04d41e4c08710061d0a1a0c40d12b61a4c13f92c3205e329c09a80870e8a3b143009344809b09fc961902f011a0f241a08cd31a26021c3a28e5b009a0a6478c4341811a4b0c1e4827f205e22e465384d5068122e602e888982ae3c92429c13719c51f463e8884d9c16379c1da8ce4900f1d1441b8ec50e7a3544349871b0d6e249c6698349194d1f4639e8e350e8a3b144f98ce31c4a37923e5cdff1b52378466f846112c11f164d48e0d1bd232441da8ce68a1713542678d1687a700946f74137853e119c2db826507a621443a5850a81c3149c09b92d080bb2dcc043401f80ba007c6d680e11b6a149c267917718d11f066d680251b491e860128d6e8e4714b469a462b81d62bca2ccc5f10b3111ce2ff8a1280bb18ac0708457003e0174391852d0bfe319423584cf0fce1e845c785ff08e51e8622b800d21411c8e02e862b01c2007c22b8b0b0e462f6a3b7cd6d0fce3d4c2da83891ef91cb6139819a8e4714b401389a480bb007c02e862a8e3b009463046bd828e3c0a02ec213088a0172357c7fb1add084e0128da1091e084a2dec5bd25e11a665888da88d1740d4751462b803e03846d484cf18c614948bb44418cd61102314c14b099e21046cf852515721ff440387cd194a247c80f45e58bde428a2ebc02518be368419586a31cfd16a62ba87da8b3322246dc458fa6421bf22c4d1c90e7a371a2c1c025182d0cbe22e832e8a17000472c42e78a16125c1734535891e16d487b424b939a3062062cc831322360a00fc0e1003e092c06285348ae700946f68c830bae360a29ac457004a37b464185270c1a481220cc5270a6a357a062c0c5088a1c7400f416b853e2782062c01f049615cc070816b0496007c062857301c2183463b845708e21f9c3f68f531daa106464a8c0104f63bf220cc05718ee494c5cd823104c61062062c573003e092c07080c502d7160c306845708e21fa4756816a8b07325460091ef19d505ae22b920502d503162b9801f136a007c306801f01c2115c2b984710fd23ab43f38f5306e2092c0b589db0b0600dc2c782650189160e9028d8e82d737ec5cd40c5899e115c23887e50fba1fb441b8ed50fce1e3c0c9805701161624221857525fa44cc14982cd24aa160c284850d018a0efc89587c10ede05ac93d84fc8b070f042c1912e8b13133c02b84971d7e4adc284802302ae07147cf8e53052616222c7cc95200a30022c4c3cd059a495489585838f82215c35e8689202515ce00f852d01c10fc67e28cb8877b18743154389800e243214ec41f08a5092e12587cb003d092e00f824b07e1041e13c8607044e15ac4e88389020e3bec16585a90b620ef414e87c50b050fc6303828b105e231a125c0e1003e092c491824707e1156e41e922d14f5140e30391890fce115c28185011f7e3212281c83d151e140620f90a087e3181c012852d23121f941f88fc5182d121e2478db687e32a3c41e8c8512e631fa1b1ccad1715092e00f824b06c5078683d81e086c7111c47a424b803e181c07084570496148c8b9836307e22e5c11887ed1daa099c85b82cb261e306a1f8c4570c0e148c8b987e7099e21ac850436388ae14048b9424b803e181c070845708de1fa47568247049637ec5cb424b88ae181c29384cf11122c82123c4571d2508563498628842311f434541eda5261f5c39d8f1e83334c140168ff90ef1007e00f81991bfd07ae1188fe510a5066600f819901c1079e13292428333) (ReplayFast.packedGroup 6 0x1342f68ce3029609ec04387450e863b1472f845283b7013430a808d038211140288035009a05f42f6805b087a18643b383e703b632346ff8b111c0a128c96186c7086e054c37e83470522472c6c541db8682322440c81db18a610dc64584cf0a4a16d43074437888a014421e84a30d8e163a1a0c27d07ce021c1a0874482ef3b6422881768383013430a804d0bda070421b84870b05141635185390b15121e0128c7f18de320c6ef85390fce3c74384848687d738d43e683c7234615d424b83eb15bd10de0e08c8d011a07041f38c7d183201342f681c1011a02a430c8c89049e322c2a692c30d8630bc26a86a3008a10dc3fe84f309e2420c3eb851d0ea64f320e0c04d0bda02a413286d9004a0704665802d0a0907062f681c084931a8c3a287431d8a397c12493148db31f2c0468265009a18642f6814b010e1cf43a187cd1cbe1b642478ed08db3338c6f288b91f6a3812229c14b26b20e6476841e788a6494c3a28f531daa1f9c90181e719e11aee8c48f470fcd1ade22a8a388a0b116c4dc85048b1f01443b380330b1d195e17f814501691896011863503a5183e3518625262911ee012847b1905098e1338d9b04c5076e13e82ff044e15ac0ed44bd9d8a173213cc227116d09de13d8f48809b013413c82771b5a183c22286d30d6e12f4694460f84f21f0413bc04d04ee111432b860f0da634a435bc4450d6d09de13b804d0cae183c01a86d30d7509de02686570c1e09e43698277205e15147a54277804a320c66c8d8304ee37b232bc04d0c1600d402686d30cae1aee339862d11fd195e13c8d8b009a1b4c11386731acd09e602686d3006a09e431686570c063e3232bc04d0da609e432b803518c636a434d85fd0ce6051c3168a4f13021ac41d7827313ad1ade73985331f0d195e02686d3006a09e432b862d9ce620ec4978e71234d162e55186bb08a2370c2354279809a162c13c86d30c5a371435b8c651082304c22d8c4d0c0611c43f3870913421a6c3018f7e8d6f162c13c804d0da6371431688410c061adc6b98cb319691ade4208603050a00bc4368cc50d3600bc14291251dee4532316c58b04f21c742c582790f42162c13c804d0da637143018285005e21b402686d31b8a0094660902f1e95162e13c8c631ae236a4026853b0d36449428fc7431cbe051c7e742798c5a162c026860504f2315434d851f088a1b4c3398a2324ea289228fc02518a109e6316858b009a1adc42082790c0a147c60d845b0a8a11c43f687290c0a089c339856b0b59147e222851f0fce16e235bc62d0b16013413c802518fe2acc2b58e630fcd147e384851f14c118b6026858b0d6e1b64420862d11aa32f2316c6d9088a18b402646d9809a162c30286b7004a13946bf46b7a0663d4c3f386051e151a8622d8457183918b613f86a08b1701342c5862c8caf18147c6462d8c0a1b4c6c386730c5a24bc47f458b8b16013430282150cad1a8630282c310e212143a291ff1d8a15846e846578b1618143698c530b3e089c2b585ad103a3742316c227130a39c44d14533806a44d228fc0bf1ba111ee0128633182d11ce29991728587051c34d88710c8e1d0c22893b4842b14ec323845122ed06769038fde82d7009466a404d809a007c817816b135206742398cc7166600946d284451cde08546de86c70586389c15489e088e705ac026801f13521534012847b18c21114239853918c911ee0ce89a9205e10140288767042a17fc4ec8cc9005a4a72202c025205e3304202880d1b4d1016012902f1982116c01692c312ae33f4041416b809a007c817847b16c600940b58c83183e2abc651860d088a39bc10a8ca10d8e10120b5d02f0b3205ac28f8cf482d711140288e6f0aea1d9c81782150d8e0b0c306816b19e600b4316416b8c1a13940b58e168b33183401284e51bd914162828c7688f7013400f86570b321a84817847a8d4340bc350863318351a86222854d0a7211ca2ccc025205e305c643845b0d42321463f854d004a181c29c848f23f216643f384d51d4e30b417a8c6e8d4300949618c2d18fe009429c848f0e5613543924657809a181c00f902f11aa195c2728cee8caf007c02688d50c0e40bc2b38e6f0aea165432b802d19da18b622c862c8caf01443b38d030429165630384e48acf0094303902f19aa13962478539130d1016161816a837b05e40de43fb880a0fec199436788b60d9a25bc1350cae000c2ca447b8c66308a229c27d0c0e052c76c837b8896280a181c43d244a1e52098c1311a3d0a76230829c8303123c879916a809b01346318181028e36a20c0c01f009a26a46318dad030240bc6618daf08ce16bc139802d0d9e214217ac40d057f153419c41819b522cb40ce8181042b1534222821500b60bbc7194181a586342426a8c63030210344ad8693091e2a1a0c0d02f1986367c230841f258634246d684530119013600f804d192206042a687f7081a0ce40d94181991a060415f902f1832323c14f85f3088a39bc36382c313c10afe0c08a9715260afc20685a112b61aac4968214857f323430092c3011a3234644881902a61a8c4b68e7b1305085636180510a9a11147c3843d00b624ac2518400830332348178c1918fa01142a68181191e17cc2d7829f1c4a489c3a587510d6e1c2476a8215011a103438d86931e7908562f982148303)) (q (ReplayFast.packedGroup 6 0x3d4c3f387451d8a17fc2b591e1249101e62ff858a807f038c2a091210fce1fa43f787571d5a1e047b38f0f00d649140d68493001200fc01e8233077e391c23f406d85263daa02cc3490e79013602685ed019a01e404a806d205e186417a80c502fa185421b8058818b009463f8c17185a116c6ea406d812a01e4066804d02fa17b40628051108211140368615026210f424b81af18ca123c27c41af835e306c3198c94835f1a840d78dd5186506be29392030fca1f7495b810702ca18cc61a41079baa3032062c09500f201342f680c518ca3184633932d036a3754609922d1851031604a8079009a18540be80c5020e20f42ad81db09aa2a7a083c09508f601e2062c09500f203146408c8318a2115c39140c5818a3c240ab804b012a01e422a81af0ae6041c3918c54835f326c14a8c56820f01e422a804d0bda149c90187e50fba42ca062c04d0c2a172403c8619012a1b4c2f681930d4200946408c8318a2305c237852d0fce1fb438487831daa1ca40834095809a185403c804d0c3203340be85ed012a03140d78841086e04c40fa8cc708b6079a0fac4e5198a342c22d8506835f013430c80c500f206bc20287c083cf36d43ce8dba835f03141098078818b01e404a804d0c3203340be85ed018a210421b8131035e24f422b852d0ce906be272824711aa33a2098c44500a210f475f803503ea09ea062c079004a0254062902f107a2d1c36d8b48818b01e4012804d0c32031496185990f5a0d9c2b340c5809a01e401285ed098603146f6879d1be5031603c8025048e23aa04ac0cd009a186402c809500f200943578da480b301443b38058812b01e40128d33009a00d42f68095009648b4145809b1e121eb444e8293035e3bfc227409580f20094699804d0bda025406281310ace116c5b841319afe22cc66a40c5a31a031204ac02509860314499852d004a276c1f84079809a185409880cd012a31f44208c19009a186454b8c6302fa323402c843704ce322c03c8c2f0366205202cce6f0b0a176c2228051087a103401a817d00da1534250851d0d520bbc02c894106a61bf2098c095026221048178de31b3e48b41328f092606344a098c04d0c2a04c40268619012a367c6d4817d03ce10dc17641e7812a04c46cf8e6f009a176c6d68cc30c3217b46b8806d050a1534961851d219234246d48157089612da098c04d0c2a092c04a80cd009a1864206803502fa17b4098854d25861b0c21b826519a637946f08d13118204d414c8693010e113c38c8745043a0d2c7628e5b09c23922098c0cd009a025412582650c32103401a85ed02620144222843d1cde176c0f38ce11c0a37f446085b50d8a1a4c27485231d8e1c642b0837d0859079e04a804d019a092c132817d00f223b423288451bfe079c68f4079806a01e40288445087a07d475f827b9bb61bf2125c09509c6379436e8d7c8263334c4098de4812b09ec0988a9718c6323404a804b107a099c04d8c530b6a0a4c108c2270ad600c46e792a9280102560988c1908c201146468c63009a186464482111916153496186c3185e135459a82990e961f3c04a91a302ae3eea108c13118c6092c6464131826208448178dab245a36b41398f0926063422098c1310422330c6848da91b5a098e230841f026a13540168181a1523dda098c181009a186406682f5026236aa108c04d026304c430a4181809a185434c8131826240bc91682651e12055c0c08dfd1a3a4b7c41f4181826240bc9168f0902ae0994829937a82630334026861904c60d04108813119c6337c653827f09aa222441f4131808a1184098827f1bfe347c26a8180826304c4195434185ea0842195d2c319be255c45c4131a58622e41da813084c710bc3e58265204a23b2108ce05076a33820f3c165096d076e41e902f01162abc28184988383009463f40cd809a033481788410bda070462f87c103b640bc6d48c631b5609c431441c1819a0a3491682630f56054c44e40cd809a1854026861903ce070462f817d0bda39bc2ed8211019a10dc1a0832b185210cc632434183ea3a7a195cc5f065633146da8d0b0b1236ca195cd9b18be292c04387451ea63b143f392030b9a36ea108c1e7088a070462f8035009a17b46d48dad18c61a8c139814b005a3d145b787450e8611447628e5f0b8e0e6427941e784f60704026861918be17b43e081e72586084435b832b18ca30a492886a3149614e426a8dc2865709cc0128c5f1b420cac2824211809a18640e081e70d864b0c2a687c118be330c6d48d9f0fee318c68480450d46118413984d507d61cf43fe808909e64bc400190830f9e14743b2909283cf07043e0804d0bda079c02681c10bda076e01281da83cf317c6d48dad1b56318c292817784e605da0edc5d71b45070613d81c10422076c026817d0bda186473785db06820334131843703cd0d0666784e51829079e0f386a118362adc60f41e7868223340f343418d7633a2148c4570a0d0846108827b8c2a0132108c1db038201340be86191cde176c59880cd04c610dc14684451d3e07d43d58153128d07d611f844500a210f475f876700b600d437481f5085a084420e84a706524fca066ce6f00a21d9c222843d00b600d403682910a9a4b0c251851d02a61b1c20086fd068e14cc066836d1281076e0e0808d03b6306466f8445006a) (ReplayFast.packedGroup 6 0x7dc24b845902ba12041498057094e0c4c31a87ed106e398418385a88627475c8ee8ef302ae3e14899831d03ee125c22c8a5302bb30143218bbe819b3bcc0ab91dd23ae03345ce8c0717822f941378fb2819b4774779815723ae2ef422c87ab019a17c429c815d17222ed40bdc273107d057635184f1020f12f440240cd973631dc5df8957012b16dc137835b089a29b2047c6930c220dda024c0cd0092023c083815d012a17fc0bd42e18b7613d20bdcbaf02f62f3a04ac2e106262e8404a8ba3051209cc4638c7b24b6184422487431766397c9c6431388b625dc1398c7b17860a2446386110df24812170cbaf08b60c4a0aec107176230246838bd0820f2e745c38b9b06f62e2c22d92490fce3c745c5813d06c6123c3088372811f0334083808e81d312dc3fe85bc81770034854408f89ca01c40668049173a2e1c5cd845b011e2e6429c8d35171a0d046ea8b88811f480c3f28e350fce1d5c78e84cf08b6295452c8409032613f4091815d04be16d48548389001a023c8cc81670542123c05d887d01d22e7c1fa8611110105762678527091e21f45cf8611215234d443c8289171901260ae804906f617fc7fb814b175e2f3c22d854104de0b82024c04917222e9463b8bc508b62392024c401052a2ebc5e7845b009110065c38b9b1716116c594415d82ba041e083837b080217fc5d786090a72377c60587e725860c8478e8971177d10062ff8c08820f0dec2ff810686f717fc5cd415d82ba2e1c5d28baf02963b64143837a82bb05742728b9082bb116c200814b08b60572200cab717350f9e2e68b9a87732c44603437980120242066d10501990dd613982c281e716dc07940cd970e2e6c0668b8909aa14e48fc8db90fca003471a8eb686e7425c5cf40cd80e203345c38b9b0be20dcc5cc845906ea2e2c92487e70fca1d5c71a8ad686eb11641a0861b17190dce22c92030fca38d4154926520ed0c4e3ad8bce819b092c066410796223012066cb9102922e6c3518539091e43448fc404984de31ea01fc0cd007e0c4c0388049062600fc08389a71de623743f3876510950db6073888c820f01c4189803f020e154427580f501ce225a083d1d71f0a0c742e491dd2266015c0fb84a70c6a3afc1498459020e0c1c3ed85751cc220dc7cd41f780ae46f4221858d1cf218d405784270045041e8eb8ef302ae116424b81f7028e041c8b043078636109c21280232596074a0fbd1dd07cd041e3f387e51ea61f747de80e119350126024813b157d01268ee805725d239f47c2840f23ae11643d5815310ca012463a907714d5012645288a3063a0dd41b9837911420124457830703ee11e4359403f807e041c1b680270be2116429c814725a10db62f884591bae2adc60a4107a20a375c60f403f820e0db40d08dd7181e29d41b88a71007d041e22c807106da16bc2f883991bae23743f38f1d0eae14e42048d3518220a24014848f01ce041c0a680bb0682307205dc90d0ba2004434983b901750e662f88ee886db44141b6437d891e039c969436d8bea296c60f431386fa0db42f885af04960b4c40b831307320104202841f0be216bc4868c7525c23a842e643998be211641cc431386fa0db416988170be216bc125831308020104202d2cd052615ec516431386fa0db4169881708120dc42f885af049611642e48a89151a111c29c88dd080a1f9c6408709099e0804850842308422214441887f0c261c34369888706261a5c7eb440582fe026400e8dd30cb90db61b681f4880316dc20f85f5018a24342d541f58496320a01fc0e303ea00fa1f8c5b706690fae0bf8099003a42bc77693f31cce18c432d43e78cf630d21ddc5b71e2e373a1bec37d049600942e58c1687332adc637437d84960d221b6c53901890d260128c8284973ac489f41318bea4812066c24b019a04c41a44367a2063d4c3934349a20a269c6244131849648cc09842fd9f7a33fc77e4131849603344d38816819b033409841db883e076a098d1050262477433d8c36826344140128c8481c3115c29392b6819b01c49198fa7217e05d40708131069203346408aa71866115485e81af051231d2066c5ff1f4e05d491984570a4e133c90187e71e3a1c24066828906ce0bf42808c6e86cf1734615434980e2038409890bf24660d2494a8c56869317fc90187e50b6a4a54176d29718a104c67d3817502ae42fc9198c83186a04c464d40e19f4e05d47db8053007242fc89c9233056a0d241b380e10c222b8457391ec81c3009401385ff01c237dc1768d1681c300940138457242a038410e8eda86cf00940cf8efd1ea61f9c9528932869300947d38175217e48cc6f98d191e0e237a125cdd704950d1e2da8273169e21421a0c1791ba61464177c323015a15bc13dc289023a0eec6e9424b849609ec8828c1e84f709ec88282ee85db04d4176432b8bfe1392177c5ff26821f9c78e87570fd23ab43f0802915162afc0408df101ce123c60681230292002411580bb25a6305460882f918460a2497792c30d26123460e42ed8a7e1a6c3318ac0852b16d476c427ba20a3082125cdd7157e051c09e8c0e848f4c2c8399048812f04f457680968427116441941f5a242433c33041e7850621d201fc13d007d076e2da832e835f09c458b413189aa149c7ed40cda17a0ad450840c5a5c2434c9714095a24a))) (q (q (ReplayFast.packedGroup 6 0x9402486070486092c0db827f004e3eac3a08f531d5a08c47738d9723de247479381ab00d63bdc5658ac7007a0dc419f81a30dde088a125c003009208c40db827f14ca47520dbc243004a06dc63f4243800608c4024895f0486092c37d80028497000c02486331035090e00180490c0e089e899829304ce07c2111c0490006099c11886070e661e7c79382cb148e0b3a10bc01f08b2181c2878472835702a40d54049804a012464191051bd905ee11381c704c2090a024c00300922e6c30684e51801040645a859711890126080800302f6116c423874b0e9a3d4c7569005009105ee39a8c1e8203000c0bd81010df505ee8eb81f702f507660928b12837b17ec77c9262836f000c118860d0a721b7a080c539020106ae0138dd883370d6c13893da818f136c8a840859a82069a01fc1570a19000e0428003007e2f6a042c03f0006319406380251b4236d40139133052609cc2da8f7d0e8a1d0472d8ead0109031e001803f198a319422d872d1b69000e001803f018e066a039c0310ad601ca0cdc02517d5031e01f8003018d04c61438f44822b158494040c7972e031c08a92331755045601685cf1801031e6008c03172e094c5d582d31796475c8ee8bff1de6042c5dd40c591ae0242001c0c5018e0ad4001803f022a04c440b854701d640048d88af2826300fc0628003018e045415a8f9f02ae066c09881b708ae06ac6b241b7856a3e7c09881bd08da1f9c7a9897f1f7904c60ab81870262357c33291ac83370314063803f000604540cd84eb0bfe11d43f38f5305f9066e15a8f9f02ae061c0cd8131889206ac098419b8bfe066c23787e71ea628cc7de41ab8a8e18aa098caf90835045601292331bda3e9c0ba90bf246600946f582911a29031e00180c5007e031c013811519d647d46af4115804e17fc08a8cb10a8e1cfc23a4115804e259a063c0c719d604540808670822b0c6c2f686091c324b0c08a874b1ea625f47de4115822a1a02063c027018e17fc139819b27420762063c0270bfe16d41398f7d27423b747a986930fce0c842dc8cee8007031401f8131192a17fc15a81b71886009463f8f9f02ae2a6454e808b0b92151c07584750fd21fbc3f58ead0f0201ac0d381ab044608cc10b8c930aa2115c00180c70f36278c48c86111ce6326433989e4818f00f424e80c6842f0ad47cf8187024906de64a9233217e31fc28d8c928263306c01d845b1f963252062c03f042e04c406241a1893606da062c0c5004e00946f793c31bd9031663f8c9704964b843ea88370ca6325406285af16ee21ec14992cd192613ec5374131842e00fc0d08c9505ce0c6470b8d5f026217d4918431985ce32548ee8ef302ae38447548d2685cf32548eb8e1708b250146af41a185ce009c0d083191366384a18cc02723ae1ddc6b041a183420b9e64b82d31886475c8ee8c931862136c7798157192617c422c80e923121fb43f288370fba0b9a10bc03f042e17fc18c8341004e4f0c676434186320c6e01386868633306c2e58c96862719b42204165a1f20592183c7411d5a192a125c5f5192d085e70b8d9519d506f629685471ac905964ab8fbc8263106470841018a5a3842074c52d0b5501268e08c1e807f012401f8b8f06562f7a05dcdd307d5012601f8049004a44146304003800600243dd4049807e02ec02440e18ade3d5a05dc0bb0262015c8998ef302ae038496d817a81c304042a880e90fca1f740708497088617742f08165003d03860708d3d18ce0d9c6dd40bb826202ec0de89a92586092a0dec42b0fd21f841be40bb81d21f9c3f287e91ea63ab489f8c6918ce020422b84cf01750596369838b069e1b82074d341254a03a46dd4131826205940bdc14f024a03d41b6416580ae4b6c09886e30aa203d444b80eb157904c6125817b0c2a17fc02b8175201604c47218c5f14320c8c0de82bd0636236410b816513521a3c33f89990c9e1b52098c17500ae402c30a85ff003e1b4c29f869b060e1ac40a681310b1a188431743078da6153c521424b89822afa0dec3191d3505ee634824b1b7905962a681bc8263015c2218ebf0235012601f8048822b0a4c79b41018a82295a074c5ed0c06007a024d1051bae304a01fc03f009200940748b930202045440b8ddd1fea34045f7411597de3e9c85f815702ea142c0bd8bb682032e4c0748bf102022edc5f78539026a13549af80071ede1d0c72f86bc812b04d426a809482032e4c0808115029a3c34189410197262f840a5810117e104566ee8bf125ce04c2080c26f1d62021a074c307068200945c98ba70a722edc26a845b17de03a45f681150c062fcc08085b5194a1f8c0038346822b04545db40e988b6059471180e90edd0d060128307068214fc6ee85270c990d061838bef174e03341a08d07102d0d065f78cb30c062fcc961831396222fb2183c0cd25ce3b4a066c0251725012601f8049246603320aecf530eca4ca488040cd807e0124038815d019a3bcc0ab8307173a3de45e04307862614e457a8306862711645c485f51ba904567898471000e0452183c2f30835057601f804902ba07de0c38ef282bb0124038815d019a441422c869517322e2c26785f5091e04f431c415d87722e72066d1d71f0a47748998ef3063a055c0fb8497019a301c3228bc0819b475c8ee8ef302ae3e140669133063a) (ReplayFast.packedGroup 6 0x29dc2da8025182e1114028843d1f0e02fc24b80dd121a11d460e87e70fd212840d187090fc203842b0857109961b242df892d0ce61a4c61186110b21023e2ff845b0006012401e800d011e11c40288445087a08f47c380dd092e084c02140bf91062b0c442408f88b6010c024803d000e205c94480250fce1fa43f78f1d0fc21e0409e848f01ca15b40d6909715ee19bc1f0808f190d010e001800d047a001c03c8049007a011c60d8c43038217fc95c844500a210f47c385b50fce1fa424b80dd0e121f8426284cb090a19bc33991ff19321584308840b0b7e1a4c1bb400d8006012401e8047006a02fc2228051087a39bc24b8575001a41fc021843a81d30d547c34043800600f400380470bfe03a4608856b1c8a210c41382930fe23bbc02185a681d3116c2ff846b0fd21f8469a8c3901b3123c2bf40bf8006012401e80470202116c0128d3518a101260018079002e001c01a80bf047a0a2417580490dee0acc1578357272618743138a9f077a2aec356848f0d3619cc51a40bf800601e400b8007006a02fc222805100b610f43d383131cde38cc08e86a4817f036400180e9008e130c05f85ff08d61f9c3f28709044616d469a82ec81b302fc001804701b2206c080c1e7182d03662ff80790812116c29c846b0fce1fa43f085b51a6a03646288c27083e430206cc14d05ea05e462e81b9091e2da205fc00300f2001c62a80bf1d3e087447d40bf98aa1024001804718fe05b400688430a46040414986110d86267203cc00301b208f40de8047007a01e464a8c1f06921114028843d1f0e125c06e82131bbd01e60de800301b200f411e8047017e07d42228051087a3e1c24b80dd00f2305461e92b904271fa43f0923480f3000c02381bd01b208f405f803d04261a8c0a1827100f107d60fa802518dd07d60128b4d182d02fe01e8003183631cc62181c10bfe4ae42da8271088a014421e8f870fce1fa424b80dd0e121f842e080bf0989079e60884551a69036614781bd0006036464a8c77188e31640a1834904d211140aa894681b306f401e8003008e003406c8c4f1fee30547178dde81b3000c02381bd007a003400381e700a2111421e80351cde41fc21d80d9002e1a8c109814303ea111402883130c223bbc53c93cb04723e1c1aa8155126d084e5a68c0e801b306c0068c5483eb1ac42aa8a16812f123c17f80e5012d079e0018047102e07040fa8025182e314422d85ff03cd07d6627822918dd06f60018035037a11140288f970f4e10f4737907f00f7008c03d843a83e71e2444541bd804a000c0238c7f1906305c5a68c6e836b11542a293a91a7e180c22a82c10d3a34d46bc416d9836324c2ff81b482d708f430892c3082a15347ec846907fe0abc71993bc820314e42f440f38c221054361854d1f11012630882e4808719cc611400d88b634d2005c0dd1091001e024800b07a6009400580490006001c023804d102e36846f685470019002e01280430092002a049c003009a205c6308c6f12a6320a021c0250092001c0018043008e17d422c804d1bba4812021c0070092000c023804d1bba3184641800da4c61fb441b85fb08b20a6c97e826723d2165c0de4007800e01240b583d3000e01240128ded101a31fa003c049004a001c005cdf906563212003c025009207d40128049000e0e6460b40078a72012400588170006013401a91f90fce1fb43f288370202097c00380f3001a009413881f2801b000c11e8e350be216bc22c82eb257e0a4c3098f752332024c369800d00860cf41e6890d02da134c42f4007a3f21f9471a87e71ea617c401284d514760cf4003886b10d23ffc46886130a9a3202080d1f90fce1c24012800313d64e6c35180f3020207ce4068c6e820308f4144824d020103ce3c78459004a03cc4068c508017002c024802519b637e46838c84801717d40248025049611642a0920505ae11642a084710fca38d43f688370fce1e3c3848025151a2a2464185af04260aa40f982011cc246640af85770016003419e825d0aca1ee2125ccd9042e305a079c2a901e64c7464140498092000c121c44500a20c4c01a804d002e01fc74f83271cde3fac7108d4d23fd085e1398f048093012410b42239c8a315a10bc00300a2111401a848a836f01442228b388357415401141a3888a014421e84a1062600d48ff841d13a50336369801e807b14e401e40c39cca0f2a024c003088a014421e84a3006a3b3201ec5471885004e007909c800700f4012800303462faa001c0cd0186033422d8003002600f402481a3175644cc14991f70fce3d4c3c787628347000c00985950091033600180490c0e1d1c00180131f520122035c615003d004e009803d019900fe97e85970595004e009803d000601243198b86802700f45cb806b0346172401e8b9914aa296402480030c0e480c3f3878f0e12133c293845704ce16d4724934516422f8c10085630d2e004c210909d10120a4c14b885b1f3e44c401f41a3807a2e6400182c50092185410b8b9c80d700f40019133052601240358843171a00dc2da82670c0e2e5c29c91f70fce1fb4384878f1daa39249a283e717c6095c16582cd0ac21a4c5c88b9f038a08741f086c303fe0d2c18286f50e2d01ae01e8b9d000601248db87ed106e1f9c38484590c0e099c724829b25fa165c993403d8006)) (q (ReplayFast.packedGroup 6 0xd4028844500fe0474181422b88ce06f41488031057e00ec073822b1f4601a2185c4eb16f6023215fc46f0522172424382bf04860c6a15fc5ef0ad616bc2338045070247f4185894509ca135414183f5082a11ac15f808c89f731e427d44fd88ce351217bc0e709c20bda27dc02f0cad13e607382a905ed082e1548e57041506c601581b087033dcc88992388007000c1c0419180060642275c0030fed13a600192de89cb000c2cf44e180061b3a265c003143d06ce00181b28253000c09444c980064bca261c00314cd13060018b64897b000c70544b7800629a2253c00316cd12760018b58811b000c046449980062a4a249c003152112360018c8e8917000c54a448780063232240c00316ad11fe0018b5288f7000c6ac447980062b4a23bc003162911d60018afe88e7000c58c447180062c0a237c003172911b60018c4088d7000c617445b8006324222cc00316d5115e0018b6088ab000c582445380062b52226c00317f1112e0018d8a8887000c6f244418006381221bc0031c1910ce0018d56885f000c6d6442b800636ba213c0031b5110660018b2a881b000c593440b80062cb2202c0031bfd10060018b5487ff000c70143fd800637f21fac00319150fae0018e0887cf000c6aa43d380062fda1dec0031c0d0ee60018bfa8733000c700438b8006383a1c4c0031b550df60018d3886f7000c6ad43798006354a1bbc003194d0dd60018d1e86e7000c690436d800634121b3c0031a390d8e0018d1a86af000c691434f80062ee21a4c0031a250d1e0018d088683000c6f3433f8006378a19ec00317d10cae0018d7c8637000c63e43198006378217ec0031b3d0bb60018b4485cf000c6f442df80062fd216bc00317f90b3e0018bc8858f000c5ec42c18006362215ec0031ae10ace0018bd4855f000c69842958006361a148c00318a509ee0018d8c84d3000c58d42618006318a12ec003152d095e0018ce484a7000c657424d80063382125c003197508e60018cde845f000c56742298006334a111c0031751085e0018c188427000c67141f58006339a0f3c0031985070601d8467038105ee0018bd902f62f520e1c00318c601349268b9483833e8c04041bd800632220dac5ef0b5e1d443a688371d5a1f847ba85d500d2167426484ff099906c6339822b0ad601a47a085ac8347000c0268d38833f000c646880b1831043e15e812080f703740804079805a2922012c0e511cd005e247810e800f158413d40038006441403d8007000600940cf807925623692001c003004a005c42080791905005e03c8017183d067e03c8003000e01346af413f9cde00d40288445127103a64a08618817f111401a913501d1024e23b885c80f3000c03c80070126000c02681b1102d02a60c38ac90f31024e0018007009a205c05f80250c0e0704049813f0b6a0dc45468a891d921f9c3f48f1d0e121d5c3f08e49268a08042b18697027a03942478f030ada02e426882c722c5024e00380250152024a09fc003000e01340e080bf102e181c7348ec8817f001c38e4017800601e400b8007004a36943068003000e013440b8547002e0094641822f1b4901261bc8510802f01245bf80168093012403dc00300f3001c02689048093005c2a38025000e3f1463040178006001c0268905102d00361508090800f003488280170006011c6758007002e00346af903f002e001c95c8d5e800f000c0038043004a005c6f6403d8c22102419085a1007a1aac4964043888a014402d843d1cde161403d4017827e010c00180070092111402d8051087a39bc2c2807b0bfe01e40068017008e02fc11e8289209a04ec65885610b6a09cc2e08ec50fda4c5a09fc32b001904ee0d181b6820305649c240498bfe01e40068003002e001c080813f0276012410b881680930a2411e8047006a0bac02482b3055e18b41ab939315c605b62478374827f04042ff8079001a000c00b8007027604fc9208816827f0a2411e8047006a0bac02482b3055e18b41ab8ad9272504ee080800d0006011c01287fb19710406080881708b650140064101801a116c03c800302020bac14985b504e600b44284101801a00940cf845b0c6d023e007851080f317fc03c84e5001901e6001807900a211140478cd1017f17fc001800d008e25dc65e408f800e01e40018e6f0b0a0144222843d00b6003403d808f0362350a047c00300f201442228007087a003402d8e6f0b0a01ec143845b0bfe04ec501407b80a2111401a8cd10f4e074c03d4079804a01e40068003008e17fc0218295199501e60068079102e00940018047011e332c16f813e811f003403c8b7f102d01e60018047008633540018079047a17fc021800d002e011c003803508aa333c56c852f19de18440b58fd907fa33a4157849b10aa4e4c498899680f3010c001800d008e001c1478cb719aa32f40da802f21ba33bc10e80498c2243a2021c5ff1f4a0036003800300f2003464a8047183e005c021844500a210f473785850092311c95c87e50fd2427c3f08c9b094215b4557866f0ce6328c308840b0d520dda024c04300060144222843d092e01e40068c950a722abc00b803500fe1e9c06e848f023a131461a8b370fe5010e0068348807b03cc20483210a9a070a006c04300f200341448003047a001c024803d002e011c01a85ff011e) (q (ReplayFast.packedGroup 6 0x6f429e80eb01ea225c449813d091e48a42aa88950e6618442148f1d11360b8444c405d8092123200bce8f010d003600b84c100ba07542028139005a039429e848f227e45dc4b5873d0e821d0c2248e350eb21df472f922b0a22069c0d684f500120034174405d80ba0dd40ac89b7080901762028025889604e401680e50a7a44fc8bb87450e821d0c2288e5b0eb21df413581c708ce144200bc02500da017400b807b068e2414016904505f901ee7cb836303820c6202ec02500da01c402e8427009204e476787450e7a1d0c762877d072601ec024815d073101ee11e8033088a01441898f87073210f406780f7017e0ff425082730b6a01ec0aa8289259603842b083651e864ce203dc7b3126e15842f68ec680bb009400bc1d5028214f40728ecf091e25ac3a1877d1cbe06b40d38017212e13d419b835d02be3aaa012c02d00da0124012842b057a138c09c8ecf050a0bf43a287410e86411402e8e5b0eb21df472f834702ae057c21380e50a7a123c04b8511035a425c27a80b90142003c19b83ef02360dfc8a3402580da00b40b0807b004a3b3c18c904506da15ac142843e804b00b409c829506c611fc2408e6f01060a140ac856b01ca15d43a2873d0e821d0c6528ea51d8a1e1c08887590efa114426e84df004a077c08085c503920c042a486a680f701b40b0807b03a606ac10c836d08760a14105407b805a440439e8e310e8a396c01a84451cde0acc01a817b00f506ae29e8579069101ee024807b06e505860b0802d009204e41cc8295010615ac3a287431d8a396c3be839307fa4c7444582930bfa3bbc1ff416180da06ac0e98273093e082c0b0449f84e600b488087430efa1d043ac87451cb6050429e832b01ca123c05b85b5038e119e12d84d9034d074e01691010e821f843ac873d0f9a050429e804904f60d04072848f016e0a142b584cd001e0f1c2ce8e2a835700b488087410eb2050401a844500a239bc0d5805b0b0a074c69b8022835748940d54161805a440439e8e35214e055c3ee816104e61d043ac87451cb60b0428885b5038e204412d420b8282496c02e873d02ae1f3443191a3211215520aec7cd1c6a082c6bd831880f70564024853d043205741a0877900f63e1a21fc7451d8a0d240e3888b08c2011486a443b8692279c1b342b3888a0144737843d20fe008c21d80a127ae0db42da931d21920a4c2fe8eef06ad01b603682b3239a1132159c2b3239a0b1a159c0e501ea04e4446827311220a240aa406d88ce01b4226810d087d01b607280f5093e0acc09c8ecf0ad60a1444687450e8222443c38e5b0eb213ec04683a71f064c740368ebc893f03947c744998bfa0b5a233c42f058e0c1c15e443f880a0a54183c307095d090612087c8882b1e5c3fc429f828229420dac48f027a039458f800101ca3672024c049036a1724045829f082906d60248261036a10ba0b0c161266d105630a85f70a950e0e095814108d50aa61f680c4827704e4767816107061d0a062c0eb0a7a3ca2034c5490a7a0ffa024c0c5027601a423382a9005a44fc39e87411c6a1d6402440c58276119c1548405144209cc00280010189082e18c93d507f90706016904482f738849598d4d085901a60348433036a04ee0e0817b037a11bc243806908da14f411e82c500e217242f78afd063611140288f87264a041c046828902763fac21f4107820e005a0bdc1bd02f6121c148803105524c743c887590a22002410543db9fba37321cbc11906cd0e1e3ac82fe870320a472f8016865f123c08c907309e905260a482fe864b1a8c2478149002e13cc29184d50a3a05e41a740698326022c03441f7a65e0f6a05dc1f701750c0e20f832e85ff00a487640d98a7a036217bc0330c590a0622e90b2840704cc1c342018cbe080a0f1c45d128906ee19281e2826f28142ce8a0880d301a40dd804d0502080409b82c68503119c17b8280857f039c14391b48503013416f42019ffa44fa0ddc1bb00d208040bd423399ee0f4a100c2011f2e0c6422185ef005a123c0a385e5011a0a247c18f6f0ac22082100c467036a13e422641c39f220b7a0dac5af005a13f20b1c48f0a761a6c140406982f6070c0de806902c5067e8a987fd10020afc83b416387ea133c24391fd06360aa47cb846f0076119c24780e7005206d40484069837a121c0cf831b1f2e11bc2f782a9060616bc24c825d08ce123c073802905fe0234034817905dd01a601480e7055200ec2f785af0916119c0d9846b02321d743aa86b51d8a20dc85489751faa1cdc10085d5084610840b180690afa08cc7b843038932097426a846b02f2123c073802906060234177c2ef1ba50c0e2e6814904e2208c4138e650eb22c8a17fc6a3029213cc3fe88010ec20afe3ac8011016d082e233820a8503135408c907309d909a647f9275120108b60a3824e83434a4c24780e70a4a0682115c4f3210613c20bdc17b055e0de490e846c825f123c0a3808d04d20a0417f87450e82414c3de8759061604bc05e80e7069e028422683d30d4605e42ac839682f708ac02681c3048608b4086817a845b109c11682de84870a5408682b284570b140388243045509a627588ef0119090e13482bf021a1724181824316a21132181c49f16a2110a15fc4ad080909a614a810d056609a401685c908961794046880b0656) (ReplayFast.packedGroup 6 0x1a8c1ff4043840e0dd2003c007090e0034021804d03561132021c007090e01440068405021a11340798043086e110c29d8461008a01bc1ba813509aa107c016848f014a020427787fd0e4209443b0406f8a7601bc046869f04de00ea039c2d5068d017616a83488077051c247892510e1001e0288073000e00ec06786190352109c02e89a8819f003496180ce8077098430082671049001e039803b001a014400380d902c903be89f869b0a76147a06cc051001a05e428c807300be0c1c121807f057e023203fc179058a01c41774007837a01fc22d869b0a76001c23581bd03660cba003c53b0bfa0974162807101ce123c06c93b305221fcc2da81070e12023400380be80ff06f4961846b007a02343d58271035e3bbc3b48f2480e700340bd8073009a05cc23783b5067901ce0bd8051001a01cc03f8273067a0b7c20f846101de0d3c26a812d05ae33ec7ef412d8c223aca077d2c3093206c203fc051001a03cc03f80ef011a1eac09681670bfa14ec0bb416785ce0a741ab412d86c60ffc2fe869d050e16d41ad855681df09cc07785b5031a0b9c131835682071354139808081df0c641b183ff083e01142fe802d025a02947c18f6f1fde158439e82950e420a240e2927680ff003402880f300de02342da828702621d1439e8ec50f9a040c17383ff02ce0f1a037c1790a3200d416280710812374c0a6811d003a008405580d3037201fc7c580ef0a4201bc9e5821b0bb60b8a039c17b00a20034237831b037a107c230804500e611ac079845b0d3614ec26a853481e70b1403880f3007a05ac14740738636107c961845b0a7617f401a825d058a01c4083808d1ba6047400e80a101563e2c03980ef27963b6c148417b80a200340bd819d009a05cc13f860105be06c41a78957010e1d043a187591cbe3f7c16b86c31fbe0b5c2a684d5005a123c052883f064a02dc0ab808d01ba4daa0d8d2c3042a0b5a0cec00d00a205ec0d881c1036a010c139834f12ae067416b41c183620c84021869304e60b7c1a7895709aa0f220dac04305bd06c6961804304e60b7c16b80f7891e03da0bdc46f00860132028c17b00a2121c0d5c10d080905ee028844d00a20034026817b08861104243822d080905ce02682c6827701341e94051801a0144026813b02e60e240d483d282e71194028813b1622211421341698e5e201209dc051001a0fd4130804d08de00ec53981bc816716d41398edc812316d4139869b0bfa3b72040c135005a123c43880a50e7a1d043a187cd0eb2397c1ee40518102024402880b301220144040813b067e09cc247816901ee0faa0b4c02d04e621c43a2873d1d8a1e1c3e683c702d20b042b590cd0b36222a0b4c611047a0b942da808d02cf1a8c2e685930b8904ee0bd80b3821a0f4a048c0511622020602883f5016611bc073848f005200ec29284cf08ca124c2da80811f5e1ccc398873702ce05a478e87af1c6a1fd4276842308420244266869705420802059c05107ea05ec09d831a80a306f40e1802d07fa1274006817b06323ed415687cf0fa60d8c7a9878f0fea04c4046814d1ede014408e817307fe03bc3088fd905ca0a4c98e829480a3126c059400d80920034028847a8353009c7d582310d0504ee2da804503c502fe34d80be80a300341bc846d00a204341674051801a11b4016805106fa241480787c881ef17f41614051801a11b41bc913f0e8a396c0a3813b0866115458084cb0b6a06341bd86110d8606a43e48051088a39bc21e805b0b0a1284251841101ee0abc5a78dce81ef08f482680f706aa24dc38b86a902a906a6006813b08da0de402284610866132c43885b50e7a38d43e68435234615d424b818d06f61b0c6bb918b0a4106362fe8646827700341bc813b07cd05ee02884451f2e1e9c21e81b7009e387a09dcb1108d9040e2fe86ca819f00ec0b2408b8282005a006c04901160e64024808b097a14f400685f90919022e04580e5001a101429e810306ea0096243848f027a14f4072917712d644fc01284d30e8607543be8e5f117606b438184f48117003404580cf0a7a099c14c85f9035611ba067c2df02f606f2045c13b001a039448281b1027a022c44680cf029d022e0d8853d091e04f404581b5029e063445388a903522b220dac1b1019f04f429e80e511c617e418d845b10ce033c361835902ae34920d8c1bd076a0c6209dc13b080a06d4220413b827603d407281618aa2225c0afc5310a7a0ff209dc00d120a057c0b081b5027606f20d5c60103e105ee09c827f03d505861da83f482bf0c6c09d833e82bb099c1084159811e426a088c3ed0d361ffa080c56b04da267a02ec69b0bfa19cc134400d80ba003413040d98bfa06c205fc5fd0b7d017600681bd001a121c02e800d036a0fd405f80d91f2e0c6a06cc049091a04f4072853d00f6116c36180d9092e14840ab80ce81b3468c84680d8819f1d3c85340bf801a02fa03dc48f027a039403d40bf8092123414885b504da040418d80bf0c22033a080c031006a11140288e6f087a41fc24b8023014214443ab87f301b1033e1488049091a09b42da8eb3017f0114230848f027a039429e845b0aaa1a6c84b87ff100a1ff44008ec51f8e1f842e184970de6131a02ec05d001a121a04bc0f5163901ee9d98859212d01b6209930a80bb003402e800d08de))))) (q (q (q (ReplayFast.packedGroup 6 0x11bc18d81a107e901e69668ee10562007405d4061808e09bc030905307a5018601380890e7a1f3482983bd23ba4b8419f401389d602340238153002611bc06c846a8027011c00992cd02fe42bc14980f900f2148c2a6802704de29241ab869f0075004e00987d904de018482983bc80c309bc04a905306cd004e02391d722660a4c03c80270026018203cc079069d004e0138013091e039c0cf406588820fc4221406194920dca009ca4906cd002e030800b06f2109c1cc81bd0272039401684050b5e17cc13f8fa91dba3b1c3a287430c7e396c3be91c300260dc403280ff0bb244dc1f183f280cb109c1bc81bd080a3ea43a08759073204e40168363029e029405a82f9021d004e2138379037a10147d487430efa01941cc85f30096023400983e504ee4c14149882b02bd01961bc80e501ea058452f81d8802706f41bc842706c610148af87451daa0e642f9808d022e0a4c788400b80c2002c217837d04c2004c025803f8a7a123c072802d048e0d1c09e83db227e0e243a287411056396c3ac82930a22003c5c1401384c20b1c01380648017018406180df0206012c012800b091a00b47d48b110e8a1d041de8e5b0eb220ac28882930025002e030812d01be040c06180250be616bc01a80ff0a7a0dc4133848f027a0394005808f0536041c148812f09ea454c2778697089202f405c875d1d8a3b5441b803f0b8102f614d85f30b5e0be405e877f035a0f8c1ae87a50f6a215c1b086bf04b220e40cb412f900a200413a80bc820f0a6c2f985af0062372c08387911cca1e7c3ac8823059602e40eb85c0811f037c08180c3004a00b413f8fa90e8a1d0472d8759011e394a061c0df020614f4061848d05e60dca061c0df020605ac01a813d04ce123c07280c308d604bc4b582f902cd030e072848f006a14f426a930b22ee200413a80c282d714f41ba82f3090d040e23d84331082090206fc12d01ea037c072810303b20584786814904ce2242081c0e501ea00940ec40df81ea04b416780e708da09940a38b11112222340a483e6818714f41c180c308d6135414d84930916099c2f985af020602f422287490fb6201440783cb092e15d43d184f1261639943ef825523d6174c34b8bc7061e073404940c388d6135413385f30b5e037c14884450186372a0b3c087017a1d12032c37d04c2050429e82c701d6440c3a087431d5a1df4726806482930e84776814e825f3fcc1b6412d825a0984096808d08da14f4243848d070227ca096c08d099204b41be842f0a7a1a8c139803a825b0234132812d0a7a0662096c47b0866123c09885f3049101ce07a888d01ca039c167406595de0bf2030c061037a013416f842720120e62030c06100e6121c096806504c104b6026846e80cb12342d780e7005204b4097831b0082099c19a83f514320d64032878d226d04be2f98226825b039c23581190d6a1cdc7ac41038b5e11ac18d826709aa107c22f80bd0f15037e23582910636135420f845f070902f614d85f31d8a3b5472d8e4b0596394c2b089dc80e70184026819300e6113416383b904fe21c4829874507a6396c0bf80bd069e2b7450c40bd84fe21c43a087590e7a38c43a28ed520a616bc0a385f31d8e00b45b7848f09aa02944d58fb91c7202dc05e83c5067a037c7cf816f05261dc416582cd0f522832039c027020610ac21780e7091e051c039819f1ede0e243a08dd302231d6405082fe8207040c25e8fab091e051c5888741077a1d6408c82ff27be0dca081c10302222c4489f826508821d1450c8e5b15b9040e0218fab0e821d643a28e5b091e051c0814043804e010a088c29b04fe17cc736410f8be60a6c13985d9010e0f843a2873d1d8a09549b28d50821b0e3c89f40638e8a286472d84d680c301840318405037a109c046827d009a0b7c27581ea82070bfc0078bc680c7018c2468063009a0984243846f011a27cc41387591046399413e810280c70234026810d077210ac25e8fab006e1d043ac848f1622400c08c8149077a0d040318372821b02340868173085e123c09882730d461d04829803b0eb20e242918119029205fc1a380a120be27a2086c08d02960134132810d089a16bc35185f316e9043677e87450e823b143ac89f3006e123c829900302320524220844306ea018e050817f22662cec087406180c206f42468261009a0234243829108de27cc073848f104e1d641854061811a013448d802d09d60184086812f04f50186016842705be0a540c88089044a039c3a287410f0e3ab43ac806100c50436275802d1236023402680890e8a3b1408689f3025e0af2086c02d025e112a083c7570f1e426405b4103891e394c007814881b302943e38118819f22ac1d7890080930b9c0778318808b16d4886400d833606ba005c5430221001e0248007091a002c1dc8f910979002e0248007091a011413d802f097a0a141cc800d10e21cf43a087431c621d6472f800b06e6033c046856b0861002e2478147009a13540528fdf1f7213bc05b838b02ae148c00540cf809a102482983bd06720bd4291838b01031a6c01d4045800e0124006804d1f2e0d040228461073212f40a3824f077a020404686a3050e04c43a2873d0e863b143e68e5f04560f1c22885c50b26170a040c04d1f2e0d0425e845900fe040c1b9406f8bda181400f40518d3a) (ReplayFast.packedGroup 6 0xea400f40df807a011c026820f0e1e033206ec1bb0079036615c8f108173182c2fe842e807b001c01e804d04a6085c11c853d01260bcc1bb4093800e094c11c8007042e079c109827f24b61d043ac87451cb6050429e802d01ca45dc288801708a2028400781571f8100c6018808f8c0209e2042c48f048d00f6003821301ba001c01e8745011e021c10b403d800e0214125808f047a085c01e80dd24be024c3a085610eb2038405c91b905f227b205cc00701c2021412580dd0126158401e821724be1d043ac802d1cb616d4047823d0326037c01081c504b60d6406c904901720ddc17c801b0512055408f40e1800e123c11c40df800e021412580330046001c01e821701ba497c3a087590126158401680850496023c11e80e51e9d03760038273042d024e0038ec50b6a023c10b803d24be3b1c2e287430efa024c0fa86ed0dd603640d64093800e024c11c40d981ca00f2061c0070471024e00385b51d8a085c2e2808f1d8e1a8c04680070bda0214125823d05ba0a4c01e821724be1d043ac802d1cb60562047c007042e04e401e4085800e085c0178285007a15ac2da81c7010a050404487450e823b143c387e10b8207742d2856c810b001c0e3803d042e16d42b5802f050a0b14042813901121d1476287871cb617142e081df03ba451c84d85fd161208841e182ab109d02160038217281e00f60038217000e00f4129800704720234109828701de02140fa403d800e00f4125823d04a64e4411c80110c22084c07781f4807b001c01e8213000e07d411c80ef042d00f60038253000e084c01e808d0506085c042c0070472004482980f3049900f60038213042e0a14003821704720044829803d0499016688187430efa0162032c44d05be0194119846e80ff022403cc45d09361494267873d0e861f7494b8e5f050214242d885b31b9a3f4c27883cd012644c2032c00700220b7c237807900ca0b5a03cc0ef08990196003846f005a0b7c0a3848f089a088c25b84c300f20b1c13f88710e8a1cf43a08e5b1c621d640328293213a003c28880b7059e212c06e8f5080cb0274966818700c901e615a8eee80e71dac7718e5b0e860cec8a34065829e04940394063880a09fc0de403784e610ba009c06906f50046004800b0472095c10b848f0026004401b825301ca084c031824b051208f4139814710e21d143a08ec50eb202e417c81150035018e016848f0a7a03941238371028e11e4117828510e200ec3a287411cb61d6428880b901460bec98e92c105460a9c97f9272806f0044009800b042e0024229823904ae084c01b84cf09aa09341bb807f00c6092a01bcb5104960bac7cb829304522ddc1ec88308023004c1b8800b042e00b411c848f00120b1411180e70022094c07a853d220603141238b1112d6225c3a08743066e15543ac877d0da6144492280a307ed00460058223002608e410b8147091e00242298257042616bc01b837700c6092c03f824d08c6454c877880100220e1a031c28520a621c4031824c806f0b5411140138016095c0468217005a08e42f282128013002c11c821703ce11e41178257091e051c016801304a614f4072913f162245dc123896b0e7a1d043a184d109a61d643be8e5f0a22069c0d684f5001e002405183bf02e20fa432087710f520c543df84e106ba087c2c0820c802708e410b8147091e013411180e70219002e0058013008e0b7c24e8399058a01c40de802700ca0c64329808502ea101403c827307fa4a4c3e787d71ea61e3c39d81311ede0eec78f808d02460a5410e83230de20a2401b80ad01c1021618c804705be194c0de802706c6255c20285af010a0ff4966829304e650547b7408589b60c0a032c39900ca47741bc82d3080901960de839906c61014169837923ae3bcc08583fc8027002c0098095010a0194047802722061d047568e4d06820b4c221409588da121c169848c810b015c00580950a7a050406180e50109025604a800a8187011c22682d30771021688187430efa021204ac057012a004c023847b059e009c247814701ce067c96d83e6812b004c04a8065011e017405ec48d0ca60c6a047c047011d017601391030e8243fc02e409580260494023809508da11bc072846b0a7a123c0148246812b011c04a82cf069e02d624780e5005a14f41234095812a14f488180eb0e861df4577409585aa106a047c3b90ca60cf2032c47b0ca61f22030c0eb02c1016629e8e3e8027011c009805923ba05d40a68f0d00c2121c246846f07ea0c5c18d4061812a018425e8cf7077901860a3848f004e0c8c0328f6f0e82047408893f280b310241628071008e0184966817f23ae25bc14982b100b21234237846b12520c6a02cc147011e11341dc834f067a00b402c8f6e811f051c013808f097a0dcc0fc8f6e811f123c013808f06ea09cc7b787450e82396c3ac909b001e0bfa047c0270232023c35a825f14290186023806108de11ac0d9897b07e901860238061012b08cc2264061828e13a4030809508820cfc1cb87551c720ef204ac48f22a618f440081950691018601381471de6055c030848f01ce414c0cf82730979023e24784d502321d5435a87590ebe38c43a1880106223b944a684f305da0d6413586931fce0ecc182832a80c313a41cb868b06cd004e023808d09d6004c8ee807900c2)) (q (ReplayFast.packedGroup 6 0x8602d804f007a0024023804d009600840d18433099618040a380ef10e2414c247837b0e7a1d041f386c31c621f84425809f20b6147414984970a460a942274021807a000c004804f0ac200d4216806300b6011c0a080210cd6199c50884a7081609cc149860111fa113a031c445006a012c19383910ee60ae41ef85eb13e234bc1e8402180b600d40278561085a11140048001000600f4586802500ce09cc01e804b008e00fc01a8001007a2c340019321028210b42228009008e01340258943010e1d043f08063141600840e881cf06660c1400d83a7075e0e840908187003e15442558619090601b43828677143901b60fb86c10e31018e990803d008e01340258063004607fc0fe80d306960eb41d280a912c602c42a880e880cf00f4023804d029e01b4133806680db02d41a34067a642050404387410e861f843be8063028200f4025804703fe07f41a583ad074a0c144b180b120de176c30c809f0e32055c291923e80c7157449d856c80b700d40278561085a11140048001000600f45868047009a012c1bc8427093a018c20283190c0215a42b1806706c6049c8af815b0e8a0ff476293091d0a4c8402d8371007a011c2138001080a01341bc836322be1d0c3be87410eb21d1472d81270b6a018c240847f006a012c0a7802d01ca229c8e18f4f0912008c35381c506be096a033c001080a16d40278569007a011c2138601009a0de42b08063093a00d40048003161a012c07f8773264204e404387450e821d0c7628e5b0eb21df4742805b06e200b407291c31e9e008c0e2909b04b60a5c1f9405b8c021584046828d106a0f9400d88db0b460d2c1a289ae809f00f4023804d009e0de40de842700c610143008e49105a329492f404f80ea17b401e8047009a0094027826700b604947c1846d08d614f4724848f00d9016e000800900ea17b403e803d008e1864033805b00062c3401a804d00961dcc990807f0aa212ac212808f0e0a176c38086c11312139c93581f6811f1094990808f0032405c1a5828d075a0e9438c408f89064c8401a802326ea223c0e78333011e0d2c38586770c761a44212836503f5023e9ba842513120a34203920a80ff2aac01e407580ce016c01e80090002000c01a8047009a012c03a86d3003e1b0c7ce85e30c6a4dd421c80a9015d009601e8047009a0094217407984c2099c243407580ce00f4023804d0aaa01d400f85370172109451e4075807a011c02680670aaa00242348001161a000c0259309264200d4212807503a2157c2c381ff26e607f203ac03d161a00040048067084a011c026855508d2000c02593092642016c7ce86c900ea188c25480a91336223c17b899880eb00d433c86ad1332139c447855d14160a3480b4067806a10b402d803d001200040018b0d008e013402580670bda186403a807d00f2027c56f85eb09563d94360818f090615ba03cc001001200f4023804d0006016c01a842d00ce17b403e8075009601e458682b92642123c09b898c80fb00f4023804d094e1154205825d1c9238b43c94075807a011c01a842d009a012c4de8e8b264a01f2033c04b00f22c3401a8a3100ce4c8403e932512a1016e420803c804b10cc012816a809f00f402381a3085e098414f8f82802711b429583f48013001c01e8047001100060038035000200f40238011105e0a2c216801300ea2c340258079011e013c2f585e7027e1d248fd818b00b61864289928718e212ec1a68940809f001c01e803500220004047804b085a01e40278047105e0a2c001804d095212d403f80cb0aa1023e0258047056e394203cc035226a1924496807c800301d4001803d088a01e40c3800080f3001c01e8047009a000c008882f0516111401a804b1eba02ac03c407f80fe24444e584bf137d01fe03f890f0972271203fc4b30962245a03cc125029e252c4a484b30962241c9e9894e8027001c03a80030022033422280010a2a145c361803d008e0134145882f00f2004c034853b06f101e64e389c1096612c44898e73139d000600380110b9200f4023804d0aa212ac145882f01a200f4023804d000211dc1578473057a0a5419582c10522050403c8792800316d401e80470002023c213840d0346106417e838904c2050403f4001800200bc0de831b03c60fd2068c433088611040af907c819b001c01e8035002219a45868350819700f4023804d15be4c9474540ab81a6189425440759e1200f2001c03d00060cb418e8047048a00f401a80cb1ff5000e003803d008e002400190af0079000e01e80cb00ea00f4023804d065a0c7401a804b069619f433f86230c3e18842b886d3085a007c22283d10e261c1425285eb0156036c0c1814f0f8606ec00140ab8096034404c4075807a011c026855100ea00d4055842d088a032c40f8329007a012c02380d7094a027c31885df019a1b42055c03d161a0cc401a80de80eb00f4023804d00ea060c055930702360554526839d0e3214dc30c86e5003d01d601e8047009a0ca418e8075082e0a340948e7d02a2000c0708619061a1c6203ac03d008e01341988329161a00d406e8125029e03541b7868d0dae007c30c8719073601d406fc42506a101d601e8035085a006c222807503c2207a06ac32d065200f401a80470096037c04d82bb019603540f2807681bf0ec406f83b681c3) (q (ReplayFast.packedGroup 6 0x11ac04a8487091a003c1fa846306b609c42da8ef322660da414982d110ee031a015c25d058a01c4144802b002242f4001402b8006003424380950b6a184422d846d0512001c235804700ca06f40958491100a20047628759017e158489d82f91e75006e00182b505123edc16d871507f20d12005c27100150036001804700ca00a4001802b003600bc02482b508da0c6c243800708d6011c032886f1c9a0fd439987371e3a1df40068447037a04ac26a853d1ebe1e8c98583e108b612149db8d77137a3b0a006c78f0eca11ac094808d001a06f2015c003002b006c017804700ca0c6c243800708d60a4413681c7005611b40758041083e393439987370f1e00543be9147021204140d3853d037900be001801b0636011c032800f07ea4a4c3e7845d000e11ac26d841f2142121a00dc00324660042003c02f000e006c1fa4007800600bc003846d00aa0c6c0238b3d00c9015600192330006001c0178094809302f4001402f800600441788003005e011c032805500be4104024844280bf0dec1bc80ef086500be0018011056a0154023806500ae3e7c415815700be000c02a85370aa6011c07a802f06f60de426580810865017e29b80270246020c3a1877d1cbe017c20292450865017e29b8e3f06f60f9c7e98378805f0154072802f07d610dc09c82730a62005a017c0e50a9200ba02dc6c10bcd015600182c500e2004430882b515ce017c003801b0aa2011c7db92331f4e3d7402a907b030a018c02d406d9de6000a031cec106a603f2003c00302ea3e9c0034055800601549e3405f80060c74194818313f5016e0018f5b13f5013e00180530306026201ec00f0042053a01ac1cb05d10086000801b14be000a000c0030002006c0c3800f013a098423684870526099c002860104621ce47a640018006003c054801b030e146416c809d05260ae401b8001215e3bb47798f0d0952111c31888c307420daa000c03700be00d4000800508fa10cc1bc837d0b6a18048648ed9055e023420e84950ade0c244388e3d010d006e0018007030e3e9a00cc04102c9000e00180c2801315ac0f981008007006c0048019009e016c88187450f0e000c080802080070044037806d00061b0c27b8075007a006400d804f00b6018c06280790512024c0a7406f80ea01bc00c407983aa01e41b888cb117e0f04344830f10b61edc4d6407987420e7c1d188cb117a2324870889f06b901d600c8273001100f601e80190036013c02d81412085013e004800f009e33dc00c40678a7a0212031c08d00ce0064031800f00df414c027406382aa00f4046806f00b6050c00486a30036006488188af0e8a1cf472d8e31001a018c1eb80ad0ca2025a037c00f009e0024046827120a60062036c00900360064013809080cf09c4004404582ea06fa017c13912150076139802f0ad638a403a401b807a006a007c01d001e018c00e8019008a0044961800901de000a007c00f003a006c00c8045026a009c08c80090d6a1d0c7b74045803a030a021c0c100cd00fe34d8044803b00447708057003a42fc8178ef500ca00fc89c80ba807f00dc01f8043085e098407b89a88087010c036846b02c6116a036c04d006e009c037806c807f00fc0de406f8c0a16d49be40438086121a036c3ff08b60b541ab404d92ae06ca01fc7b1063100de01b8078807716d40ae403185ae00141bd800f801e0132012c13b001e0f4a005c35b0015008e02f80f4801f011c01e400580ca001409c803f00620004242803d005a25643a287410e86396c3ac877d0046039405b800f004a055c0c3815f034d0096202803d26960272011c031027225643a18e5f0efa1d043ac802d0002353401f80ff007a00d4242804b004a343c13f80e50a7a14444b5808b035a00ec05080a302ae0efc0368023013a1dc485587a903aa0d7201fc0310326049401e8001090a012c072802d12b21d043ac904906ea0d8c13f853d1a82022a018c03d008e10bc025803f084d00160088065000a0a44243803d008e00c4130400580ca00f40238079090e00141fa8531007a011c130806f0b6a03940258193037a154409e9153100a1ff476292971c920c6c2b08749036e3afc48981ef1f0d00162438065007a0394023807904c209740c98035161a0004242804b2612353420e81bd0a7a001423580a9030e20ac24b847d0caa0a4c24a865900fe021e2da8259213a0d640e29307264207fa002c001090a00f49858247100a1ff40028e5b1c62426c6a78fb8806f099401b407f882a131203ed2ed05d901d60178f6e801716d42e684d50ed9001e003800a8023001c008406d800e05c2033c00702dd018e003837680b7001c129404f800e0932010c0070495006e00382228033001c10b4009800e084a001c00703e9000601a804f0ac210b422280090002000c01e8b0d008e01340258021037a11b412e8261090e0c6c300853d00b6018c990813d091e039403d845b0036019c00c89f100da053c1d08121030e15442558a2707e901b64b689630e2225a2033c1e9060a0eac064890880374c8411b93710035016e01e8047009a0234146814301b2019a010c035009e1584216844500120004001803d161a011c026805b004202341468d9b02960364033861d0c4e129c22a840b063e1acc35183e51361019e990801b03fa0d2c2ae815512c5) (ReplayFast.packedGroup 5 0xfe1fa81ed063500ce302803e805f00cc03b802e80eb03ac002402f80ea00ba03cc01700190196002846c806f003c4468037114900be017806480ef03c40324075847e0192019c03300c9005e00b806480df01bc0aa407383e20022038cee70011019e00e8df080bb1c1c00440598dfe0f52022c395001100be00b8076804b003c012402780160c8a00ec2310011006e0028432801300bc00d801d0012003c58880268037001401480e3005e04f4008848f00ce006c000802722a60e34400403780ba0162001c0450005001e003803680d7001c035406f8292000a00fc007003d01a600380b880c73a64001405f9096000a02ec3cf0005016e0038c6c80b3001c7994057a15e000a02ad1330005014e7ae800280973c3400140498136000a023c09f000501060038618805f001c213402b800e185a013c00707110076003837c8037001c1a34019800e0a3200bc04b0005005604e8002801b0264001400b82ea000a004c261000f0044001800d002e003c22b80410016001c1b382c500e2011c0328fb722723e9c7ae805302ae09cc00c8009058247b400d8015005e023200cc003002e0b14038800d001e115c74c840f056a010400580070bda0b8c10e823b0582013400e4017800600341628071001601040238065004e001c00c807d002e106c3e483e700ae004415a818b013e055c0c4802b055e3ae411a84cb066616d47be87450e7a3b1472d8e31040601240464017802e0042024c403259633349db40178032005c18c80030016011c032800700b9005e001804700ca03ac0058041056a009c00b812701061d0c3be8f9f02ae01640d381a50a460f840af80690c22016c361802b12563a3416e8294802f000c02082d30032001c1b98349056a3e7c0ab80170a7a0d8a00cc0030016011c0328007003100360088003001a002c020810b1f4d00ae001800b008e447403240178006001c20d804700ca002c075804104e6049400b400d8006001c0068349009213dc005923322660dcc1498957005500360018049001a0102024c4f7000e0052020c011000648cc001804700ca002c02084430882003c219906708090106001804109b6002c02380650022110c94987cf0eca401c7d34041800e0dd2017c13306b601cc089402b800616dc02380650016009c003836706ea118c1398f6f03021d1472d8fb0802b13a41fe84db06c5003602381db00c9002e0018015000600bc00592330635002e00684870bda00ac046800708d60104094800b03790106046800f07ea11740d781bc805f000c003846b090e011c03280950b6a003c1fa84db005e0c0c18d402f80060034015808d000e)))) (q (q (ReplayFast.packedGroup 4 0xc6402280788057003c1fe815700163ecc1b140278032006c58880248037001c0338efc8033002400c83e706f2017423688710e7a38c402f87431cbe1d043ac87451cb600b40a3843308e20044000801508360a4c24784d5014a20fc98e909b09e649b405b80c10069006623686db06f1000e00c8405001206f413f805b00061b4c02088c68033002400c8487004e006c1548432804f0064243800f00dd00660048605003201ec0b6846c80331a6c0048605001e001c00c8529099e34b403e85b5268a0134411800b252e01b418d4019801e00941fa80290165000e3698003003201a402c40038006006412f8009009a012c013848707ea04f4267846d001601b418d841f08ba00ca013c14700070064369840500b606f4028808d000600ac1cc88ab009a04e4025837907fa009c35c86cd1205000e3698019080a06f4028808d093a1004029807f009a04e4025804f06f20fec2a7800280ff0064202805b0da6016602088aa80a30dc40a280510d6222ba00cc0190da6010402c407d8012121c1fa860502d23cc2037cb11088101661d3812300b201f2032c00507ce0194829837880b301bc34983af019e229445886f300b222b2037c68500de22ac45286ed115d01be007806e80fb01a447480cf0dde23ca03bc27f0dcd019e3a08ead00cd) (ReplayFast.packedGroup 3 0x17b4006800708da004c00a801d0052038c09e81ad00921dec01c9268800f000c0008019003e17b4003400b8006000400c801f0bda002c003c00700e10066006800700ca0094588800a801b00042028009000e06f403b8017000a0de4015800c800300640028193002203ac0118027007a0004026888c804f00640c980050046018200cc019004e002e001800f001601aa00ac293000e01ca005c003037a121c12e800f003e05f40048063002a0a4c01d8291005e0074019806d02ae002c076846a8067003c01f4015801e121c1fa8055002a0c6c0ab800b083e1174026846b0b6a3f82013c019000e009c202802b00da)) (q (ReplayFast.packedGroup 2 0x106a000c0010006001c007801b000a017400b8379028e00b4044873d1c62017c3a28ed50012011c14982c9068611c423a803109ee029426a89ab1d46029c1e280430ee21dd418a886104120814187872100221b0c439400b8042053c00088a5000e015c0078037111a101c07d4007800600040058019003e) (q (ReplayFast.packedGroup 1 0x3c2364001800e003c00d800506f201740a3802d01121d043ac800900020034843841a801b00840034009807a001a000c007001e006c00280010042) (ReplayFast.packedGroup 0 0xc003800f00020024002800d037a116c09e800a801b01d4004c001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30737 : (runProg 6 (evenMask 217) (s30737,get4 s30737 0) p30737).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 46] [58] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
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
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h36 h38 h44 h52 h72 h74 h85 h98 h102 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u104 := (R u102 (R u101 (R u98 Z1932 98) 101) 102)
  have u110 := (R u102 (R u101 (R u98 Z1936 98) 101) 102)
  have u118 := (R u102 (R u101 (R u98 Z1937 98) 101) 102)
  have u70 := (R u102 (R u101 (R u98 Z1938 98) 101) 102)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s30737 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3745,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z934,Z5736,Z934,Z934⟩,⟨Z1642,(R (R Z6871 u110 110) u118 118),Z1642,Z1642⟩,⟨(R u52 Z2872 52),(R (R Z7806 u104 104) u110 110),(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨(R Z193 u72 72),Z4539,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1112,(R Z6048 u70 70),Z1112,Z1112⟩,⟨(R u121 Z2106 121),(R Z7004 u70 70),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z3106 57)⟩,⟨⟨Z621,(R (R Z4899 u8 8) u72 72),Z621,Z621⟩,⟨(R u10 Z1327 10),(R Z6318 u104 104),(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨Z2389,Z7305,Z2389,Z2389⟩,Z3292⟩,⟨⟨Z760,Z5187,Z760,Z760⟩,⟨Z1508,(R Z6702 u118 118),Z1508,Z1508⟩,⟨Z2607,Z7534,Z2607,Z2607⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3799,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u52 Z993 52),(R Z5780 u36 36),(R u52 Z993 52),(R u52 Z993 52)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6899 u70 70),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u121 Z2932 121)⟩,⟨⟨Z406,(R (R Z4755 u8 8) u72 72),Z406,Z406⟩,⟨(R u21 Z1160 21),(R Z6081 u70 70),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2207,(R (R Z7034 u70 70) u118 118),Z2207,Z2207⟩,Z3175⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R Z5016 u36 36),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u91 Z1383 91),Z6394,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R Z2434 u103 103) u109 109),(R Z7375 u104 104),(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,Z3317⟩,⟨⟨Z793,Z5409,Z793,Z793⟩,⟨Z1534,Z6733,Z1534,Z1534⟩,⟨(R u52 Z2660 52),(R Z7654 u110 110),(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3840,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1032,Z5847,Z1032,Z1032⟩,⟨(R Z1815 u97 97),(R (R Z6938 u70 70) u104 104),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u27 Z518 27),(R (R Z4802 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1198 u85 85),Z6114,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u44 Z2242 44),Z7109,(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3239⟩,⟨⟨Z686,Z5089,Z686,Z686⟩,⟨(R u27 Z1401 27),(R Z6570 u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2450,(R Z7436 u104 104),Z2450,Z2450⟩,Z3375⟩,⟨⟨(R Z828 u72 72),Z5474,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1560 27),Z6777,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2776 u38 38),(R Z7699 u110 110),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3614⟩⟩,⟨⟨⟨Z149,Z3886,Z149,Z149⟩,⟨(R u21 Z1096 21),Z5974,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u37 Z1971 37),(R Z6973 u70 70),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u44 Z574 44),(R (R Z4834 u8 8) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R Z1251 u72 72),Z6166,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2299,(R Z7147 u104 104),Z2299,Z2299⟩,Z3272⟩,⟨⟨Z733,Z5145,Z733,Z733⟩,⟨Z1470,(R Z6612 u104 104),Z1470,Z1470⟩,⟨Z2541,(R Z7477 u110 110),Z2541,Z2541⟩,Z3427⟩,⟨⟨Z909,(R Z5547 u36 36),Z909,Z909⟩,⟨Z1606,Z6830,Z1606,Z1606⟩,⟨Z2850,(R (R Z7770 u104 104) u110 110),Z2850,Z2850⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3750,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u27 Z944 27),(R Z5758 u36 36),(R u27 Z944 27),(R u27 Z944 27)⟩,⟨Z1646,(R Z6881 u118 118),Z1646,Z1646⟩,⟨(R u52 Z2876 52),(R Z7811 u104 104),(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z4659,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1132,(R Z6065 u70 70),Z1132,Z1132⟩,⟨(R u44 (R u10 Z2121 10) 44),(R (R (R Z7010 u70 70) u104 104) u110 110),(R u44 (R u10 Z2121 10) 44),(R u44 (R u10 Z2121 10) 44)⟩,(R u57 Z3118 57)⟩,⟨⟨Z630,Z4912,Z630,Z630⟩,⟨Z1351,Z6331,Z1351,Z1351⟩,⟨Z2403,(R Z7335 u104 104),Z2403,Z2403⟩,Z3299⟩,⟨⟨Z768,Z5321,Z768,Z768⟩,⟨Z1513,(R Z6715 u70 70),Z1513,Z1513⟩,⟨Z2639,(R Z7541 u104 104),Z2639,Z2639⟩,Z3496⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3814,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u52 Z1004 52),Z5792,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R u98 Z1752 98),(R Z6920 u70 70),(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u1 Z424 1),(R (R Z4761 u8 8) u72 72),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u21 Z1164 21),(R (R Z6089 u70 70) u118 118),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2220 u108 108),(R Z7062 u110 110),(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3188⟩,⟨⟨Z674,Z5022,Z674,Z674⟩,⟨(R u91 Z1388 91),(R Z6462 u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2438,(R Z7386 u110 110),Z2438,Z2438⟩,Z3326⟩,⟨⟨(R Z801 u8 8),Z5441,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1541,(R Z6740 u104 104),Z1541,Z1541⟩,⟨(R u52 (R Z2670 u36 36) 52),(R (R Z7661 u104 104) u110 110),(R u52 (R Z2670 u36 36) 52),(R u52 (R Z2670 u36 36) 52)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3861,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1039 u116 116),Z5854,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u37 Z1879 37),(R Z6944 u70 70),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u91 Z541 91),(R (R Z4811 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1222 u8 8),Z6134,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 (R Z2247 u36 36) 44),Z7116,(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,Z3251⟩,⟨⟨(R u10 Z690 10),Z5093,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1423 91),Z6584,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u44 Z2454 44),(R Z7453 u104 104),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3382⟩,⟨⟨(R u1 Z840 1),Z5484,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u27 Z1570 27),(R Z6785 u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2806,Z7704,Z2806,Z2806⟩,Z3619⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4023 u8 8) u72 72),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u21 Z1100 21),(R Z6000 u104 104),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z2019,(R (R Z6979 u70 70) u118 118),Z2019,Z2019⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u44 (R u10 Z581 10) 44),(R (R Z4855 u8 8) u72 72),(R u44 (R u10 Z581 10) 44),(R u44 (R u10 Z581 10) 44)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6260,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2345,(R Z7158 u110 110),Z2345,Z2345⟩,Z3277⟩,⟨⟨Z744,Z5158,Z744,Z744⟩,⟨(R Z1494 u85 85),(R Z6622 u104 104),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u52 Z2552 52),Z7482,(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3446⟩,⟨⟨Z914,Z5594,Z914,Z914⟩,⟨Z1623,(R Z6848 u104 104),Z1623,Z1623⟩,⟨(R Z2857 u103 103),(R Z7775 u104 104),(R Z2857 u103 103),(R Z2857 u103 103)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z971 91),(R Z5765 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1650,(R Z6887 u70 70),Z1650,Z1650⟩,⟨Z2894,(R (R Z7834 u110 110) u118 118),Z2894,Z2894⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z4736 u8 8) u72 72),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R (R Z1147 u70 70) u118 118),(R (R Z6069 u70 70) u104 104),(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨(R u44 (R u10 Z2133 10) 44),(R (R Z7015 u70 70) u104 104),(R u44 (R u10 Z2133 10) 44),(R u44 (R u10 Z2133 10) 44)⟩,(R (R Z3155 u109 109) u117 117)⟩,⟨⟨(R Z640 u5 5),Z4958,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1358 u74 74),Z6366,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2414,(R Z7347 u110 110),Z2414,Z2414⟩,Z3307⟩,⟨⟨Z775,(R Z5377 u36 36),Z775,Z775⟩,⟨Z1519,(R Z6720 u70 70),Z1519,Z1519⟩,⟨(R Z2645 u116 116),(R Z7555 u110 110),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3521⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3820,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u52 Z1008 52),Z5799,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R Z1786 u36 36),(R (R Z6926 u70 70) u110 110),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u10 Z460 10),(R (R Z4767 u8 8) u72 72),(R u10 Z460 10),(R u10 Z460 10)⟩,⟨Z1182,(R Z6093 u70 70),Z1182,Z1182⟩,⟨(R u44 Z2226 44),(R Z7076 u110 110),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R (R Z3208 u110 110) u118 118)⟩,⟨⟨(R u10 Z678 10),Z5038,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1392 91),(R Z6482 u118 118),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2442 44),(R Z7403 u104 104),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3351⟩,⟨⟨Z809,Z5462,Z809,Z809⟩,⟨Z1547,Z6746,Z1547,Z1547⟩,⟨(R u37 Z2706 37),(R Z7666 u104 104),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3874,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 Z1049 21),(R Z5879 u70 70),(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨(R u37 Z1885 37),(R Z6950 u70 70),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u91 Z550 91),(R (R Z4815 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1231,(R Z6138 u104 104),Z1231,Z1231⟩,⟨(R u37 Z2281 37),Z7127,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3260⟩,⟨⟨(R (R Z721 u70 70) u110 110),Z5100,(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨(R u91 Z1428 91),Z6596,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R (R Z2483 u104 104) u108 108) u110 110),Z7459,(R (R (R Z2483 u104 104) u108 108) u110 110),(R (R (R Z2483 u104 104) u108 108) u110 110)⟩,Z3388⟩,⟨⟨(R u65 Z866 65),Z5494,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1585 91),Z6791,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2827,(R Z7710 u104 104),Z2827,Z2827⟩,Z3645⟩⟩,⟨⟨⟨Z177,Z4147,Z177,Z177⟩,⟨(R u21 Z1104 21),(R Z6029 u70 70),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z6984 u70 70) u104 104),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u52 (R u44 Z3066 44) 52)⟩,⟨⟨Z608,(R (R Z4879 u8 8) u72 72),Z608,Z608⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6282 u118 118),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2353 u38 38),(R Z7164 u118 118),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3281⟩,⟨⟨Z750,Z5174,Z750,Z750⟩,⟨Z1500,(R Z6654 u110 110),Z1500,Z1500⟩,⟨(R u98 Z2587 98),(R Z7504 u104 104),(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3463⟩,⟨⟨Z922,Z5650,Z922,Z922⟩,⟨Z1629,Z6854,Z1629,Z1629⟩,⟨Z2862,(R Z7786 u110 110),Z2862,Z2862⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3784,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z982 91),(R Z5774 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1656,(R (R Z6893 u70 70) u104 104),Z1656,Z1656⟩,⟨(R (R (R Z2911 u104 104) u116 116) u118 118),(R (R Z7841 u110 110) u118 118),(R (R (R Z2911 u104 104) u116 116) u118 118),(R (R (R Z2911 u104 104) u116 116) u118 118)⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),(R (R Z4745 u8 8) u72 72),(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R u21 Z1151 21),(R (R Z6077 u70 70) u110 110),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u44 Z2172 44),(R (R Z7026 u70 70) u110 110),(R u44 Z2172 44),(R u44 Z2172 44)⟩,Z3170⟩,⟨⟨(R Z665 u69 69),Z4972,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1379 91),(R Z6371 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2429 u103 103) u109 109),(R Z7367 u118 118),(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,Z3313⟩,⟨⟨Z781,Z5403,Z781,Z781⟩,⟨Z1526,(R Z6726 u70 70),Z1526,Z1526⟩,⟨(R u52 Z2652 52),(R Z7637 u110 110),(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3536⟩⟩,⟨⟨⟨Z88,Z3825,Z88,Z88⟩,⟨Z1021,Z5820,Z1021,Z1021⟩,⟨Z1799,(R Z6932 u70 70),Z1799,Z1799⟩,(R u121 Z2944 121)⟩,⟨⟨(R u10 Z482 10),(R (R Z4795 u8 8) u72 72),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1194,(R Z6098 u70 70),Z1194,Z1194⟩,⟨(R u44 Z2233 44),Z7086,(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3219⟩,⟨⟨(R u10 Z682 10),Z5082,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u27 Z1397 27),(R Z6503 u104 104),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u44 Z2446 44),(R Z7426 u104 104),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3357⟩,⟨⟨(R Z824 u72 72),(R Z5468 u36 36),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1552,(R Z6771 u104 104),Z1552,Z1552⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z7677 u110 110),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3881,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z5955 u70 70),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1961 37),(R (R Z6956 u70 70) u118 118),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u91 Z558 91),(R (R Z4824 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1242,(R Z6148 u110 110),Z1242,Z1242⟩,⟨(R u37 Z2290 37),(R Z7142 u118 118),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3268⟩,⟨⟨Z726,Z5116,Z726,Z726⟩,⟨Z1447,(R (R Z6608 u104 104) u110 110),Z1447,Z1447⟩,⟨Z2511,(R Z7466 u104 104),Z2511,Z2511⟩,Z3415⟩,⟨⟨Z904,Z5506,Z904,Z904⟩,⟨(R u91 Z1592 91),(R Z6821 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2831,(R Z7722 u110 110),Z2831,Z2831⟩,Z3661⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4355,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1108,(R Z6038 u70 70),Z1108,Z1108⟩,⟨(R u57 Z2076 57),(R Z6990 u70 70),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R (R Z3099 u108 108) u116 116)⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z4890 u8 8) u72 72),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1307,Z6306,Z1307,Z1307⟩,⟨Z2383,(R Z7299 u104 104),Z2383,Z2383⟩,Z3285⟩,⟨⟨Z754,Z5179,Z754,Z754⟩,⟨Z1504,(R (R Z6664 u110 110) u118 118),Z1504,Z1504⟩,⟨(R u52 Z2597 52),(R Z7516 u110 110),(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3470⟩,⟨⟨Z930,Z5705,Z930,Z930⟩,⟨Z1634,(R (R Z6860 u104 104) u118 118),Z1634,Z1634⟩,⟨Z2867,(R Z7794 u118 118),Z2867,Z2867⟩,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3746,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z935,Z5750,Z935,Z935⟩,⟨Z1643,(R Z6872 u110 110),Z1643,Z1643⟩,⟨Z2873,(R (R Z7807 u104 104) u110 110),Z2873,Z2873⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z4563 u36 36),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1113,(R Z6054 u70 70),Z1113,Z1113⟩,⟨(R (R Z2112 u97 97) u109 109),(R (R Z7006 u70 70) u118 118),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,(R u57 Z3110 57)⟩,⟨⟨Z622,(R (R Z4900 u8 8) u72 72),Z622,Z622⟩,⟨Z1329,(R Z6319 u104 104),Z1329,Z1329⟩,⟨Z2394,Z7311,Z2394,Z2394⟩,Z3293⟩,⟨⟨Z761,Z5188,Z761,Z761⟩,⟨Z1510,(R Z6704 u118 118),Z1510,Z1510⟩,⟨Z2620,(R Z7536 u118 118),Z2620,Z2620⟩,Z3489⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3810,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u52 Z999 52),(R Z5783 u36 36),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6900 u70 70),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R (R Z4756 u8 8) u72 72),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u21 Z1161 21),(R Z6082 u70 70),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2214,(R (R Z7035 u70 70) u118 118),Z2214,Z2214⟩,Z3178⟩,⟨⟨Z671,(R Z5017 u36 36),Z671,Z671⟩,⟨(R u91 Z1384 91),Z6396,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2435,(R Z7376 u104 104),Z2435,Z2435⟩,Z3319⟩,⟨⟨Z796,Z5412,Z796,Z796⟩,⟨Z1536,Z6734,Z1536,Z1536⟩,⟨(R u52 Z2662 52),Z7655,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3841,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1036,Z5848,Z1036,Z1036⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z6940 u70 70) u110 110),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u27 Z520 27),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1199,Z6122,Z1199,Z1199⟩,⟨(R u44 (R Z2244 u36 36) 44),(R Z7110 u104 104),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,Z3245⟩,⟨⟨Z687,Z5090,Z687,Z687⟩,⟨(R u27 Z1402 27),(R Z6571 u104 104),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2451,(R Z7438 u110 110),Z2451,Z2451⟩,Z3376⟩,⟨⟨(R Z829 u72 72),Z5477,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1564 27),Z6779,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2777 u38 38),Z7700,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3615⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3891,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u21 Z1097 21),Z5982,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u37 Z1972 37),(R (R Z6974 u70 70) u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u10 Z576 10),(R (R Z4836 u8 8) u72 72),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R Z1252 u72 72),Z6168,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2339,(R (R Z7149 u104 104) u118 118),Z2339,Z2339⟩,Z3273⟩,⟨⟨Z735,(R Z5151 u36 36),Z735,Z735⟩,⟨Z1476,(R (R Z6618 u104 104) u118 118),Z1476,Z1476⟩,⟨(R u52 Z2542 52),(R Z7478 u110 110),(R u52 Z2542 52),(R u52 Z2542 52)⟩,Z3441⟩,⟨⟨Z910,Z5568,Z910,Z910⟩,⟨Z1614,(R Z6831 u104 104),Z1614,Z1614⟩,⟨(R (R Z2853 u103 103) u117 117),(R Z7771 u104 104),(R (R Z2853 u103 103) u117 117),(R (R Z2853 u103 103) u117 117)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3752,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u27 Z945 27),(R Z5761 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1647,(R Z6882 u118 118),Z1647,Z1647⟩,⟨(R u52 Z2877 52),(R (R Z7815 u104 104) u118 118),(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨Z300,Z4711,Z300,Z300⟩,⟨(R (R (R Z1144 u70 70) u85 85) u118 118),(R Z6066 u70 70),(R (R (R Z1144 u70 70) u85 85) u118 118),(R (R (R Z1144 u70 70) u85 85) u118 118)⟩,⟨(R u10 Z2124 10),(R (R Z7011 u70 70) u104 104),(R u10 Z2124 10),(R u10 Z2124 10)⟩,(R u121 Z3132 121)⟩,⟨⟨Z634,Z4914,Z634,Z634⟩,⟨(R Z1354 u74 74),(R Z6338 u118 118),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2404,(R Z7337 u110 110),Z2404,Z2404⟩,Z3301⟩,⟨⟨Z770,Z5323,Z770,Z770⟩,⟨Z1514,(R Z6716 u70 70),Z1514,Z1514⟩,⟨(R Z2641 u116 116),(R (R Z7543 u104 104) u118 118),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3816,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u52 Z1005 52),Z5793,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u98 Z1754 98),(R Z6921 u70 70),(R u98 Z1754 98),(R u98 Z1754 98)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u65 Z443 65),(R (R Z4764 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1173,(R (R Z6090 u70 70) u118 118),Z1173,Z1173⟩,⟨(R Z2221 u108 108),(R Z7065 u118 118),(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3197⟩,⟨⟨Z675,Z5026,Z675,Z675⟩,⟨(R u91 Z1389 91),(R Z6463 u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2439,(R Z7389 u118 118),Z2439,Z2439⟩,Z3327⟩,⟨⟨(R Z802 u8 8),Z5443,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1543,(R Z6742 u110 110),Z1543,Z1543⟩,⟨(R u52 (R Z2672 u36 36) 52),(R Z7662 u104 104),(R u52 (R Z2672 u36 36) 52),(R u52 (R Z2672 u36 36) 52)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1040 u116 116),Z5857,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 Z1880 37),(R Z6945 u70 70),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u91 Z544 91),(R (R Z4812 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1224 u8 8),Z6135,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z7119,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,Z3257⟩,⟨⟨Z691,Z5094,Z691,Z691⟩,⟨(R u91 Z1424 91),(R Z6590 u118 118),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2455,(R Z7455 u110 110),Z2455,Z2455⟩,Z3384⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5485,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u27 Z1571 27),(R Z6787 u110 110),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2807,(R (R Z7706 u104 104) u110 110),Z2807,Z2807⟩,Z3620⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4035 u8 8) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u21 Z1101 21),(R Z6006 u110 110),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R Z2032 u36 36) u38 38),(R Z6980 u70 70),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u44 Z583 44),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6264 u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2348,(R (R Z7160 u110 110) u118 118),Z2348,Z2348⟩,Z3278⟩,⟨⟨Z745,Z5159,Z745,Z745⟩,⟨(R Z1495 u85 85),(R Z6624 u104 104),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u52 Z2554 52),(R Z7486 u118 118),(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3447⟩,⟨⟨Z916,Z5606,Z916,Z916⟩,⟨Z1625,(R Z6850 u110 110),Z1625,Z1625⟩,⟨(R (R Z2858 u103 103) u117 117),(R Z7782 u110 110),(R (R Z2858 u103 103) u117 117),(R (R Z2858 u103 103) u117 117)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3757,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z973 91),(R Z5770 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1651,(R Z6889 u70 70),Z1651,Z1651⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),(R Z7835 u110 110),(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R (R Z4741 u8 8) u36 36) u72 72),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1148,(R (R Z6070 u70 70) u104 104),Z1148,Z1148⟩,⟨(R u10 Z2136 10),(R (R Z7022 u70 70) u110 110),(R u10 Z2136 10),(R u10 Z2136 10)⟩,Z3158⟩,⟨⟨(R Z642 u5 5),Z4959,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1363 27),Z6368,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2415,(R Z7362 u104 104),Z2415,Z2415⟩,Z3308⟩,⟨⟨Z777,(R Z5378 u36 36),Z777,Z777⟩,⟨Z1520,(R Z6722 u70 70),Z1520,Z1520⟩,⟨(R u52 Z2648 52),(R Z7558 u118 118),(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3821,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u52 Z1009 52),Z5805,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R Z1787 u36 36),(R Z6927 u70 70),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u10 Z472 10),(R (R Z4770 u8 8) u72 72),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1183,(R Z6094 u70 70),Z1183,Z1183⟩,⟨(R u44 Z2227 44),(R Z7079 u118 118),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R (R Z3209 u110 110) u118 118)⟩,⟨⟨Z679,Z5039,Z679,Z679⟩,⟨(R u91 Z1393 91),(R Z6484 u118 118),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2443,(R Z7408 u118 118),Z2443,Z2443⟩,Z3352⟩,⟨⟨Z810,Z5463,Z810,Z810⟩,⟨Z1548,Z6747,Z1548,Z1548⟩,⟨(R u37 Z2708 37),(R Z7673 u110 110),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3875,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u21 Z1051 21),Z5946,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z6951 u70 70) u104 104),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u91 Z554 91),(R (R Z4819 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1232,(R Z6139 u104 104),Z1232,Z1232⟩,⟨(R u37 Z2284 37),(R Z7137 u104 104),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3264⟩,⟨⟨(R (R (R Z722 u70 70) u74 74) u110 110),Z5101,(R (R (R Z722 u70 70) u74 74) u110 110),(R (R (R Z722 u70 70) u74 74) u110 110)⟩,⟨(R u91 Z1429 91),(R (R Z6605 u104 104) u110 110),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2485 u104 104) u110 110),(R (R Z7462 u104 104) u110 110),(R (R Z2485 u104 104) u110 110),(R (R Z2485 u104 104) u110 110)⟩,Z3390⟩,⟨⟨(R Z878 u85 85),Z5495,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1586 91),Z6792,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2828,(R Z7711 u104 104),Z2828,Z2828⟩,Z3647⟩⟩,⟨⟨⟨Z182,Z4187,Z182,Z182⟩,⟨(R u21 Z1105 21),(R Z6030 u70 70),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R Z2036 u8 8) u36 36),(R (R Z6986 u70 70) u110 110),(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,(R u52 (R u44 Z3069 44) 52)⟩,⟨⟨(R Z612 u74 74),(R (R Z4885 u8 8) u72 72),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6286,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2354 u38 38),(R Z7170 u118 118),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3282⟩,⟨⟨Z751,Z5175,Z751,Z751⟩,⟨Z1501,(R Z6655 u110 110),Z1501,Z1501⟩,⟨(R (R Z2589 u116 116) u118 118),(R Z7506 u110 110),(R (R Z2589 u116 116) u118 118),(R (R Z2589 u116 116) u118 118)⟩,Z3465⟩,⟨⟨Z924,Z5659,Z924,Z924⟩,⟨Z1630,Z6855,Z1630,Z1630⟩,⟨Z2863,(R Z7788 u118 118),Z2863,Z2863⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3792,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z985,(R Z5775 u36 36),Z985,Z985⟩,⟨Z1657,(R (R Z6895 u70 70) u110 110),Z1657,Z1657⟩,⟨(R u57 Z2929 57),(R Z7846 u118 118),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),(R (R Z4747 u8 8) u72 72),(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R u21 Z1152 21),(R (R Z6078 u70 70) u110 110),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u44 Z2175 44),(R (R Z7028 u70 70) u118 118),(R u44 Z2175 44),(R u44 Z2175 44)⟩,Z3172⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R Z5013 u36 36),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u91 Z1380 91),(R Z6372 u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2430 u103 103) u109 109),(R (R Z7371 u104 104) u110 110),(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,Z3314⟩,⟨⟨Z784,Z5404,Z784,Z784⟩,⟨Z1527,(R (R Z6728 u70 70) u118 118),Z1527,Z1527⟩,⟨(R u52 Z2654 52),(R Z7640 u118 118),(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3833,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1026,Z5824,Z1026,Z1026⟩,⟨Z1811,(R Z6934 u70 70),Z1811,Z1811⟩,(R u121 Z2945 121)⟩,⟨⟨(R u10 Z483 10),(R (R Z4799 u8 8) u72 72),(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R Z1195 u85 85),(R Z6100 u70 70),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u44 Z2235 44),(R Z7087 u104 104),(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3232⟩,⟨⟨(R u10 Z683 10),Z5083,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u27 Z1398 27),(R Z6504 u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2447 44),(R Z7428 u110 110),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3359⟩,⟨⟨(R Z825 u72 72),(R Z5469 u36 36),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u27 Z1554 27),(R Z6773 u110 110),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2764,(R Z7679 u118 118),Z2764,Z2764⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3882,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5958,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1962 37),(R Z6957 u70 70),(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z2998⟩,⟨⟨Z560,(R (R Z4825 u8 8) u72 72),Z560,Z560⟩,⟨(R Z1248 u72 72),Z6150,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u37 Z2291 37),Z7143,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3269⟩,⟨⟨Z728,Z5127,Z728,Z728⟩,⟨(R u21 Z1455 21),(R Z6609 u104 104),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u121 Z2516 121),(R Z7467 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3417⟩,⟨⟨Z905,Z5507,Z905,Z905⟩,⟨(R u91 Z1596 91),(R Z6823 u110 110),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2837,Z7726,Z2837,Z2837⟩,Z3663⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4455,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1109,(R Z6040 u70 70),Z1109,Z1109⟩,⟨Z2086,(R Z6991 u70 70),Z2086,Z2086⟩,(R Z3100 u116 116)⟩,⟨⟨(R Z616 u108 108),(R (R Z4894 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u10 Z1321 10),Z6314,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨Z2385,(R Z7301 u110 110),Z2385,Z2385⟩,Z3288⟩,⟨⟨Z755,Z5180,Z755,Z755⟩,⟨Z1505,(R Z6678 u118 118),Z1505,Z1505⟩,⟨(R u52 Z2600 52),(R Z7519 u118 118),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3471⟩,⟨⟨Z931,(R Z5712 u36 36),Z931,Z931⟩,⟨Z1635,(R Z6861 u104 104),Z1635,Z1635⟩,⟨Z2869,(R Z7795 u118 118),Z2869,Z2869⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3747,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u27 Z938 27),(R Z5756 u36 36),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1644,(R Z6875 u118 118),Z1644,Z1644⟩,⟨Z2874,(R (R Z7809 u104 104) u118 118),Z2874,Z2874⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z4575 u36 36),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1114,(R Z6056 u70 70),Z1114,Z1114⟩,⟨Z2117,(R Z7007 u70 70),Z2117,Z2117⟩,(R u57 Z3111 57)⟩,⟨⟨Z624,(R (R Z4902 u8 8) u72 72),Z624,Z624⟩,⟨Z1344,(R Z6320 u104 104),Z1344,Z1344⟩,⟨Z2395,(R Z7312 u104 104),Z2395,Z2395⟩,Z3295⟩,⟨⟨Z764,Z5190,Z764,Z764⟩,⟨Z1511,(R Z6706 u118 118),Z1511,Z1511⟩,⟨Z2632,Z7537,Z2632,Z2632⟩,Z3491⟩⟩,⟨⟨⟨Z35,Z3811,Z35,Z35⟩,⟨Z1001,(R Z5784 u36 36),Z1001,Z1001⟩,⟨(R u102 (R u98 Z1750 98) 102),(R Z6917 u70 70),(R u102 (R u98 Z1750 98) 102),(R u102 (R u98 Z1750 98) 102)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R Z4757 u8 8) u72 72),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u21 Z1162 21),(R Z6083 u70 70),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R Z2217 u108 108),Z7059,(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z3180⟩,⟨⟨(R u10 Z672 10),(R Z5018 u36 36),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1385 91),Z6458,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2436 44),(R Z7383 u110 110),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3321⟩,⟨⟨(R Z798 u8 8),Z5431,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1537,Z6737,Z1537,Z1537⟩,⟨(R u52 Z2665 52),(R Z7657 u118 118),(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3843,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1037 u116 116),Z5850,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u98 Z1848 98),(R Z6941 u70 70),(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z2972⟩,⟨⟨(R u27 Z531 27),(R (R Z4808 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1201,Z6126,Z1201,Z1201⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z7112 u110 110),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,Z3246⟩,⟨⟨(R u10 Z688 10),Z5091,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1421 91),(R Z6572 u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2452 44),Z7442,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3378⟩,⟨⟨Z830,Z5478,Z830,Z830⟩,⟨(R u27 Z1565 27),Z6782,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2778 u38 38),(R Z7702 u118 118),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3616⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z3979 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u21 Z1098 21),Z5994,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z1973 37),(R (R Z6976 u70 70) u110 110),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R (R Z4838 u8 8) u72 72),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R Z1253 u72 72),Z6238,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2341,(R Z7150 u104 104),Z2341,Z2341⟩,Z3275⟩,⟨⟨Z739,(R Z5153 u36 36),Z739,Z739⟩,⟨Z1483,(R (R Z6619 u104 104) u118 118),Z1483,Z1483⟩,⟨(R u52 Z2545 52),(R Z7480 u118 118),(R u52 Z2545 52),(R u52 Z2545 52)⟩,Z3443⟩,⟨⟨Z911,Z5569,Z911,Z911⟩,⟨Z1620,Z6837,Z1620,Z1620⟩,⟨(R (R Z2855 u103 103) u117 117),(R (R Z7773 u104 104) u118 118),(R (R Z2855 u103 103) u117 117),(R (R Z2855 u103 103) u117 117)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3754,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z959,(R Z5763 u36 36),Z959,Z959⟩,⟨Z1648,(R Z6885 u70 70),Z1648,Z1648⟩,⟨(R u52 Z2878 52),(R (R Z7816 u104 104) u118 118),(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z4733 u8 8) u72 72),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u118 118),(R Z6067 u70 70),(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118)⟩,⟨(R u44 Z2129 44),(R (R (R Z7013 u70 70) u104 104) u118 118),(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R u121 Z3138 121)⟩,⟨⟨Z637,(R Z4942 u36 36),Z637,Z637⟩,⟨(R Z1356 u74 74),Z6344,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2406,Z7344,Z2406,Z2406⟩,Z3304⟩,⟨⟨Z771,(R Z5373 u36 36),Z771,Z771⟩,⟨Z1516,(R Z6717 u70 70),Z1516,Z1516⟩,⟨(R Z2642 u116 116),(R Z7544 u104 104),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3517⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3817,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1006,Z5796,Z1006,Z1006⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z6923 u70 70),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u65 Z450 65),(R (R Z4765 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1180,(R (R Z6091 u70 70) u118 118),Z1180,Z1180⟩,⟨Z2222,Z7073,Z2222,Z2222⟩,(R (R Z3205 u110 110) u118 118)⟩,⟨⟨(R u10 Z676 10),Z5029,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1390 91),(R Z6464 u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2440 44),Z7390,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3339⟩,⟨⟨(R Z803 u8 8),Z5460,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1544,Z6743,Z1544,Z1544⟩,⟨(R u52 (R Z2673 u36 36) 52),(R (R Z7664 u104 104) u118 118),(R u52 (R Z2673 u36 36) 52),(R u52 (R Z2673 u36 36) 52)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1041 u116 116),Z5863,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u37 Z1882 37),(R Z6947 u70 70),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u91 Z546 91),(R (R Z4813 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1225 u8 8),Z6136,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R Z7120 u104 104),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,Z3258⟩,⟨⟨Z700,Z5098,Z700,Z700⟩,⟨(R u91 Z1426 91),(R Z6592 u118 118),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2471,Z7456,Z2471,Z2471⟩,Z3385⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5490,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u27 Z1572 27),Z6788,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2808,(R Z7707 u104 104),Z2808,Z2808⟩,Z3642⟩⟩,⟨⟨⟨Z175,Z4095,Z175,Z175⟩,⟨(R u21 Z1102 21),(R Z6018 u118 118),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z6981 u70 70),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u44 Z585 44),(R (R (R Z4864 u8 8) u36 36) u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6270 u110 110),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2350 u38 38),(R Z7161 u110 110),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3279⟩,⟨⟨Z747,Z5161,Z747,Z747⟩,⟨Z1496,(R Z6626 u104 104),Z1496,Z1496⟩,⟨(R u52 Z2556 52),Z7501,(R u52 Z2556 52),(R u52 Z2556 52)⟩,Z3449⟩,⟨⟨Z920,(R Z5612 u36 36),Z920,Z920⟩,⟨Z1626,Z6851,Z1626,Z1626⟩,⟨Z2859,(R (R Z7784 u110 110) u118 118),Z2859,Z2859⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3763,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z977 91),(R Z5771 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1652,(R Z6890 u70 70),Z1652,Z1652⟩,⟨(R (R (R Z2908 u104 104) u116 116) u118 118),(R Z7836 u110 110),(R (R (R Z2908 u104 104) u116 116) u118 118),(R (R (R Z2908 u104 104) u116 116) u118 118)⟩⟩,⟨⟨(R Z326 u5 5),(R (R Z4742 u8 8) u72 72),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u21 Z1149 21),(R (R Z6071 u70 70) u104 104),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R (R (R Z2166 u74 74) u108 108) u110 110),(R (R (R Z7024 u70 70) u110 110) u118 118),(R (R (R Z2166 u74 74) u108 108) u110 110),(R (R (R Z2166 u74 74) u108 108) u110 110)⟩,Z3161⟩,⟨⟨(R Z643 u5 5),Z4962,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1377 27),(R Z6369 u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2418,(R Z7364 u110 110),Z2418,Z2418⟩,Z3310⟩,⟨⟨Z778,(R Z5379 u36 36),Z778,Z778⟩,⟨Z1524,(R (R Z6723 u70 70) u104 104),Z1524,Z1524⟩,⟨(R u52 Z2649 52),Z7559,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3524⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3823,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1016,Z5814,Z1016,Z1016⟩,⟨(R Z1788 u36 36),(R (R Z6929 u70 70) u118 118),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u10 Z480 10),(R (R Z4784 u8 8) u72 72),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1184,(R Z6095 u70 70),Z1184,Z1184⟩,⟨(R u44 Z2229 44),Z7083,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R (R Z3210 u110 110) u118 118)⟩,⟨⟨Z680,Z5043,Z680,Z680⟩,⟨Z1394,(R Z6501 u104 104),Z1394,Z1394⟩,⟨Z2444,Z7409,Z2444,Z2444⟩,Z3353⟩,⟨⟨Z816,(R Z5465 u36 36),Z816,Z816⟩,⟨Z1549,Z6768,Z1549,Z1549⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7675 u110 110) u118 118),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3879,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z5953 u70 70),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1959 37),(R (R Z6953 u70 70) u110 110),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u91 Z555 91),(R (R Z4822 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1234,(R Z6140 u104 104),Z1234,Z1234⟩,⟨(R u37 Z2285 37),(R Z7139 u110 110),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3265⟩,⟨⟨(R (R (R Z723 u70 70) u74 74) u110 110),Z5111,(R (R (R Z723 u70 70) u74 74) u110 110),(R (R (R Z723 u70 70) u74 74) u110 110)⟩,⟨(R u91 Z1430 91),(R (R Z6606 u104 104) u110 110),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R (R Z2487 u104 104) u108 108) u110 110),(R Z7463 u104 104),(R (R (R Z2487 u104 104) u108 108) u110 110),(R (R (R Z2487 u104 104) u108 108) u110 110)⟩,Z3412⟩,⟨⟨Z883,Z5496,Z883,Z883⟩,⟨(R u91 Z1590 91),(R Z6798 u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2829,(R Z7718 u110 110),Z2829,Z2829⟩,Z3649⟩⟩,⟨⟨⟨Z187,Z4239,Z187,Z187⟩,⟨Z1106,(R Z6031 u70 70),Z1106,Z1106⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R Z6987 u70 70),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,(R u52 (R u44 Z3072 44) 52)⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z4886 u8 8) u72 72),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6294,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2355 u38 38),(R Z7171 u118 118),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3283⟩,⟨⟨Z752,Z5176,Z752,Z752⟩,⟨Z1502,(R Z6656 u110 110),Z1502,Z1502⟩,⟨Z2594,(R Z7509 u118 118),Z2594,Z2594⟩,Z3467⟩,⟨⟨Z925,(R Z5667 u36 36),Z925,Z925⟩,⟨Z1631,(R (R Z6857 u104 104) u110 110),Z1631,Z1631⟩,⟨(R u52 Z2865 52),Z7789,(R u52 Z2865 52),(R u52 Z2865 52)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3794,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z989,(R Z5776 u36 36),Z989,Z989⟩,⟨Z1658,(R Z6896 u70 70),Z1658,Z1658⟩,⟨(R u121 Z2930 121),(R Z7847 u118 118),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),(R (R Z4753 u8 8) u72 72),(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨Z1154,(R (R Z6079 u70 70) u110 110),Z1154,Z1154⟩,⟨(R u44 Z2177 44),(R Z7029 u70 70),(R u44 Z2177 44),(R u44 Z2177 44)⟩,Z3173⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R Z5014 u36 36),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u91 Z1381 91),Z6384,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2432 u103 103) u109 109),(R Z7372 u104 104),(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,Z3315⟩,⟨⟨Z787,Z5405,Z787,Z787⟩,⟨Z1529,(R Z6729 u70 70),Z1529,Z1529⟩,⟨(R u52 Z2656 52),Z7642,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3835,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1027,Z5839,Z1027,Z1027⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z6935 u70 70),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u10 Z484 10),(R (R Z4800 u8 8) u72 72),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R Z1196 u85 85),Z6106,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 Z2236 44),(R Z7089 u110 110),(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3233⟩,⟨⟨(R u10 Z684 10),Z5084,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u27 Z1399 27),(R Z6522 u118 118),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2448 44),Z7429,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3372⟩,⟨⟨Z826,(R Z5470 u36 36),Z826,Z826⟩,⟨(R u27 Z1558 27),Z6774,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2768,(R Z7685 u118 118),Z2768,Z2768⟩,Z3603⟩⟩,⟨⟨⟨Z139,Z3883,Z139,Z139⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5966,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z1969 37),(R Z6958 u70 70),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2999⟩,⟨⟨Z565,(R (R Z4826 u8 8) u72 72),Z565,Z565⟩,⟨Z1249,(R Z6158 u118 118),Z1249,Z1249⟩,⟨(R u37 Z2294 37),Z7144,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3270⟩,⟨⟨Z729,Z5141,Z729,Z729⟩,⟨(R u21 Z1461 21),(R Z6610 u104 104),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u121 Z2529 121),(R Z7474 u110 110),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3418⟩,⟨⟨Z906,Z5508,Z906,Z906⟩,⟨(R u91 Z1597 91),Z6824,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2839,(R Z7731 u118 118),Z2839,Z2839⟩,Z3665⟩⟩,⟨⟨⟨Z191,Z4499,Z191,Z191⟩,⟨Z1110,(R Z6042 u70 70),Z1110,Z1110⟩,⟨(R u121 Z2093 121),(R (R Z7001 u70 70) u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R (R Z3102 u108 108) u116 116)⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R Z4895 u8 8) u72 72),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u10 Z1323 10),Z6316,(R u10 Z1323 10),(R u10 Z1323 10)⟩,⟨Z2386,Z7302,Z2386,Z2386⟩,Z3289⟩,⟨⟨Z758,Z5181,Z758,Z758⟩,⟨Z1506,(R Z6680 u118 118),Z1506,Z1506⟩,⟨(R u52 Z2601 52),(R Z7531 u104 104),(R u52 Z2601 52),(R u52 Z2601 52)⟩,Z3472⟩,⟨⟨Z932,Z5734,Z932,Z932⟩,⟨Z1640,(R Z6862 u104 104),Z1640,Z1640⟩,⟨(R u52 Z2870 52),(R (R Z7803 u104 104) u110 110),(R u52 Z2870 52),(R u52 Z2870 52)⟩,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3749,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u27 Z941 27),(R Z5757 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1645,Z6876,Z1645,Z1645⟩,⟨Z2875,(R Z7810 u104 104),Z2875,Z2875⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z4583 u36 36),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1115,(R Z6058 u70 70),Z1115,Z1115⟩,⟨(R u44 Z2118 44),(R Z7008 u70 70),(R u44 Z2118 44),(R u44 Z2118 44)⟩,(R u57 Z3112 57)⟩,⟨⟨Z628,Z4906,Z628,Z628⟩,⟨Z1348,Z6329,Z1348,Z1348⟩,⟨Z2398,Z7318,Z2398,Z2398⟩,Z3298⟩,⟨⟨Z765,Z5191,Z765,Z765⟩,⟨Z1512,(R Z6713 u70 70),Z1512,Z1512⟩,⟨Z2633,(R (R Z7540 u104 104) u110 110),Z2633,Z2633⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3813,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u52 Z1002 52),Z5789,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u102 (R u98 Z1751 98) 102),(R Z6918 u70 70),(R u102 (R u98 Z1751 98) 102),(R u102 (R u98 Z1751 98) 102)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u1 Z417 1),(R (R Z4759 u8 8) u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u21 Z1163 21),(R Z6084 u70 70),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R Z2219 u108 108),(R Z7060 u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3181⟩,⟨⟨Z673,Z5021,Z673,Z673⟩,⟨(R u91 Z1387 91),(R Z6461 u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2437,(R (R Z7385 u110 110) u118 118),Z2437,Z2437⟩,Z3325⟩,⟨⟨(R Z799 u8 8),Z5432,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1540,Z6739,Z1540,Z1540⟩,⟨(R u52 (R Z2668 u36 36) 52),Z7658,(R u52 (R Z2668 u36 36) 52),(R u52 (R Z2668 u36 36) 52)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3854,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1038 u116 116),Z5853,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R Z6943 u70 70) u118 118),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,(R u121 Z2973 121)⟩,⟨⟨Z534,(R (R Z4809 u8 8) u72 72),Z534,Z534⟩,⟨Z1206,Z6133,Z1206,Z1206⟩,⟨(R u44 Z2246 44),(R Z7115 u118 118),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3247⟩,⟨⟨(R u10 Z689 10),(R Z5092 u36 36),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1422 91),(R Z6580 u110 110),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2453 44),Z7443,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3380⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5481,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u27 Z1566 27),Z6784,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2779 u38 38),Z7703,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3618⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4007 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u21 Z1099 21),(R Z5998 u104 104),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1974 37),(R Z6977 u70 70),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R (R Z4852 u8 8) u72 72),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1254,Z6250,Z1254,Z1254⟩,⟨Z2342,(R Z7151 u104 104),Z2342,Z2342⟩,Z3276⟩,⟨⟨Z742,(R Z5154 u36 36),Z742,Z742⟩,⟨Z1489,(R (R Z6620 u104 104) u118 118),Z1489,Z1489⟩,⟨Z2548,Z7481,Z2548,Z2548⟩,Z3445⟩,⟨⟨Z913,Z5587,Z913,Z913⟩,⟨Z1621,Z6838,Z1621,Z1621⟩,⟨(R (R Z2856 u103 103) u117 117),(R Z7774 u104 104),(R (R Z2856 u103 103) u117 117),(R (R Z2856 u103 103) u117 117)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3755,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z967 91),(R Z5764 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1649,(R Z6886 u70 70),Z1649,Z1649⟩,⟨Z2879,(R Z7817 u104 104),Z2879,Z2879⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z4735 u8 8) u72 72),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R (R (R Z1146 u70 70) u85 85) u118 118),(R Z6068 u70 70),(R (R (R Z1146 u70 70) u85 85) u118 118),(R (R (R Z1146 u70 70) u85 85) u118 118)⟩,⟨(R u44 (R u10 Z2130 10) 44),(R (R Z7014 u70 70) u104 104),(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z639 u5 5),Z4957,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R Z1357 u74 74),Z6354,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2407,(R Z7345 u104 104),Z2407,Z2407⟩,Z3305⟩,⟨⟨Z773,(R Z5376 u36 36),Z773,Z773⟩,⟨Z1517,(R Z6719 u70 70),Z1517,Z1517⟩,⟨(R Z2644 u116 116),(R (R Z7554 u110 110) u118 118),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3818,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u52 Z1007 52),Z5798,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨Z1765,(R (R Z6924 u70 70) u104 104),Z1765,Z1765⟩,(R u121 Z2939 121)⟩,⟨⟨(R Z455 u74 74),(R (R Z4766 u8 8) u72 72),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1181,(R (R Z6092 u70 70) u118 118),Z1181,Z1181⟩,⟨(R u44 Z2224 44),(R Z7074 u104 104),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R Z3206 u118 118)⟩,⟨⟨(R u10 Z677 10),Z5033,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1391 91),(R Z6470 u110 110),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2441 44),Z7402,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3341⟩,⟨⟨Z804,Z5461,Z804,Z804⟩,⟨Z1546,(R Z6745 u118 118),Z1546,Z1546⟩,⟨(R u37 Z2703 37),(R Z7665 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3873,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 Z1043 21),Z5869,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R u37 Z1883 37),(R Z6948 u70 70),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u91 Z548 91),(R (R Z4814 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1227 u8 8),(R Z6137 u104 104),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u37 Z2278 37),(R Z7122 u110 110),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3259⟩,⟨⟨(R (R (R Z719 u70 70) u74 74) u110 110),Z5099,(R (R (R Z719 u70 70) u74 74) u110 110),(R (R (R Z719 u70 70) u74 74) u110 110)⟩,⟨(R u91 Z1427 91),Z6594,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R (R Z2482 u104 104) u108 108) u110 110),(R Z7458 u118 118),(R (R (R Z2482 u104 104) u108 108) u110 110),(R (R (R Z2482 u104 104) u108 108) u110 110)⟩,Z3386⟩,⟨⟨(R u65 Z859 65),Z5491,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1584 91),(R Z6790 u118 118),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2817,(R (R Z7709 u104 104) u118 118),Z2817,Z2817⟩,Z3644⟩⟩,⟨⟨⟨Z176,Z4123,Z176,Z176⟩,⟨(R u21 Z1103 21),Z6022,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R Z6983 u70 70),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,Z3052⟩,⟨⟨Z596,(R (R Z4878 u8 8) u72 72),Z596,Z596⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6276,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2351 u38 38),(R Z7162 u110 110),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3280⟩,⟨⟨Z749,Z5172,Z749,Z749⟩,⟨(R Z1499 u85 85),(R Z6653 u110 110),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u98 Z2577 98),Z7503,(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3460⟩,⟨⟨Z921,Z5634,Z921,Z921⟩,⟨Z1628,(R Z6853 u118 118),Z1628,Z1628⟩,⟨(R u52 Z2860 52),(R Z7785 u110 110),(R u52 Z2860 52),(R u52 Z2860 52)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3774,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z980 91),(R Z5772 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1653,(R Z6892 u70 70),Z1653,Z1653⟩,⟨(R (R Z2909 u104 104) u118 118),(R (R Z7840 u110 110) u118 118),(R (R Z2909 u104 104) u118 118),(R (R Z2909 u104 104) u118 118)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),(R (R Z4744 u8 8) u72 72),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u21 Z1150 21),(R (R Z6072 u70 70) u104 104),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨Z2170,(R (R Z7025 u70 70) u110 110),Z2170,Z2170⟩,Z3166⟩,⟨⟨(R Z644 u5 5),Z4963,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1378 91),(R Z6370 u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2427,Z7365,Z2427,Z2427⟩,Z3312⟩,⟨⟨Z780,Z5393,Z780,Z780⟩,⟨Z1525,(R (R Z6725 u70 70) u110 110),Z1525,Z1525⟩,⟨(R u52 Z2651 52),(R Z7635 u104 104),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3525⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3824,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1018,Z5819,Z1018,Z1018⟩,⟨Z1791,(R Z6930 u70 70),Z1791,Z1791⟩,(R u121 Z2943 121)⟩,⟨⟨(R u10 Z481 10),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1193,(R Z6096 u70 70),Z1193,Z1193⟩,⟨(R u44 Z2230 44),Z7084,(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3211⟩,⟨⟨Z681,(R Z5078 u36 36),Z681,Z681⟩,⟨(R u27 Z1395 27),(R Z6502 u104 104),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2445,Z7425,Z2445,Z2445⟩,Z3355⟩,⟨⟨Z822,(R Z5466 u36 36),Z822,Z822⟩,⟨Z1551,Z6770,Z1551,Z1551⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7676 u110 110),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3880,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z5954 u70 70),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1960 37),(R Z6954 u70 70),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u91 Z557 91),(R (R Z4823 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1240,(R Z6146 u110 110),Z1240,Z1240⟩,⟨(R u37 Z2287 37),Z7140,(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3267⟩,⟨⟨Z724,Z5115,Z724,Z724⟩,⟨Z1446,(R (R Z6607 u104 104) u110 110),Z1446,Z1446⟩,⟨(R u57 Z2490 57),(R (R Z7465 u104 104) u118 118),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3413⟩,⟨⟨Z898,Z5503,Z898,Z898⟩,⟨(R u91 Z1591 91),(R Z6800 u110 110),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2830,(R (R Z7720 u110 110) u118 118),Z2830,Z2830⟩,Z3651⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4323,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1107,(R Z6032 u70 70),Z1107,Z1107⟩,⟨(R u57 Z2070 57),(R (R Z6989 u70 70) u118 118),(R u57 Z2070 57),(R u57 Z2070 57)⟩,Z3091⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R Z4888 u8 8) u72 72),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6302,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2382,Z7298,Z2382,Z2382⟩,Z3284⟩,⟨⟨Z753,Z5178,Z753,Z753⟩,⟨Z1503,(R (R Z6662 u110 110) u118 118),Z1503,Z1503⟩,⟨(R u52 Z2595 52),(R Z7514 u104 104),(R u52 Z2595 52),(R u52 Z2595 52)⟩,Z3469⟩,⟨⟨Z926,Z5689,Z926,Z926⟩,⟨Z1632,(R Z6858 u104 104),Z1632,Z1632⟩,⟨(R u52 Z2866 52),Z7790,(R u52 Z2866 52),(R u52 Z2866 52)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3795,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z990,(R Z5779 u36 36),Z990,Z990⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6898 u70 70) u118 118),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u121 Z2931 121)⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R (R Z4754 u8 8) u72 72),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1158,(R (R Z6080 u70 70) u110 110),Z1158,Z1158⟩,⟨Z2188,(R Z7030 u70 70),Z2188,Z2188⟩,Z3174⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R Z5015 u36 36),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u91 Z1382 91),(R Z6390 u118 118),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2433 u103 103),(R (R Z7374 u104 104) u118 118),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3316⟩,⟨⟨Z790,Z5408,Z790,Z790⟩,⟨Z1532,(R Z6730 u70 70),Z1532,Z1532⟩,⟨(R u52 Z2658 52),(R Z7652 u104 104),(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3837,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1029,Z5841,Z1029,Z1029⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z6937 u70 70),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u10 Z485 10),(R (R Z4801 u8 8) u72 72),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R Z1197 u85 85),Z6110,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u44 Z2239 44),(R Z7092 u118 118),(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3234⟩,⟨⟨Z685,Z5085,Z685,Z685⟩,⟨(R u27 Z1400 27),(R Z6569 u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2449,Z7435,Z2449,Z2449⟩,Z3373⟩,⟨⟨(R Z827 u72 72),Z5473,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1559 27),(R Z6776 u118 118),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2774 u38 38),(R Z7697 u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3613⟩⟩,⟨⟨⟨Z141,Z3885,Z141,Z141⟩,⟨Z1095,Z5970,Z1095,Z1095⟩,⟨(R u37 Z1970 37),(R Z6971 u70 70),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u44 (R u10 Z569 10) 44),(R (R Z4827 u8 8) u72 72),(R u44 (R u10 Z569 10) 44),(R u44 (R u10 Z569 10) 44)⟩,⟨(R Z1250 u72 72),Z6162,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u37 Z2296 37),(R (R Z7146 u104 104) u110 110),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3271⟩,⟨⟨Z732,Z5144,Z732,Z732⟩,⟨(R u21 Z1467 21),(R Z6611 u104 104),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R (R Z2537 u97 97) u117 117),(R (R Z7476 u110 110) u118 118),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3420⟩,⟨⟨Z908,(R Z5546 u36 36),Z908,Z908⟩,⟨(R u91 Z1598 91),(R Z6826 u118 118),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2841,Z7732,Z2841,Z2841⟩,Z3666⟩⟩,⟨⟨⟨(R Z192 u72 72),(R Z4515 u36 36),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1111,(R Z6046 u70 70),Z1111,Z1111⟩,⟨(R u121 Z2100 121),(R (R Z7003 u70 70) u110 110),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R (R Z3103 u108 108) u116 116)⟩,⟨⟨Z618,(R (R Z4898 u8 8) u72 72),Z618,Z618⟩,⟨(R u10 Z1324 10),(R Z6317 u104 104),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2388,(R Z7304 u118 118),Z2388,Z2388⟩,Z3291⟩,⟨⟨Z759,Z5184,Z759,Z759⟩,⟨Z1507,Z6684,Z1507,Z1507⟩,⟨(R u52 Z2604 52),(R Z7533 u110 110),(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3473⟩,⟨⟨Z933,Z5735,Z933,Z933⟩,⟨Z1641,(R Z6869 u110 110),Z1641,Z1641⟩,⟨(R u52 Z2871 52),(R (R (R Z7805 u104 104) u110 110) u118 118),(R u52 Z2871 52),(R u52 Z2871 52)⟩,Z3743⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30737 ok30737)
