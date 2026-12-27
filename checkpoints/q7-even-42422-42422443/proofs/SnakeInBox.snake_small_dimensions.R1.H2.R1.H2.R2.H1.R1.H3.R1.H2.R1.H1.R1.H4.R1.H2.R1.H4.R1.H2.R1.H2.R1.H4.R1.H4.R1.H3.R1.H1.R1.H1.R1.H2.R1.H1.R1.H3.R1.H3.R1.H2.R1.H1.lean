import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s22939 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 57349) (lf 57349)) (node (lf 4228243471) (lf 1135017067730141256) (lf 4228243471) (lf 4228243471)) (node (lf 14430134471) (lf 130857722298476) (lf 14430134471) (lf 14430134471)) (lf 16443547861)) (node (node (lf 147337511018500) (lf 963877533244899358) (lf 147337511018500) (lf 147337511018500)) (node (lf 137451571470490) (lf 9372062974519473537064) (lf 137451571470490) (lf 137451571470490)) (lf 9298167940976811344076) (lf 14093884496544365527102)) (node (node (lf 1269787) (lf 900827140743299136) (lf 1269787) (lf 1269787)) (node (lf 140750441922748) (lf 107761535320076) (lf 140750441922748) (lf 140750441922748)) (lf 130307497681061) (lf 3318163)) (node (node (lf 88255274378863047984037892) (lf 783713207050420254) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13758931085) (lf 122056126218266) (lf 13758931085) (lf 13758931085)) (lf 62129856929839) (lf 3195205))) (node (node (node (lf 1335435) (lf 3473791) (lf 1335435) (lf 1335435)) (node (lf 103916265447589) (lf 1117018062383415396) (lf 103916265447589) (lf 103916265447589)) (lf 15101239497) (lf 8389615675)) (node (node (lf 1812111379) (lf 1026927928699289640) (lf 1812111379) (lf 1812111379)) (node (lf 103916399665325) (lf 9372062976718496792620) (lf 103916399665325) (lf 103916399665325)) (lf 105785658228184424395685918) (lf 70927023841377)) (node (node (lf 121508719730843) (lf 1117002671837872200) (lf 121508719730843) (lf 121508719730843)) (node (lf 11953940559313576148996) (lf 8707863078881247084556) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 131407143526599) (lf 3277077)) (node (node (lf 8412526040113757855906) (lf 1008898685977493544) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13893165199) (lf 8117414159328276348964) (lf 13893165199) (lf 13893165199)) (lf 140203907735727) (lf 3178833))) (node (node (node (lf 1613957) (lf 1135014318682636312) (lf 1613957) (lf 1613957)) (node (lf 1368215) (lf 8486276979910565527582) (lf 1368215) (lf 1368215)) (lf 1794139) (lf 70926889492541)) (node (node (lf 99516339658901) (lf 1144021519279570988) (lf 99516339658901) (lf 99516339658901)) (node (lf 9298023808194401632412) (lf 8264979113515059462196) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 8657838175) (lf 70926620958785)) (node (node (lf 6375596047) (lf 1117010368419266646) (lf 6375596047) (lf 6375596047)) (node (lf 8486430125394151096454) (lf 130851414065166) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16846282987) (lf 3309861)) (node (node (lf 1384489) (lf 1116987276057837612) (lf 1384489) (lf 1384489)) (node (lf 14698602707) (lf 1818718) (lf 14698602707) (lf 14698602707)) (lf 17181843692) (lf 3539291))) (node (node (node (lf 13355835527) (lf 123155772432480) (lf 13355835527) (lf 13355835527)) (node (lf 16711622837) (lf 8412490009113151242280) (lf 16711622837) (lf 16711622837)) (lf 16846119067) (lf 141304224653533)) (node (node (lf 14429659287) (lf 1008913530995081268) (lf 14429659287) (lf 14429659287)) (node (lf 17114341567) (lf 9372026963314640552008) (lf 17114341567) (lf 17114341567)) (lf 15504023779) (lf 141304224686273)) (node (node (lf 6510092313) (lf 1117019164512288870) (lf 6510092313) (lf 6510092313)) (node (lf 1695949) (lf 107762072190996) (lf 1695949) (lf 1695949)) (lf 132507057823949) (lf 3522869)) (node (node (lf 7315234853) (lf 954865386053599290) (lf 7315234853) (lf 7315234853)) (node (lf 121510330785989) (lf 129755526299716) (lf 121510330785989) (lf 121510330785989)) (lf 8121131109) (lf 3457383)))) (node (node (node (node (lf 286727) (lf 3187075) (lf 286727) (lf 286727)) (node (lf 131404458745999) (lf 1080980469271363668) (lf 131404458745999) (lf 131404458745999)) (lf 118211661586583) (lf 2039929)) (node (node (lf 13758734477) (lf 1116999920575774750) (lf 13758734477) (lf 13758734477)) (node (lf 35738222026797) (lf 9150368781461153497132) (lf 35738222026797) (lf 35738222026797)) (lf 9298154428528259072156) (lf 141304358887615)) (node (node (lf 1270064576834265106) (lf 1026927930309902400) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 565315) (lf 1146892) (lf 565315) (lf 565315)) (lf 130307497435301) (lf 3178765)) (node (node (lf 125905424130211) (lf 963857192145567774) (lf 125905424130211) (lf 125905424130211)) (node (lf 647239) (lf 120956614574106) (lf 647239) (lf 647239)) (lf 69826438324327) (lf 3342661))) (node (node (node (lf 1597603) (lf 878294296514854936) (lf 1597603) (lf 1597603)) (node (lf 134702322458773) (lf 1135033560404557926) (lf 134702322458773) (lf 134702322458773)) (lf 14295834777) (lf 16980599019)) (node (node (lf 10403111059) (lf 1144021519011135528) (lf 10403111059) (lf 10403111059)) (node (lf 139100906021021) (lf 8412553062806469427246) (lf 139100906021021) (lf 139100906021021)) (lf 140202699579551) (lf 70927023808577)) (node (node (lf 121508719730829) (lf 963886881576763476) (lf 121508719730829) (lf 121508719730829)) (node (lf 8412634141899923931268) (lf 8191020979543525720078) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 127008761233574) (lf 3162395)) (node (node (lf 8412526040113757855876) (lf 1134999475544096808) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7584096329) (lf 1540156) (lf 7584096329) (lf 7584096329)) (lf 9372026984762365821102) (lf 3293521))) (node (node (node (lf 11074183301) (lf 94568470110252) (lf 11074183301) (lf 11074183301)) (node (lf 3825639465) (lf 8412499010814847860766) (lf 3825639465) (lf 3825639465)) (lf 6376087579) (lf 114852675792889672658419772)) (node (node (lf 117110136348821) (lf 963877534318641198) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362592303) (lf 8265006138411358617658) (lf 4362592303) (lf 4362592303)) (lf 794717) (lf 141304359002337)) (node (node (lf 105014032031887) (lf 1035951072684589152) (lf 105014032031887) (lf 105014032031887)) (node (lf 4899528773) (lf 108861181181966) (lf 4899528773) (lf 4899528773)) (lf 68726792478765) (lf 3457321)) (node (node (lf 162731479343142) (lf 954858788983832622) (lf 162731479343142) (lf 162731479343142)) (node (lf 1744981) (lf 1949806) (lf 1744981) (lf 1744981)) (lf 1007699) (lf 3293533))) (node (node (node (lf 11342651527) (lf 131954482839664) (lf 11342651527) (lf 11342651527)) (node (lf 12416524441) (lf 7822257249148155150376) (lf 12416524441) (lf 12416524441)) (lf 68725987057755) (lf 139104664527037)) (node (node (lf 14429708439) (lf 1116999922052169780) (lf 14429708439) (lf 14429708439)) (node (lf 12819226783) (lf 9150612004428334268512) (lf 12819226783) (lf 12819226783)) (lf 15772442787) (lf 141303956119745)) (node (node (lf 158336117375000) (lf 1135039060579942512) (lf 158336117375000) (lf 158336117375000)) (node (lf 1679499) (lf 103364025614356) (lf 1679499) (lf 1679499)) (lf 132507057627309) (lf 3506487)) (node (node (lf 33538124849165) (lf 1080966175620202554) (lf 33538124849165) (lf 33538124849165)) (node (lf 14832803989) (lf 122059079008326) (lf 14832803989) (lf 14832803989)) (lf 8389566549) (lf 3285391)))) (node (node (node (node (lf 548899) (lf 3416479) (lf 548899) (lf 548899)) (node (lf 130854635823246) (lf 1008923974744932438) (lf 130854635823246) (lf 130854635823246)) (lf 16711868629) (lf 206716776947768)) (node (node (lf 1216014783430647814) (lf 878297596123529256) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 68723570860077) (lf 9371810775139363586092) (lf 68723570860077) (lf 68723570860077)) (lf 53332690001951) (lf 1153061709118554334)) (node (node (lf 8043492070650799079562) (lf 1135014321366990912) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1614019) (lf 107761535320076) (lf 1614019) (lf 1614019)) (lf 1062975421309026468) (lf 3293453)) (node (node (lf 95119098552453) (lf 1116979579476443166) (lf 95119098552453) (lf 95119098552453)) (node (lf 6375989319) (lf 130852219371546) (lf 6375989319) (lf 6375989319)) (lf 110621361578709332567834702) (lf 3457353))) (node (node (node (lf 2483134469) (lf 900827138058944536) (lf 2483134469) (lf 2483134469)) (node (lf 1098979476296204436) (lf 1135043456009207928) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 16711950489) (lf 17114816731)) (node (node (lf 46732801155093) (lf 900827139401121836) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115557073053) (lf 9298113871936450363438) (lf 106115557073053) (lf 106115557073053)) (lf 9371954918371161194654) (lf 70926889590897)) (node (node (lf 990895282651873420) (lf 1080980471888609364) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 56630687899719) (lf 84671925010446) (lf 56630687899719) (lf 56630687899719)) (lf 893035) (lf 3326235)) (node (node (lf 6912598055) (lf 837764099160358956) (lf 6912598055) (lf 6912598055)) (node (lf 184725470445646) (lf 129755526299716) (lf 184725470445646) (lf 184725470445646)) (lf 7584211053) (lf 3490133))) (node (node (node (lf 1543626759) (lf 107214464581684) (lf 1543626759) (lf 1543626759)) (node (lf 4362543129) (lf 9371846796239801221150) (lf 4362543129) (lf 4362543129)) (lf 14967087323) (lf 141304224768237)) (node (node (lf 7822230218758660702340) (lf 1080971124630487086) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4228341791) (lf 9371846814931498893376) (lf 4228341791) (lf 4228341791)) (lf 141302345490653) (lf 141304358969537)) (node (node (lf 855771350710796430) (lf 1135030264486920288) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1646791) (lf 8781650056275731136526) (lf 1646791) (lf 1646791)) (lf 68726792429613) (lf 3244331)) (node (node (lf 101166412513444) (lf 1080959578550435886) (lf 101166412513444) (lf 101166412513444)) (node (lf 51132995510293) (lf 108864268189756) (lf 51132995510293) (lf 51132995510293)) (lf 2007267) (lf 3318163))) (node (node (node (lf 1646745) (lf 878294296917508126) (lf 1646745) (lf 1646745)) (node (lf 4094124059) (lf 9298059825442386935848) (lf 4094124059) (lf 4094124059)) (lf 1567320846489067610) (lf 9445872513899808129212)) (node (node (lf 1677910037) (lf 900827140340645946) (lf 1677910037) (lf 1677910037)) (node (lf 1581121) (lf 78074720927756) (lf 1581121) (lf 1581121)) (lf 55531981545509) (lf 9482770506747171569856)) (node (node (lf 11208532131) (lf 1144052856904466556) (lf 11208532131) (lf 11208532131)) (node (lf 1794243) (lf 120956211920916) (lf 1794243) (lf 1794243)) (lf 9298240007368016167116) (lf 3473723)) (node (node (lf 103915460010125) (lf 1008911880117026880) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510330671253) (lf 122060555403356) (lf 121510330671253) (lf 121510330671253)) (lf 7852433461) (lf 3359091)))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 1597573) (lf 1597573)) (node (lf 33538661720085) (lf 1117015863360159840) (lf 33538661720085) (lf 33538661720085)) (lf 15101255833) (lf 140754200461496)) (node (node (lf 7600842271574514024582) (lf 900827139132686376) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 68723570810925) (lf 9150593961442522431532) (lf 68723570810925) (lf 68723570810925)) (lf 69825364418591) (lf 1148555359906676926)) (node (node (lf 86322065875085) (lf 1008916280780783688) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613893) (lf 8191345237617185357836) (lf 1613893) (lf 1613893)) (lf 1892455) (lf 3244303)) (node (node (lf 99517413499013) (lf 783718704608559144) (lf 99517413499013) (lf 99517413499013)) (node (lf 6375989263) (lf 120957285662756) (lf 6375989263) (lf 6375989263)) (lf 140203907735787) (lf 3244363))) (node (node (node (lf 4630814725) (lf 1026927927625547800) (lf 4630814725) (lf 4630814725)) (node (lf 1515687) (lf 9150341752166807830558) (lf 1515687) (lf 1515687)) (lf 1117015867253227672) (lf 2072701)) (node (node (lf 86321931657363) (lf 1026927928967725100) (lf 86321931657363) (lf 86321931657363)) (node (lf 139100905971885) (lf 9298167915131978907694) (lf 139100905971885) (lf 139100905971885)) (lf 1843297) (lf 70926889525313)) (node (node (lf 2080595983) (lf 1008923977362178134) (lf 2080595983) (lf 2080595983)) (node (lf 98531217785703672605851654) (lf 120955809267726) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040960235) (lf 3277089)) (node (node (lf 15503532199) (lf 1008900885000749100) (lf 15503532199) (lf 15503532199)) (node (lf 5839151123) (lf 1622086) (lf 5839151123) (lf 5839151123)) (lf 141303419363565) (lf 3424599))) (node (node (node (lf 1368199) (lf 109961632899144) (lf 1368199) (lf 1368199)) (node (lf 8120639513) (lf 9298275992726942973982) (lf 8120639513) (lf 8120639513)) (lf 14967070931) (lf 139105067180221)) (node (node (lf 2080579607) (lf 878304193998700596) (lf 2080579607) (lf 2080579607)) (node (lf 8523341855) (lf 9371909869724328706120) (lf 8523341855) (lf 8523341855)) (lf 6913040483) (lf 141304224751857)) (node (node (lf 999903581552427150) (lf 1117018065000661092) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 745539) (lf 90169885884436) (lf 745539) (lf 745539)) (lf 13429788191944845590572) (lf 3391797)) (node (node (lf 1342130966965370914) (lf 837768497206870068) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 12544308438262509764628) (lf 130854501072956) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 1859795) (lf 3391845))) (node (node (node (lf 1171595) (lf 878304192522305566) (lf 1171595) (lf 1171595)) (node (lf 138001528610971) (lf 8412724196293774934056) (lf 138001528610971) (lf 138001528610971)) (lf 123709890928797) (lf 70927023726687)) (node (node (lf 12416393365) (lf 1080971125435793466) (lf 12416393365) (lf 12416393365)) (node (lf 141300197728441) (lf 8191020978444014092300) (lf 141300197728441) (lf 141300197728441)) (lf 13134604257418382426148) (lf 3162371)) (node (node (lf 29140078370853) (lf 6862999526919656341528) (lf 29140078370853) (lf 29140078370853)) (node (lf 1925259) (lf 8781713109969049321492) (lf 1925259) (lf 1925259)) (lf 9298226494919463764140) (lf 3440961)) (node (node (lf 129754989961356) (lf 954873082634993736) (lf 129754989961356) (lf 129754989961356)) (node (lf 1540282755446358038) (lf 140752253354076) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 16712114357) (lf 3252619))))) (node (node (node (node (node (lf 155653) (lf 3473785) (lf 155653) (lf 155653)) (node (lf 7449468943) (lf 1144024266984898632) (lf 7449468943) (lf 7449468943)) (node (lf 14967038151) (lf 140753327095916) (lf 14967038151) (lf 14967038151)) (lf 16443547829)) (node (node (lf 17985536013) (lf 1008913529518686238) (lf 17985536013) (lf 17985536013)) (node (lf 137451705688218) (lf 7379481350381815316524) (lf 137451705688218) (lf 137451705688218)) (lf 8265136760400524181660) (lf 141304358985967)) (node (node (lf 1270046982769172498) (lf 954870336271843392) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 140750441922744) (lf 108861046964236) (lf 140750441922744) (lf 140750441922744)) (lf 125909316706469) (lf 3514795)) (node (node (lf 88255274414894044026257412) (lf 837756402578964510) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15906611405) (lf 1261594) (lf 15906611405) (lf 15906611405)) (lf 69826572574823) (lf 3227973))) (node (node (node (lf 1597579) (lf 3506559) (lf 1597579) (lf 1597579)) (node (lf 101716973625493) (lf 1135032460892930148) (lf 101716973625493) (lf 101716973625493)) (lf 16711950549) (lf 8523833451)) (node (node (lf 10134659219) (lf 1080971124227833896) (lf 10134659219) (lf 10134659219)) (node (lf 103916399665309) (lf 9372080991117006307372) (lf 103916399665309) (lf 103916399665309)) (lf 140202833862871) (lf 70927023841345)) (node (node (lf 103914386137229) (lf 1135017070347386952) (lf 103914386137229) (lf 103914386137229)) (node (lf 11953940565910645915652) (lf 129751768203276) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 131407143297191) (lf 3375385)) (node (node (lf 8412490009117514285188) (lf 1026913084487008296) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 16040845519) (lf 8707863092075386617892) (lf 16040845519) (lf 16040845519)) (lf 140203773452463) (lf 3211601))) (node (node (node (lf 10000375941) (lf 1144021517937393688) (lf 10000375941) (lf 10000375941)) (node (lf 104465954029718) (lf 9150359766565317345310) (lf 104465954029718) (lf 104465954029718)) (lf 6376104027) (lf 70926889361469)) (node (node (lf 117108525703317) (lf 878307492130979886) (lf 117108525703317) (lf 117108525703317)) (node (lf 9298010295745849426076) (lf 8265006135112823734324) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 794719) (lf 70926084087873)) (node (node (lf 52228882915351) (lf 1135024766928781398) (lf 52228882915351) (lf 52228882915351)) (node (lf 8486466154191170060422) (lf 103363622961166) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1941613) (lf 3375401)) (node (node (lf 1333096278779019300) (lf 1135001674567352364) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 14430134419) (lf 129757271130206) (lf 14430134419) (lf 14430134419)) (lf 1007733) (lf 3178845))) (node (node (node (lf 13355901063) (lf 123158389817440) (lf 13355901063) (lf 13355901063)) (node (lf 12953526441) (lf 9150359772062875484200) (lf 12953526441) (lf 12953526441)) (lf 9224371956933029675162) (lf 141304224653501)) (node (node (lf 10671546515) (lf 1026927929504596020) (lf 10671546515) (lf 10671546515)) (node (lf 12819325103) (lf 9372062992111659581512) (lf 12819325103) (lf 12819325103)) (lf 15772459235) (lf 141304224555201)) (node (node (lf 158333969612824) (lf 1135033563021803622) (lf 158333969612824) (lf 158333969612824)) (node (lf 1679555) (lf 120956211920916) (lf 1679555) (lf 1679555)) (lf 132507057823917) (lf 3359031)) (node (node (lf 4094009357) (lf 1008908581582143546) (lf 4094009357) (lf 4094009357)) (node (lf 121510330785941) (lf 130855037943876) (lf 121510330785941) (lf 121510330785941)) (lf 8121131093) (lf 3195245)))) (node (node (node (node (lf 548871) (lf 3219847) (lf 548871) (lf 548871)) (node (lf 104465350049934) (lf 1117009266290393172) (lf 104465350049934) (lf 104465350049934)) (lf 999917328870719638) (lf 206716776947828)) (node (node (lf 7527046286980775231620) (lf 1135014319085289502) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 68723839311931) (lf 9150422824656682041388) (lf 68723839311931) (lf 68723839311931)) (lf 9298167940976408625308) (lf 141304358756543)) (node (node (lf 102815008792731) (lf 1035935129564659776) (lf 102815008792731) (lf 102815008792731)) (node (lf 581699) (lf 129751768203276) (lf 581699) (lf 581699)) (lf 134705543946405) (lf 3195149)) (node (node (lf 99517413499043) (lf 1008893188419354654) (lf 99517413499043) (lf 99517413499043)) (node (lf 778319) (lf 122056126218266) (lf 778319) (lf 778319)) (lf 61030076833839) (lf 3162439))) (node (node (node (lf 7158066364012550996100) (lf 878300893584719896) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 846777897163456660) (lf 1117024659453182064) (lf 846777897163456660) (lf 846777897163456660)) (lf 16711852185) (lf 16980599003)) (node (node (lf 14161240211) (lf 878300894926897196) (lf 14161240211) (lf 14161240211)) (node (lf 106115557138605) (lf 9150422825756193669166) (lf 106115557138605) (lf 106115557138605)) (lf 140202699514015) (lf 70927023743073)) (node (node (lf 846763051944411276) (lf 1008922877850550356) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8412670170696942895236) (lf 81373390077966) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1071983720075411622) (lf 3195163)) (node (node (lf 1368103) (lf 1144006674798854184) (lf 1368103) (lf 1368103)) (node (lf 1513271053890732104) (lf 120959433146436) (lf 1513271053890732104) (lf 1513271053890732104)) (lf 9372022478413690945710) (lf 3342673))) (node (node (node (lf 13221666949) (lf 107213927710764) (lf 13221666949) (lf 13221666949)) (node (lf 3825639449) (lf 9297942726354516951070) (lf 3825639449) (lf 3825639449)) (lf 6107586587) (lf 114852675792889672658288700)) (node (node (lf 6641530511650192507012) (lf 1008913530592428078) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362592287) (lf 9371846811632964010042) (lf 4362592287) (lf 4362592287)) (lf 8657838173) (lf 141304359002305)) (node (node (lf 122606218076303) (lf 1080987063388209219) (lf 122606218076303) (lf 122606218076303)) (node (lf 180324806475844) (lf 8781541969884674048014) (lf 180324806475844) (lf 180324806475844)) (lf 68727060930661) (lf 3522857)) (node (node (lf 162731479343140) (lf 963865988238589998) (lf 162731479343140) (lf 162731479343140)) (node (lf 51132995625029) (lf 2097280) (lf 51132995625029) (lf 51132995625029)) (lf 811091) (lf 3342685))) (node (node (node (lf 13490135175) (lf 136352529350776) (lf 13490135175) (lf 13490135175)) (node (lf 16711622825) (lf 8264979106917989695528) (lf 16711622825) (lf 16711622825)) (lf 68725987057749) (lf 139104127525053)) (node (node (lf 14429642887) (lf 1135014320561684532) (lf 14429642887) (lf 14429642887)) (node (lf 17114325167) (lf 9372026976508780085344) (lf 17114325167) (lf 17114325167)) (lf 8634112179769926238370) (lf 141303419248833)) (node (node (lf 303139) (lf 1144046259834699888) (lf 303139) (lf 303139)) (node (lf 1695939) (lf 107762072190996) (lf 1695939) (lf 1695939)) (lf 139104127590605) (lf 3522871)) (node (node (lf 59927477723173) (lf 1116994972639232058) (lf 59927477723173) (lf 59927477723173)) (node (lf 16443416773) (lf 8781650087062056714310) (lf 16443416773) (lf 16443416773)) (lf 8389566517) (lf 3309935)))) (node (node (node (node (lf 9518817198302440767492) (lf 3441021) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1071961176664227982) (lf 1144031963566293078) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 14430150809) (lf 17249018101)) (node (node (lf 1216014783430770703) (lf 878300894658461736) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 35738221977645) (lf 9371846803936382615596) (lf 35738221977645) (lf 35738221977645)) (lf 69825498701855) (lf 1153061709118554302)) (node (node (lf 8043618172539944263818) (lf 1144021520621748288) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1630403) (lf 8707745985290935238668) (lf 1630403) (lf 1630403)) (lf 1099004218327990436) (lf 3326221)) (node (node (lf 125905692598437) (lf 1134993977985957918) (lf 125905692598437) (lf 125905692598437)) (node (lf 7449731143) (lf 8781713113267584204826) (lf 7449731143) (lf 7449731143)) (lf 110620845065368920025317422) (lf 3490121))) (node (node (node (lf 4630618117) (lf 954870333587488792) (lf 4630618117) (lf 4630618117)) (node (lf 1098981675319459988) (lf 1144050655263965304) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 16711753881) (lf 17114816699)) (node (node (lf 10182836929063844724740) (lf 954870334929666092) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 139101174472877) (lf 9371900848231422787630) (lf 139101174472877) (lf 139101174472877)) (lf 9371954918371161129118) (lf 70926889590881)) (node (node (lf 8117414155484147122316) (lf 1117009268907638868) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 56630687948871) (lf 90169483231246) (lf 56630687948871) (lf 56630687948871)) (lf 7449960547) (lf 3178785)) (node (node (lf 11342766243) (lf 864785696924631084) (lf 11342766243) (lf 11342766243)) (node (lf 184725470445640) (lf 130855037943876) (lf 184725470445640) (lf 184725470445640)) (lf 8657969263) (lf 3539285))) (node (node (node (lf 4764852231) (lf 102265051504698) (lf 4764852231) (lf 4764852231)) (node (lf 8120705081) (lf 9150539910550412492830) (lf 8120705081) (lf 8120705081)) (lf 14832853203) (lf 141304224768221)) (node (node (lf 7822230220957683957892) (lf 1116999921649516590) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8523341883) (lf 8855446067257749012544) (lf 8523341883) (lf 8523341883)) (lf 17248821471) (lf 141304358904033)) (node (node (lf 999886538786652302) (lf 1144037463741677664) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1646789) (lf 129751902421006) (lf 1646789) (lf 1646789)) (lf 13429788193594314408036) (lf 3309867)) (node (node (lf 3959808045) (lf 1116988375569465390) (lf 3959808045) (lf 3959808045)) (node (lf 64327672045589) (lf 120958896275516) (lf 64327672045589) (lf 64327672045589)) (lf 2007251) (lf 3342687))) (node (node (node (lf 1646761) (lf 878296495940796446) (lf 1646761) (lf 1646761)) (node (lf 11585104751533025091610) (lf 9371846801737359360040) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 1567320846489067604) (lf 9335178535360133824700)) (node (node (lf 1261038683667218452) (lf 954870335869190202) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 8657575997) (lf 81373255860236) (lf 8657575997) (lf 8657575997)) (lf 64328745918533) (lf 9482770506746634698944)) (node (node (lf 15235063971) (lf 810733705034629144) (lf 15235063971) (lf 15235063971)) (node (lf 1925315) (lf 122055723565076) (lf 1925315) (lf 1925315)) (lf 9298240007368016167084) (lf 3350935)) (node (node (lf 130304812884133) (lf 1116998271174115392) (lf 130304812884133) (lf 130304812884133)) (node (lf 134705007206549) (lf 9445732885811436437596) (lf 134705007206549) (lf 134705007206549)) (lf 16980582645) (lf 3391859)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 11363716799950966136868) (lf 1135030261869674592) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 16711868617) (lf 2056315)) (node (node (lf 1171597) (lf 954870334661230632) (lf 1171597) (lf 1171597)) (node (lf 106115557187765) (lf 9150611975841031946284) (lf 106115557187765) (lf 106115557187765)) (lf 105785658228184424664186958) (lf 2105473)) (node (node (lf 103914386186389) (lf 1026930679290298440) (lf 103914386186389) (lf 103914386186389)) (node (lf 55531042054213) (lf 120955675049996) (lf 55531042054213) (lf 55531042054213)) (lf 1612349146651181094) (lf 3260687)) (node (node (lf 125906229502117) (lf 837761900137103400) (lf 125906229502117) (lf 125906229502117)) (node (lf 7449731087) (lf 122056797306916) (lf 7449731087) (lf 7449731087)) (lf 140203907735783) (lf 3260747))) (node (node (node (lf 1155205) (lf 1035935126880305176) (lf 1155205) (lf 1155205)) (node (lf 1515671) (lf 7379472335485979164702) (lf 1515671) (lf 1515671)) (lf 1117010369560772760) (lf 68727732019293)) (node (node (lf 99516071190675) (lf 1080971124496269356) (lf 99516071190675) (lf 99516071190675)) (node (lf 139100905971869) (lf 9298185929530488422446) (lf 139100905971869) (lf 139100905971869)) (lf 6510338141) (lf 70926889394241)) (node (node (lf 6375596059) (lf 1026938375871692886) (lf 6375596059) (lf 6375596059)) (node (lf 98531217821735768159698950) (lf 122055320911886) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 15906726115) (lf 3326241)) (node (node (lf 15503515811) (lf 1026915283510263852) (lf 15503515811) (lf 15503515811)) (node (lf 14430150867) (lf 122060555403356) (lf 14430150867) (lf 14430150867)) (lf 16175186156) (lf 3473751))) (node (node (node (lf 1630343) (lf 109964250284104) (lf 1630343) (lf 1630343)) (node (lf 12953526453) (lf 7379472340983537303592) (lf 12953526453) (lf 12953526453)) (lf 16846151899) (lf 141304224719085)) (node (node (lf 5838675991) (lf 878307492533633076) (lf 5838675991) (lf 5838675991)) (node (lf 12953575611) (lf 9371954905720602493000) (lf 12953575611) (lf 12953575611)) (lf 7181475939) (lf 141304224751841)) (node (node (lf 4362330137) (lf 1135032463510175844) (lf 4362330137) (lf 4362330137)) (node (lf 876611) (lf 6936714443421567451156) (lf 876611) (lf 876611)) (lf 132507057873125) (lf 3424565)) (node (node (lf 1417261) (lf 864790094971142196) (lf 1417261) (lf 1417261)) (node (lf 14832804051) (lf 140750105870396) (lf 14832804051) (lf 14832804051)) (lf 137455329886418) (lf 3457381))) (node (node (node (lf 1269899) (lf 878307491057238046) (lf 1269899) (lf 1269899)) (node (lf 104466222637210) (lf 9298167911833444024360) (lf 104466222637210) (lf 104466222637210)) (lf 139103322218701) (lf 14093889002893577404510)) (node (node (lf 1253525) (lf 1116999922454822970) (lf 1253525) (lf 1253525)) (node (lf 106115624304824) (lf 81373255860236) (lf 106115624304824) (lf 106115624304824)) (lf 13134604253569890156580) (lf 3195139)) (node (node (lf 55528357437477) (lf 9150395792063801491480) (lf 55528357437477) (lf 55528357437477)) (node (lf 8634058124478226382986) (lf 107762474844186) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 9298240007367613317292) (lf 3522881)) (node (node (lf 1062952877763625100) (lf 1008916278163537992) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1540278906820018198) (lf 129757271130206) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 16980549861) (lf 3375481))))) (node (node (node (node (node (lf 548869) (lf 3506553) (lf 548869) (lf 548869)) (node (lf 11142328850567594819598) (lf 1008922875233304660) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14967038103) (lf 140753461313646) (lf 14967038103) (lf 14967038103)) (lf 16443416757)) (node (node (lf 11611119757) (lf 1026927928028200990) (lf 11611119757) (lf 11611119757)) (node (lf 1548349) (lf 8264925065921484406828) (lf 1548349) (lf 1548349)) (lf 9298167940976811344028) (lf 141304358985951)) (node (node (lf 1270064574955216914) (lf 963877535526600768) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 140750441906360) (lf 120955675049996) (lf 140750441906360) (lf 140750441906360)) (lf 134706081079493) (lf 3547567)) (node (node (lf 95119098552483) (lf 900806797362266142) (lf 95119098552483) (lf 95119098552483)) (node (lf 14832738445) (lf 130852219371546) (lf 14832738445) (lf 14832738445)) (lf 62129856897071) (lf 3260741))) (node (node (node (lf 1335443) (lf 107212853936152) (lf 1335443) (lf 1335443)) (node (lf 103915996881045) (lf 1144039660147687524) (lf 103915996881045) (lf 103915996881045)) (lf 15101239449) (lf 8523833403)) (node (node (lf 10403094675) (lf 1116999921246863400) (lf 10403094675) (lf 10403094675)) (node (lf 103916399599773) (lf 7379535394676855488558) (lf 103916399599773) (lf 103916399599773)) (lf 140202833862815) (lf 70927023808625)) (node (node (lf 121506572181645) (lf 1144024264971190339) (lf 121506572181645) (lf 121506572181645)) (node (lf 125908377247941) (lf 130851279847436) (lf 125908377247941) (lf 125908377247941)) (lf 130857387704518) (lf 3408153)) (node (node (lf 8412526037914533249156) (lf 1035920283741765672) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14966972559) (lf 8781713118765142343716) (lf 14966972559) (lf 14966972559)) (lf 9372026984762366017742) (lf 3244369))) (node (node (node (lf 11074117765) (lf 107212988186654) (lf 11074117765) (lf 11074117765)) (node (lf 1515577) (lf 6862972508620426952734) (lf 1515577) (lf 1515577)) (lf 8255152219) (lf 68726792364093)) (node (node (lf 99516071190661) (lf 900827139535339566) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564735) (lf 9371846808334429126708) (lf 1564735) (lf 1564735)) (lf 8657838175) (lf 141304359002361)) (node (node (lf 52228882915343) (lf 1144031966183538774) (lf 52228882915343) (lf 52228882915343)) (node (lf 8486466157489704943750) (lf 107761669537806) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 62129722712165) (lf 3408169)) (node (node (lf 162730472685604) (lf 1144008873822109740) (lf 162730472685604) (lf 162730472685604)) (node (lf 14698569875) (lf 130856782774366) (lf 14698569875) (lf 14698569875)) (lf 958563) (lf 3195229))) (node (node (node (lf 13356032135) (lf 125357413072996) (lf 13356032135) (lf 13356032135)) (node (lf 12953526425) (lf 7084360464600666636328) (lf 12953526425) (lf 12953526425)) (lf 1810525) (lf 141304224522429)) (node (node (lf 14429642899) (lf 1035935128759353396) (lf 14429642899) (lf 14429642899)) (node (lf 12819325087) (lf 9372081006510169096264) (lf 12819325087) (lf 12819325087)) (lf 15369789603) (lf 141303956250849)) (node (node (lf 158336117096472) (lf 1144040762276560998) (lf 158336117096472) (lf 158336117096472)) (node (lf 1794253) (lf 122055723565076) (lf 1794253) (lf 1794253)) (lf 139104396091597) (lf 3408183)) (node (node (lf 7315365933) (lf 1026922980091658298) (lf 7315365933) (lf 7315365933)) (node (lf 14832804037) (lf 120959567364166) (lf 14832804037) (lf 14832804037)) (lf 8121131061) (lf 3244397)))) (node (node (node (node (lf 286739) (lf 3375485) (lf 286739) (lf 286739)) (node (lf 130854635823270) (lf 1135023664799907924) (lf 130854635823270) (lf 130854635823270)) (lf 15101255893) (lf 1693423836756607032)) (node (node (lf 1171471) (lf 1144021518340046878) (lf 1171471) (lf 1171471)) (node (lf 33539064504365) (lf 9150449846254446313516) (lf 33539064504365) (lf 33539064504365)) (lf 1826911) (lf 140204578824415)) (node (node (lf 120407194837147) (lf 1080971125838446656) (lf 120407194837147) (lf 120407194837147)) (node (lf 680003) (lf 130851279847436) (lf 680003) (lf 680003)) (lf 1099008066820260036) (lf 3244301)) (node (node (lf 125906229436579) (lf 1026907586928869406) (lf 125906229436579) (lf 125906229436579)) (node (lf 909391) (lf 8707863086577828479002) (lf 909391) (lf 909391)) (lf 69826438324271) (lf 3227975))) (node (node (node (lf 1089541) (lf 878304192119652376) (lf 1089541) (lf 1089541)) (node (lf 1098981675520925860) (lf 1135039057962696816) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 16711950537) (lf 16980598971)) (node (node (lf 945840594210685075) (lf 878304193461829676) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 106115557138589) (lf 9298059828740921819182) (lf 106115557138589) (lf 106115557138589)) (lf 9371954918371161194702) (lf 70927023743041)) (node (node (lf 990878240020267148) (lf 1026937276360065108) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8412670172895966150788) (lf 84671925010446) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1925227) (lf 3277083)) (node (node (lf 3154452519) (lf 783720903631814700) (lf 3154452519) (lf 3154452519)) (node (lf 184724396556360) (lf 122058944790596) (lf 184724396556360) (lf 184724396556360)) (lf 1974385) (lf 3375445))) (node (node (node (lf 13221798021) (lf 95667981738030) (lf 13221798021) (lf 13221798021)) (node (lf 8120639541) (lf 9150422816960100646942) (lf 8120639541) (lf 8120639541)) (lf 8255135771) (lf 114852675792889672121417788)) (node (node (lf 7822122132367603810436) (lf 1026927929101942830) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8523358271) (lf 9150593969139103825978) (lf 8523358271) (lf 8523358271)) (lf 1056865) (lf 141304358969585)) (node (node (lf 122606218043535) (lf 1080987068958376032) (lf 122606218043535) (lf 122606218043535)) (node (lf 13490512069) (lf 120955809267726) (lf 13490512069) (lf 13490512069)) (lf 62129722662957) (lf 3162411)) (node (node (lf 11342766245) (lf 1008901984512376878) (lf 11342766245) (lf 11342766245)) (node (lf 51132995624981) (lf 130857722298476) (lf 51132995624981) (lf 51132995624981)) (lf 1666398940121808978) (lf 3162463))) (node (node (node (lf 1253509) (lf 138551552606332) (lf 1253509) (lf 1253509)) (node (lf 16711622809) (lf 8412553059507934543912) (lf 16711622809) (lf 16711622809)) (lf 12839492374438441861204) (lf 9445872513900345131196)) (node (node (lf 7895918115861830975622) (lf 1144021519816441908) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 17114325151) (lf 9372063007504822370404) (lf 17114325151) (lf 17114325151)) (lf 1876069) (lf 9482770506747171700960)) (node (node (lf 6644080675) (lf 1135043458626453624) (lf 6644080675) (lf 6644080675)) (node (lf 1794255) (lf 108861583835156) (lf 1794255) (lf 1794255)) (lf 139104127590573) (lf 3359035)) (node (node (lf 59926403915789) (lf 1135009371148746810) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295802005) (lf 129755660517446) (lf 14295802005) (lf 14295802005)) (lf 7852564565) (lf 3457393)))) (node (node (node (node (lf 1204357) (lf 3473789) (lf 1204357) (lf 1204357)) (node (lf 1482805) (lf 1026943870812586080) (lf 1482805) (lf 1482805)) (lf 15101255881) (lf 16712114361)) (node (node (lf 11745353871) (lf 878304193193394216) (lf 11745353871) (lf 11745353871)) (node (lf 68723839311925) (lf 9371900847131911159852) (lf 68723839311925) (lf 68723839311925)) (lf 69825364451415) (lf 1153061709118423230)) (node (node (lf 8043618171440365453450) (lf 954873085252239432) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1728707) (lf 8191246158425383026700) (lf 1728707) (lf 1728707)) (lf 9003074083391570215076) (lf 3162383)) (node (node (lf 125906229469349) (lf 1144001177240715294) (lf 125906229469349) (lf 125906229469349)) (node (lf 5302181903) (lf 107763145932836) (lf 5302181903) (lf 5302181903)) (lf 110621361578709332567638062) (lf 3162443))) (node (node (node (lf 2483200005) (lf 963877532842246168) (lf 2483200005) (lf 2483200005)) (node (lf 1396149973103722518) (lf 1144052854287220860) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 1117015867253227720) (lf 16846119099)) (node (node (lf 10182981059645083369476) (lf 963877534184423468) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 139101174472861) (lf 8412724199592309817390) (lf 139101174472861) (lf 139101174472861)) (lf 9371954918370892693662) (lf 70926889590849)) (node (node (lf 990895282651824268) (lf 1135023667417153620) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 98531217821735768226848834) (lf 90169483231246) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 8255299691) (lf 3211553)) (node (node (lf 11745435815) (lf 900814493943660588) (lf 11745435815) (lf 11745435815)) (node (lf 5839167571) (lf 120959567364166) (lf 5839167571) (lf 5839167571)) (lf 8657969261) (lf 3359063))) (node (node (node (lf 1171591) (lf 107214867234874) (lf 1171591) (lf 1171591)) (node (lf 3825541145) (lf 8855446048566051340318) (lf 3825541145) (lf 3825541145)) (lf 16846135515) (lf 141304224768189)) (node (node (lf 7822230220957885309060) (lf 1135014320159031342) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4228243487) (lf 9298167925027583557696) (lf 4228243487) (lf 4228243487)) (lf 17248821469) (lf 141304358904001)) (node (node (lf 999903581552459926) (lf 1035953271707844708) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 745551) (lf 130851414065166) (lf 745551) (lf 745551)) (lf 13429734148749317144620) (lf 3457327)) (node (node (lf 1342130966160048162) (lf 1135002774078980142) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 12544308438262509879364) (lf 122058407919676) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 2056419) (lf 3514795))) (node (node (node (lf 900812294652477572) (lf 878297595452440606) (lf 900812294652477572) (lf 900812294652477572)) (node (lf 138001528627387) (lf 8412670153098246389800) (lf 138001528627387) (lf 138001528627387)) (lf 139103322218715) (lf 9445872510601273245884)) (node (node (lf 10268893333) (lf 1008913531397734458) (lf 10268893333) (lf 10268893333)) (node (lf 11806492703664705601592) (lf 6936642381429482881036) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 59930162274341) (lf 9482770504547611443392)) (node (node (lf 124255955353763) (lf 837755302798901272) (lf 124255955353763) (lf 124255955353763)) (node (lf 1925339) (lf 129752305074196) (lf 1925339) (lf 1925339)) (lf 8855504637150434525356) (lf 3375425)) (node (node (lf 130303739076749) (lf 1135012669683630144) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002017000365523092) (lf 129757136912476) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16712114405) (lf 3473779)))) (node (node (node (node (lf 1335431) (lf 3408255) (lf 1335431) (lf 1335431)) (node (lf 11363716799950966136852) (lf 1144037461124431968) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 14430052505) (lf 8523849851)) (node (node (lf 1163404) (lf 963877533915988008) (lf 1163404) (lf 1163404)) (node (lf 106115557187757) (lf 9371972904725949218860) (lf 106115557187757) (lf 106115557187757)) (lf 105784551419033653416149022) (lf 70927023841401)) (node (node (lf 103914386186381) (lf 1035937878545055816) (lf 103914386186381) (lf 103914386186381)) (node (lf 11953940565910847266882) (lf 8707854071681992327180) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 1612345298024710182) (lf 3326223)) (node (node (lf 125906229436549) (lf 900812294920405032) (lf 125906229436549) (lf 125906229436549)) (node (lf 14966972615) (lf 1343524) (lf 14966972615) (lf 14966972615)) (lf 132507192058031) (lf 3293515))) (node (node (node (lf 1220741) (lf 1080971123154092056) (lf 1220741) (lf 1220741)) (node (lf 1564839) (lf 7822194193255813709854) (lf 1564839) (lf 1564839)) (lf 1117015867253129368) (lf 68727732019261)) (node (node (lf 117108525670547) (lf 1116999921515298860) (lf 117108525670547) (lf 117108525670547)) (node (lf 139100905906333) (lf 9371972905825460846638) (lf 139100905906333) (lf 139100905906333)) (lf 70925010329693) (lf 70926621089889)) (node (node (lf 2080563215) (lf 1035945575126450262) (lf 2080563215) (lf 2080563215)) (node (lf 127008023060679) (lf 1163278) (lf 127008023060679) (lf 127008023060679)) (lf 16846266603) (lf 3178789)) (node (node (lf 15503581351) (lf 1035922482765021228) (lf 15503581351) (lf 15503581351)) (node (lf 14698586323) (lf 1802332) (lf 14698586323) (lf 14698586323)) (lf 140753663541484) (lf 3490135))) (node (node (node (lf 10134610055) (lf 116561320050772) (lf 10134610055) (lf 10134610055)) (node (lf 12416622761) (lf 7822194198753371848744) (lf 12416622761) (lf 12416622761)) (lf 14967070875) (lf 141304224719069)) (node (node (lf 5838725143) (lf 900827139937992756) (lf 5838725143) (lf 5838725143)) (node (lf 12953575599) (lf 9371972920119112007752) (lf 12953575599) (lf 12953575599)) (lf 7181492323) (lf 141304224751809)) (node (node (lf 6509813785) (lf 1144039662764933220) (lf 6509813785) (lf 6509813785)) (node (lf 876635) (lf 7231862348601457147924) (lf 876635) (lf 876635)) (lf 139104396091627) (lf 3473717)) (node (node (lf 4094009381) (lf 1135006072613863476) (lf 4094009381) (lf 4094009381)) (node (lf 14295916741) (lf 120959433146436) (lf 14295916741) (lf 14295916741)) (lf 2007157) (lf 3359079))) (node (node (node (lf 1155085) (lf 900827138461597726) (lf 1155085) (lf 1155085)) (node (lf 137451705696443) (lf 9298185926231953539112) (lf 137451705696443) (lf 137451705696443)) (lf 139103322218653) (lf 14093889002893577404478)) (node (node (lf 12416393365) (lf 1135014320964337722) (lf 12416393365) (lf 12416393365)) (node (lf 1153027620231151800) (lf 8707529812508821061644) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 13134604257418382180388) (lf 3252619)) (node (node (lf 55528894308389) (lf 9371846792941266337816) (lf 55528894308389) (lf 55528894308389)) (node (lf 14832738501) (lf 108861986488346) (lf 14832738501) (lf 14832738501)) (lf 1957999) (lf 3547567)) (node (node (lf 1433647) (lf 1026930676673052744) (lf 1433647) (lf 1433647)) (node (lf 1540282755446259734) (lf 130856782774366) (lf 1540282755446259734) (lf 1540282755446259734)) (lf 16980549845) (lf 3408249))))) (node (node (node (node (node (lf 155655) (lf 3539321) (lf 155655) (lf 155655)) (node (lf 131403384938639) (lf 1026937273742819412) (lf 131403384938639) (lf 131403384938639)) (lf 14430036119) (lf 9298276040562678857908)) (node (node (lf 13758603405) (lf 1080971123556745246) (lf 13758603405) (lf 13758603405)) (node (lf 35738222026805) (lf 8412499018511429255212) (lf 35738222026805) (lf 35738222026805)) (lf 9298167940976811278492) (lf 141304358887647)) (node (node (lf 1270064576834289691) (lf 1008913531800387648) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1597507) (lf 122055186694156) (lf 1597507) (lf 1597507)) (lf 134706081079461) (lf 3383707)) (node (node (lf 99517145063587) (lf 954849992890810398) (lf 99517145063587) (lf 99517145063587)) (node (lf 15906480269) (lf 107762474844186) (lf 15906480269) (lf 15906480269)) (lf 69826572574767) (lf 3293509))) (node (node (node (lf 1597587) (lf 878288798956634136) (lf 1597587) (lf 1597587)) (node (lf 134702859460773) (lf 1117019161895043174) (lf 134702859460773) (lf 134702859460773)) (lf 16711852233) (lf 17114833147)) (node (node (lf 14161191059) (lf 1135014319756378152) (lf 14161191059) (lf 14161191059)) (node (lf 139100906021037) (lf 8264979110216524578862) (lf 139100906021037) (lf 139100906021037)) (lf 140202699612319) (lf 70927023808609)) (node (node (lf 121508719730837) (lf 1144024269602144328) (lf 121508719730837) (lf 121508719730837)) (node (lf 7822338331541218279556) (lf 6051198666989325418510) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 130857387704486) (lf 3490073)) (node (node (lf 8412526040113556504708) (lf 1080956280015552552) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16040714383) (lf 9445795905419894161444) (lf 16040714383) (lf 16040714383)) (lf 8855513644349823500462) (lf 3260753))) (node (node (node (lf 13221601413) (lf 107213659275304) (lf 13221601413) (lf 13221601413)) (node (lf 4362543157) (lf 8264925058224903012382) (lf 4362543157) (lf 4362543157)) (lf 6241869851) (lf 114852675792889672658419804)) (node (node (lf 117110136316053) (lf 954870335063883822) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362592315) (lf 9298167918430513791028) (lf 4362592315) (lf 4362592315)) (lf 8657838173) (lf 141304359002353)) (node (node (lf 87421577519247) (lf 1026943873429831776) (lf 87421577519247) (lf 87421577519247)) (node (lf 1646665) (lf 8191246159524894654478) (lf 1646665) (lf 1646665)) (lf 68727060930667) (lf 3424553)) (node (node (lf 1333096278779019300) (lf 837765198671986734) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 8043744303020015894674) (lf 1933420) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1007715) (lf 3277149))) (node (node (node (lf 1253511) (lf 126456924700774) (lf 1253511) (lf 1253511)) (node (lf 16711688377) (lf 7379535391378320605224) (lf 16711688377) (lf 16711688377)) (lf 53332555817045) (lf 139104664527069)) (node (node (lf 10671546503) (lf 1080971125033140276) (lf 10671546503) (lf 10671546503)) (node (lf 17114325179) (lf 9372062998708729348180) (lf 17114325179) (lf 17114325179)) (lf 15504007331) (lf 141303956250817)) (node (node (lf 158336117375006) (lf 1117024662070427760) (lf 158336117375006) (lf 158336117375006)) (node (lf 1925325) (lf 1212436) (lf 1925325) (lf 1925325)) (lf 139104396091565) (lf 3473719)) (node (node (lf 7315234829) (lf 1035930179346415674) (lf 7315234829) (lf 7315234829)) (node (lf 16443482325) (lf 8707854103567829532742) (lf 16443482325) (lf 16443482325)) (lf 8389566565) (lf 3309933)))) (node (node (node (node (lf 548883) (lf 3391869) (lf 548883) (lf 548883)) (node (lf 130853629116558) (lf 1144030864054665300) (lf 130853629116558) (lf 130853629116558)) (lf 14430150857) (lf 206716307144760)) (node (node (lf 1216014782356905990) (lf 878296496611885096) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 68723570860085) (lf 9298023798844391161900) (lf 68723570860085) (lf 68723570860085)) (lf 69825498701911) (lf 140204578824383)) (node (node (lf 6862900449933387776138) (lf 1116999922857476160) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 811075) (lf 103363488743436) (lf 811075) (lf 811075)) (lf 1099008066820260004) (lf 3260685)) (node (node (lf 99517413531813) (lf 1080950782457413662) (lf 99517413531813) (lf 99517413531813)) (node (lf 647183) (lf 129752707727386) (lf 647183) (lf 647183)) (lf 69826438291503) (lf 3375433))) (node (node (node (lf 1409392645) (lf 878307490654584856) (lf 1409392645) (lf 1409392645)) (node (lf 1098981675520925844) (lf 1144046257217454192) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 15101141145) (lf 17114816747)) (node (node (lf 1220629) (lf 878307491996762156) (lf 1220629) (lf 1220629)) (node (lf 139101174472885) (lf 9371846805035894243374) (lf 139101174472885) (lf 139101174472885)) (lf 8265145767599913156766) (lf 70927023611969)) (node (node (lf 990895282651873428) (lf 1035944475614822484) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1630279) (lf 8191048001141289992206) (lf 1630279) (lf 1630279)) (lf 7449976939) (lf 3293467)) (node (node (lf 6912548903) (lf 810742501396086828) (lf 6912548903) (lf 6912548903)) (node (lf 184725470298184) (lf 1605700) (lf 184725470298184) (lf 184725470298184)) (lf 70926084202605) (lf 3391829))) (node (node (node (lf 1105927) (lf 107214061928494) (lf 1105927) (lf 1105927)) (node (lf 4362543145) (lf 9150485867354883948574) (lf 4362543145) (lf 4362543145)) (lf 104576584825608357357961242) (lf 114852675792886373586534460)) (node (node (lf 7822230220957885309074) (lf 1035935128356700206) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4228341807) (lf 9298167921729048674362) (lf 4228341807) (lf 4228341807)) (lf 15101321437) (lf 141304358969569)) (node (node (lf 122608365592719) (lf 1117015865977405536) (lf 122608365592719) (lf 122608365592719)) (node (lf 13490512069) (lf 122055320911886) (lf 13490512069) (lf 13490512069)) (lf 68727060930605) (lf 3195179)) (node (node (lf 12416524453) (lf 1026916383021891630) (lf 12416524453) (lf 12416524453)) (node (lf 64327672045637) (lf 107764756545596) (lf 64327672045637) (lf 64327672045637)) (lf 2056437) (lf 3211615))) (node (node (node (lf 1384601) (lf 139651064234110) (lf 1384601) (lf 1384601)) (node (lf 9150449853405299277976) (lf 9150422822457658785832) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 1567305453124927572) (lf 9445872513900345000124)) (node (node (lf 1253401) (lf 878307492936286266) (lf 1253401) (lf 1253401)) (node (lf 9371810785588751483038) (lf 9372081032898448162936) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 59930162520133) (lf 9482770506747171700928)) (node (node (lf 319523) (lf 1144050657881211000) (lf 319523) (lf 319523)) (node (lf 1925327) (lf 8191345242015231868948) (lf 1925327) (lf 1925327)) (lf 139104127393965) (lf 3440955)) (node (node (lf 59927477723149) (lf 1144016570403504186) (lf 59927477723149) (lf 59927477723149)) (node (lf 134705007206597) (lf 130855172161606) (lf 134705007206597) (lf 134705007206597)) (lf 7852564533) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 3539325) (lf 1335429) (lf 1335429)) (node (lf 33538930286613) (lf 1080987066341130336) (lf 33538930286613) (lf 33538930286613)) (lf 16711950551) (lf 17249018041)) (node (node (lf 13892837519) (lf 878307491728326696) (lf 13892837519) (lf 13892837519)) (node (lf 68723839311917) (lf 8412724198492798189612) (lf 68723839311917) (lf 68723839311917)) (lf 69825364418639) (lf 1153061708313116862)) (node (node (lf 8043618172539877081226) (lf 963880284506996808) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1859779) (lf 108861046964236) (lf 1859779) (lf 1859779)) (lf 1099008066820014244) (lf 3211535)) (node (node (lf 125905424130181) (lf 774711505353801768) (lf 125905424130181) (lf 125905424130181)) (node (lf 7449862223) (lf 108862657576996) (lf 7449862223) (lf 7449862223)) (lf 110621361578709332299202606) (lf 3195211))) (node (node (node (lf 4630683653) (lf 1008913529116033048) (lf 4630683653) (lf 4630683653)) (node (lf 1564857) (lf 6862945487022662680606) (lf 1564857) (lf 1564857)) (lf 1008923978503880856) (lf 9372081034554964132026)) (node (node (lf 10182981059645284720644) (lf 1008913530458210348) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 103915996946589) (lf 9150593962542034059310) (lf 103915996946589) (lf 103915996946589)) (lf 9371950412022486253726) (lf 70926889525345)) (node (node (lf 1302559) (lf 1144030866671910996) (lf 1302559) (lf 1302559)) (node (lf 98530627489893313900199942) (lf 107761669537806) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 909419) (lf 3244321)) (node (node (lf 11342766215) (lf 954857689472204844) (lf 11342766215) (lf 11342766215)) (node (lf 6107619411) (lf 122059079008326) (lf 6107619411) (lf 6107619411)) (lf 1657395039200723052) (lf 3408215))) (node (node (node (lf 1237127) (lf 107215269888064) (lf 1237127) (lf 1237127)) (node (lf 8120639529) (lf 9150611968144450551838) (lf 8120639529) (lf 8120639529)) (lf 14832853147) (lf 139105067180253)) (node (node (lf 1237015) (lf 1144021519413788718) (lf 1237015) (lf 1237015)) (node (lf 8523341871) (lf 9371900862525073948744) (lf 8523341871) (lf 8523341871)) (lf 140752589668572) (lf 141304358772929)) (node (node (lf 999903581552459918) (lf 1080989267981631588) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 876623) (lf 140747018862606) (lf 876623) (lf 876623)) (lf 13429788193594314407980) (lf 3375413)) (node (node (lf 1342130966965354530) (lf 1144009973333737518) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 12544308438262509879316) (lf 129754989428796) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 2056403) (lf 3342691))) (node (node (node (lf 1155211) (lf 878300893987373086) (lf 1155211) (lf 1155211)) (node (lf 138001394393243) (lf 9298113868637915480104) (lf 138001394393243) (lf 138001394393243)) (lf 139103053766813) (lf 2089087)) (node (node (lf 1253527) (lf 1035935129162006586) (lf 1253527) (lf 1253527)) (node (lf 141300197744829) (lf 8117234002149041668108) (lf 141300197744829) (lf 141300197744829)) (lf 13134604257418382426180) (lf 9482761497348356702400)) (node (node (lf 1351717) (lf 864776900563173400) (lf 1351717) (lf 1351717)) (node (lf 1794187) (lf 130851816718356) (lf 1794187) (lf 1794187)) (lf 9298240007368015970476) (lf 3408193)) (node (node (lf 130304812884109) (lf 1144019868938387520) (lf 130304812884109) (lf 130304812884109)) (node (lf 1761367) (lf 130856648556636) (lf 1761367) (lf 1761367)) (lf 16712114389) (lf 3539315)))) (node (node (node (node (lf 1597575) (lf 3441023) (lf 1597575) (lf 1597575)) (node (lf 11363716797751741415444) (lf 1080989265364385892) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 16711868569) (lf 8389615723)) (node (node (lf 1204243) (lf 1008913530189774888) (lf 1204243) (lf 1204243)) (node (lf 106115557187741) (lf 9298276000423524368428) (lf 106115557187741) (lf 106115557187741)) (lf 105785658228184424664121374) (lf 70927023841393)) (node (node (lf 121506572230797) (lf 1080973874818842696) (lf 121506572230797) (lf 121506572230797)) (node (lf 11953868501719538221060) (lf 122055186694156) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1612349146650951718) (lf 3227925)) (node (node (lf 6641602578041397330052) (lf 954855490448949288) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 16040714439) (lf 129753378816036) (lf 16040714439) (lf 16040714439)) (lf 140203907735759) (lf 3342667))) (node (node (node (lf 1351813) (lf 1116999920173121560) (lf 1351813) (lf 1351813)) (node (lf 1564823) (lf 8412490003615593103390) (lf 1564823) (lf 1564823)) (lf 1117015867118911640) (lf 70926889492573)) (node (node (lf 117110136283283) (lf 1135014320024813612) (lf 117110136283283) (lf 117110136283283)) (node (lf 9298023808194401697964) (lf 9298276001523035996206) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 6510338141) (lf 70926621089857)) (node (node (lf 6375596055) (lf 1080981571400237142) (lf 6375596055) (lf 6375596055)) (node (lf 7896134315035445444742) (lf 129751902421006) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16040943843) (lf 3195173)) (node (node (lf 8486285992611741450374) (lf 1080958479038808108) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14295916691) (lf 130856648556636) (lf 14295916691) (lf 14295916691)) (lf 17181843694) (lf 3539287))) (node (node (node (lf 11208351879) (lf 117660831678550) (lf 11208351879) (lf 11208351879)) (node (lf 12416622745) (lf 8264916056523206393896) (lf 12416622745) (lf 12416622745)) (lf 14698569883) (lf 141304224719037)) (node (node (lf 10671562903) (lf 954870335466537012) (lf 10671562903) (lf 10671562903)) (node (lf 12953575583) (lf 9371981927318366765128) (lf 12953575583) (lf 12953575583)) (lf 106993846205060452603936802) (lf 141304224686305)) (node (node (lf 6510092319) (lf 1080990367493259366) (lf 6510092319) (lf 6510092319)) (node (lf 1486246157188972610) (lf 7305649324896429572116) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 139104396091621) (lf 3506485)) (node (node (lf 3020201997) (lf 864793393506025530) (lf 3020201997) (lf 3020201997)) (node (lf 14295916693) (lf 122058944790596) (lf 14295916693) (lf 14295916693)) (lf 8389599349) (lf 3408231))) (node (node (node (lf 17985282052) (lf 954870333990141982) (lf 17985282052) (lf 17985282052)) (node (lf 1126004373065261210) (lf 9298275998224501112872) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 139103053717661) (lf 14093889002893577273406)) (node (node (lf 1515673) (lf 1144021520219095098) (lf 1515673) (lf 1515673)) (node (lf 1153027620231151800) (lf 90169349013516) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 130307497681093) (lf 3293443)) (node (node (lf 55528894341157) (lf 756691609286148126) (lf 55528894341157) (lf 55528894341157)) (node (lf 15906480325) (lf 120956614574106) (lf 15906480325) (lf 15906480325)) (lf 69826572574827) (lf 3178821)) (node (node (lf 3154436111) (lf 1117002669220626504) (lf 3154436111) (lf 3154436111)) (node (lf 14967038163) (lf 8781713150650979549278) (lf 14967038163) (lf 14967038163)) (lf 16980549813) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p22939 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e423e6c8110fe51f06408880e8f3b20443ec478d8ff21e323b3c8090ecd1be640486f88f3720243e645cd8fee17323ccc7f50b99137e3eb84de889f1f04227435f8f360d7a3cbc79906bd1e563cb835e8ed31e741af47678f2a0d7a11ac76904691bee3b3823480271bec00946ff8dfe004a37cc6f9002530a61ca8c289a4f01041944cc58622331225ac0770969330e16b8cc294cb095c532411380f6044a087c07b021d045603d8114822f01ec08b434586260d1260cc0791831026603c809892f7094c4bd411180f604421e3c315078d022e03b808a864f0c441934c0b8bde302a1a1c31306850cfe189833e89d70c5c275432d86220cb2195c31106550ca61888328999b0c446664c8b8db2322a60bc311182d34661cf837a8fd7115468c47d18fa21faa692c6790b291bf6020837d06220f941a9832680b300cc0f684f50df9015e02b80590485348e1a48033075e34863d18c2f8e1601fa3b2c64508e106a611a85cd185e1d920d0c1a9002e068268fc5fb0ce5347612d82650195346e0a382429a33114c2ed47c98f92156268bc7fb0c151dae11a877d0ed51cae405872a9a2b00940684d13903e1f163ff860a8e6b05a439a87c48e17202c3854d11862a0dea687c3c9087d290603d8a408fd3241c48986a7121d1f1e3e387e90f0920065ba83d117c11d36400874c9a1b1a2410485a89a0f0b7c68381589a170b9413f4d098baa150429485aa9a0f08ec17d4d058bb633b418b837a82c71ce40b14d038776176a651c4cf19451fce3f985cc9a03010c08c80a501a533fe2378cfd99ba1e8a67dc23f05f533e613382fa816b02d438fc7f90e3d1ca6394880190121dfa3dcc8010f7133de0da820c99eb058c39488090e6533ce136824299b71a1c66d4cf182d21eac39dc7730e7533be1bd8ced8a8214fc2ed4cd780f2335a675c25b05f52fae1c6838b17d533a6013837a99cf1a1c2d44ce58c5a09f2671c3170bb5338613282fa99bf03e412147138ee61c4a39cc7e90e71337640587c499b7134c2594cd988a21a1c26884b299af015404c4a41814a1174088433d94760cf45204cd5839e01d2669c0cd055a0342653cccb0142329a396c7e90e59197e02080748cab195432f85da99a3016c1a78340984330840404ccf87da03323e4c7e70f9130866108556994300cc6504ccd80960df41f88326999700bc03f4cc9835e06423f3c7d10fcd12d61c0808a896312d41b684b0998f167c2cc837a98a70b9c629427b854208bc116827b0092062c052802a998b01041a9832a9987187434f85870cf933060608cbf84be08ba3cfc79f06bd32f63c087a2997700cc0408cb9875a32de38987730f5531ee172827a903331ec40c47e390161f8a65ac2e10daa0c0a659c419096d32c611d823702a1206e40d8818995f04e459d4cad889205140824cab847e0c0a654c78901011e064058780994f0414652cc250e113286650807e99470fa42414ca1863e1e2638987730f111c663c687f90e31327e3e688090f411dee3bd877d102d1d6e400875a993b02c410e476d90361db264dc2e9041532665dc8349175d325e0dc8528992b03741da83fa9927055c10e4c9183a208f41814c658bca3192647c5670b8132361ed85da8fe3098c3f84c65849a3192645c26b18a13226039843e990f09ac30c4c8585c20bf2641c5e3183a1ed6307876198f61ed2382c7050ec11ebe40887ae98e331c40794c81855a0c0263fc2af04b631f62ff822e98f7206c3fd4c6f84ae31ba63ccc6b03911d263f7874898ef1fec3074c758ace19c23bcc7790fff20043ff4c738bf619ba638c703100931be0e48c6d8c1e31ae3a487ef100531a612d822e98cf095c2f2817918cb183c10d81578eb21ff20a9c153047e055a39ac80b0e69318e2ff866e98c31c143bd4c5f89c214323ddc7bb0fc31fbc3f04c5d8bea315c11c861898b717e413086188fe30b8418147078e0e1fc42e64c59988a1c8a62bc4e10a511d66408875898ab08ec11b807b00f20542629c6330d291d8e383876304691d1e40087468fbb206c3ee4c2b846a30ac3914c518be618623f6c7ef0fd91c9e30182308e071c0c3934c4f8c66176a626c0fb00e92e7e0ef81e116152bfe5cf81e715fd312e03c8c4980ee0272623c17b0385311640d87b48423189c349420f841e08f4108472182e206fa33ac7e90e4119c633a85cf0ce12996129824d14c9145e2fe86728a2306ec2738526860b14442e8851686030c1411b830098871804286440388060cfa3f2c7e50f071fe43c14c17808e305a1a0c31306811d563f787548dfb020438686fd0f060c82620c25b05fd30fe3878c3d8fd21f1a61dc30909ea0c823a9c30909ea00e419047018e021d4a61cc53906f530de01c83090642060c3c387418fa21d023a7c80b0e9d308e611874e986b11741bd4c3384ca0c0a618c3f90b9a1edc617c8110fe51e2e404878a985b08d43ab8c2b90361d8a614c0530121309e384871590121c52612c8090e51308e405871698431f9c3e88710983f11ac2f4864a983b0ed41fc4c1b8372090a60cc3a70131065e0c481970055305e1c08328982b168c609c1bd0a5530460dc8526981f136427c4c0d810a04d20fdc08503f5302e123817f0526086a604c2c705922aaa603c247050e0bd20c8c4d90a3506160c28191005525ee123825112f5) (q (ReplayFast.packedGroup 6 0x31b40e14e5f810a07e272ec3b507ad396616f8e58997332e403f4d19862634620d4c4d90351396e03083a1067d396613282fe9caf0c6c5f04ce999d2045272ac157043d394e01281a49ca301041964e4f872a384a726c38f0759300e333865d1805392e2f1860c9c931294723c2ed0d2d2cd659a8b4509ea2d4a4d9c3850252022a026c503009a0cb24d7c9b1135e0a1c4d94e4583ce078c5eb43f989220fe271ec0c71c79390e1c780908ccb199424247ef984a1c541cc87ee9c8316e46f2478980661e2271fc0e5005538f630282309c770e3c0494e39997a0eba71bc9bf1376152c4e14e3586ea0d942dc85709c6717946d64ca9806632a418f4e3187120eba717c049019538b6297838d0ecd38ae2a387669c530ecc2aa834709da0caa250c13707ee1282713c137095d041622381049c4b332c711cc3f08dd388670683491c3f1e8c3c08d409b43130c224813b1b421c2270ec44708e1386e2038c1a9c33110c1c587949c2b38543d14e1788220cfa245c0530671121624283650915385638581e70101384e02983369a57111c6954e118e621f2a3e3c31f0f8e11ba707ccb7076138361a48dcc9c1714c40eb4e09997a0c7a703c03300fd38161a88075083e0cfa701c1af038d380662d819e8af7178430545738ae60d9c2bd4d7f836a0742315c45d022518a6314862b06f5012e025834d1afd37fe04a81589bfb0b5c33e4dfb86920eb26fcc5e50c1d37de31282729beb0b6c13f4df3855a0bfa6f8c61d0cf937be2f48251052a3272108c6c705d616841084ded8b361a5a6f5c2bb198137a62f186a90ef1342e0858d0a9bcf0e3c1d78dd10121379629c85769bc711441d1837a9bc300c40f680809bab34846e64dc989aa37220eac4411ba905be0b781b103a9368e6038cc88ebb1d243ae47f99b461fe23a2c1c30e8a13e23cec45709051d163ce87449bbf0dd424147798c1a1de417a4ddd808604940454ddb87b60f9c6ac4dd988ba375e08c87f89bab18e42434d31874634c26e9c44708dd34fe385853d83ce020a1f7c1df02d634fa1f0c53d0a760fbc1f085da9ba31c743d54dcf8ece1e82009c0a10025373626483ac9b971a1c2584dc98cc212020c0c16b03011e363c687a49b8f33f42394cef996e020266ac0f919a930ee1898cee8e9b00e43a68c3a9b8b006c03a4dc388ba05626e0c19b019d1e7e38e879e9b67180c6d94dbf9aa612726dec62d04fd36ee27085da9b73116c22c8d9a9b6f014c1ca808e9b6b101c19f4ca388a204946514db3833608b26d8c5310f2936be24e83f7067d33be1cf8cee99cb045467281108807016c1898351080536b6126860c9b57080c6144241848208326d4c3c9063d369e0508d889b4b18cc17386929b470b9408a4d41806e35026d0c79b0939367e3e086489aeb050425f8d749b3b118422f8d9b89fe14142ed4d999a7235bc6cbc71d0f9536565f58c23185134a61a6832680270c2c0298139002634a26c7c4cf090134ee020831106fe349c19384ff1a7a363c69d40f781fe03dc1214d938bf6143a6c8c3970ecd081e1038209048505360a6814f048534e625f8d389b1f11841bd4d8d814a04526c5c18d0055362609d84490209361e26a848080bf082466b405d80ba017c1214d85809a0d94230845f0a060cb268dc1491a35360e6ac837a87f30ed41fc83d70f5e1eda6c0c04b1aff0dfc1f683269afb140c6934d2d888e04e469681049af700740d24d798ec61d0c0e440fd81fa35ca6bbcc230125358e1898d629aeb35bc0b287390e35313601e8c4c9ae703d41214d7180ca090a6b7c3990282023a6b6c3e901f60332613c08f184e01fa6b5c539186b01ec61a4d6989120454672c2e519c9359e284837c8f131e2403f44bd897a11b237fc7010dfd35961c381f5008a022a6b1c5391a3119d633a870e9ac30fdc1e4843a9abf01ec05280cb1abb061c0154d5b8196181406647898f120c826acc53d0a76176a6abc19f0346141c1174d55867207f428c85a697d714dc0b58bea9aa71e543e74d5186220dfc1bd4ccf8096333a6a1c37f1a851c6601281a281ab0ce438c8c28819f035400a80ce9a9f117c2ed4d118cce195c3f58d110bb535361718ce49a970f446504d498706351e330857080131c4438487010e2a00226a2c37f069e350e2848d269a830f4418f4d3f8df21c240404799809a1424196472d89f21f5c3cc435f8e5a0d7a69ec53d0a7634ee1ee83eb0bb534e6221846e9a6f1c4c03f4d35880e03b2699c04107da32b2698c687095934be07180e7005534b6396871b011d34ae05081049a531c5c0474d0d82d6075261ac3a31869336619386010a1d32b61a98326980f1f343ef4beb84060752408c1710055203e1ae84708a07140c28585da901717d4270850e901330942238109001e1d9a3fcc0a502210df61be804b07e20cb23fbc39f067d1fd61d0806101311fce31982e704f91fbe0a28cad0fb7001c0474009812200240ea4059861201623ecc3a71a19100e1ce8402863f0c2418f432386120c8a18ec30906390c86184832086770c2c19d433586160cd219cc30b06710cde18583368fab0b1c603477d87122faa3b9c3a319b11d2e3be874a8e631dcc398471d8ee61c723cac80b0f29004e40580128e7f202c39f47bd8faa1ef23d8c7d50f611e4e3ea87928faf1fbc3ed47918fde) (ReplayFast.packedGroup 6 0x3dae2648bba9ed3026c5844337807a03d405180cc8003000419b4f67839e073412147df81be090a19ac2231c5d05be1fb87cd066a1f7c0b74d0d8a6207846864f658b622f227b1c5b517953d861d0805506a20d04291833f080e00fc02f8075039e306c68d8f5c9ebf12a43784f55807e073c7aa414f829e3d7610487f49d470bac16e86f09ad3340408c838508ae37747518d689d3b0e1474e4f5b9dde1f0c7134f59888e3a5c7abce2d0f4103fe267838508a204a4241405f81fe03dc68d805e9eab088c0cf4f538276112424e4f51814a04640664f4f87a234e27a6c457022536fe22184bf1b7d3d1e26a8f469e970b7c17d4f499e8e19743f54f47890e12141f387ea9e8b0bcc0b34d8b833a362a38cc0150e313d0e1b283750aed39c61c185731ce215e2394cd410e5234aa7a0ccef075d3cfe25284a908713cf61c1857106ea120278dc3611e353cee78b8eea9e730e2c2248766820f112409d81069e6f0e345bb40e381c6037c7174bf3898613345f94f3586920eba799c3491c6139ee052811b009208940694d4f88c2353a65ec4c31cf50ece65e83b29e630d941ba85789e5f1e8c73e4e0f9c1e01fa796c0190052067a795c3a50131088611081a09e530d841b78578845b180c1164f278b9e17542894f2581d2090a753c25b1d4d34961cb8d249e4717ec2894ed5844a06822c6c3570b190fbe01883ee80270e540094de984a637a26afc0491abd36b62f28dac9d9f179c76a439b84060e6a706c3891c19381602d8e0482af09340ab4ec98bce3b3a084c6b11d91004600881089e4317843074f1f83de020a6f9c25b1be537fe1358d7e9a970ba46ff44df8612352a187c30f09bd3a0e01e8e829d8709347614e85807e3a1275cc2cd1d71122e1ca848a9d630b4c7584e778bca39da6fcc24d1bf137de1698df699470e146514ddd870a377274fc3851d3d3a861568ea09d830abc7604e6b808e39aa731c3811cc538f612f8e3c9bd717fc6f54f1d8bea321a78dc36f0aed075e29b81d69e330ebc78bccbd06413c56101814107353c4e12d83029e23110c24e4f0f8b0e127a2c6c443097616042c68e7d193e127a786c6030a193c2e01e831300f6029400e802a982313846084f0986a23132743c0491d0d3c1e26383b099430c246504f05899211ba25ac04709693c0e1a78d269c3f387c6e64121870619ac09081551b1f11446c7412188ae04842444f01897e110c7124eff81ee01d26b6c0fb1ad93ab67568e968edf1ffc3b74efd86921d4a77dc0bb005511d623a837a9dd70e2c7754ef9888611c277bc37b19c70c546714d69870a049405284571ad2375a77ac1f50af13bce1aa83ac9de30e342d883ae9ddf0c2c22183910ecd3bb62528694809f0e64027479986fe1e62694c0411a511e761c2879c9dd7130c1d6435982820e6425f844306b13ba61c78dcc9b23010c0454d4d88863642153c2a71a9936b606d8dad0ec20ff20abcec302ae38ca773c387011536be25d8e2d0f8636ba772c0a5021d2046189806510213b8e289837f0a1d3b8620284ae864b0c94286838307e93b7e310864a9dbb179c310854b0c913b362f38ecc9db712446b84ed98c0a031c65f4ed7836216140c84ed5852e15443244ed38bc23b4612b860c9d9f0a640bf821a9d9b154431082910c913b2e12c8e4a9d530b4c75447c58f8a204a3bcc24f0bca1afc3bc4ec98bbe1832763c1ad03853b162f5821c9d87179410d4ec184b63afe2ff822c9d7b03040954ebb85d61a5a75cc6a31d6f187433f4eb585c616a2759c81b0cf935de3e087fc87370e6c6bb8bea825b08940964eb18c4a19fa757c25d0c0606541184ead996e020a755c4ed0f113aa631284930cfd3a9e16f82fe84c309841174ea584c217e41164d55872a3552751c2b909113a8630280c918d1321613386d119090d661ac849c8e3b1c743e94dc585620c026b6c03d1b8a35b274fc1291d253a7608f808a9d37101c29182429d2701147494e998bb633b418b8de29d2f13241d84e9586e616aa749c1f101153a4626689f099ab097c1154597807e33522c8c0610f52165c3e8835d0b2120261388537101133f667e84709d1f0dcc0154dcf9b9e0eaa028c051027a023a746c5f91981007600e851106811cbe02d834086b7138429243598fa61c74047410986b2003c1ad810904e21cbc745c70103ad042613881089d1309741154e87844a067a742c1cd02e2067a741c0a301ea034261fcc3f01053a0628385010bb539fe7078cca8b2f0e843d487a10fa21e6c24f849b026e0fdc04c834503fa14642cb4e7d897639ee1c583b09cf301041954e77849a087a168c2d10ed514760d784d90a3939d61d380610a420d02709c38d0b620ec2674c07b08c209dc674472d872a384a29ac52f0a6a1cb26aac0530e2a1e2c6aa80909ce7068c0d08173044e176a656c03b070232b2713c4bf1b5f110c3b2404f88861e6c38a84bf1ade05040278dae9c271e2c38a80531c26023c1fb8e2682df05bc0c84e7187060dd42ae84889cdf30b46f74d3788e234dc3e54ca5994a01fa736c6630ae5388e71180829b930e0c6e44d7181ba30721ecc46b0bd20f6233dc61d0cf5018e0318d709cd70e041934e69805e01fc65b8e308f3b047c3ce4e67900e183a732c34917d9398e023832c802f009400b80d09a2b012468a81a69cc3))) (q (ReplayFast.packedGroup 6 0xd0a6b7ceeb1ba235ba7f7cd6f1fdb374465e4feb80820d3c02d80749f5f0a3c7d74f9f86223e7a0b9c50102e53f2e1338fca8ff302943fc4fd1870e3f425aec03316b9042612b81089a97037c6a54591872e16427f4c45d0296336a7c6c7150f163e326ebc1371bad03560298687074616a42d281fd0a320352714c3990e2a1d9c0058d6e87270c2c1c94e239c461c4438583c90fce1e8c714408186920202677c033069233ba082c7a3020a1e82275c139131505ce0b9852109d511a63d184691c253f9e2af8d929fcb16941074f579eae068a7f1c5a105d61a4a7f0c2e904253f7e1748f249bd30b346f447938f2620127eec31b17b936660298d989fb71c2438a8d6e9e030f247804fd9881610e2287c4ed1cc50f961f28ddb0a0a13fc3f58dc889c7010469383270c02138c2874fd7874616ac2d386870b813f560fb89b29a7700ec4d941058e561c540824d3180f634ea1ffc4d108a234c434383ff0cba3df27e9c45908b60dd41d186870b7239042ba85a50cb636ea7e8c1f71f9f198c7204f2b823a3a4a273c0551e5506ee0dd84e70a513f3609c8db6901f020c388870f0fce30f42acc80f0ab1399e06c82d11ccd3f2e37386189ee71ad47b94da384361d740e349df89b2368a4d7cf1b0b5114ee4d7853b13b20a244ed453b85260a344ef44eb8a7613aa70bc4271c2d3f262da8bda9af700fc6bd80749f8f0e0c3308e4099b70e8c66d40e5878603940564fc580c20e841a04fc387d2033a673c3a319cd3f0629c83831bc51a6634c86ec9f7f015460c410d821a04c23e3c4c9006e387c1e883550f8d3ef61c48e209f77308c686497792ee05744f846ff8dfe382a7dcc3ed1cd53e860b580351f413ede66e838f0992111c74b87950a8e11c27dac7a11c253ece1c18d62997300bc65c4fb193ea0a3c4ef4faf8bd63b7a7d6c1f71dcd3c2e0f78f0a9f57180c2ed4f1182ca3c443cd8732889f1dac227435f86da1222083c44906be041a79ec3c91cd533d612f8cf49bb7135433083831e7a376c2b84fa989da3cf21f7c0a107dd16be3ff857a861f13342d983b083af077413881d682db05b418741d98c7e16ba006c00d03b13ce612b81c2994b191423947318e62369a3e9c44902760e5c652807f001e1c24385879b1e721e8c24f857f19791cc67a987310fa53e9e26683b09ca313b47284fa5915605f445c4fa3806a086405941d782d6075a7d0c21903052d76018802f16b938ae71587529f3f0c5c1b183730aee3c8c2ba4cb7996e38325f9c4c917e53e764f88a1b0d4628727cdc3e3014e03326e1cdc302291f6e15b80d0820b04e43ed8104824f0fa40934e7186420c7c27683c91ce137ee1c48dfa9f333aac2b94535879614d27cbc05b06a201d4643843e888b11143b34f87899a32ea5a8c38d16a1020601980810e1a1e0c190870b0f461c243c5871519523be47c38e4c9f2b1c543c58f879f0e3e321d9c3b306413e4e33583830af13e463358e709f1f05046db4f0980b63c227c6c48b1c9e36dc61481b103221eec76d4f8b85c216a27c4c2e5022132de65b8e069f0f30a42c2848a9f0b206c33f4f7984e2382c00681029eef118c1bd4f0b8c823c2a730c2571cc13d8627a87e49e83180c65f434380b60d0a2d7c52f0b5e154a785c5af1ef13be61c78f409d370e7c37b86f30c2e1a24031833f1d360d02004c0090101382670483ae991b0f9c6464e2b8b620e3471c4dcb897e3be2332c1cf1835049e0938664994b32946c44d0f89a6372a617c40b086905be22b811680bf3da40b7805f068e3e145e38c2f1a1e1c2c3d18f651979343e1d0805507160cfc1fb8309179214bc2618ccb1eee2d9c7858b82985f100c5e0405f82de0d1c7b48bc71f0a079c2018bc107160e9c02a83410a460cfc1fb80330612130c04087090e1a1c3c385879b0f0630f43d18f53197a2e0c2d68f631c563d8402f8c2f177a3db426a8d0f06453e160b78349177138ae2218e2b08e138c62fd85149c2b206433e4d3f81f60fa421f4cef99de38c2617c401080e0e84030841b0c2e184c1a08ced0a461f64121477384b6090a0b7cf69006605bc2018773185e3d947b4816f0066100c3b98c2f08961e8c1d78eeb071a2f12617c3a106a2015419f83f708060c246178f6117062f04298838b09863dda617c05900663db479d8b9a97ff34fc3d1477397863484775444d87162ffa225c033185d05be7b48bc702de2ee41c48f651a4505be5dc838902de112c5c18f63089a079c65d444d898613245e08bbd02961dca225c0331c2a38c20b7c033071215f4184807f0f12348c388870909e613bc2a685451ec61c043c58cbb1e721d9c25c8bc108821134225816f1a6138461c48d2288df11bc7088d2a88df111c1e8846e9f07063c06745358a6614d2713c36d06c23b646f5848099eb3b6411785ff09091f9619087e50ab11cd625f87351c4d30c609d8cf51b4d0e4e29783930ecd0f3e1e783cb18613e0637583009eff0b8434b4e999c721d4a32ec6530cba3a627bec48108221bb23dfc2d10f7d3dee6518bfc980f197424043b7876e301a7bcc52f0aad363608c8d8c98ef1f84401474d8fba31da19ac74d1a1903e607c83349eef11246a98f529eaf0adc0d243ab9eae0eaa120c23f04813dd616f82b105f53dce14a81569ee331ac3064f6f98d6071a7b6c4f51739) (q (ReplayFast.packedGroup 6 0x45c4dc860b10061e4419e873509262a724dcca4309262a8239ac32f067a124c54a89e315250cf61978a3b067a0d2a08bc9b913f6045c3058e6110061ff43c887c1146e124c39a8ecd149528de55789e31565045e4ff849315c62bbc08b8ae693ff293c52c811714a527ee27b857b1472124c54044f790061ff43eb87910f8227ec2a88ecd09ee299c18d8a6893f729c453b89e386360d2a4dcc9b90c161ff43e089e31cc229f45368a750c420a4460f49e39492124c55e49b994ae124c5764993932626e45748a791cc22ad24dcc9b9156e074c56649b98c16200c3fe87490f8226e44f18a7b14d60a4476f49e384ae311a4dccaa71d9a2ae24c9ca8514be2a6454b81ad04ae3dbc7694735949a29147308a3680d7016c0358c2e808b013476c83010e6a011436e900e8e6b1b847c08484808b013480f801b01760e14180869b008a37744c98ed920420b14804900109aa12144f18a1d09fa189439a4993809a01dc76c825f097233d424290111bba3afc0c5806701891e4e12b8e4a8e6b28744e68a051432285c4d085e30b0e3854768404d9f92013418045278d661a84519404d81f601321b6ca1b1326124c51a408993c626e450d404d8036013480f900100e2335405d869b008a097c11786030bf217746b281771db24094044806f021e266c4cc81d3132d043e08789ff1416288451889c1022f0c6c2a88bb0821f182c12b88030ffa1d243e081c7035a273c4e389d51d9a26b2022c25f045e17e42ee8cd5008a05dc03b806f0116062c033901b109e21ac4238087835a182c12b8f6e809b0304097401ba0420b7c8008ed900360d9c1ba8113022e37ac66080c10602180c66a8d8700de303438c401ba0420b7c80f9001009a0d841b28113022e006c04c80870139013681082df20023b64178804d1bd63304060860319aa149c037810f01de303438c8579022e11741b6433d947a28fc18d833c8a4f01346608603060237ac17880ef0dd61354269857106db2ea45e38bbd0e6a2f02087c457090101366d78f8100e2097c800902105be3b9411786030bf23b6408780ab0226118466a804d08ae31fc315900906da2624205832f00de0c0434d87931c3e28645028a1513f6149c4d04e1f8926261c4c2898d132611ac7ee47939466283c5018a251356149e18d8ed30f260d2a1b6c0712002408416f811306da043c00d825f1dca08bc30185d11db202ac2308cd5009a115c63f862b1c3e06dc7fe83011c6a149a7fec2f101de3ff2814c60b10323ac27fecbd520522dcc5f88ffd17f5387e12f822f0bf23b6421a4dafa03e400481082df02260db4087801b0132097c772822f0c0617e476c80ab08c233540268457088231fc31590090b5215c417880ef06021bb42178419067e40a470f8daf1751387e5fa8be5169a2fc40298f651fdd36be3be8daf16ea399470f4daf86123ff45bb8daf16e540a65e78bdf17ba1cd45f05027870e15c21afc36106bd40967318db30969408e1b083650965408612f82faa03f097c80ec2dd05f5406e062802b007e335280cc2df02a9401e0f28b8c8177097c05d900693730a444dc50178d4e28d280ac69d1439404e0b881a2a0230d8c1b884829f9303ec63f4e61835a3982636c5e318d935c64db89e1052228324fec4991ae126764ce89fd02f626d2288cfc917ad0d0e1a1833f073e1442807c6e9090931ae07d822e940331ac14889eb138e28044cd4c6b932e26b44e08a01835a31aa4fcc9f9140211ac4fd500d9022149a0b7c2df02dd0f1e1e386370bb5402e188855f0a19402617087729b870b740de877282df370c0a8412b826a05bc0955007845e174c056500593c627ac35389ee9b87370c08750039446279414889ba9e7311ac5fb4c6b9e72177c635860aa003097c16d82fa9fff15dc2864a1185b609f24c4c9891ffe284424c8a1c9fff124c2488a129313262c4c4848f13292ece2d88bb29ffb19141e88a0c9df726e44e1846b136d06de20e8341081503160628efa836706dc0d94fe1836a02547f04f3d868e3cf2771cee3064d3c3e2d0820c8f9f15041bd47cb8282110c1c784c90e2e1e8c3e780931e1e3a5a0b2cf4f0f961cec0b24fb78b3a1fd2327c38f027234b4047800f0e2e1c543d08fb6875b0e3c3bf87830e2a1e2c3d28db71c9e12441d644fd831e193a27bc4fd09ee05dc2e3822b050a19220d9c1b300553a2e2988e8a9ff70f447124c3980f20e9c61c4dc78992371c6e6468b8d160ba42594ddf86ce377a7bcc47d056a19c26cfcd9f0ff93dde395874f1ef12b561388b86958f2b1c1438ad48bb317642ea84628ab333743f185589ec300e47b044e9805205d42ec85d509d23dda7fcc0df094a05527fbc14102722e2a7fac7ed104136460be8b9c9b07048c6c84d23862236e46c14c19871e0414774465799421e24691870b1832195a77bcdb71ba237ea32bc7a31bf5157632b855d0cce3bda7f9c539074635427dac37f1a511f4e26180330fa538b67168fb49ad30fa46b44ff180a635ba7efc1f7010a3a940674f9586ea355260ccf950e1108261048c189dbb0efc1de81149b230e1c0fb8d909a5704dc695477b8d720a2c17a877b1db93dce0be8f72988f06b4623464f84ba3afa326c1b51fbd170e32685c30c9d324e0c78ea486df0db41b78636973f17946498e3295ff2e7c57f4eeb9822) (ReplayFast.packedGroup 6 0x1b4662806f067a01a400d82ab055a16bc2e5830305be0b8433a816581160d841b281652045172e15582ad055e0bdc269877320263bec5ee8f6d137516be19e806900360aac156829b055e16bc2e542318bf208c43b945af80360bdc0368cc5067a01a415582ad05360abc07786750116026c1b28159022638dc3758efb0b5d19d658d8afb16220f444db45cb80da097c077830305be172c089836501162c222e5c5af09ae3bea2d7c2f117e22e246188b70821f35dc76f40bb8b5e02ec2a88a1b146228d44d486a702f6043a2d7c9a31442288c4e785df0af706b4637433d80e201a400d82ab055a0abc17880ef067a33144da89bb138626dc041831b0e1e2f7439c846b02d113ee4da89bb1cae26da20ec05f01390cf603e816300360cf41128afe867b10740b180ef042a33140f38b75005e200419e44f7805e0cf220ec06902c6079c5fa413f941a2784505813f1d9a35dc2bd4231a02608c21edc17b17390f5602f8bb086f30de4747437786ee0dc4015435f85be0c0a034c01b055601a421282af055a0d7c12f84d506060b7c16e806d13660dd2034c01b055a0abc2428e3d055600fc03481f9839a404a034c01b055a0abc2428e3d007e031c15583db03f20ddc1b8845708aa02b40348e7283f3006c15682af090a031c1ed90091c7a0aac14d848706ce18dc0fc83d5022907e601f801b055602b4739836306d201a601f80691ab9058e00d82ab055a0abc79881631f220e0c212848682c7006c15682ab083a058c0fc441d80763b9a0b1c01b055e0a6c15682ab02c63cc408983d985be1dca1eac06f0e3107e600d82af0556058c80481f904be3ca479883d506ea0b743b943d585be3c94256815486eb0274033809883f3006c15782ab0ae61bac0b190091e623ca40fc82df02c907e600d82af055615cc12f81f8865b039405683bf0869059665984d682c701bc00d82ab00da404c71e801b055e0aac2b9825f047a0c0c156806d1dce0274037901300e2015c37385b903f23cc414d82f101de3e4419680fb086a0dd40728113026e052c0b28b5d00fe058c387416596362c4457d8b1f097e05921bac32d20260dd41b68f29005600745ce8c9913390dd61b483790af10db61b183730af10cb61bf832c867b332c33a80b6858b0efc1fa422d822603920fcc6eb0605006e12f801b047a0bea0e2c49305b23ada08bc865189600aa044c85910b600aa043c36b1d2901ae50285e31431006e7e4801a808b161c6fe401b8036011475e902105be40248008ed904be01ac6d98087038a02244f2898d144a281c5108a150926013408b4089838a021c00d80451d7a408416f900920023b6405d8089200a08b42939015143104fe50286b31415022676c801b008a3af40e28089017717842f68a0a81133b64800900920420b1416f801b008a3af40358087203e097c6d98089038a0cf41ba8ed9027e0db405d83d5132102ee76c81f9017628320fcc3d513d628c43108ea908d607e440e43d58c16045c3fd89ed10363ada1b6ca33141e27bc51a860b08d618843fe81f98f82191c2a181f8827f0db44c4841d09ee06b41ea84931466182c12b87fb027e1d8a1eaced9130e26444c2846b0c160c6c40187fd0fae1ebc1ec83d5015e172c66a817709f513de4d5849312fd0cf612f8a05143617b419e8375831e074205dca0b0176267a19ec98b1432268405d8a1c845b28d41b68a1b022e28c20e2c25f0bf231aa044c9c91302271c4eb89d5139e27342f684930d423adc08b881f13a61ee476d841f1395021e12f806b1b66006c0228ebd20420b7c162901f2012400476c8f8106021a6c3748087011227244c089d713a6273c2f6806f13323b443fd881b1d6e126420c89ca8113097c76c82c51b66021c0448a25140e287c5108cc3009a344a044c25f058a36cc04385e7011228ac4c78a2f017601bc4d340bb835a095c76887fb10361d8c09f8eb68113097c1628db3010e179c162822d1466265403789ab035a095c76887fb0ec6037420c8a12810f27b451a89d5144628b451886250b0e02ec33e406b8036011475e901f2012400404384ed175201ac0448f81060215cc34d81c5067a15447228b0a867b27144df822d8b0e330c2a58ff50b6d022676c8d7100d6121404481c508d62c145bf81e304e226c20e2c9ed03a6270a08bc6a7205102ee2d7881e810f2ea400d80451d7a4004801825f045a065400d80451d7a408416f90090602021c374841f096226245e04087860205dc76c90010036011475e8d71203e01340358087146239844d440878d362802035c9c713aa0a444d6404d8bc617a45184045803602ec81082df058a407c80490011db2097c03b804d08ca0e140228deb1982030418085d30bba17e43018cd50dfa1a6c0bb84d51b1e361c0378e2706e20dd404d8ef500d6406c0c58071086a102c0db832f0a32045c5ea8993038a0cf427b8735010e2a6a39ad0071cc232bc52b44f795762aa41488a86838b13dc39a81c5157e2aac1488a88838b07144108791200e32bc4ff47919516290c7548aa0838b06b43a481c489ef182c3fd880310361d243c889b906960c6c4f189fb09ee29724fdc2571d8d278e51b8eb7156126e630588030e9226e412b81c7035a2a0c5528291155926e627b8a5a8e6b298c537829114fd0cf653e8a6d0522298208bc32f1326)))) (q (q (ReplayFast.packedGroup 6 0x1dbc307401b8d661842000c13f013e01a400d82ad05360abc11681f900ce015c625800080af0654112869b0c060a14013837106f20cf442e886b10da2154423804d0f2611ac087400183f201a40c6819d00ce00ac038801b045a0bdc12f82af05360ab4034809f027e00040fc8225031a0654301832d015601ac2ea850100ae027404a82070c5616ec34c406b865a02ac04e85db08c2044c04a8097029601ac65a86370ab633b42dd406b8dda18bc674832500d6130c5e0406b80d628644d0857b139902ce18883170a250006034860300360aac156825f00ee00ec045806706c6000439380c5016d000600d82ab055a00ec045836300ce26cc25a807700d2180c1128d8b058a006c11282ab055a00ec045829b00ce01a403b83631b160d9403889b3013612d411682f7027e027c27682af086a0fdc072811302b2100c25486ed0b5a02cc5da8bab06920e2479a87a30f421e043c580010641015e3018dbb00ad08c601b83b2845b097c00d81f9044a08b4034819d031a04fc30182ad055e019c118837706f2312c6c54379862a0c441b1848707e90cf643188611b1508c614d82250c060ab41df80ad06060b7c7a6811307ea1184281422d84be006c0fc822500d2067409f809f05560ab414d823100ee022c038806706c60d9418184351b160b7c116423184be006c0fc813f013e01a415582ad0536058c038843506060b7c19e8230864706740c6860306450cf6429884d03a62122191cd8b06f20ddc0b7423180ce02741ba87f509ce0dac20583c31b1507e6034825f01f61c9a02bc77300ae06fa0b7c63719c504fe037813e818b1394062416586220d8c2bb8514827f059412f813f02c5059600d82ad02de266400d82ad013e274c15789d50bbe04fc63782af055a27540d5900902ca275a0b7c16f027e027c00d82ad05360abc12f830305c22f2c0fc81d313d507e60fc81d313d907e634e81d313dd05be09f809f00360aac15682af04be270c4e0830305c227140b2c69d1795058e16e83028287042412b8c78827f006c14282ad0d360bdc37582af05360aac04f84250dae058c09f8a2b137e28bc516862102861fec0b2414385a61db440d81d31bee3ac433e89d1020212342be9019041a263c0d581b50286269c12b8762827f006c14282af05360ab4155809f084a1a6c37586d702c604fc4e089c3138a177c31082d302de1fec40d867d1986160c4d68dc3137905be30589c0827f04fc00d8285055e0a6c15682ab013e109434d86eb0dae058c0b78a31141a28d40268d170c4a0b4c40d81d30cfa27542c18dc3145105be310854f0c9201342ef8a0a827f006c14282af05360ab4155809f084a1a6c37586d702c6204c40a87ff0fda04fc0b782310212074c4e98dc303f108c600d869b084a027c15682af14621e4c50641f98212153c5138a330b0616da0b7c9c10212270a09fc80d1036097c00d8285055e0a6c15682ab013e109434d82f70dd61b5c0b1816f027e27144cb82d31be2306c2c189bc82df26a451a8c1b05a6189433e8583145104fe406881b00360a14157829b055a0aac04f84250d361bac36b816302de26ac09f82d31be2370c2c189a482df203440d825f00360a14157829b055a0aac04f84250d360bdc37586d702c6306c0b78a2714660b4c2c18df082df204c3ff81658bbe182a0b1c9b113d227b44f789e113d6153c30e804d0f8a192209fc1d3133102ee7718512816f360c25a8514813f03ec034801b05560ab4157825f0e4e3abc0ce842b0862107c2428067018e027c6b284b50116026c1b0836506ce3814256813f06060b7c05b80ba827f180c7e582f70ee6317c7f28720816f10ac2188433016732644fc409f84be006c0348727086610ac218806718960ab4157848505560a6c04f8bbd1612180c7e58efb13f202cc5b38baf1996350c05b870f178e2e0c61e854f07523872063c2e10da20c0a059ca09142e11ac516409f8612006c034825f0e4e3abc219842b0862107c03382ad055e12140ce818d0c063f2c27682ab05360bc40778215013a107472d85011e363d0c62d82f70da21dcc25680c7012a081c3be8989027e381c01987090e1a1c3c38f87830e720c8c0b48163078e027c0598b7282c714b41bc809f0ece02cc2338b6e827f2c5458c8e2115f1031e39085250a7226ba05bc19d06220c9c6c28d8b18b60d9c05586d10c6e140a036c03f03f101a6034801b055602dc063806f1c7a01b4809842508260f2407783d920120ab410a84b1027e262427b8b06827f12c44c48b6480d3006c15580b7018e01bc71e806d2026402438c84250826181403482ad053612d4045809b07ea0d841b2816f1dba12dc3b982f7179602ec59e84cb09d626245c040bb93122eea05bc0fb00360ab41558163198a02ec05b807109f502de05d825f00da01bc0b1801b05560ab405b8431083e08c416f82e1096226245e140b7817601b4662833d00e201a40b1801b05560ab414d82af05e203bc10a80b701160d8409f82ad17ea20042648a04827f019c034816308320cfc5ba8bed17c20d243e38bf4816f2c745898afd07a200dc50380b7027e1c7c25c873702d102ee0368cc500de0cf4038806902c6006c15582ad05360abc2d785cb05be0b8416e82f718b602ec584816509ad172e2d7806d00de006c15581e1173a404c3b945af84be) (q (ReplayFast.packedGroup 6 0x13921fccae507f2092424e43f994060fe410c806f14e62ea40bc82b115250fe60348fcb15c210c456d86b715ae11ac2f883f904361c1440b8faf15960b6c14f8ce087f30a141478acb05b633821c8c46b0b8509b635c82f4842f042c14140698bf22b142fb8ad70be62b943098615042e09b45688069050a0a3c56582db05fd09b62fc8ac5042e25f412585f715ae02c42fa8add0be62b940ad82951bde1d5c3af8705188a1ec41c8841715b611ac35d822c842f10c456d826d14a2085c0af8ad0842f17dc56b85f9158a09b452885f315ca184c2188adb08d6107c56c85dd0ffe0fe45018edb0f6e1d6424884b10bea2b743ef8aaf042e3b246e28a92842f085c5ea8dc5086d09b6309861504da0d7c568426d8bee2b5c13685f315ca17e456285f515ba091c242817d093b01bc539426d8be62b94309843115b611ac30a85f515ba17e456287590e0a1ddc40b8a0304da03dc0d5849f155e1f7c24e8ad114e6091c14a8598893f09b430a86130bf22b1424f84db048e2b42136c6130bf22b142f98ae505be0b945688acb04da3eba26dc6150c2617e456285f315ca127c568829504da172a24fce590ab610de14f85ef152501a63ef8aaf0bf22b1457285e904ce25f4058824b043a1d5c034835f14a10e464be85e90792249456c8437076a036c60e83fb1cba12e426d83910886354c24f4069988a17e4562824b0ba21f6c0ae8adf15b6105c56c8c9500d20cbc0d585288fff036406e897d083e2b623efc2dd04ce0c0a136c26d0862314456d86bb15c91ee623e87b88f8b025404e47b98dbe31d23d2c56d1a3d0cf619e8a508eb711fc28b43ab871a0eaa154c10b05ca0aa227ec2b909f91c76152833c8d27063c744468d8d360a1437386dd15c22b942f586931526153c3468aaf14060a7c56586210c92204c3ad821b02ee05e46ff8a728d270ac4501468d94060a7c2f7c1d31595172e16482f482af05e40ab459f84b60aac17d44e7835e0722255c451090d12a62fb84e4894f08d43de83fc80bb017404c439d84963b1204bc6d50f8a025c0fb85c085fb211c428817d10c9025e17086d5060608e404b809d05fa3dfc10684e685fb16847df4097873a0b8436a830318aa098c122823b012e30cc3e282b105fa12ac34a84a70952167c38e85a10b36331c433885f104a213c3dc885101b60b3c2e5459f85c21b543e282b1060608ec1ce84ab0d2a129c62a82670b3e21ac663459f8daa1c722ccc5ef02fa368a255c59f0b321a344068154873b0b8436a830304ce30cc3e282b305620bf47bf86931c9212ac25384a90b9e009c00c87a4812f0e7417086d50606315411d87c505620a743ef862f0ffe05640aa8097101b1c7467447ff873a1f14158829d0d1a215425547df8d2a1a4c2538855198e1c762b485c0895718bc31882e10daa0c0c62a8f7f09561c721cec7c505620a741ce89eb0f9b099c65a439d85c21b54619839d0d26166c3e282b1053a0a1417e8303048a098c3e647db836201a22eacc770a350e763e2829d05c21b5417e839d049a09644bc439d8c5e18c42ea87c505620a7414282e10daa0bf41818c4b0472098c1ce87cd93b225d44f38983133606bc2f2860f18ca1fec0be806913ca271c2b185a10b791f1636a83008f7306bc0d889988f5f036416847a581960de421c439d8b3637b42958313073a1c761bd85690b79160601c8e0885fb096c15582fc8aff32c47a541bd8b4a06f42d4432786fe0c9a0ddc1bb0a520c5c015409388860e3c26487cb1c3216042bf80930e3a127a3b7c38f020a0ec21f9c2c9035a093c6bc43e387c60fcc68247678ede1d9a3c9c38319c61fac61c449d836a12723c8c3510a421cba3c2c23b046e05623b9c2370476042c0aa476f8ede2a3c34e8a8c8edf1aa43518a9e8ecf2a8c54886b515411d863ed80cc8e6f36e47f9473582463a4a393c37306c607dc31585768e4314c40f085548e3318ac0f9836c8e1b09345cf4699886201d233ac6510cb6338a320c42d120118ae32c866919c5154e1ae8552897b110c31f84bc8c470e14045461f8362163c0c845d781b609640d685cb8ed6201c6fc41b781c206da26dc5e70c3e136c2e6408f871e023c6e88ee888db1e143c18c3d0f4a3bcc23645c98976110c6e745af86a60c442718c348af7080c0f08d948a670e8c3bf8f950a65156e15882fe866b0a3c139864904360b3c19a453386921dfc3c1872d0a1f1e9425c8dfa86830d0451986af14310d0635486c1143901960328523068113ee32c85da89ef0b2c616848488f7206c31187070a6619f223ac47b08e913ae2f189fd0ec21832272c2670c3112d62f183b50f99127617487de890b17ac14a821a88cf11e426b43d9855a3a9a1e3c17702ad0ade15b8c0c8767126416c89fd1d6e1ef441142618bf209821d4c10b012a054a19ec10b18f503ae0758e3e8183030415685f9197d0c9606d80f2858b036c1da80b107f6316407942a9855236f2116c5e9043a1d7c38287b1102e0f5c2e4864a83f30f2428741df83ca05ac27a85310ea63d8461b8787051e3a2a004c2030062077c004419d888612ec69b414b884e108437b413f8c822f2a087c5df13f61a74062c74b100e3b4205bc3930e1102ae6118e42813f0e2c26083b1193e1272035c4a905da03a434a85d7081501a616a80d90ec5019e2828d2280af) (ReplayFast.packedGroup 6 0x1ac164893906da3c7462d8c87192e251c47085f71292091c49581b106362464219883701b639ba1b6cbcb09ee272a06cc20517961aec06c89cb1196220c1b684f789ee251c2a8c6b512f913de276889f0052006462d81a51b2223821b6c2c917961aec4c5831706263c7462d8c87192e251c47085f71292091c49581b1063624642198887106d0366102898b062e0c4c42d842d0eaa076c4be836d08461a6462d8c97086226442a88e65118a21f448e88dd106206c4123817f01b213da4c8c92d119a22144aa88e310720b240d88247110f37bc06c8c2c8d331a64102485b840a2f2c35c88870862056c41e4771885a247a3aac205131600a400c801f004e10b43aa884b10b61ad408b831b084621723aac205003e0dac04c86991e3a0274042836d0b811ad62b189ce8d3310b4233c019003e1a621bac885063621fa173c3170626247464b8898840b2f2c35a82f1003e0dac4358849133608141ba88fb0c663f8c04c899b05ce18cc3f98283023a02721bac20517960bc435a846713222f2c1ba869597960bc42df884886eb266c178884906d61684242837503a622f21bac08506e9119e5e586b5040a056c44442059796266c4c982f110921ad418982ed133226cc252806b1bda15f42d088fb0d2a250447a84851812188414581b1040a20fc12880db0ec61dac3ab81d3117a1d5423389328eab1ad418885e9076a17346f784d911d225640cd8f26840b2f2c17888491326266c25282ed1bda23d40d889e901be04040ac8273011a1dc43aa820493d30bb47fc49e785da3bb24abc957063624c24f2c311062a278e30283f493c3268c48989110d42241a4ebc9c912261aac48649d58be626124e5c9cb12d21b0c4a849cb8d721aec4a647e993961fa24e9c371004e04544d981109337266c35a86a912e1274618b83111e19273e18b8311138127264e486c30d5a254a411c9cf104625324e7c6c30d82259a4e5c9cb12a61aa44a749cb8d821abc4b749c992d61abc4a649c785d6168467b49c59c92222a4e1c6030a290bce1798ba8938317d428649bf862e0c4428649bd92ce25ac34e896893771a9c4b3480d805200642fd880c855f0abc62049b985ba3e2a45cc54b117126de45f88bd0d6222ea4dac8b7113e232c470822d12a126ce2528c5293130c5c18989889363229c4ad8d9111d526be4ab855112d1089e18b831100520064182850d044e067a4d6c239060526ae4d589ad12a61a744a849ad8d4e1acc4b849ab92da25bc350894e93530c5c189859d1825269e7d2817902f6238a4d2c91117960c4c424890d18ba1adc48589070662105c48249a3934625c4357895093471aec35189529327264c4b686c112a1267e1b98363062e0c442bb857103e625e24cec5a10b7d266e4b786a312d926665e589930d6a1a8c724896e932f2f2c488890f0d3a1acc4898e49120d26364ca898d114d26564518263121925f678e897c93271ad435d894e932320fc35a882e931f18dc7408718931b1ac4452498b86222eba4c4c59b0a49261e18b831312aa325c45049858c4e338a2d5c37306d6136c13181630b55260e235886293032484491869d124d121624288c292ff25fc45e4925924a229a4bfc96d052e243a4bec317062200a400c8e0112f317d428948d191a2234c35888d491eb23d44b1497582f22e72492c8970d6a229247ac9610d6a242a457c90112421ad4491484d909a25ac4b386a912192126424896912ce1ad4486485990b2253c4a886b11299218643688690d6221aa42cc85912d21af44b648598d6e1acc4b3484d909a1ab435f896e90a7214c35686b912e1214e4b586a312d1213648986a5121d212642489110d62243a424c6bf0d7225b2411c6bf129d205e0a08c26902b151c77747df8fbe220c0b0887a902706e4295480d8bfe06923ffc8db051e23ba148c29105120a2c45f4291915e0a44488428d8ffe22bc14688da8fff0a2414388aa8fbf05740ad89068f9f21e447a815d10591efe3df88ad053223f23dfc28d051e22fa3d6c82902c2227a3b0c4c90edd04160828e968ebb083c468465786920e5432b8e068e6f095c0e5468d922223ac14388fc8ce717ec28643a5874a01e422d87ce80cf0dfc033419983160664015461581b60964638860c8bdf08ec65545d18b6a16cc5e645cb9f620a1c14a89ec89c70d9c27145c780f6115c7d9459988b23a022adc73706fe0ca2294c0d10ec23a9227ccfdb1995084e11b8239012a1e14109848d0afa19ea1cec0b107390e4635b839089b7098c65a44b182f615442f38ed310061ff43eb87c109f2171c767449f85ba338224ec62d0ce5121646a86b511a50fe67aa802501f1072e7b881ca87af096463882fe867b0a7c68542ff8bc6183a060c2551e4101a603480c109c908b62f5817904361d7476340c1818225f4501822d055a2b14125868c845b1ba456d80c112fa057452882df19f103061168ac50182280a116c43115b60fe40378a7304920bfc36e868d15ca17ac34d8249083e10ac56c8ad7076a11ac1eb822d0f5a0a3c5018c4515963b6c19e42ff890a01bc539824907f210c456d826708560bfc20f8ad7050a2b642f8821d0ebe1ec472e8a0308d60ad4572448580de29cc124843115b60b7416f82db155e294456581ad0856107c3ff8ad715b21efc76d43f9885601a41fc84378dba))) (q (ReplayFast.packedGroup 6 0x71e4578ce30c3610544828849121e262447a842f105e09640e3890909b20bfc25a87fc838f09641888f2702ee0654492851f18da071a05dc0d90912240c4878bcb109206a4489898b062e00641a3831b1212180c05d8177032a2494730899d118512261888315019211e44f1435f88d602c45b8424786220c542fb83f4843725ac35b8952835303645e5867703520dd44de82470d3a243c1af8bcb0d3a086c180829f10d5086e5e5869d0602086c158886a84372f2c34e88fb0bde23a414782d30bd6187418a8313117a122446982dd1352058c4b08239048a098c132821b041a229441f87570afa06bc40d86810ec6123406d840b128112265e5869d117a074c47d421b848a098c10d817911490d7e0d480d91796091c34e890f19022f2c34e886a848f0364488824719022f2c0d4867701b22444123825b135617e427b837106c60dac24484d7082a0d7c25b45f989ee24d406c8911048e2f2c0d486771316260418d895b0c0612a42e6cdf310d913de33b80d91222091c3028f1309530dcc1b882db02dd091e06c8911048e13dc2e6424791d606a45e5867706ea26f418888a7048e12a40bb8179060a158c45f44a9973a12a479645cd81b224445e581a90cee0dd44de837306e20c5413181d10b820c0c18082db131d13de11e89ac89530364488839d9b8a21b21bac6a50d3e25b20d4c67717960dd40d4839d084612a425384f711d617164c58313082e10b421889431246210418d824b12b631742658962894f108c25344f797961a7c0d4839d084612a44c5831311ce105c2168431127e247c41e8957049631744af84cb86620b12254c9350d3e24c21cec39d0d3e1a844a6439d92d21aac4a841a98cee2f2c1b8836300320dac013839d035210cc21684271082106c4a88c5b126a12044a184ad11d6034424780b109962dba0d4c551073a06a4491439d8aa20dd433b8bcb0d420e744a38423094e10c42a888e3085a108c00c802701a2108c49688390162246c1898417127612a44c3833116d912a600c801f038201d21cecbcb0d4215441ba82670cee0dcc1b88363062200641b58027073a10cc2168427106e106c62d892b090224e425688e101a202c45b98b71093218fc400888310c63dd42bc439d97961a841ba839d09ee12a449544f786ea19dc21184a70846237c13384f702ee05f4648889a89ef108c00c855100522e740d38dc510b90e7630e8bcb0d420dd44c5831b073a2462253c37306e2006401384310bf2338c31b82db053637cc0668260873b262c18d83c90bce15445e583110032009c2188c5b082e20c446e80d1122e02c41da839d0f66173472e84f109de190c4008b9d0e322da21cec705073a0a1418043758cee03644c58bcb1222278434f8423121a240c175c551085a242418d890081b3262c5e582f101b219dc35189e11336214c21684230aa2248c49a831b12b5036606c897117960dd4178896d04a60bac4ad85e1094e1d341f944a786ea1a520d5cbcb062e0c4c0d5852b11ea06c4198848507fa123475d43f3909215f42d0859b090a23d40d8819085d703641ba896d04a62f2c4c982f1109225c41f988af09ee249428f898911ea0bac24284a70afa17140e444a7862a007c1b583131c92026425383311286128c205823f0d2d129e1898bef04062d22175cbcb05e20dd406c89711092262447a899312da094c1f984f7124a147c45782eb0b421a5c724848d0946222c4a182cb0662037425345c58e96201c3a187dd0a361714307451f909206bc0d688f51352121227bcbcb10920c5c1898c9711ea13dc0d889c7090913de4b68bcb115e212418b8313192e23d434c851f09ee24d228fc5e30c1e1fec3ee8c450832250c198851f192a15f44e2469992da2f2c424884109ee24d417f880708760c4c251806b18a6222c3d788fc89ef0c5c18883150c02310c62785130ac623f40bb81950522319447543f381b20dd44b68bcb13260bc442489711312108447a893507e601cc49243f38bc606bc637437581b225c45e58317062a0c4c1ba8f1d0bea31742a888a7189e258c4e5824f035e23f420b8431058e250c42080db1af10dd606c895b13160dd44a8842d12460c6c211893486eb03640d4892308660db60b08840848f23ac4ad80290032229c102c1a51b2106a662d895b131600a400c831b126a17dc64381a5136103665e586bb040a03640d489a313963f8c2e78c8709ed06a606c82051316108c123836d085a26a4164841705d616847f18e490d2e173c30d8633091a10c464381a906ea0b2c34c889b125e20cc1f989288d330c6c4508955107224ec1f9c24f035e036c19884a68353226448a891b1062245c478891d049e06bc2f480db076a0b1c0d4436d848e2f2c35c898b12ae1dc2123cbcb0d720c5c18a83131e3a17d462e84310aa2214c49888a3107a257c20b8c4f0bd2093c0d7893f11f2036c163828b0ec61d5c64e8c5b11cd03661028bcb13160364123842306da0fcc429842d0aa20b221f9cbcb0d72262c1b9836b0626105c72489e70c3610c421683f318ba15442d343f38afa0fcc48f8899122a246c48b859b0bd20ed44ef891c87e71a6418d88cd114220e41f9893a8d33231c44d883312520fce06d83f286db262c78e842d0592279c2e78c868593249c4ae831b126d091e5e586bb13160c5c18989a31196) (q (ReplayFast.packedGroup 6 0x94c2ef861d059a18343fd881b1d7219f4253857d118a3f8443e8499122e10640ad883085930d8c36f85fb0abe14545e58985124e1aa448082c9083a3a4c1804625862e402a169c5ff0bb5011631282d3062e0c4c022867d0d76230a3a6c29311591d2e14387d517ae1dd42d88eb28d671acc3a1ce330c1a178c46f4719859a0b1c47f4705917a23044598873116a1bee12984ea8a2b0c5c188855f0a2911fe064847e8d7b208c483890f0d7a2432198c3311392241a35dc57d0b06304c48546b98032009c68e46b78d6e1aac352894e8d6f26ec4a646b381861a8e2fe847e8d4317f44c2447f86220c5423f83f48d3f1a9435e89528d330c5c18981bd0a4907267b28bc6818b095c0d780c503911a5e2468493091e222c07489428d2b1f742c18cc88d2324d42a589308bef066c2fb468d822e21b2340c37306c615c46d985768c83017c5a044cb8bca132a31fc2b106e60d8c2bb822687fb0ff434645f9914e152c45141bd86e60064011801f06d6009c18981bd0376169208bc0290032007c01381170a9621a22fbc3170622270a2c7c317062a3eaa27bc82f11b6243c48284f712051536252877287fb0ff43ff437586ea0b4c3128e151c65147e18b8313102513de05886148997093472a8e3281d30c5418980e9081512fe18b83110bba177c2f3850d12b112d64b7848f129d12a612c860c84a30964128890e894f163c6fe44a3804e00a400c801f0111122606c8315062603a420584d31ebd036606c8057122106a602b81a912e112161b98363062e0c441ca85f503263ffa23cc479117e22e445d4479935e153c2a6895a886f0b1c3bd443180ae1a6c49088f111ba0a3c3864423892225121fec29505162362136c24f058e0a2c13643f3858e0a2c17a4395862e0c444bc434385c212a2198c4b913ad092e1258c9c86370e1c77a430f80b60d0a0e2c6a103890bfe1cf8790857b0af43dc42eb84b20bfa16ac0431ea10b263718f78858b17cc21b4065873e019202bc63900ad03561ca80d4846b12fc788422d8b623d620e9c3651e91071e26a8f7c83570d947e9417986a634c205dc38d061d01a618b8313192d015e0bc8057179601a405d88591356136c65a825b06020a14122823905c23c3c0d588a5117a234c11688e883571acc4da417980ae2f2c03480bb1356025c42c40bb80ae06a405d830102f20a7c43741798352015c05d817911fe21bc0e382dd0355071e46081d311ad05e66e2886e817705e402b809700ae05e403480bb0602071c11a828391f622f40e988d2846b015c0bc83010176071c26d8989043601ac2ef8c6e8437225444781d3112106ae0d480570606098c4548029003237cc4768dc51182067c4ba417f90e621d40e9887882f306ac5e5806902f208d4468417980d2015c5e581a902fe0b84181825b11d217ac1898317182a258406c8263131a06bc1228301050a368c0bc821a846b01a402b8bcb035205fc170830304b623a406c8263131a09141808285045a086e4db8dc510d5071e170863305060a7c4e941ab97961ac402b81a900d205fc17080d906020c0c142825b132a239c63389b7056221820bfc96f0d6225aa05dccb504720b847874069817610b403440dd934e2284449817f111d01a605d842300ae06a44c5831301ba129c03482c9126e23b478e8c5d082e10c44548965128a210c12484ca81bb015c063c267018d02ee02b8267179606a405d80c7043502ee02b81a917960dc41b1801906d6009c05d80dd042a1f344a980690866109c421841b090224dc06880b1095a11ac2628b6e81bb015c13380dd0352316c47640dd996a015a05dc057035202ec1a3855104ce262c2fb8cb5059102ee272805680d706b40d788ce80af03645e58057099a241a02bc05701b202ec46d864101b201ac20b89050846240c4c5831b12123c744d2889708620924162882e80d7108c48182eb1315015e06c80bb11b617ac0d4891317960c541898849121e1acc126890701ba314c477828f00ae2414035840b083221ec206823f105e240c34b8ded193a168447a87570fb6121202bcbcb01b206a448980bb11b617ac424890f049a1acc48380dd18a623bc1478621038e06ac4cb89e90b42040424282cf00ae09ca0d5c1c701b2243c5e581a9122602ec46d85eb10920934359890701ba314c477828f035622bc43d84251206262447a83310f6a32520e3cbcb01b206a448980bb11b617ac487824d0d66241c06e8c5311de0a3c0d58d611206135c23c88568357105426b890508ca10bc210882f120602c464e8e5d0f621d7a06ec0d91796243c35989070176236c12685eb0352244c24684a3094a241443d80dd046a23bc14781c7105e06ac45783f3183a0b521f9c0d9121e09343db8759193a0b56210890283570364487824d046a23bc0d587bd100a37e20d5c0d9121e03745e588490352244c1fe83311216399c2cd81aa846b037406c8bcb109206a44898317062a18cc6278da51fc615f42cd848511ea0b540d886fb046a1f843de8191183a24243008902838f03640d489131796243c359890709462414252887b01ba123405d88db049a10946418902817703645e58c5b121e177c359890710ae03644878bcb0352244c2448903017622bc20a8905038e173c30189e7121221ec06e842f105e096417f8c830ff612343ee83f30d21) (ReplayFast.packedGroup 6 0xc5417d823b0472102c343820c82130004491805700d21b5448f82e106e60dac0fe810905f6050c48e85a704d9050e18b8315062608ec11c840b0d0e14aa084c92300ae01a436889210bbe1b5448f81010d3624641428143106212a408487fd11621f042a784c90b85050e491805700d21b4449086d50286247a000c92300ae01a436889210daa247c08083170626000448e8c15118a07040a1c06f113206b40a141c38fe623c20e0c92300ae1b4421e40019246015c03486d102020004037843c821300a400c801f004e09a2000c92300ae01a436885190202246448b82e10052007c000848d092221f421e826501be352c0df82428003248c02b80690da22264080836b06e204242578685087a248c02b80690da2248412b85df0d36182c3fe87c10eb21fec3b680290032007c01380df0002070431081c311e1070609b892300ae01a436880290032007c01381c103870cf404441c191ba24842ef80570d3623c42188faf0e520cd2084c92300ae1b4449085df0d36246430587fd0f820d8c1b88317086a13245f88487191a3a8430d863311ba192c14788f080d3248c02b869b02020dc400c801f06d6249c30e8069113204242568917038224740e189210bbe182c3fd881b094e0b64462887d1a9601d20e1c91d124e2464247837306d61b9c48f85a50b062ff20e0c1091246015c0e089271232245c24789230c3a015c34d89210dda095c4d4801b118a1fec16b8f848213248c493861d00ae1a6c48c8109123a070449086ed04ae26a400d88c50ff60b5c40d867f038a1234074887c83831b9c34c4109924e248c02b891906e60dc41b1836b0a3204243738411123e071c2d289150b063ce2084c923124e187402b869b123200a400c801f004e24842ef860b0ff6206c25381c5118a21f475180e904260bec2468eb111e20a7c04440699246249c30e80570d36040448c81c104c601a448f86e705ce24842ef810903861fec40d84a7038a2314326887c838738cc25488dd1062038400041099242177c02b869b122e123c689861d00ae1a6c25382d90cf6231443e857d1fc101a6491805702020dcc1b1836b0b5a1bb403484850b4a15c40e441018422247c08481c31242040449386a5179608141298259049a240441888dd0dc610940008923122a038406f8917076621f2102c921123e249c3528bcb0052006400f8027040a240437182631246177c30e860d0ff61ff440d87c11986231416e82fb050a19242a788b104d30ac404442059242247c49386a517960c5c18a82f10dde18443fd88070fba3184102826911e218b413582d311b909ae13488f10c5a0a1449383730052006400f836b004e0a4c04488b108fa0a9c3d285a9118a246c28f861f123909a6143828911ba13f44584205859a1a9417a41018422247c08481c3124200a400c801f004e081434d86c90dae248c48085df04a618343fd876d04d608ec11b825d04d22374418829502b621f404484a50a9a055447881010c420b1c139426b821201bc135426d8b0a2f22135c1c31242084448f8109040a1b5c48082530d921a6c13589151246177c48f837306c60c5c188860d0ff6200c3ee87d704da246c3008c430a26064c2bb426d86260c5c64b891d0a963b5c60788c502ee35fa135c83112020f240ad843b091221f2102cbcb0d7e1fc448041c38386249c367805713aa248a0e1c10904d6070c49186db18a1070e1088373021219dc48f83630c72121448d85710a960f6a084c211123e12e4189889902122484102892300ae1a6c37486cf1202249c12782cd0d3206f448e8583035e37c45f78dfb103e20843d187470fda1e040e18efd0b6d081608489210422247c36d8bcb13aa249c35682c51201042644c8211123e00a400c82c912360424491826d17961afc3528901124e0b84157820511b909b648f869b0d923b4c49386990ff61a5448e41099236084448f837306c618e402b86b10212152c2b8880718c20f6c36b89011ee612c413688dd116223c415087f287b7247c4938699037a24742c18c0085930b24108891f1796015c3528923124e0b2e2fd89848593084448f88990d360b2448086e30dae248c49385df021218743fd87fd10361f0466182cb11890b6616c84991d6d0b2e16e89230422247c0148019003e009c1ed86490a86153c20e82cb11610f6e00c801f050a338403a42cb810a0222164c69b1132095c1088317062a0b2449185fb0d92249c1668611100e318417a86750bb6194c14285fb059623742fb849d11620a2447842cb850a17ec143829311e222c42b6849c85930bc434d8609123e00a400c801f004e18e408486ef100e318413688f10c66163c46e82950ef2055c16588b1011221f41528d0a8423084444c84671242095c164869b0dd61b7c36989011246249c16685df0c1a1fec3fe881b0f823ae46f8857d072e187449085df0d3616b418383db123a16242dd85430b92191a1edc57d062e0c4c29242c98422119c490805712460b246478899123600a400c81a307b622c2108c21112421b9464580571245084618b8313192e145402b89230592246c1088901060216ac31585bc8423178402b89231796070417382530d52183c49387fb0ffa08444c287dd0eb223142ff81b111ba0644605857d1162159c2de451583820b9c34d86eb0dbe1b4c4808923124e))))) (q (q (q (ReplayFast.packedGroup 6 0x10bc165847f03961a6c36f86e30db6087c4898903121e20bc4868ecb0ff6206c02288ef0c5a0832119c2bb0bfe08cc75f81191961087e0be82bb0bfe072c36d86750d3611fc00d841509a600a42ff82cb00360c5c188801900e6017c28681a31d7e2e743c2870503c22f1a0e5c17d0bfe11fc23e82bb003610bc165837100520064011801f06d6009c1898bcb18c6135c338862d085a105425b83d9109a10c42af80730346072c1198ebf015e08e412281bb043a1c6410f883f1282258419280db05e9087e354824f12b90876487882f120a036c1eb41cb91522294354889682fb006c0398287085e0b2c2168421082a05f437182e682fb05f446d88ed11be23a4449882b12f61aa42f18bcb09521b7c40186990e92139c472417d84de009c00c80d1043a1fec3fe88050eb21c0c10f824b0be202c4421883f105e20a4354824d17960fcc41c817d0395092e49b88331206226c4948431059a094406d8bcb0ec61b7c0d78699125d087e23e824b04a203cc10f80db1251092e421883f105e20a43548e7702fa2f2c1f98838843f17c4128824b064a0a144828c0d052622d210ec0270032034423e83170622108c2f882a104a202c41bc87250eb2087c10e8177050a303479180dc8543210c41f82a1105d108e49984311c650de61bc890f105e2414126832486f325ec1bc832510860a8441f4379928a2504150c6a91c650a1e00d842f05960de4211862d084221744288857104a17c4143824b0eb21ff4216886b054238ca211c37905960e4421182a1179510c649b89330d52240a215c0290032069414680dd16b5108e1c8837900360064013807100e6032c13783db07e717ec18b83110052006428685130cc615b46ab43db803200a41cec1a505fb0bf45ce43918be6338a1bcc6e305660de431586e306010ace159830086f30d8c00c8108851b0a34477874d11b10dd618b83111c610cf617e81cb108d0cd64288287850e2152175c3d11a82131c23642cb804e189c106801b062601c400c834700e6275435080d119c620341658639173a03740ed833d00be0cd47b6875305d624b441c88e30efe1464058878b16da122c595433d8596189c1068ce3101a2e7406e802700321a8406886670c56303417e433581ba076c189805f17da2d4c04082fd010a2c8a175cb9d00723db43f2892d12b2228441c89550a5e137417581af0ba90bd60d78c2a85cf0ad418042a386e60d8c01480190046007c01385771aae067c36682a306450b6608e8fac84270a7410942d3918222fc45a8873076622ca0e2c9d1062200a400c81c48593243c4818905122621ec53284ea840b0dc4013820502210b1e0de869912de259c4b0858317910abe34c8df510d221bc433885510a2160c1ba41c7838e25b2153c5fb0c490a86437886b0d52215a139c0dd173909b635b896f0d3e25aa135c4b30815093e2f082530d52183c4a2824f108509a62f0861484cb1af437a8bca849f201406d870301e5091e123895308462232123c2471106123c44042478926126449c421792a6210c0ae888c84270a7c045421192e2250c24c888a841b0c5c18a82d2840b025464d41c792ce153c45e41c5833e0c120e1c6d700ae0e72064c371019107062ef82531b3e18320dbc6d505c230cc02b82cb10820c5c18a85e51bf21ff43ac81ad189e180449a87f3050a092a0d6c0970daa015c45f87bf09b6319c45341018622163c3198f27033622b2064c60106f1022623583d1129e1c344704069810a107200dc00106220c4c64c4001820224640008901019206b449086c1179601a436389231202248412986c10052006400f802702be022443e82ed0036201c63083f311e218cc10b4069920224640d689210d822f2c12980290032007c01386f102be0584044887d106237ac15488dd0d6601a447841ad920206d40d68926836b1b344ea80d8835b1abc5e580290032007c01386d9124606b41428297052a0a2c458808911ba23c4746883102ba1c7443e41ad8d5e2f2c36c8923035a20743e0861d183e24540b0842b106106b675c81c5091a123c43e80e9122d032608089190002240448f86c31796032437986f50be6249c1668317062a19d432a85db0c3618b4478874b11ba00a400c801f004e05840448e8d1061032600081011232240448f86c317960dcc1b183170052006418a801f004e06b449186f7036a150c2b884850bea226462785db049e23c430d828b07e61ddc3e086490722170c2f5891508ca237412380c9011106d600081011232240448f86c3179606b437b8317062227040d6891f1246246c2a58bc6835b000448081011232247c3618bcb0d8a248418b8315130a19542ff88dd038638cc034c80718c21f52000c101000201a417086cb186626142fe85f3087d01a600081011232249c03486e117961a9c162892082870d8c00c82b50566198c084c08b083901a600089270202246448f86ab17960c5c00c8315003e01a40848655093e01d2084c91f0d562f2c1318317062a195480e40698002249c0808919123e1aac5e5836b06e623142d485870cea3d945e640018002248c02b806906d6040448c8317062a007c1898109118a30540a1868701d206dc43e815d1061050e491805700d20d8c36a8001021223140a1891f05c20dcc10681b5039215c431f84a28287248c02b831305c2) (q (ReplayFast.packedGroup 6 0x2c2200fc02306e60d8c0d4806b0dd21bac00d8347085e01cc26a84d3082a035c2b8857709da050c04e801f05ba037404cc78916361f1c57d401f83521ba4375801f06d6026416f80dd0b3e02cc31f8c0c82870dcc1b185770ae20dc41888027013607dc0fa80851a0e3c9c088858f055e0b1a06bc06b004606a4374801b00be1bac34c81bd085e1a6c0e4896712d2035c3ae40dd8032009c06880dd19d5035e4b58931107a257c30e84a710323b2a059c86b108e20944378851109e217c16b85d680d7006c038802306e205bc0dd807306e601ac06b8ce30c6e0a6c011837306c600a400c829d0286067c20e80b30af1035e011837106c612040b781bb00d60d0c0d486ed00e60d1c1b9836b062631a417d8ce3047608e431b81bf0396035c04d817f040a34242dd856307b505fe1b8831506d60c4c2bf817e81af00a400c80d70739072e011837306c60064045841d01ae15e20dfc371062a0dac189812f021605fa0ddc37100320c541b580270626034406e825b037501ae011836302de0dcc00c806b0c06096c0df82ad0556022c2bc841c837f0dc418a836b062606ee17d823f05be05fe2598fd880d7173c01181a906e20d8c240816f0dda01cc1a38311062a0dac01383130c0e10e403580d7013605fc1828f2d00d2284408a857f0966102c11d8cfa82ff008c30384ed0b9e177403985ad068e1a6c18985630b720d6c1078a11050605fc47280c5112505fe01183130f7e2da401b8f19071a0e245f740d789da008c20e81350ac6209442e886d10a2212c3c480b105322bd2035c02306e205bc18981a90dda181c21c8073062a0dac17c806b083a02742dc835b01ae025425982410815035e014801f06d602640df814d01d101ae17c82f70626008c303843909da01cc2d683470d360dc4014801f06d6026c0a181bb1fa2158c1ad820f037e0a0c1218f2501ae3b840bf877d0436095c03587431e32201c01b803905a2132c46c41bb86220c140f8822682df008c0d48613004606a4373826706e60dc41a182fb133e10740b7814386c6006410940dd8032009c66940878162132a022c84510c6057441240238052006416580450286008c5e587e90662322c2a88c5b191e069413940238cea011416581430046099400d85f3010e03744df8073003200a403481a281bb011416581430046099406e821f010e3a945d481fb05190376316839080470c5c18a86550cea107400d8073054e00640148087008a19d41b8836b059606ec2598069034612b420782a900e2017c0a1834706c60c540118027046616ec068828d01ba197421587c7174106ee33a86d9062a0c4c0dd81cb081608ec00d82a700e6021c0148019083a021410541cb8036017c0388087008a0b2c21c82470d46054c08c841c837719d436c8bd5003601c41538143010e011418a8313037610e4205823b00be006c03985ad010e0d1c01480190396082e0d18ebf04e5072e0ed808506262c7c0198e111df22d1a0ddc5fd08fe1d6c3168e5f0519050e0a1815180e6006a0a1c087056a0c0433a8087062e0c4420e8085028619cc014801903462e720a1c17706ea3b0406e4109896a2502043c0450596021c0a8826502121a6c0e5801b06c60064189841d0286022c03981bb05f6167c11c824510a221ac42385e5067a031462b8866837709941b8831506d60c4c11f82df0966102c0bec2471781054608486dd008a006c431885702c201c44124109810e01141658bcb10de218c3558868810f072c04386d90b81021e0e5804505960d8c00c808717961fa41598108810f072c02282cb00360dc418b8019062a009c34d865500e2017c04385ff041a18943168653022a054405780cd081e05f20a8c371062a0dac18989e518fa10e411d8cb104d5021e0228317010e40443298c8c810f006c0388315062e1954370804505960dc41b5831302a208fc04382e905c61a2c205824717aa0cd44bb887a810f054411e82cb004e00640e58023003e0c4c0dd80870b75054600d8045059601cc37080270396017c18a83170caa1a6c1b8836b0416085c259840519ca054210bc01b059601142078071004e0dc40748111045e21ac53287430ff6206c10b8eb11b7a1f3a117c4c310c5082e00d8071008a0b2c01381cb00be0c5418b86550dc21a6c039837106d612b4105822f048d082e1b8836b095a009c5ea820b045f054c08a862d0a2e10e2105c0270032032c1b88111041617742e785fd09ee09fc19a420b86220c5424e83f5066a0b220e5c675039601141658bcb0fd218ac18041cb8036072c0398567003200a42af81a306c60d1c31c837100460dac01386d90722157431582c5084e316c5e5862d00e2033406e828d08560bac5d041cb808a0b2c0e5867517960b1419841cb808a0b2c1368675179505f6412886b10be09a44324045804e092c0be801b085a011415c85ff084210bc00c80cd045e072c36f8675046e08e4165837306d6017c10585a9039221a2125c01b085a011404281cb0cea10720e5c17d003610b402282b9084210bc1658019004e2f2c0e58c7d019a0af4159884c83972f2c0be801b085a0114165825b191e2132022c01b059605f402281cb08420834316885d10de212c4358855051237a210fc317062a19520e5c17d004e011400d842f003210840668c7f10ad01160be85ff0036) (ReplayFast.packedGroup 6 0x3cdc02683af00721e84593872d16bd015e01b804d86263c641c68389071e2d2a022c023003e036418a80d3009a011426986f10d0e1a1474085ba809b034c00d83470046007c06c805706e20d8c6c384ed062e0c4400c80270dee10bc039804d03360344035850d03e607d460680c880d705dc2ee850700d2008c00f80d90d36211c39b886a809b0dcc1b1857703890116069801b068e008c00f80d900ae0dc41b18d8709da00a400c85ad00e601c4022804d010a026c0e2819f0a0e01ac4bf8291011602bc16a815301d21bc406e8bf1169e30645c540e98046007c18b8315189e0404477829711f90376011801f01b21a6c369841505a6084414b85df120a1854417408b850a00a400c83150626355c11d840b087212e41188b6680d7006c1898023003e03640398045009a02140e285b90efa16b41a384ed1e3200dc5d4812316cd013600d834700d5011600d807101a6015c02284150116008c00f80d90d362174026885f10d620941e886148117008c00f80d900ae006c1a380d3062201c402284b9004e006406685ad06e20d8c6c384ed062e3aac06b808b1d2635942fb8ba90a1a215c2e7833504fa3e2414040d784622bda022c023003e036437880870089034e00d83470046007c06c805706e20d8c6c384ed00320dac01383130c2626fc219841b085a034c2d681b50b7212b43be80d7019a031c6b2878915ee00dc78c40d780460dc400f80d3036a0364309801b137e01cc35a842d08360dac25684330c2e0d1c02b82a300d6026c16a815302f9034e00d84330046007c06c86170c2626fc1a3805706e20d8c6c384ed06e60064013899f0aee36cc0fa80d1026a0326013801901a22174069878915e5015e1888317188618041e484ed0046007c06c83130036108421386f10dee16b42dc8ce30d0a1df402b40b38046007c06c869b0bbe12a43068253105d025e011801f12220db44a8405780360d1c71c831c803f008c18b83110052006400f80d70166006c03980570c02310c28983430ac6067c12d8ea10242032202bc0e9005202cc04b8057003601cc00c801f01ba3a840d280d706e21b541b58313081e12b41a385ad07922fa45ce83890b01037606e80e9812e015c05986d501ae1b9c00d801f081e04242ef8429068e16b434d83c90716130c7048939106e00dc30a40dd81ae0dc40118363090e037404b80570166006c06b83710daa0dac00f840f095a2fc206ec09700ae02cc373801b003e103c21483470d36035c3e384c9129e24e441b85df0c2902ce00f802306e60d8c00d80e91d4203cc2b880dd00e602ca079c01f0792006c1a380e91942008c0798085161103ce1b98363062e0c442bb8c4281d3007c06b801b0852008c18b83110032009c07486010192032c35c80f30d02310a079c373062e0aac112816481d30d8c1b980230ae203a406b8371090e2fd4264886281d3045c04b40dd8562397a04bc01f0046025c4b680c1884e006a04bc023003e006c06e80730852229c420825701d204ac4ad80c1100a1c0c214884106e60d8c207894301b603cc057886d13ca025c2bc80b2825701cc18b831100520c5462185630c02144c1a183f51eaa048674382fa81d3008c06b801f06e20d8c2438ea111d637e400f83e70c12006c207802306e2035c1b184871d4223ac06e8317062a03a44d58c4f035903a6011894310061d243fd881b003e0dc406b8363090e3a84475895100360374214884100e6229c2d6834707920dac5e586d512e212b434b815d1b5a3ac444588fd071216041d489fb11a90376304801b01ae007c011837106c60c5c18a8027062621645e586ed05c2103c21489431082096406d8611100e03a424383e907ce3a8462788fd02a2229c06e82b1010a0bec0958c8d04721a14341852b1a0e258c04a81af11aa0b3c3b540e98046007c07488eb1d4221b2074c0230c12006c00f840f128610a442080d710b208542f2886d02a2037404b80af0c290376011837306c615dc05940d7803e108400d40d3904a02c4428409785623032044c6911259021e21c8f3f01d1007e0448097003e0b84011837106c632141808ce105f61a6c36b80dd04b6098c24080b3181a034c0bb885d10d62094043885081a70c4418282fc81670c44796830504e5022600f82e10046022436b8057126a02cc2e688ea81671b5c02b80230b8a008c00d896d082a10bc4a1884101b602c41eb4089850a025c00f802301661a6c36a86d10036034c158829f055a022406b82ad05621b4436a837106c6120409081c717e9048634d837106c61204142812111ce22ac2a78bf482430c4471987fd0eb21f0476185c302ee0c1423c4089824212fc0448933126222cc46f88f30a9e38cc3108d9e8243008c06bc96d117e23ac0ab8073114d034e01180d3018f031c43640d3804621b400f809701661b4436a869b00460dc41b1848110d6034c08b8bf481a70a1418889d1060a0f1c42840c793062172059c023179617040638858812f007c011837306c6031c04b80b30aee15e436a8cb500ae096c4b681b711d502ce170837106c60064013859f038607dc042848119c2034c4368851104a21741af8862812f007c00d834705c2008c1b9836301661b5404b80710b7e0c042f7809d0af203742d08fbf024213b404c40b380360d1c011837306c615c4035c4ed0f12))) (q (ReplayFast.packedGroup 6 0x8c0268571003e0364189801b0002134c02f809d003211e4042868c80332fb45a98ff117f50006011801f01b2013437b86130de6000400c868319c50006011801f01b20dc41b1804d003600040a58d8706e600dc2b888a3114e227c450889b0a9601a200cc3170626149400f8023009a036437983150dee184c627801b000210cc01b801912be20ec485896312aa23dc12a84368033009c00d8001009a008c00f80d90dee10cc1b883630296361c1b980370ae20064014804517ea11e4042804d006e008c3464045835e013401b8023018e0f440428833125a24d4459847904aa13642f3817b0e8900a61b18373006e008c026857116ea2dc423c8085018d0066013801f0046013406c801b00020dc41b1814b1b0e0dcc01b857100520064022805716ea2dc457d8059018e3d5c5ce405780ae0d8c1b98037004601342b88b2316360f44044405789be2ef2022c01f0046013406c86f30dee184c0138ce30d0a0c5c18a8c4f04c201140434027862e007c011804d01b21bcc18a86f70c26313c00d800108660dc41b1814b1b0e0dcc01b8571005200640138313019a338c30d86850d06015c0bb81a31eae0214035808701162c7c5918b1b162e2c942978f5a8117006c019878900fe1c242f68023003e03641b88363009a006c000814b1b0e0dcc01b8571060e022c6008bfb17ea14d46a6408b862e0c4c2928023003e03641b88363009a006c000814b1b0e2ef4011804d0bf217b418383cb0c8a25a44b189df178215146a640878626008c00f80d906e20d8c026801b0002052c6c38373006e15c45eb8bd517a62f445878bd9088600cc05b807e80d7008c00f80d9009a006c000814b126a240c4798ca105162c3a02bc023003e036402680270032033406886f71d4a14a4091805680d311ac5fa405786c60dcc01b8023009a15c457f88b3117e22dc2358bbc80370d1c00d404d809a030400f805700d201ac0b0885680d7008c00f80d9009a1b94431806980460dcc1b8801f009a06d406c801b0c26338c31b86e506d6106c25683630902015c01b87df0216054c04d805f02620a942bc40578046007c06c804d0dca06d41b8836306d6006c219841b084e210441b8843095a20d46c3883308d6123c5f8404d806e008c00f80d90d360c5c18a801b00e601c402b86f1131201a404b806b106620fc4178839105220ec12980b31ee6200c41587490c0a380c6278ce309ea20b430d804c80d7006c039807100ae16b400f802301b21bc44c48069012e0d1c01b825100d6243c4848903112e242c059840f0ff6200c48287dd0e92147470183330b0101ae00d807300e2015c00f802301b21bc44c480970d3605843d6894f1292177c0624069803601c400f802301b21bc41e480870fbe006c038801f0046036437883c9010e20bc41b815f104d015e00d831300e201cc011801f01b21a6c18b86d30842015c419883f105e210442188290bd202cc16687fb103637c42be8525018a20ea02bc01b0046007c06c841508421b4c25c8071068e16b434d830704a2015c488893512da250c4b880990bc60ed406d82cd19061fec24a849708f6373a02bc01b0046007c06c84d5082a108403980370d36015c481892d1266226c49485e11ee612c430a88df116602bc15b885c80af007c128801b00e60c4c038802301b21b4c210841509aa015c09b84b9006e1a6c1b9836300520064034890f12b225bc4a0886b01160c9405783d1016223a415b85790346017c7b6806b17cd022e30e82cd062e0c4c391872510361f046f88ecf0afa22f4292808512c21f1425388d280d3006c20a842100e2007c04c87fb0ffa31143e0808b120a08741da80db07f602bc1e880b100d2215a045c01b062601c421080990ff6206c0398023003e0364369841509aa015c01b869b062e022c4a2889d1276217c166861d1be212c42be88b50a4a021449e87c5094e2322045c01b00e2108404c87fd0eb237bc3e087fb188a206c2f48023003e036436984b9068e16b434d8307076a036c30a8c1d07f602bc1e8806910de0b3430e8df1092a0eac3234069803601cc0388023003e03643698421082a135402b813709a612e41a385ad006e1a6c1b983630052006403485790346017c3c2815300d61e2447180d7023a08aa035c3111dee2cd2034c069181a150c14285c280af00dc011801f01b21a6c02b808b10fe221443d888b11122204438806b0bc618547b982d3108a02bc15b88768117056c04540998046007c06c869b1d9602cc49a408b8046007c06c869b1206241448883b3122501ae01b8023003e036434d888510f6222c44484b110e1015e011801f01b21a6c419883f105e210c41a86fb104d013614581c0808b007c01183fc806f13b418b8311008a0e5428983050bba180430180371f3e0134011801f01b21bbc3f9801b0046007c06c86f7085e0dc41b18d87004e0064068834703ee0262026c01f0046036434d801b0dee105421784f706e20d8c6c38027003203447cf8347013202143938335175100de022801b068e0c5c18885130c06180418284ed0046007c06c8019004e0c4c2d685b900e20344026877d1e3200dc01c8b58809b011400d834709da008c00f80d906220c1418b85130c0201c42698603004e006406885b906e20d8c6c385ad0132009c00c80d106e20dac189809b00ae) (q (ReplayFast.packedGroup 6 0x6146e640ff80363da40748b1b164a2c4457881851c1903a607480ff178e0e242848d430f320d1c1e48dc70c7234f418d40ff81d203cc5fa40e9977a2f1c5d78d6506923ef459e8c1916ce04645c140c197c62d541a48fbd18322ddc08c8b9080a319142a9876480372c24009c1230036004a01ac3a308a20e1403b812b0a8204941f18dde805b14e46a3401b805a006c0608053173a00d437e8bdf193235ba01ac0530a860e1403b830b0256328c267853f0a82323407f8d8f0f3a364c7318b6b006a0142060c02d003606a2028cb6b170e2f3c56a80a102d6078437f401b8afa0e141c4830b069201445ce801b1dfa12e43c181e10a6203043cb8f610252075205bc1e501d101461a48543173a00e427a81991e7600dc2d68543070a01dc09583ff0a5a14fc2a08c8d01fe363c288863903d63d82016c19f00a200b40db8077028a2e740d98f8f0e2e1c6c39f8739016e3f442dc8fc71bb60f940ed84ed16d63e845e740b78282130c01d8fd501aa059a016c0530afa0e1403b83491ade04f40bf801b0072133401685ad17f60d241c28077025602dc1ff853f0a82300c64680ff0cd905fe02983491ade2e8c22883a3099e1cb43d08dfb1e6613342d683ff174d04f602983491ade01dc0a28bc080a3067c2be81af1946014c1a48d6f17f6328c6ee812500860fa407d83371f363f7c20584390972006c5ce40138026048c02881a9035a15ec5ce40518026048c09e834900a635bc232838906162e7401c84f51dfa1e1c3bf87830e821c0438a878b02d60784298817f03023f340288e4f0df2060c7058f610f2e08040ff83b904921884227413d8692150c09e8e2b00be2cca09ec5430c81004e0098bc6805b0d241c485811e66066c7c687a08027048c0cf81af173a004c1a480531ade2f04055802d1751004e5ce801b099a12e41a480531ade00e41c28f7b180a2ddc5fe816b0cc2004c255811f1721006e1a480531ade00e477b8dfb003604f43d187a10f021c543c5831f064230a472784f1036230743dd851a836f1bf45f041b5824a35b20cdc389069200e478c40d585e62f2a016c3490336035401641b38dfa2f7a0d4c09b035106be37e8bae835b1bf45f141a98dfa2d120d1c4cd179500b633581f71faa04a40168e7083370e143358129095505fe7dd8c28823703ec052811b199d048e0918b09177a2f1c0bf8381033e2e740cd857b0a6206445e485af1781065e1c084c90c8a065c1a38dcd1b8e1e8c1e48e510ab1066e0cd8b82832f14c40f28196833f026c59e417f978e2ef45ce817f175d066e2648c191e7a3f346cb8dd283330e241a48e9881d33f3409c80e882ff3db40bf41978c8a011c1c08e6b06520f2427687c9194906461c4830b08861e7c7c741858f421c546d5417d87920d1c0be417f8692383401c8f1682f70f2416a4123824605ec584803b00ee2ebc1a98cad07922ef404d855b1782366459e417d8c72371a0bdc12316122e741c3803b17922ebc6998b6701362cf4029803502d602ac0098ba905b22e0a091c17b16122e7401c853906920e1c0be8bbd1f7a132470687a30f4233743c08321063e13b41e490270aea07dc04d812300a635bc6aa83a3178105f61c38b9d00720d241c485ad0b723ccc70487a30f420f2466e871502fa3ef4264809b02fe30640298d6f1782052c5c1417f870e01dc29c8b2b16ae03ec6c182d502fe190c5a1417d870e026c5a680531ade3f345f8814b1711048e31c807702fe048c0be8dcb165105fe2388441088e042c1d18dcb165d05f616a8d0104be3afa0bdc17b00722e720bdcb9d177a2f245848fbd16ce0d2470687a30f020c7c1e4832109e21e841c480fb1b060b545d4817d013605ea0bec3491c1a1e8c3c0831f0f421e2c38a83890616014c6b780511852122c727858b088a0f3a0bdc809165905be1a9868719b6408c22d84591af9059613b836e82bf067477785471cf90006000819882b700041d24159800211d20abc0011a5d03ae00080ea82a300040d9414d800230e20a5c0011ad505160008fc082870004314412b8002378a091c001186904860008d5e822f00040cb410b80020dea084c001030900ae000802a820314bc2d8803103da378461087090e1611a41c940f386a6350a074cf770e2d039e33580df8712037c0ed8cef195232ec3c485ad079212e47d440df88961e8c79985ad1f31034e0ee8bea81830d2477e80d303be030206ecf4703a6194c646848281b70d2406c853103ca014c1c4830b1e66379c3d187a103fe1f8c6d8878b0aaa155c2458e4f09de13cc0c8863d076d03666d58dd11de1035e3308bca81ab1e0c28740d386920e2477e84f5007214cc2d68f18819b14e42dc80d4819318d414040c7878a3a02062c639204d03061d68bd4816f14cc6d48d8e8157077405540b383ba3e8202ec14d00b902c66ee83f1024a37041be40af840e169a055c20301562faa04cc5d308c5025e21f80570879024e0dc8c568117080c71d408999b2349a043c1450732309a035c07b08c230ea034c3c10786358c80640578c02340a026c447194d00a60928ddd00ee115c0144045879239e201bc05f167500a600080a50086363408887f902b21e1406f80e71ab609ec06540279a4202ea011ccd70139007e0a080928003262c0a8800080370e246fd878d067100061b18373006e) (ReplayFast.packedGroup 6 0x1f0c2d680c508e1013e02280ff0a7202741c380771a3211040a5838f073e016c5de8bc102820d443fb804f07ee1f0c11a8f4f1e0a03bc0bd8b6682530d443fb412386a21cba022c1af013a03fc5d78539070e01dc68c803b024601141a7855a808b14e41c380771a3200ec1cf805b069e1fdc0328fb9080e0112091cd9d1e05024e17883470b5a198426a8e9a807b00f4049410786fe02047814105899204e42374101871e2ed40828b7c81ff004c5dc40f380760b62074cb9703ba2ea2073c4bb088633fc73e40df8a720e8c0d5810a81b707cc11040d98286318a06bc65908c502de1c18457029902c62628f44815f0e0c0a68455005a14042838792815b051c0a4806d1a363d9c11040999e4e176423185d30a25024e03d80a5005502460a180990cdd020603d8d9d02150116274802b006f0f140564027829a056c2cc4019870e14e46b285b91c8219447e885751d02117c09740138032004c5d440198102011401b80911e3e07bc3878c3d06a633345de84c90031004e0408027008a089401b8013065e03ec04e83ed06a634cc02a8cc51d06165c1b083670cbe13b4049809103ce14c404187110fce15542d680af1ec9019e0588bae80a709d431b4045810200dc04880270712019c02980b7008a2d9c5e5802f09f21bf46138bc1177a04dc2698e9702de3d9205bcbff0121019e04086fd177a020401b80270712132405b87090e16019c61287a307622cf45b38bc11eca3d8c7f484d3170634ac0b740b78a7a0242040c081006e2ebc2a180b180be2cf2040c0910cae2eba01bcbc7004e00dc0408d6701ad020604080b6806f02c401b80d916ce009c6a183470f3214240488e690b5a16cc1f08d491795036605880d7806e2ebc04883491c22037c2d980d68163009c07980b102462f7201bc037178e0206079802680b30d044f84037975e02dc01b8bc70122016404081e3175100de05b8037069202441c1805901be198459e8bc9179601e41d3814d0a720c040ac847701aa3a4205bcbaf0163024465b8bbc814307cc7c9408783e6021a016c3830b7200b2048c0131611005600a8e52810f16e4736406787121c24387870b1dde30f43d18dcb0a8e3a5a00cc645194a0064407402780262c240138b9c80b30d24073402780b2009c65b8bbd06920e2406f866b0cc22ea45e581e91f0d0166013834900b20c64009803715fe0202013c013004e2c2201ace191e5d009e01a8bc9173a00c45d78041035e0e241a98c4b177a040403f84c9178e1c3c0138e0f06fe0c9c61e8bcb0b5a349c1e483dd1a72374c2398d9b17822e0c31c868509a6019c1b786ed0de609dc13c861705f501362648e0e806b00d45d740458b6a3e9a01ac13d006a1bf45de8b3d00f20e9c0228bc706fe01041a981791a66156c5c18b67178204ec0264045973a00c41c485431bc207b438887090e161c043d1835309c63ab40af85ad1ec62f0467381fd1a1900d65d786fd177a04f45d78b9d006a2f041d1805306160d4c0228bc702f236045c183ef16cd01161a980530712150c6f084e30e121c2c38a878b0f4602446db81fd026e3f5c28c833b07ee343c5e58f631e0d00d6018804100a6021c5c18353006a2f1c6c083271e022d9a01ac4bb088600d46f08b670e1e046c61e8765175100d625d8443071200bc6658e7f1a6e2054384401989da0112009c32f002600d464c401381362cf400c8013023e03fc5e380a101b22f22050c01901d23a7c5d48013023e00ec31181db08ae0e1403b80a102560e8c29680b10b5a16d41ff8bca81630e241d787a30f421f8c396855709a204fa050c0531ade2f0200dc443097633f473e40139706067c00c832f00fa006c74f8ba900263f3438b872b02722d9c0508271020500de1ea8b3e806b1bf400c4013803200d41a3832f00fa004c6ee812507d203ec7c181b4806b00646b48019070a026c01a80371a662cda01bc035003205ac197838500fa004c39a80b1175202dc5bd40358032026c0b58129070a01f41c4830b027a1cd45d48035165a14c41388107194600da01ac019070a01f40b5813d0e6a2ea40298d6f016e2e0406d80d90b6a2e1401a8bca82d704a400c838502d634cc5d8416b8252006402f8b3f00a635bc6518bc2806b134401a413d865e006a058cccd00e202c2094c019024a03fe6b280e980fa0cbc009401980fa0cbc00c4051874603a200cc01b00a2006458440cd83e63b5200ccbbd0032067c029864f071214c40c88b831782117406683811e562ea40f28196819b13245d781231bae3bda060c5a30ddd00660cf80cd00320e240608bc68033067c06684c9011a03fc5f083491f7a006477b8c1916ea04dc6ec8b8e81ff067c0668c991aca0e1c0298c191ade2e0c0a5811916e63ef45ef40cd97ea0e1c06680f317b9033602983491ade2fc40a580cd17122fe409c84cd1ded03a622d85410215030629c85091a861e640be831a80a3006c7b480e900a22bc458d8b25099204a2028c0c100a22ef42648129179101461c0838906162d545a685b1045a132474b8b310f463cac66e87e3168601440fc8ca481832cf402980ff0992193c0608129830a384a091cbaf1f7a2d9a060c4c900a62f8c0608b9106923ef477b8d6f16ee04dc5208bfc81ff2f745fb834901b103a67b4801b071203a407f8b2316362c945788d43068e)))) (q (q (ReplayFast.packedGroup 6 0xb0c283805b007e14e41a887f708023a0431b8377065a02e405e8f9680eb14e41cf802700e226e42d682df1eba005402281f300a63f3c5f982f1007e016c1a8807501de01ec0b487390f4e03141d8407b871633c41d84071808a00fc02d835100ca3bfa013c045002a07cc0298071032a062403d80911896009a048c65904ea0afa03dc045039a073c1cf806e80e3011400a805302e6141c012804503e600fc02d83511e1201943fb80750802039407b8e810cb21a3c13a8c4b06460afa037c3510031014e022801500de016c2b58365073e14e41a8806500321fdc2008e810d1e014a037c04500d308dc11c836906a20242031c57300bb19a427d405984c6036a028c2e51eb900862618f6a8033018c6da8242802b01140b9839f0a72005403b83871aca07d46b180190296037c22c8051025e02dc74085db063608a42fe802100de345200cc015008a35941c380771ac607d40b9839f0a72016400c812f09ae00942308507016e0c6c01085fd0be601bc6444059808a026c1c380771ac607d41cf80430192054c02c805d1bca3904051830106a20e7c02d872f00ca165c2ce82ef1ae601ea02ec39f00b6358c0a180271d02063403483c100e21fda02cc1f5070e01dc29c831b020e15d201bc351067d005600a805d0129009e02d803f0056031c6b1401580b2016c022803f002a009c0ca8f41006d009e02c8045007e00542838173073e02542dc8561004a04cc0138f1d1c09025602280150a72027403c80a906a20194048c0f700f7016c01f80750fee06240758f6680b3016402e80f480b301640228015032a3c22034c03f014d0166022805900b60054098803d03123c2202cc045002a141c03485b90ac60fe430c8027808a05cc2838561004a158c2dc809d029a009c05180c909ae14ec02c4069802a01140348e8507f201140718539048602a404e4069808a064c784405d8b720c02012c07b013100862b3856501b2068200bc0650255005600b8045002a017403780210ace068412f8c7c80430054010801700ba016c03887f7083e10641cf872f0b3604d418080251795017600a80710a72019404e80a901ed008600a8017008a05cc1cf85390b72024402e865b0ca232fc01f805b00de01c40d281a10e5e1fdc2ed80210ade01a202ec5b900b601c403287f701c2106402e409199c21f6404e405d8de61bdc3448cf2802b14e400a80cf0aca159c0228095007e005c0e78c7d034e008468c8073073e1cbc2dc80c30122017404e40c38186033e04a809d00b601cc3fb839f0e5e01140e785390152386a00ac017026a005205fc0e500550006022818b013a008c03c81570001005600a85b90602005c05f8261002a16e41cf80950d2601cc397859b17961d9c0678ba9052e28c43548a34819f27dc4fa869d13e503161c78b4e817f011400a85b9073e0c0404e80c3012a073c039872f0b3a166c02e802309ae31ec05f8bdb099a3e72061c09d073e011404a81cf00e6073468d8fb70e5d0256022803f00b600da00ac57300b6011401f8017026a027404a8539002a02a61cf80ed1eb902560c7803786a201d200ac0450ae615c41b28369073e05cc00a835100b635ec72d80e50211005601b87f3018a16a42d285cf012a034400a80a90cc900de0898115028e3d9c00a4025804a3e72000c0790ad2000401b814c817f172c4ec89dd0516276a051c39f0b36048a024c9a11436286450e810f1399009629390171461005e012804501ea16e400b822900923c240c3805b013a01bc03c814f0056135c05f8f96804b005c0228223004a0e7c04e802300f2081c05180fc804b01141118f09039a01cc0954017802e044400b80250262052404e4025802e03d47848045009216e417282ed06020274039806f029e396c71780cf09ae104401281a70ace01642e5813b13b605844b94017808a012402d80f9026201ec052803d1022005c061810d1e1234d47b3410d81ea011429c804901f204c403d80a51022043468c85690342073c1a8812a81eb016c29c839f027a03b407a413d808a016c78481cd039e01cc3fb8407048504ee09d8ac7159d04ee09d8295051e2b2209dcac105162b0a07cc0f9039a073c12180e380b6038a07cc049034a00940b880cb01f235ca088c05b01eb082404e40ed85da0ba42d440e38146101c07a80e301d903466a78110814f029c1ef80d080b32f545ed84c100b103f602488110486018c20380fd01d9005e00b8e8319bd04ae79280630fed041e2dc8090818b1fcc75a827c80bb053c1cf85230b3a017205bc57518e63d0a021c04302323b9a04ccd4f1ac501fe1fb849a809f09740e84045973a011404d804500aa013c07f8b0900fe100c1a887f707ee2e0c5e08e070716368203fc0ff008a01540278b0906a21fdc1fb8031074e01e429c80990716130c03f87090f363d4c5c1409986a2100c5d6837f1a52354437e8d81079211045dd8b6509923892027c013009e024e2018bb8809f024c01c8045016e03fc02a8b09177a2f04264838b088637547fd834716ce0bfc032804e812701141d3853901fe041c5d7404f82ea00f2022cb3d01fe027403b803b008a3f540a285c71fee2e0c5e08ba909861fbc39987a10162059c65e8e4d01262f2a022c045013a03fc0278403063214e41c380771a32110404c8bbd17822e0c26487ef0ede) (q (ReplayFast.packedGroup 6 0x10401684c9005e01f4201800500e201440268e7f1d2e000c018809d0f4616ec66e872b00321a6c26b8025178634e46c4806d07922e4c5d28e7b16f100be0208061005b01145e4834f06fe349c28284ff00823ed404e80770056176c201805d1a8a00b42d685b317962f0459e86510f963c6c3a7802e805b13247da83c9080600b41d887a319ba374c1a7837f1a4e141427f8041013a01dc01585db00ba01a42768d4500de3f9c2b180e71e0a0d7402580431701012e3d487d10f461cfc5cd8b3b16ca012c5c0406f88e6285c31c80851e3501a61a7837f1a4e3ed402d8425081a3bac32f4061800a2f34201800500c2026c2dd807316410186201806f0806001403884c9069e0ec404e87a31cd616ec66e83c90032374c34d84d7004a039c50b811d171901761a78e6b182e016c668833f18220182027c00517e9012e10180b30b2a2f5433b8164800b0014201802d0a86014c01083b10f4633743f1809d0b760064025869b177e2eec59c84d70cf2050452a8e4715d5012e2a185bb00320d3c73583c9009612f45e2404b8a860d3c60b85bb09da076400c401781061c2c3d184c907620d541ab804a800b150c1a7809b1f8a14642018051009e16ec01083b1003201a400b8bc5000a2efa00bc02107621e8c3858de10a86006434d84d70f521f443f1852f002e3c2c2c9805d17762e6c5d481fd088e020c0ec87f51702076c27680ac80c3104c32f404b8082388c0414045869a396c200804b06fe01841d08079008a0ca203fc1dd1e2900361388139001901ee06980ab04321d4400380b480eb38643e5400d8a6e080c04587170e561d3c0068102805f076c017404f871a0e2c5e24045809e0112039c06d003101c61c6844c80df16b42d9801880db02ec2d9801680d32c3400b8b0680cb00045e340538b5a16d400c40518b5a174400c40498e2a05040288048801314dc00440518b1a38ea027c37f0a0a35640404011888e14dc0eb81dd0e0200443b44049888638a2016c38b0059011e0098be4808b0cfc00e80be805b0e3c5a8401b80b600ec03b8f0901f604640528151019604840274019978e006c37e8bbd01fe006c00c8bc1069a39ac1e480e7008a3d9200dcbaf00be2f0400c801b01fe2ef40338bcb028200b426a84c307162d9c0248153170629543988f6507ee011a024c38509aa047c02c8f65142d00d638a808a805b0d4426a8125005a03ec7848ddd1a7e324c7e1401b80362f0407f804900a22cdc5d98fef001600d2028c3090976110c7168bc8806b14c401a4049808e0fdc5d7806706120e2c0a085311b7d011e02d8128805f2cf45e48beb173900665848bc11796011c04e805f01fe006c37e802100922ef4002844306a23f1428c832f07163d945b38019199600bc7128cb9173a1c4c0ce83d3079a0d2c31d854b0a8e1e3c0b6870680930d4472d84071f8a34cc1f6811b1e12014c1b38cc50372012460880510fb207440aa82f901821fd200dc05f175d0016261838b1d5a383c00d85490009018e5de844309763fec5b34047978210740d78ba9177a2c240f384430976011a02ec94b1c59016626a82ff01b9001600280348057016c1df83bb061e00aa029c34f1f8a016c626801907da304466240519cb639d42008654808f30fc3b240158742018472d8fc51c2e103420984e1002a025a022c3811a520f741a78fb91e06011c03b82ff008a0222024c0411a520cac1b0880b19a10116281805b0c021fdc035803780b6104c07281171fd5006602d83530fee101c200801907d6104c6768feb01523d9a00cc353073e01946948cc506ce01a40548018802b050c20686ed0c5e0054085402d89aa049a013c0011791009618080d515a5005e1d080610cf20e2c26087a1002e16443cd81fd0a321fd42508344804701f404e4017874201842d984c1072e19e43d487a10b221f443cd85191a4a0d141ae807e8003004c0008bb8802b18c42ed83c1077a10ea000c403000200540228017015e3f1c0fa809c802f011400a838302e614e400b83008003312c29c8045073e05cc00a85c700460e0c02d8d111a3211542298e81005a15c40128579019216b43f5844106a2323439787f70b3a0fdc3fa81370002063c3038417004e068c09d402797aa027c5ed40018a7200541c18571073e0d44397859d0af2011418d805b007e171c7028c4d0002181a012c45508a63a0418d809c8047011400a838302e614e400bc0a11d3e141c3f5814d013900562018539008a00540128027009201640438bf309ae0e7c0b18037002e0b7c01140499aca0ad418d403780b2021c0f981770342033462d8c7f055a15cc65a8048804f00540128027006e011402d81f3073e01cc39787f700a60f04028805d0aca358c0a68c4880bb14e42ba80a9070e0272028c04503e615cc2ce805080a701140f9817300c6167402e8051808a07cc1cf85390636027401180ad00a20afc09682c0806f0e7c00a8027004a016c01b804503e600fc1cf81730a720d44397840100c639cc2cd865904ea3cc431b4027808a005401281f300da0e7c03881cf00dd005e02281f3073e016c7b381cf02e614e4039872f0fee005c20480630b3a008c03b83871e560c6c06b8d62804b100c02281730a0e014c012801503e63f3c1cf853909ae009c2728075032a073c0c485ef06060b6c17089b90abe) (ReplayFast.packedGroup 4 0x2e0416c80d3175100be5828049160d0016009838f0032100c5818047020200ec74b82d90009001e04680230032004c0168b0900763f545d48093000e32f43d1874f01a5001e00c803b1faa2ea41c7808d01a6077405587510e020e6c003871f0f5204e41d8803502ba3e8a016c013172e100c01640058f461d3c002402d97363fb40148b9a80332f1c00c800300cd006600c808d004500a60a0808a8033000c033802b004a2c240298bc1197a1e8c1c5830900322ef42218db08033014c5e08cbd0f421eac39d87a30e5600bc74f814100be03fc00c8b6700521fbc5c1401997520e142618da702ce02c45c180d50032047c016403596ca00a45c0402f80a63db45e08b9d197a1e8c3f18720805b01642dd402580062eba00bc3e7180d000e00b80650005005e00180010056014c0128017000600040158053004a1bf45dd8bff1979005e0f380168057100c07f40259ed203fc0128003013a0e7c668852100b60d3c3fb804100ee0e0460b8e6b0a1600ac02b806b1f7200da012c003073e3344290834f0002010404483810139000e37e800301fd00160bb80e917d5000e0208005008a000c5fb8005069e0dfc693809d09da01a46a2840300062e6459c80211776050401a873d1b022d8c59c820f040602cc5238ba901e6054a002c04f0007))) (q (ReplayFast.packedGroup 3 0xe3c0048b98801f00ac0028013071e006400783090052007c5cd8bb7160e00b46c1801b175200445c0402d807600e400c8b6507a204145c082d900f62ea2014c00f061200ac010838f00322e645dd8b05028214dc045839b0e2e07743ca8ba9089203cc5bf400f805600140108013071e000c5d58bad17722c040a0801f0016003c1868359011e34b41a58b7b0f1e006c6228b6107f603c46ba4021871e00840048b9c804300ac00c8b0900763f545d48b9d00fe2f02002c005000f009c00c4005811a008c0168007071e001401083b10f421c540148007005a00141c7802107621e84017803b0f461d3c00c8bbb0ec2) (q (ReplayFast.packedGroup 2 0x13542d68dc9002e00546ed40059612026c001cb3d000e02340118003004a0c240098bbd1772100c29b80751781000e00c8003161207d469d803f1d3a2ea40068b82800700640138005071e00ac007801100060c2400f80091735000e008800f005600141c78003172a2eb4018801f0016205a008c00f0042) (ReplayFast.packedGroup 1 0x38005071a006400080250066000c03c805500262ee4201835107422f0400e84c30fa601b45c18bcb007a018c707838308ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22939 : (runProg 6 (evenMask 217) (s22939,get4 s22939 0) p22939).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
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
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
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
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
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
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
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
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h14 h16 h24 h38 h52 h68 h72 h80 h85 h88 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6477 u24 24) u52 52) u88 88) u116 116)
  have u89 := (R (R (R (R Z6478 u24 24) u52 52) u88 88) u116 116)
  have u59 := (R (R (R (R Z6479 u24 24) u52 52) u88 88) u116 116)
  have u123 := (R (R (R (R Z6480 u24 24) u52 52) u88 88) u116 116)
  have u21 := (R (R (R (R (R Z7574 u24 24) u52 52) u85 85) u88 88) u116 116)
  have u40 := (R (R (R (R (R Z7663 u24 24) u52 52) u88 88) u104 104) u116 116)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s22939 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3861,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 Z1162 21),(R Z5155 u14 14),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u108 Z2198 108),(R (R Z7849 u52 52) u116 116),(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u121 Z2980 121)⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4224,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1498 u85 85) u89 89),Z5416,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,Z2376,(R Z3237 u59 59)⟩,⟨⟨Z618,Z4516,Z618,Z618⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z6972 u24 24) u88 88),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,Z2574,Z3326⟩,⟨⟨Z906,(R Z5059 u14 14),Z906,Z906⟩,⟨(R u101 Z1938 101),(R (R Z7338 u24 24) u88 88),(R u101 Z1938 101),(R u101 Z1938 101)⟩,Z2810,Z3633⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3884,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1344,(R Z5180 u14 14),Z1344,Z1344⟩,(R u108 Z2260 108),(R u57 Z3112 57)⟩,⟨⟨(R u1 Z411 1),Z4292,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1531,Z5507,Z1531,Z1531⟩,Z2407,Z3267⟩,⟨⟨Z707,Z4580,Z707,Z707⟩,⟨(R Z1735 u38 38),Z7028,(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2632,Z3417⟩,⟨⟨Z931,(R Z5081 u14 14),Z931,Z931⟩,⟨(R u101 Z1997 101),Z7516,(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z2841,Z3689⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4116,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u91 Z1390 91),Z5217,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2276,Z3173⟩,⟨⟨Z497,Z4368,Z497,Z497⟩,⟨Z1550,Z5591,Z1550,Z1550⟩,(R u40 Z2443 40),Z3283⟩,⟨⟨(R u16 Z733 16),Z4640,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1814,(R (R Z7116 u24 24) u88 88),Z1814,Z1814⟩,(R u101 Z2740 101),Z3495⟩,⟨⟨Z989,(R Z5099 u14 14),Z989,Z989⟩,⟨(R u121 Z2102 121),(R (R (R (R Z7678 u24 24) u52 52) u88 88) u116 116),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R (R (R Z2911 u88 88) u104 104) u116 116),Z3741⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4162 u14 14),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z1424 91),Z5321,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u101 Z2322 101),Z3198⟩,⟨⟨(R u91 Z548 91),Z4444,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1586 91),Z5785,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u121 Z2516 121),Z3305⟩,⟨⟨(R u16 Z796 16),Z4700,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u101 Z1889 101),(R (R Z7228 u24 24) u88 88),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2791,Z3570⟩,⟨⟨(R u21 Z1102 21),(R Z5129 u14 14),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2148,(R (R Z7763 u52 52) u116 116),Z2148,Z2148⟩,(R u57 Z2948 57),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3866,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1194,(R Z5161 u14 14),Z1194,Z1194⟩,Z2211,Z3052⟩,⟨⟨(R u72 Z289 72),Z4244,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1502,Z5428,Z1502,Z1502⟩,Z2380,Z3246⟩,⟨⟨(R (R Z643 u5 5) u14 14),Z4532,(R (R Z643 u5 5) u14 14),(R (R Z643 u5 5) u14 14)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R (R (R Z6978 u24 24) u52 52) u88 88) u116 116),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2586,Z3372⟩,⟨⟨Z913,(R Z5065 u14 14),Z913,Z913⟩,⟨(R u40 (R u37 Z1959 37) 40),(R (R Z7384 u52 52) u116 116),(R u40 (R u37 Z1959 37) 40),(R u40 (R u37 Z1959 37) 40)⟩,Z2817,Z3641⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4060,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1353,(R Z5185 u14 14),Z1353,Z1353⟩,(R u108 Z2264 108),(R u121 Z3136 121)⟩,⟨⟨(R u65 Z443 65),Z4312,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1536,Z5526,Z1536,Z1536⟩,Z2427,Z3271⟩,⟨⟨Z717,Z4592,Z717,Z717⟩,⟨Z1761,Z7048,Z1761,Z1761⟩,(R (R Z2644 u116 116) u123 123),Z3441⟩,⟨⟨Z935,(R Z5086 u14 14),Z935,Z935⟩,⟨(R u40 Z2028 40),(R (R (R (R Z7639 u24 24) u52 52) u88 88) u116 116),(R u40 Z2028 40),(R u40 Z2028 40)⟩,Z2856,Z3694⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4130 u14 14),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u27 Z1396 27),Z5229,(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u37 Z2291 37),Z3180⟩,⟨⟨Z504,Z4392,Z504,Z504⟩,⟨(R u27 Z1558 27),Z5656,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u40 (R u16 Z2450 16) 40),Z3293⟩,⟨⟨Z764,Z4656,Z764,Z764⟩,⟨(R u40 Z1819 40),(R (R Z7141 u52 52) u116 116),(R u40 Z1819 40),(R u40 Z1819 40)⟩,Z2762,Z3512⟩,⟨⟨(R (R (R Z1014 u4 4) u24 24) u52 52),(R Z5106 u14 14),(R (R (R Z1014 u4 4) u24 24) u52 52),(R (R (R Z1014 u4 4) u24 24) u52 52)⟩,⟨Z2117,(R (R (R (R Z7683 u24 24) u52 52) u88 88) u116 116),Z2117,Z2117⟩,(R u57 Z2924 57),Z3747⟩⟩,⟨⟨⟨(R u68 Z175 68),(R Z4176 u14 14),(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R u91 Z1428 91),Z5354,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2332,Z3202⟩,⟨⟨(R u91 Z557 91),Z4460,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1596 91),Z5840,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u121 Z2532 121),Z3309⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),Z4716,(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨(R u101 Z1893 101),(R (R Z7244 u52 52) u116 116),(R u101 Z1893 101),(R u101 Z1893 101)⟩,Z2795,Z3578⟩,⟨⟨Z1112,(R Z5134 u14 14),Z1112,Z1112⟩,⟨(R u108 Z2156 108),(R (R Z7787 u52 52) u116 116),(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u57 Z2952 57),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3875,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1198 u85 85) u88 88),(R Z5165 u14 14),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,(R u108 Z2252 108),(R (R (R Z3077 u44 44) u52 52) u59 59)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4260,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1509,Z5463,Z1509,Z1509⟩,Z2389,(R Z3258 u123 123)⟩,⟨⟨Z666,Z4548,Z666,Z666⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6997 u52 52) u116 116),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R Z2590 u116 116),Z3378⟩,⟨⟨Z921,(R Z5070 u14 14),Z921,Z921⟩,⟨(R u37 Z1969 37),(R (R Z7393 u52 52) u116 116),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2827,Z3656⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4084,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1357 u89 89),(R Z5190 u14 14),(R Z1357 u89 89),(R Z1357 u89 89)⟩,(R u108 Z2268 108),(R u121 Z3143 121)⟩,⟨⟨Z475,Z4332,Z475,Z475⟩,⟨Z1540,Z5557,Z1540,Z1540⟩,Z2431,Z3275⟩,⟨⟨(R Z721 u80 80),Z4608,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1773,(R (R Z7064 u52 52) u116 116),Z1773,Z1773⟩,(R u37 (R u21 Z2710 21) 37),Z3449⟩,⟨⟨(R u27 Z954 27),(R Z5090 u14 14),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u40 (R (R Z2035 u8 8) u38 38) 40),(R (R Z7649 u24 24) u88 88),(R u40 (R (R Z2035 u8 8) u38 38) 40),(R u40 (R (R Z2035 u8 8) u38 38) 40)⟩,(R u40 Z2862 40),Z3713⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4140 u14 14),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u27 Z1400 27),Z5276,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u101 Z2304 101),Z3186⟩,⟨⟨Z509,Z4408,Z509,Z509⟩,⟨(R u27 Z1565 27),Z5716,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2464,Z3297⟩,⟨⟨(R Z771 u80 80),Z4668,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u108 (R u68 Z1853 68) 108),Z7165,(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,Z2771,Z3521⟩,⟨⟨(R (R Z1037 u88 88) u116 116),(R Z5111 u14 14),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨Z2135,(R (R Z7701 u52 52) u116 116),Z2135,Z2135⟩,(R u121 Z2932 121),Z3756⟩⟩,⟨⟨⟨(R u72 (R u68 Z185 68) 72),Z4192,(R u72 (R u68 Z185 68) 72),(R u72 (R u68 Z185 68) 72)⟩,⟨(R u21 Z1455 21),Z5380,(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R (R Z2353 u14 14) u38 38),Z3208⟩,⟨⟨(R u16 Z566 16),Z4476,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1606,(R (R Z6897 u52 52) u116 116),Z1606,Z1606⟩,Z2551,Z3313⟩,⟨⟨(R u65 Z859 65),Z4732,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1898 101),(R (R Z7279 u52 52) u116 116),(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2800,Z3594⟩,⟨⟨Z1138,(R Z5141 u14 14),Z1138,Z1138⟩,⟨Z2161,(R (R Z7833 u52 52) u116 116),Z2161,Z2161⟩,(R u57 Z2956 57),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1324,(R Z5175 u14 14),Z1324,Z1324⟩,(R u108 Z2256 108),(R (R Z3100 u116 116) u123 123)⟩,⟨⟨Z352,Z4276,Z352,Z352⟩,⟨Z1518,Z5491,Z1518,Z1518⟩,Z2401,(R Z3263 u123 123)⟩,⟨⟨Z702,Z4564,Z702,Z702⟩,⟨Z1712,Z7022,Z1712,Z1712⟩,Z2594,Z3385⟩,⟨⟨Z926,(R Z5074 u14 14),Z926,Z926⟩,⟨(R u37 Z1973 37),(R (R Z7506 u24 24) u88 88),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2834,Z3665⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4100,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z1380 91),Z5205,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u108 Z2272 108),Z3158⟩,⟨⟨Z486,Z4348,Z486,Z486⟩,⟨Z1544,Z5570,Z1544,Z1544⟩,Z2435,Z3279⟩,⟨⟨(R u16 Z726 16),Z4624,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1788,(R (R Z7112 u24 24) u88 88),Z1788,Z1788⟩,(R u101 Z2729 101),Z3472⟩,⟨⟨(R u91 Z971 91),(R Z5095 u14 14),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u57 Z2080 57),(R (R (R (R Z7656 u24 24) u52 52) u88 88) u116 116),(R u57 Z2080 57),(R u57 Z2080 57)⟩,Z2887,Z3719⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4150 u14 14),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u27 Z1404 27),Z5310,(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u101 Z2313 101),Z3193⟩,⟨⟨(R u27 Z518 27),Z4424,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1572 27),Z5767,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u57 Z2490 57),Z3301⟩,⟨⟨(R Z775 u80 80),Z4684,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u37 Z1882 37),(R (R Z7203 u24 24) u88 88),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R Z2778 u38 38),Z3564⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R Z5115 u14 14),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R Z2143 u44 44),(R (R Z7728 u52 52) u116 116),(R Z2143 u44 44),(R Z2143 u44 44)⟩,(R u121 Z2942 121),Z3776⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4208,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1489,Z5397,Z1489,Z1489⟩,Z2368,Z3219⟩,⟨⟨(R u68 Z605 68),Z4500,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1645,Z6912,Z1645,Z1645⟩,(R Z2563 u52 52),Z3317⟩,⟨⟨Z894,Z4979,Z894,Z894⟩,⟨(R u101 Z1903 101),Z7290,(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z2804,Z3616⟩,⟨⟨(R (R Z1145 u85 85) u88 88),(R Z5148 u14 14),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z7839 u52 52) u116 116),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,(R u121 Z2976 121),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3862,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 Z1164 21),(R Z5156 u14 14),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u108 Z2201 108),(R (R Z7850 u52 52) u116 116),(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u121 Z2981 121)⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38),Z4228,(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38)⟩,⟨(R (R Z1499 u85 85) u89 89),Z5421,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,Z2377,Z3239⟩,⟨⟨(R (R Z639 u5 5) u14 14),Z4520,(R (R Z639 u5 5) u14 14),(R (R Z639 u5 5) u14 14)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z6973 u24 24) u88 88),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,Z2577,Z3337⟩,⟨⟨Z908,(R Z5061 u14 14),Z908,Z908⟩,⟨(R u101 Z1939 101),(R (R (R (R Z7339 u24 24) u52 52) u88 88) u116 116),(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2811,Z3635⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3885,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1347,(R Z5181 u14 14),Z1347,Z1347⟩,(R u108 Z2261 108),(R u57 Z3116 57)⟩,⟨⟨(R u65 Z434 65),Z4300,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1532,Z5508,Z1532,Z1532⟩,Z2414,Z3268⟩,⟨⟨Z714,Z4584,Z714,Z714⟩,⟨(R Z1737 u38 38),(R (R Z7031 u52 52) u116 116),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2639,Z3432⟩,⟨⟨Z932,(R Z5082 u14 14),Z932,Z932⟩,⟨(R u101 Z1998 101),Z7558,(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2850,Z3690⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4120,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5219,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,(R u37 Z2278 37),Z3174⟩,⟨⟨Z498,Z4380,Z498,Z498⟩,⟨Z1551,Z5601,Z1551,Z1551⟩,(R u40 (R u16 Z2444 16) 40),Z3284⟩,⟨⟨Z737,Z4644,Z737,Z737⟩,⟨Z1815,(R (R Z7124 u52 52) u116 116),Z1815,Z1815⟩,Z2753,Z3508⟩,⟨⟨(R (R Z1011 u24 24) u52 52),(R Z5100 u14 14),(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨(R u121 Z2106 121),(R (R Z7679 u24 24) u88 88),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z2915 57),Z3742⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4164 u14 14),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1425 91),Z5324,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2325,Z3199⟩,⟨⟨(R u91 Z550 91),Z4448,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1590 91),Z5787,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u121 Z2519 121),Z3306⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),Z4704,(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨(R u101 Z1890 101),(R (R Z7232 u24 24) u88 88),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2792,Z3572⟩,⟨⟨(R u21 Z1103 21),(R Z5131 u14 14),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z2150,(R (R Z7764 u52 52) u116 116),Z2150,Z2150⟩,(R u57 Z2949 57),Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3868,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z5162 u14 14),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,(R Z2222 u123 123),(R (R (R Z3073 u44 44) u52 52) u59 59)⟩,⟨⟨Z298,Z4248,Z298,Z298⟩,⟨Z1504,Z5451,Z1504,Z1504⟩,Z2381,Z3247⟩,⟨⟨Z647,Z4536,Z647,Z647⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6979 u24 24) u88 88),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2587,Z3373⟩,⟨⟨Z914,(R Z5066 u14 14),Z914,Z914⟩,⟨(R u40 (R u37 Z1960 37) 40),(R (R Z7388 u52 52) u116 116),(R u40 (R u37 Z1960 37) 40),(R u40 (R u37 Z1960 37) 40)⟩,Z2819,Z3642⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4072,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1354 u89 89),(R Z5187 u14 14),(R Z1354 u89 89),(R Z1354 u89 89)⟩,(R u108 Z2265 108),(R u121 Z3137 121)⟩,⟨⟨(R u65 Z450 65),Z4320,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1537,Z5529,Z1537,Z1537⟩,Z2428,Z3272⟩,⟨⟨(R Z718 u80 80),Z4596,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1762,(R (R Z7049 u52 52) u116 116),Z1762,Z1762⟩,(R Z2646 u123 123),Z3443⟩,⟨⟨Z936,(R Z5087 u14 14),Z936,Z936⟩,⟨(R u40 (R Z2032 u38 38) 40),(R (R Z7646 u24 24) u88 88),(R u40 (R Z2032 u38 38) 40),(R u40 (R Z2032 u38 38) 40)⟩,Z2858,Z3696⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4132 u14 14),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u27 Z1397 27),Z5233,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u37 Z2294 37),Z3181⟩,⟨⟨Z506,Z4396,Z506,Z506⟩,⟨(R u27 Z1559 27),Z5671,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u16 Z2451 16),Z3294⟩,⟨⟨Z765,Z4659,Z765,Z765⟩,⟨(R (R (R Z1842 u4 4) u44 44) u52 52),Z7143,(R (R (R Z1842 u4 4) u44 44) u52 52),(R (R (R Z1842 u4 4) u44 44) u52 52)⟩,Z2764,Z3515⟩,⟨⟨(R (R (R Z1015 u4 4) u24 24) u52 52),(R Z5107 u14 14),(R (R (R Z1015 u4 4) u24 24) u52 52),(R (R (R Z1015 u4 4) u24 24) u52 52)⟩,⟨Z2122,(R (R (R (R Z7684 u24 24) u52 52) u88 88) u116 116),Z2122,Z2122⟩,(R u57 Z2926 57),Z3749⟩⟩,⟨⟨⟨(R u68 Z176 68),(R Z4180 u14 14),(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R u91 Z1429 91),Z5356,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2341,Z3204⟩,⟨⟨(R u91 Z558 91),Z4464,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1597 91),Z5849,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2537,Z3310⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4720,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u101 Z1894 101),(R (R Z7253 u52 52) u116 116),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2796,Z3579⟩,⟨⟨Z1113,(R Z5135 u14 14),Z1113,Z1113⟩,⟨(R u108 Z2157 108),Z7789,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u57 Z2953 57),Z3824⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3876,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1199 u88 88),(R Z5171 u14 14),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u108 Z2253 108),(R u108 Z3090 108)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4264,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1511,Z5472,Z1511,Z1511⟩,Z2392,(R Z3259 u123 123)⟩,⟨⟨Z668,Z4552,Z668,Z668⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6998,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R Z2591 u116 116),Z3380⟩,⟨⟨Z922,(R Z5071 u14 14),Z922,Z922⟩,⟨(R u37 Z1970 37),Z7395,(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2829,Z3658⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4088,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1358 u89 89),(R Z5191 u14 14),(R Z1358 u89 89),(R Z1358 u89 89)⟩,(R u108 Z2269 108),(R u121 Z3144 121)⟩,⟨⟨(R Z480 u14 14),Z4336,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1541,Z5558,Z1541,Z1541⟩,Z2432,Z3276⟩,⟨⟨Z722,Z4612,Z722,Z722⟩,⟨Z1782,(R (R Z7083 u24 24) u88 88),Z1782,Z1782⟩,(R u37 Z2712 37),Z3469⟩,⟨⟨(R u91 Z964 91),(R Z5091 u14 14),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u40 (R (R Z2037 u8 8) u38 38) 40),(R (R Z7650 u24 24) u88 88),(R u40 (R (R Z2037 u8 8) u38 38) 40),(R u40 (R (R Z2037 u8 8) u38 38) 40)⟩,(R u40 Z2867 40),Z3715⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4142 u14 14),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u27 Z1401 27),Z5282,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u101 Z2307 101),Z3187⟩,⟨⟨Z510,Z4412,Z510,Z510⟩,⟨(R u27 Z1566 27),Z5734,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u108 Z2467 108),Z3298⟩,⟨⟨(R Z772 u80 80),Z4672,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u108 (R u68 Z1859 68) 108),(R (R Z7167 u52 52) u116 116),(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,(R Z2774 u38 38),Z3524⟩,⟨⟨(R u21 Z1044 21),(R Z5112 u14 14),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2136,(R (R Z7719 u52 52) u116 116),Z2136,Z2136⟩,(R u121 Z2933 121),Z3757⟩⟩,⟨⟨⟨(R u72 (R u68 Z186 68) 72),Z4196,(R u72 (R u68 Z186 68) 72),(R u72 (R u68 Z186 68) 72)⟩,⟨(R Z1470 u25 25),Z5381,(R Z1470 u25 25),(R Z1470 u25 25)⟩,(R (R Z2355 u14 14) u38 38),Z3209⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4480,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u16 Z1622 16),(R (R Z6905 u24 24) u88 88),(R u16 Z1622 16),(R u16 Z1622 16)⟩,Z2558,Z3314⟩,⟨⟨(R u65 Z866 65),(R Z4908 u14 14),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1899 101),(R (R Z7283 u52 52) u116 116),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2801,Z3613⟩,⟨⟨Z1139,(R Z5145 u14 14),Z1139,Z1139⟩,⟨Z2162,Z7836,Z2162,Z2162⟩,(R u121 Z2973 121),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1329 u25 25),(R Z5176 u14 14),(R Z1329 u25 25),(R Z1329 u25 25)⟩,(R u108 Z2257 108),Z3105⟩,⟨⟨(R u72 (R u68 Z380 68) 72),Z4280,(R u72 (R u68 Z380 68) 72),(R u72 (R u68 Z380 68) 72)⟩,⟨Z1527,Z5496,Z1527,Z1527⟩,Z2403,Z3264⟩,⟨⟨Z703,Z4568,Z703,Z703⟩,⟨Z1726,(R (R Z7023 u52 52) u116 116),Z1726,Z1726⟩,(R (R Z2616 u52 52) u59 59),Z3386⟩,⟨⟨Z927,(R Z5076 u14 14),Z927,Z927⟩,⟨(R u37 Z1974 37),(R (R Z7507 u24 24) u88 88),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2837,Z3666⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4104,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u91 Z1381 91),Z5212,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u108 Z2273 108),Z3166⟩,⟨⟨Z488,Z4356,Z488,Z488⟩,⟨Z1545,Z5575,Z1545,Z1545⟩,(R u40 Z2437 40),Z3280⟩,⟨⟨(R u16 Z728 16),Z4628,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1791,(R (R Z7113 u24 24) u88 88),Z1791,Z1791⟩,(R u101 Z2732 101),Z3475⟩,⟨⟨(R u91 Z977 91),(R Z5096 u14 14),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u121 Z2093 121),(R (R Z7673 u24 24) u88 88),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R (R (R Z2908 u88 88) u104 104) u116 116),Z3721⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4152 u14 14),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u91 Z1421 91),Z5317,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u101 Z2316 101),Z3195⟩,⟨⟨(R u27 Z522 27),Z4428,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1580 91),Z5773,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u57 Z2493 57),Z3302⟩,⟨⟨(R u16 Z783 16),Z4688,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u37 Z1883 37),Z7204,(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z2780,Z3566⟩,⟨⟨Z1095,(R Z5116 u14 14),Z1095,Z1095⟩,⟨(R u108 Z2144 108),(R (R Z7729 u52 52) u116 116),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123),Z3780⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4212,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R Z1494 u85 85) u89 89),Z5401,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,Z2369,(R Z3232 u59 59)⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z4504,(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z6913 u52 52) u116 116),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R Z2565 u52 52),Z3319⟩,⟨⟨Z896,Z4988,Z896,Z896⟩,⟨(R u101 Z1904 101),(R (R Z7333 u24 24) u88 88),(R u101 Z1904 101),(R u101 Z1904 101)⟩,Z2805,Z3619⟩,⟨⟨(R Z1147 u88 88),(R Z5150 u14 14),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z2194 u44 44) u59 59),(R (R Z7843 u52 52) u116 116),(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,(R u121 Z2977 121),Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3863,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1173 u24 24),(R Z5158 u14 14),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u108 Z2203 108),(R (R Z7851 u52 52) u116 116),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u72 Z287 72),Z4232,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1500,Z5424,Z1500,Z1500⟩,Z2378,Z3240⟩,⟨⟨(R (R Z640 u5 5) u14 14),Z4524,(R (R Z640 u5 5) u14 14),(R (R Z640 u5 5) u14 14)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z6976 u24 24) u88 88),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,Z2584,Z3339⟩,⟨⟨Z910,(R Z5063 u14 14),Z910,Z910⟩,⟨(R u101 Z1940 101),(R (R Z7341 u24 24) u88 88),(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2813,Z3637⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4052 u14 14),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1350,(R Z5182 u14 14),Z1350,Z1350⟩,(R u108 Z2262 108),(R u57 Z3118 57)⟩,⟨⟨(R u65 Z437 65),Z4304,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1534,Z5522,Z1534,Z1534⟩,Z2418,Z3269⟩,⟨⟨Z715,Z4587,Z715,Z715⟩,⟨Z1755,(R (R Z7032 u52 52) u116 116),Z1755,Z1755⟩,(R (R Z2641 u116 116) u123 123),Z3433⟩,⟨⟨Z933,(R Z5083 u14 14),Z933,Z933⟩,⟨(R u101 Z1999 101),Z7564,(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2853,Z3691⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4124 u14 14),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1394,Z5223,Z1394,Z1394⟩,(R u37 Z2284 37),Z3178⟩,⟨⟨Z499,Z4384,Z499,Z499⟩,⟨Z1553,Z5616,Z1553,Z1553⟩,(R u16 Z2445 16),Z3291⟩,⟨⟨Z739,Z4648,Z739,Z739⟩,⟨Z1817,(R (R Z7133 u52 52) u116 116),Z1817,Z1817⟩,Z2754,Z3509⟩,⟨⟨(R (R (R Z1012 u4 4) u24 24) u52 52),(R Z5101 u14 14),(R (R (R Z1012 u4 4) u24 24) u52 52),(R (R (R Z1012 u4 4) u24 24) u52 52)⟩,⟨(R u121 Z2109 121),(R (R Z7680 u24 24) u88 88),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 Z2916 57),Z3743⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4168 u14 14),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1426 91),Z5341,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2329,Z3200⟩,⟨⟨(R u91 Z554 91),Z4452,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1591 91),Z5788,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u121 Z2523 121),Z3307⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),Z4708,(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨(R u101 Z1891 101),(R (R Z7233 u24 24) u88 88),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2793,Z3574⟩,⟨⟨(R u21 Z1104 21),(R Z5132 u14 14),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u108 Z2154 108),(R (R Z7783 u52 52) u116 116),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u57 Z2950 57),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3873,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z5163 u14 14),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,(R u108 Z2250 108),(R (R Z3074 u52 52) u59 59)⟩,⟨⟨Z300,Z4252,Z300,Z300⟩,⟨Z1505,Z5461,Z1505,Z1505⟩,Z2382,Z3251⟩,⟨⟨Z648,Z4540,Z648,Z648⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6980 u24 24) u88 88),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R Z2588 u116 116),Z3375⟩,⟨⟨Z918,(R Z5067 u14 14),Z918,Z918⟩,⟨(R u40 (R u37 Z1961 37) 40),Z7389,(R u40 (R u37 Z1961 37) 40),(R u40 (R u37 Z1961 37) 40)⟩,Z2821,Z3645⟩⟩,⟨⟨⟨Z35,Z4076,Z35,Z35⟩,⟨(R Z1355 u89 89),(R Z5188 u14 14),(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u108 Z2266 108),(R u121 Z3138 121)⟩,⟨⟨(R Z455 u89 89),Z4324,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨Z1538,Z5549,Z1538,Z1538⟩,Z2429,Z3273⟩,⟨⟨(R Z719 u80 80),Z4600,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1763,(R (R Z7056 u24 24) u88 88),Z1763,Z1763⟩,Z2700,Z3446⟩,⟨⟨(R u27 Z941 27),(R Z5088 u14 14),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u40 (R (R Z2033 u8 8) u38 38) 40),(R (R Z7647 u24 24) u88 88),(R u40 (R (R Z2033 u8 8) u38 38) 40),(R u40 (R (R Z2033 u8 8) u38 38) 40)⟩,Z2859,Z3707⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4134 u14 14),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u27 Z1398 27),Z5255,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u37 Z2296 37),Z3182⟩,⟨⟨Z507,Z4400,Z507,Z507⟩,⟨(R u27 Z1560 27),Z5690,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u40 (R u16 Z2455 16) 40),Z3295⟩,⟨⟨Z768,Z4660,Z768,Z768⟩,⟨(R u108 Z1846 108),(R (R Z7159 u52 52) u116 116),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2766,Z3517⟩,⟨⟨(R u68 Z1018 68),(R Z5108 u14 14),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z2124,(R (R Z7685 u24 24) u88 88),Z2124,Z2124⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59),Z3750⟩⟩,⟨⟨⟨(R u72 (R u68 Z178 68) 72),(R Z4184 u14 14),(R u72 (R u68 Z178 68) 72),(R u72 (R u68 Z178 68) 72)⟩,⟨(R u91 Z1430 91),Z5357,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R Z2350 u38 38),Z3206⟩,⟨⟨Z560,Z4468,Z560,Z560⟩,⟨(R u91 Z1598 91),Z5861,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2541,Z3311⟩,⟨⟨(R u1 Z840 1),Z4724,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u101 Z1895 101),(R (R Z7261 u52 52) u116 116),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2797,Z3589⟩,⟨⟨Z1114,(R Z5136 u14 14),Z1114,Z1114⟩,⟨(R u108 Z2158 108),(R (R Z7791 u52 52) u116 116),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u57 Z2954 57),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3877,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1307,(R Z5172 u14 14),Z1307,Z1307⟩,(R u108 Z2254 108),(R u108 Z3094 108)⟩,⟨⟨(R u72 Z334 72),Z4268,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1513,Z5480,Z1513,Z1513⟩,Z2394,(R Z3260 u123 123)⟩,⟨⟨Z669,Z4556,Z669,Z669⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7004,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2592,Z3382⟩,⟨⟨Z924,(R Z5072 u14 14),Z924,Z924⟩,⟨(R u37 Z1971 37),(R (R Z7502 u24 24) u88 88),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2830,Z3661⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4092,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R Z5192 u14 14),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,(R u108 Z2270 108),(R u121 Z3150 121)⟩,⟨⟨(R Z484 u14 14),Z4340,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1542,Z5566,Z1542,Z1542⟩,Z2433,Z3277⟩,⟨⟨(R Z723 u80 80),Z4616,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1786,(R (R Z7091 u52 52) u116 116),Z1786,Z1786⟩,(R u37 Z2714 37),Z3470⟩,⟨⟨(R u91 Z967 91),(R Z5092 u14 14),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u57 Z2067 57),(R (R Z7654 u24 24) u88 88),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u40 Z2873 40),Z3716⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4144 u14 14),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u27 Z1402 27),Z5294,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u101 Z2310 101),Z3188⟩,⟨⟨Z511,Z4416,Z511,Z511⟩,⟨(R u27 Z1570 27),Z5736,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u108 Z2473 108),Z3299⟩,⟨⟨(R Z773 u80 80),Z4676,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u37 Z1879 37),(R (R Z7168 u52 52) u116 116),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R Z2776 u38 38),Z3540⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R Z5113 u14 14),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R Z2138 u44 44),(R (R Z7723 u52 52) u116 116),(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u121 Z2939 121),Z3763⟩⟩,⟨⟨⟨(R u68 Z191 68),Z4200,(R u68 Z191 68),(R u68 Z191 68)⟩,⟨Z1477,Z5384,Z1477,Z1477⟩,Z2358,Z3210⟩,⟨⟨(R u68 Z593 68),Z4488,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R Z1628 u24 24),Z6906,(R Z1628 u24 24),(R Z1628 u24 24)⟩,Z2560,Z3315⟩,⟨⟨(R (R Z878 u85 85) u89 89),(R Z4909 u14 14),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u101 Z1901 101),(R (R Z7287 u52 52) u116 116),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2802,Z3614⟩,⟨⟨Z1140,(R Z5146 u14 14),Z1140,Z1140⟩,⟨Z2168,(R (R Z7837 u52 52) u116 116),Z2168,Z2168⟩,(R u121 Z2974 121),Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3882,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1330 u25 25),(R Z5177 u14 14),(R Z1330 u25 25),(R Z1330 u25 25)⟩,(R u108 Z2258 108),(R u57 Z3106 57)⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),Z4284,(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨Z1528,Z5498,Z1528,Z1528⟩,Z2404,Z3265⟩,⟨⟨Z705,Z4572,Z705,Z705⟩,⟨(R Z1733 u38 38),Z7024,(R Z1733 u38 38),(R Z1733 u38 38)⟩,(R (R Z2618 u52 52) u59 59),Z3390⟩,⟨⟨Z929,(R Z5078 u14 14),Z929,Z929⟩,⟨(R u101 Z1995 101),(R (R (R (R Z7508 u24 24) u52 52) u88 88) u116 116),(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2839,Z3668⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4108,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u91 Z1387 91),Z5213,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u108 Z2274 108),Z3167⟩,⟨⟨Z492,Z4360,Z492,Z492⟩,⟨Z1546,Z5576,Z1546,Z1546⟩,Z2438,Z3281⟩,⟨⟨(R u16 Z729 16),Z4632,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1799,(R (R (R (R Z7114 u24 24) u52 52) u88 88) u116 116),Z1799,Z1799⟩,(R u101 Z2734 101),Z3488⟩,⟨⟨(R u91 Z980 91),(R Z5097 u14 14),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u121 Z2096 121),(R (R (R (R Z7674 u24 24) u52 52) u88 88) u116 116),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R (R Z2909 u88 88) u104 104),Z3722⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4156 u14 14),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z1422 91),Z5318,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u101 Z2317 101),Z3196⟩,⟨⟨(R u27 Z531 27),Z4432,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1584 91),Z5778,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u57 Z2499 57),Z3303⟩,⟨⟨(R u16 Z784 16),Z4692,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u37 Z1885 37),Z7205,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2781,Z3568⟩,⟨⟨(R u21 Z1100 21),(R Z5125 u14 14),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u108 Z2145 108),(R (R Z7755 u52 52) u116 116),(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z2946,Z3784⟩⟩,⟨⟨⟨Z247,Z4216,Z247,Z247⟩,⟨(R (R Z1495 u85 85) u89 89),Z5406,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,Z2371,(R Z3233 u59 59)⟩,⟨⟨(R u108 Z607 108),Z4508,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1654 u88 88),Z6914,(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R Z2567 u52 52),Z3322⟩,⟨⟨Z898,Z5020,Z898,Z898⟩,⟨(R u101 Z1936 101),(R (R Z7334 u24 24) u88 88),(R u101 Z1936 101),(R u101 Z1936 101)⟩,Z2806,Z3620⟩,⟨⟨Z1148,(R Z5151 u14 14),Z1148,Z1148⟩,⟨(R (R Z2195 u44 44) u59 59),(R (R Z7844 u52 52) u116 116),(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,(R u121 Z2978 121),Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3864,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1193,(R Z5159 u14 14),Z1193,Z1193⟩,(R u108 Z2205 108),Z2998⟩,⟨⟨(R u72 Z288 72),Z4240,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1501,Z5425,Z1501,Z1501⟩,Z2379,Z3245⟩,⟨⟨(R (R Z642 u5 5) u14 14),Z4528,(R (R Z642 u5 5) u14 14),(R (R Z642 u5 5) u14 14)⟩,⟨Z1659,(R (R Z6977 u24 24) u88 88),Z1659,Z1659⟩,Z2585,Z3341⟩,⟨⟨Z911,(R Z5064 u14 14),Z911,Z911⟩,⟨(R u101 Z1941 101),(R (R Z7358 u52 52) u116 116),(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2815,Z3639⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4056,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1351,(R Z5184 u14 14),Z1351,Z1351⟩,(R u108 Z2263 108),(R u121 Z3132 121)⟩,⟨⟨(R u65 Z441 65),Z4308,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1535,Z5525,Z1535,Z1535⟩,Z2424,Z3270⟩,⟨⟨Z716,Z4588,Z716,Z716⟩,⟨Z1760,Z7039,Z1760,Z1760⟩,(R (R Z2642 u116 116) u123 123),Z3437⟩,⟨⟨Z934,(R Z5084 u14 14),Z934,Z934⟩,⟨(R u101 Z2000 101),Z7565,(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2855,Z3692⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4128 u14 14),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u27 Z1395 27),Z5228,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u37 Z2285 37),Z3179⟩,⟨⟨Z501,Z4388,Z501,Z501⟩,⟨(R u27 Z1554 27),Z5636,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u40 Z2449 40),Z3292⟩,⟨⟨Z761,Z4652,Z761,Z761⟩,⟨Z1818,Z7140,Z1818,Z1818⟩,Z2755,Z3510⟩,⟨⟨(R (R Z1013 u4 4) u52 52),(R Z5103 u14 14),(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨Z2112,(R (R (R (R Z7682 u24 24) u52 52) u88 88) u116 116),Z2112,Z2112⟩,(R u57 Z2923 57),Z3746⟩⟩,⟨⟨⟨(R u72 (R u68 Z172 68) 72),(R Z4172 u14 14),(R u72 (R u68 Z172 68) 72),(R u72 (R u68 Z172 68) 72)⟩,⟨(R u91 Z1427 91),Z5353,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2330,Z3201⟩,⟨⟨(R u91 Z555 91),Z4456,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1592 91),Z5815,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u121 Z2529 121),Z3308⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),Z4712,(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨(R u101 Z1892 101),(R (R (R (R Z7234 u24 24) u52 52) u88 88) u116 116),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2794,Z3577⟩,⟨⟨(R u21 Z1105 21),(R Z5133 u14 14),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u108 Z2155 108),Z7784,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u57 Z2951 57),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3874,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1197 u85 85) u88 88),(R Z5164 u14 14),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,(R u108 Z2251 108),(R (R (R Z3076 u44 44) u52 52) u59 59)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4256,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1507,Z5462,Z1507,Z1507⟩,Z2388,Z3252⟩,⟨⟨Z665,Z4544,Z665,Z665⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z6988 u52 52) u116 116),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R Z2589 u116 116),Z3376⟩,⟨⟨Z920,(R Z5069 u14 14),Z920,Z920⟩,⟨(R u40 (R u37 Z1962 37) 40),(R (R Z7392 u52 52) u116 116),(R u40 (R u37 Z1962 37) 40),(R u40 (R u37 Z1962 37) 40)⟩,Z2824,Z3652⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4080,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1356 u89 89),(R Z5189 u14 14),(R Z1356 u89 89),(R Z1356 u89 89)⟩,(R u108 Z2267 108),(R u121 Z3142 121)⟩,⟨⟨Z459,Z4328,Z459,Z459⟩,⟨Z1539,Z5550,Z1539,Z1539⟩,Z2430,Z3274⟩,⟨⟨(R Z720 u80 80),Z4604,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1765,Z7063,Z1765,Z1765⟩,(R u37 Z2703 37),Z3447⟩,⟨⟨(R u27 Z945 27),(R Z5089 u14 14),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u40 (R (R Z2034 u8 8) u38 38) 40),(R (R (R (R Z7648 u24 24) u52 52) u88 88) u116 116),(R u40 (R (R Z2034 u8 8) u38 38) 40),(R u40 (R (R Z2034 u8 8) u38 38) 40)⟩,Z2861,Z3708⟩⟩,⟨⟨⟨Z88,(R Z4136 u14 14),Z88,Z88⟩,⟨(R u27 Z1399 27),Z5274,(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2299,Z3184⟩,⟨⟨Z508,Z4404,Z508,Z508⟩,⟨(R u27 Z1564 27),Z5691,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u108 Z2462 108),Z3296⟩,⟨⟨Z770,Z4664,Z770,Z770⟩,⟨(R u68 Z1848 68),(R (R Z7163 u52 52) u116 116),(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2768,Z3519⟩,⟨⟨(R u68 Z1029 68),(R Z5109 u14 14),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z2134,(R (R Z7693 u52 52) u116 116),Z2134,Z2134⟩,(R u121 Z2931 121),Z3752⟩⟩,⟨⟨⟨(R u72 (R u68 Z184 68) 72),(R Z4188 u14 14),(R u72 (R u68 Z184 68) 72),(R u72 (R u68 Z184 68) 72)⟩,⟨Z1446,Z5360,Z1446,Z1446⟩,(R (R Z2351 u14 14) u38 38),Z3207⟩,⟨⟨Z565,Z4472,Z565,Z565⟩,⟨Z1603,Z5872,Z1603,Z1603⟩,Z2547,Z3312⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4728,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u101 Z1896 101),Z7278,(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2799,Z3593⟩,⟨⟨Z1115,(R Z5137 u14 14),Z1115,Z1115⟩,⟨Z2160,(R (R Z7792 u52 52) u116 116),Z2160,Z2160⟩,(R u57 Z2955 57),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3879,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1319,(R Z5174 u14 14),Z1319,Z1319⟩,(R u108 Z2255 108),(R u108 Z3097 108)⟩,⟨⟨(R u72 Z335 72),Z4272,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1515,Z5488,Z1515,Z1515⟩,Z2399,(R Z3262 u123 123)⟩,⟨⟨Z670,Z4560,Z670,Z670⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7005 u52 52) u116 116),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R Z2593 u116 116),Z3384⟩,⟨⟨Z925,(R Z5073 u14 14),Z925,Z925⟩,⟨(R u37 Z1972 37),(R (R Z7503 u24 24) u88 88),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2831,Z3663⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4096,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z1379 91),Z5196,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u108 Z2271 108),Z3155⟩,⟨⟨(R Z485 u14 14),Z4344,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1543,Z5569,Z1543,Z1543⟩,Z2434,Z3278⟩,⟨⟨Z724,Z4620,Z724,Z724⟩,⟨Z1787,(R (R Z7108 u24 24) u88 88),Z1787,Z1787⟩,(R u37 (R u21 Z2716 21) 37),Z3471⟩,⟨⟨(R u91 Z970 91),(R Z5093 u14 14),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u57 Z2076 57),(R (R Z7655 u24 24) u88 88),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R (R Z2881 u24 24) u52 52),Z3718⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4148 u14 14),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u27 Z1403 27),Z5300,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u101 Z2311 101),Z3192⟩,⟨⟨Z512,Z4420,Z512,Z512⟩,⟨(R u27 Z1571 27),Z5760,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R (R Z2485 u80 80) u104 104),Z3300⟩,⟨⟨(R Z774 u80 80),Z4680,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u37 Z1880 37),(R (R Z7169 u52 52) u116 116),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R Z2777 u38 38),Z3563⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R Z5114 u14 14),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R Z2140 u44 44),(R (R Z7727 u52 52) u116 116),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u121 Z2940 121),Z3774⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4204,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1483,Z5388,Z1483,Z1483⟩,Z2365,Z3211⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z4496,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨Z1636,Z6911,Z1636,Z1636⟩,(R Z2562 u52 52),Z3316⟩,⟨⟨Z883,(R Z4910 u14 14),Z883,Z883⟩,⟨(R u101 Z1902 101),(R (R Z7288 u52 52) u116 116),(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z2803,Z3615⟩,⟨⟨Z1141,(R Z5147 u14 14),Z1141,Z1141⟩,⟨Z2170,(R (R Z7838 u52 52) u116 116),Z2170,Z2170⟩,(R u121 Z2975 121),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3883,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1331 u25 25),(R Z5179 u14 14),(R Z1331 u25 25),(R Z1331 u25 25)⟩,(R u108 Z2259 108),(R u57 Z3110 57)⟩,⟨⟨Z406,Z4288,Z406,Z406⟩,⟨Z1529,Z5506,Z1529,Z1529⟩,Z2406,Z3266⟩,⟨⟨Z706,Z4576,Z706,Z706⟩,⟨(R Z1734 u38 38),(R (R Z7027 u52 52) u116 116),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R (R Z2619 u52 52) u59 59),Z3415⟩,⟨⟨Z930,(R Z5079 u14 14),Z930,Z930⟩,⟨(R u101 Z1996 101),(R (R Z7509 u24 24) u88 88),(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2840,Z3670⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4112,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u91 Z1388 91),Z5216,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u108 Z2275 108),Z3172⟩,⟨⟨Z495,Z4364,Z495,Z495⟩,⟨Z1548,Z5584,Z1548,Z1548⟩,(R u16 Z2439 16),Z3282⟩,⟨⟨(R u16 Z731 16),Z4636,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1813,(R (R Z7115 u24 24) u88 88),Z1813,Z1813⟩,(R u101 Z2738 101),Z3489⟩,⟨⟨Z985,(R Z5098 u14 14),Z985,Z985⟩,⟨(R u121 Z2100 121),(R (R Z7676 u24 24) u88 88),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R (R (R Z2910 u88 88) u104 104) u116 116),Z3724⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4160 u14 14),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z1423 91),Z5320,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u101 Z2320 101),Z3197⟩,⟨⟨(R u91 Z544 91),Z4436,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1585 91),Z5782,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2511,Z3304⟩,⟨⟨(R u16 Z787 16),Z4696,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z7206,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,Z2790,Z3569⟩,⟨⟨(R u21 Z1101 21),(R Z5127 u14 14),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u108 Z2147 108),(R (R Z7759 u52 52) u116 116),(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u57 Z2947 57),Z3786⟩⟩,⟨⟨⟨(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),Z4220,(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38)⟩,⟨(R Z1496 u89 89),Z5415,(R Z1496 u89 89),(R Z1496 u89 89)⟩,Z2374,(R Z3234 u59 59)⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z4512,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨(R Z1655 u80 80),(R (R Z6947 u24 24) u88 88),(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2573,Z3325⟩,⟨⟨Z901,(R Z5057 u14 14),Z901,Z901⟩,⟨(R u101 Z1937 101),(R (R Z7337 u24 24) u88 88),(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z2808,Z3632⟩,⟨⟨(R u21 Z1160 21),(R Z5154 u14 14),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u108 Z2197 108),Z7846,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 Z2979 121),Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22939 ok22939)
