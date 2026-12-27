import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s26088 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391859) (lf 57349) (lf 57349)) (node (lf 11879702695) (lf 1062947927477813256) (lf 11879702695) (lf 11879702695)) (lf 14698586323) (lf 141303419314353)) (node (node (lf 14295441555) (lf 1135014318951071772) (lf 14295441555) (lf 14295441555)) (node (lf 1515687) (lf 130849266335795) (lf 1515687) (lf 1515687)) (lf 9298167940976811344028) (lf 8255266875)) (node (node (lf 121506840682651) (lf 131954280783936) (lf 121506840682651) (lf 121506840682651)) (node (lf 103916399665309) (lf 999883785980477466) (lf 103916399665309) (lf 103916399665309)) (lf 13134604257418583777378) (lf 70926889590881)) (node (node (lf 15369412777) (lf 139651399680126) (lf 15369412777) (lf 15369412777)) (node (lf 9445602263833815416992) (lf 1062952873400860732) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 16040960235) (lf 3473717))) (node (node (node (lf 10134560903) (lf 3408255) (lf 10134560903) (lf 10134560903)) (node (lf 35737416622121) (lf 135801497845808) (lf 35737416622121) (lf 35737416622121)) (lf 1108007568553853078) (lf 2056403)) (node (node (lf 10268893331) (lf 109964250382376) (lf 10268893331) (lf 10268893331)) (node (lf 4362543129) (lf 96766150443016) (lf 4362543129) (lf 4362543129)) (lf 140202833862871) (lf 114852675792889672658419804)) (node (node (lf 10805829787) (lf 1035944475614822484) (lf 10805829787) (lf 10805829787)) (node (lf 9298010295745849426076) (lf 129753110380576) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 61029808136231) (lf 141304224751841)) (node (node (lf 26940786663433) (lf 1080987066475216926) (lf 26940786663433) (lf 26940786663433)) (node (lf 8486430125394151096454) (lf 127558113624156) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1639378441399468076) (lf 3522881))) (node (node (node (lf 92919001391241) (lf 117660831580246) (lf 92919001391241) (lf 92919001391241)) (node (lf 132503030833321) (lf 16577691740) (lf 132503030833321) (lf 132503030833321)) (lf 1794139) (lf 16712114405)) (node (node (lf 10805780617) (lf 131952938606636) (lf 10805780617) (lf 10805780617)) (node (lf 11585104751533025091634) (lf 8707754990291166740488) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 70925010329693) (lf 139104664527069)) (node (node (lf 35736342749209) (lf 1117018065000661092) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114325179) (lf 9445723845626832846880) (lf 17114325179) (lf 17114325179)) (lf 66527500755045) (lf 3547567)) (node (node (lf 12416524425) (lf 9297996781644673400884) (lf 12416524425) (lf 12416524425)) (node (lf 1794253) (lf 1062958370958999622) (lf 1794253) (lf 1794253)) (lf 69826438291503) (lf 3342681))) (node (node (node (lf 113260302041222) (lf 1035935126880305176) (lf 113260302041222) (lf 113260302041222)) (node (lf 1532083) (lf 1071965570347876403) (lf 1532083) (lf 1532083)) (lf 68725987057749) (lf 2023655)) (node (node (lf 981886983952629915) (lf 131954483036212) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 68723570860085) (lf 846761397710192666) (lf 68723570860085) (lf 68723570860085)) (lf 8657838113) (lf 141304358887647)) (node (node (lf 123705863938201) (lf 109961632940060) (lf 123705863938201) (lf 123705863938201)) (node (lf 141300197744817) (lf 108864268189756) (lf 141300197744817) (lf 141300197744817)) (lf 136905372803301) (lf 3490079)) (node (node (lf 7315267629) (lf 1080987070233313366) (lf 7315267629) (lf 7315267629)) (node (lf 7449731143) (lf 1153042459476590672) (lf 7449731143) (lf 7449731143)) (lf 140203773255855) (lf 3539303)))) (node (node (node (node (lf 548883) (lf 3424633) (lf 548883) (lf 548883)) (node (lf 11879702695) (lf 891811142845382682) (lf 11879702695) (lf 11879702695)) (lf 1744981) (lf 1153054011731837104)) (node (node (lf 12147990681) (lf 109964250300446) (lf 12147990681) (lf 12147990681)) (node (lf 1466535) (lf 140746078945331) (lf 1466535) (lf 1466535)) (lf 1826911) (lf 17114816747)) (node (node (lf 12684894365) (lf 1144021520621748288) (lf 12684894365) (lf 12684894365)) (node (lf 106115557138589) (lf 8191345245313766752282) (lf 106115557138589) (lf 106115557138589)) (lf 130307766132963) (lf 14167680482238421270592)) (node (node (lf 15302295720) (lf 139654084034686) (lf 15302295720) (lf 15302295720)) (node (lf 811075) (lf 122059079008326) (lf 811075) (lf 811075)) (lf 16040943843) (lf 3424567))) (node (node (node (lf 1368199) (lf 3309953) (lf 1368199) (lf 1368199)) (node (lf 1369129474381430824) (lf 16577429564) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 5839167513) (lf 1728691)) (node (node (lf 10671546515) (lf 1026927928699289640) (lf 10671546515) (lf 10671546515)) (node (lf 8120639513) (lf 8117414143935113560072) (lf 8120639513) (lf 8120639513)) (lf 122610245099679) (lf 141304224768237)) (node (node (lf 12819112095) (lf 1008923977362178134) (lf 12819112095) (lf 12819112095)) (node (lf 4362592303) (lf 8117459193125526880288) (lf 4362592303) (lf 4362592303)) (lf 128108608643271) (lf 141304224555201)) (node (node (lf 10920940896786848227366) (lf 6862999537914772619308) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 15570903238) (lf 127558247841886) (lf 15570903238) (lf 15570903238)) (lf 139104396091565) (lf 3260743))) (node (node (node (lf 900803498022609030) (lf 16107307075) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 106114751733905) (lf 16577708126) (lf 106114751733905) (lf 106114751733905)) (lf 14967087323) (lf 16980549845)) (node (node (lf 828750302635278472) (lf 1144021519279570988) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12685107355) (lf 999873890375827464) (lf 12685107355) (lf 12685107355)) (lf 6510338081) (lf 9445872513900345131228)) (node (node (lf 10625612834976808796184) (lf 1117019164512288870) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1581121) (lf 11811815472) (lf 1581121) (lf 1581121)) (lf 1621361843598311524) (lf 3227913)) (node (node (lf 128105521160329) (lf 131954818678848) (lf 128105521160329) (lf 128105521160329)) (node (lf 1925327) (lf 8707854103567829532742) (lf 1925327) (lf 1925327)) (lf 13503584176538449985582) (lf 3342685))) (node (node (node (lf 10805715081) (lf 878294296783290396) (lf 10805715081) (lf 10805715081)) (node (lf 1387172460663054386) (lf 120952453726259) (lf 1387172460663054386) (lf 1387172460663054386)) (lf 12839366271999406669852) (lf 113643749955258445950943288)) (node (node (lf 2214830107) (lf 109964250529850) (lf 2214830107) (lf 2214830107)) (node (lf 35738221977629) (lf 120956614574106) (lf 35738221977629) (lf 35738221977629)) (lf 141302345490593) (lf 9445881521099734106334)) (node (node (lf 106113677861009) (lf 109962438246440) (lf 106113677861009) (lf 106113677861009)) (node (lf 141300197728441) (lf 127555966140476) (lf 141300197728441) (lf 141300197728441)) (lf 136904835899561) (lf 3293473)) (node (node (lf 15906250925) (lf 1135039062526099552) (lf 15906250925) (lf 15906250925)) (node (lf 1695943) (lf 1153043558988234832) (lf 1695943) (lf 1695943)) (lf 9372026984762365821102) (lf 3195245)))) (node (node (node (node (lf 13020315782) (lf 3187075) (lf 13020315782) (lf 13020315782)) (node (lf 16040452263) (lf 1112519960179884058) (lf 16040452263) (lf 16040452263)) (lf 1761367) (lf 1007715)) (node (node (lf 98966516727954) (lf 131954482855966) (lf 98966516727954) (lf 98966516727954)) (node (lf 2023615) (lf 5903651732698609958920) (lf 2023615) (lf 2023615)) (lf 69825498701855) (lf 9372081034554964132026)) (node (node (lf 990895282853224602) (lf 125357748936804) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 103915996946589) (lf 7305757417884556427296) (lf 103915996946589) (lf 103915996946589)) (lf 15906709733) (lf 141304359002305)) (node (node (lf 6912548903) (lf 1080990364607496216) (lf 6912548903) (lf 6912548903)) (node (lf 1630279) (lf 140750776959046) (lf 1630279) (lf 1630279)) (lf 2056427) (lf 3391803))) (node (node (node (lf 1122313) (lf 94567664214060) (lf 1122313) (lf 1122313)) (node (lf 132503030849709) (lf 13289021510) (lf 132503030849709) (lf 132503030849709)) (lf 8120967253) (lf 8121131109)) (node (node (lf 14429642887) (lf 1135014319756378152) (lf 14429642887) (lf 14429642887)) (node (lf 16711622837) (lf 122054918258696) (lf 16711622837) (lf 16711622837)) (lf 8265145767599913156766) (lf 139105067180221)) (node (node (lf 12819095707) (lf 1026943873429831776) (lf 12819095707) (lf 12819095707)) (node (lf 4228341791) (lf 9445624766435030515744) (lf 4228341791) (lf 4228341791)) (lf 131407143526599) (lf 141303419248833)) (node (node (lf 11879653543) (lf 7084387488397454164012) (lf 11879653543) (lf 11879653543)) (node (lf 15570903176) (lf 129757942218856) (lf 15570903176) (lf 15570903176)) (lf 9298240007368016167116) (lf 3244363))) (node (node (node (lf 17985404932) (lf 139651064135806) (lf 17985404932) (lf 17985404932)) (node (lf 7084346957107568115856) (lf 16577822828) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 14967070931) (lf 16443416757)) (node (node (lf 10404369013426501156891) (lf 131954482987054) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 16845856923) (lf 87971265249306) (lf 16845856923) (lf 16845856923)) (lf 6510321745) (lf 9445872510601273245884)) (node (node (lf 88521357631633) (lf 138554572824700) (lf 88521357631633) (lf 88521357631633)) (node (lf 70922862567473) (lf 129754184122416) (lf 70922862567473) (lf 70922862567473)) (lf 136904835916005) (lf 3244301)) (node (node (lf 12483674284) (lf 131955624050772) (lf 12483674284) (lf 12483674284)) (node (lf 1053962173398220994) (lf 8781650087062056714310) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 132507192090799) (lf 3514795))) (node (node (node (lf 1204243) (lf 109964250284060) (lf 1204243) (lf 1204243)) (node (lf 16443187381) (lf 122052099571763) (lf 16443187381) (lf 16443187381)) (lf 123709890928797) (lf 1153058410315284712)) (node (node (lf 6241361947) (lf 1135014320964337722) (lf 6241361947) (lf 6241361947)) (node (lf 68723570810925) (lf 130852219371546) (lf 68723570810925) (lf 68723570810925)) (lf 140752589668512) (lf 9408965512754617893054)) (node (node (lf 7084274890716363292816) (lf 109964048859200) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115288670369) (lf 891816085681651772) (lf 106115288670369) (lf 106115288670369)) (lf 132506789159081) (lf 3424553)) (node (node (lf 12685025453) (lf 9127223304) (lf 12685025453) (lf 12685025453)) (node (lf 184724396580942) (lf 1153052355081388112) (lf 184724396580942) (lf 184724396580942)) (lf 141303419363565) (lf 3162479)))) (node (node (node (node (lf 2617319431) (lf 3473789) (lf 2617319431) (lf 2617319431)) (node (lf 16040583343) (lf 16577200160) (lf 16040583343) (lf 16040583343)) (lf 122609976533143) (lf 2007219)) (node (node (lf 116560313417880) (lf 878296496611885096) (lf 116560313417880) (lf 116560313417880)) (node (lf 4362543157) (lf 8117261021547782684680) (lf 4362543157) (lf 4362543157)) (lf 105785658228184424664186958) (lf 70926889492573)) (node (node (lf 52229017165847) (lf 138551888470140) (lf 52229017165847) (lf 52229017165847)) (node (lf 7084401006900703232156) (lf 10738073632) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1892455) (lf 141304358904033)) (node (node (lf 11745419399) (lf 1008916278163537948) (lf 11745419399) (lf 11745419399)) (node (lf 12027736550504384708614) (lf 15838576720) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1639378441399517284) (lf 3309885))) (node (node (node (lf 9740061028098481635332) (lf 107215269789760) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 106114751783057) (lf 1466448) (lf 106114751783057) (lf 106114751783057)) (lf 1549291054145634328) (lf 8389566549)) (node (node (lf 2214797321) (lf 878307491996762156) (lf 2214797321) (lf 2214797321)) (node (lf 12416524441) (lf 140746616209416) (lf 12416524441) (lf 12416524441)) (lf 9371950412022486253726) (lf 141304224719037)) (node (node (lf 8191210140627843104918) (lf 1135030264486920288) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575599) (lf 1062937480238071840) (lf 12953575599) (lf 12953575599)) (lf 9076843046387410583718) (lf 9482770506746634698944)) (node (node (lf 128104447402121) (lf 1135017068803883052) (lf 128104447402121) (lf 128104447402121)) (node (lf 876635) (lf 140753327095916) (lf 876635) (lf 876635)) (lf 9298226494919463764140) (lf 3244369))) (node (node (node (lf 11745239175) (lf 109964250251288) (lf 11745239175) (lf 11745239175)) (node (lf 8855301943827363070096) (lf 16577839214) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 16846119067) (lf 974951)) (node (node (lf 102815008792731) (lf 878307492533633076) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738222026797) (lf 96767358402586) (lf 35738222026797) (lf 35738222026797)) (lf 53332555735073) (lf 115457138711704186634747966)) (node (node (lf 106113677910161) (lf 1144052856904466556) (lf 106113677910161) (lf 106113677910161)) (node (lf 96716463925156082222497824) (lf 8117459201921619902512) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 132506789404873) (lf 3162395)) (node (node (lf 15704998062) (lf 138554572865660) (lf 15704998062) (lf 15704998062)) (node (lf 5436465223) (lf 999920069864292432) (lf 5436465223) (lf 5436465223)) (lf 140203907735727) (lf 3539301))) (node (node (node (lf 1728659) (lf 1035935127148740636) (lf 1728659) (lf 1728659)) (node (lf 2007221) (lf 129749620490291) (lf 2007221) (lf 2007221)) (lf 139103053717661) (lf 1153058410315186360)) (node (node (lf 6241624093) (lf 963877535526600768) (lf 6241624093) (lf 6241624093)) (node (lf 106115557187765) (lf 8191246166121964421146) (lf 106115557187765) (lf 106115557187765)) (lf 15772475619) (lf 70927023841345)) (node (node (lf 8265006124671624741008) (lf 126457260146790) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 9445602264933595545776) (lf 8781541995173441486908) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1925227) (lf 3211569)) (node (node (lf 1433647) (lf 891811141637423112) (lf 1433647) (lf 1433647)) (lf 184724396580942) (lf 141303419363505) (lf 3309935))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 155653) (lf 155653)) (node (lf 12819243183) (lf 1071955126732570632) (lf 12819243183) (lf 12819243183)) (lf 14698602707) (lf 1153054011731837160)) (node (node (lf 12147990675) (lf 1144021518205829148) (lf 12147990675) (lf 12147990675)) (node (lf 1515671) (lf 130853897093200) (lf 1515671) (lf 1515671)) (lf 9298167940976811278492) (lf 17114833147)) (node (node (lf 12684861595) (lf 131954483134528) (lf 12684861595) (lf 12684861595)) (node (lf 139100906021045) (lf 1062934181703188506) (lf 139100906021045) (lf 139100906021045)) (lf 1603340847951945826) (lf 70926889590849)) (node (node (lf 15369412781) (lf 1008923973939626070) (lf 15369412781) (lf 15369412781)) (node (lf 1597507) (lf 1071960072789819452) (lf 1597507) (lf 1597507)) (lf 15906726115) (lf 3522869))) (node (node (node (lf 11208302727) (lf 3441023) (lf 11208302727) (lf 11208302727)) (node (lf 35737416605737) (lf 12616958003) (lf 35737416605737) (lf 35737416605737)) (lf 9076798001593970114710) (lf 2056371)) (node (node (lf 10671562903) (lf 954870334661230632) (lf 10671562903) (lf 10671562903)) (node (lf 8120705081) (lf 792708306576998408) (lf 8120705081) (lf 8120705081)) (lf 123710025162911) (lf 114852675792889672658419772)) (node (node (lf 105014166282395) (lf 131955624009812) (lf 105014166282395) (lf 105014166282395)) (node (lf 9298023808193998979228) (lf 130852622024736) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 108203214782563847118798886) (lf 141304224751809)) (node (node (lf 31339370061833) (lf 1080990365010149406) (lf 31339370061833) (lf 31339370061833)) (node (lf 8486466154191170060422) (lf 129757136912476) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 139104127639781) (lf 3547567))) (node (node (node (lf 110511187435657) (lf 123158389719136) (lf 110511187435657) (lf 110511187435657)) (node (lf 106114751766673) (lf 14898937907) (lf 106114751766673) (lf 106114751766673)) (lf 6376104027) (lf 16712114389)) (node (node (lf 12416458905) (lf 131954482970668) (lf 12416458905) (lf 12416458905)) (node (lf 94905178124558541550665754) (lf 8781541966586139164680) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 53332690051105) (lf 139104664527037)) (node (node (lf 35736342732825) (lf 1135032463510175844) (lf 35736342732825) (lf 35736342732825)) (node (lf 12819226783) (lf 9445732852826087604256) (lf 12819226783) (lf 12819226783)) (lf 57731273498665) (lf 3383707)) (node (node (lf 15637881001) (lf 1080969476167958586) (lf 15637881001) (lf 15637881001)) (node (lf 1925325) (lf 1071965570347958342) (lf 1925325) (lf 1925325)) (lf 13503584176538450182222) (lf 3178845))) (node (node (node (lf 113261375783046) (lf 131954482806808) (lf 113261375783046) (lf 113261375783046)) (node (lf 1466515) (lf 1071965574978715718) (lf 1466515) (lf 1466515)) (lf 53332555767837) (lf 2023639)) (node (node (lf 981886983818403986) (lf 1116999922052169780) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 68723570860077) (lf 8707709964190497603610) (lf 68723570860077) (lf 68723570860077)) (lf 70925010214945) (lf 141304358887615)) (node (node (lf 106113677893777) (lf 1008892088102420508) (lf 106113677893777) (lf 106113677893777)) (node (lf 141300197744801) (lf 12617121852) (lf 141300197744801) (lf 141300197744801)) (lf 132506789388489) (lf 3211553)) (node (node (lf 7315365933) (lf 9150593984532266614870) (lf 7315365933) (lf 7315365933)) (node (lf 7449862223) (lf 1044957166320730192) (lf 7449862223) (lf 7449862223)) (lf 9372026984762366017742) (lf 3309929)))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (node (lf 12819243183) (lf 135800021450778) (lf 12819243183) (lf 12819243183)) (lf 14832804051) (lf 1153054011731804336)) (node (node (lf 14295474329) (lf 963877533244899358) (lf 14295474329) (lf 14295474329)) (node (lf 1466519) (lf 140749501890640) (lf 1466519) (lf 1466519)) (lf 69825498701915) (lf 17114816731)) (node (node (lf 14832378013) (lf 116561655914580) (lf 14832378013) (lf 14832378013)) (node (lf 139101174472885) (lf 96767761055776) (lf 139101174472885) (lf 139101174472885)) (lf 15638241507) (lf 141304359002361)) (node (node (lf 15302295724) (lf 1080949682676662296) (lf 15302295724) (lf 15302295724)) (node (lf 1630403) (lf 127556637229126) (lf 1630403) (lf 1630403)) (lf 16846282987) (lf 3473719))) (node (node (node (lf 1630343) (lf 107212585435160) (lf 1630343) (lf 1630343)) (node (lf 1369129474381414440) (lf 990895284127760444) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 8120967255) (lf 9224480056518695862450)) (node (node (lf 14429642899) (lf 1035935127954047016) (lf 14429642899) (lf 14429642899)) (node (lf 12953526453) (lf 108860778528776) (lf 12953526453) (lf 12953526453)) (lf 140202699579551) (lf 141304224768221)) (node (node (lf 14966595743) (lf 1035945575126450262) (lf 14966595743) (lf 14966595743)) (node (lf 4362592287) (lf 8191246169420499304480) (lf 4362592287) (lf 4362592287)) (lf 131407277777095) (lf 141303956250849)) (node (node (lf 10920940896786378440712) (lf 7084360466799689891884) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 13490503816) (lf 129757271130206) (lf 13490503816) (lf 13490503816)) (lf 132507057627309) (lf 3342663))) (node (node (node (lf 900812294115631238) (lf 16107724944) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 132504104607913) (lf 15570722920) (lf 132504104607913) (lf 132504104607913)) (lf 14832853203) (lf 16980549813)) (node (node (lf 32437673631771) (lf 878307492130979886) (lf 32437673631771) (lf 32437673631771)) (node (lf 16845873339) (lf 1062924286098538504) (lf 16845873339) (lf 16845873339)) (lf 70925010329681) (lf 9445872513900345131196)) (node (node (lf 10625756950164884652056) (lf 1135033563021803622) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 35738356260913) (lf 120958090969136) (lf 35738356260913) (lf 35738356260913)) (lf 1621353597059760168) (lf 3326217)) (node (node (lf 8560118009301034123400) (lf 1080987068756918336) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1794243) (lf 8781641079862801956934) (lf 1794243) (lf 1794243)) (lf 13503584176538181550126) (lf 3162463))) (node (node (node (lf 11879456905) (lf 878296495806578716) (lf 11879456905) (lf 11879456905)) (node (lf 12685090997) (lf 120958292295760) (lf 12685090997) (lf 12685090997)) (lf 12839492374438441861148) (lf 141303956283625)) (node (node (lf 33537319477275) (lf 1035935129162006586) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723839311925) (lf 122056126218266) (lf 68723839311925) (lf 68723839311925)) (lf 141302345474209) (lf 9445881521099734106302)) (node (node (lf 123705863905425) (lf 109962706681900) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115557105825) (lf 129754989428796) (lf 106115557105825) (lf 106115557105825)) (lf 128108474212521) (lf 3326241)) (node (node (lf 1548461) (lf 1144046261780856928) (lf 1548461) (lf 1548461)) (node (lf 16040845519) (lf 1062977062656868432) (lf 16040845519) (lf 16040845519)) (lf 9372026984762097385646) (lf 3260781)))) (node (node (node (node (lf 73733) (lf 3219847) (lf 73733) (lf 73733)) (node (lf 1564847) (lf 10737836064) (lf 1564847) (lf 1564847)) (lf 6376054855) (lf 111830139851395718072385586)) (node (node (lf 116558702772370) (lf 1116999920575774750) (lf 116558702772370) (lf 116558702772370)) (node (lf 2023591) (lf 6936669400828223897608) (lf 2023591) (lf 2023591)) (lf 69825364451415) (lf 2072701)) (node (node (lf 1302559) (lf 126457260564582) (lf 1302559) (lf 1302559)) (node (lf 139100905971885) (lf 846764696245076000) (lf 139100905971885) (lf 139100905971885)) (lf 16443580645) (lf 141304358969585)) (node (node (lf 6912598055) (lf 1144046256949018648) (lf 6912598055) (lf 6912598055)) (node (lf 12027736550504854511682) (lf 14764703824) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 1941613) (lf 3506491))) (node (node (node (lf 9740061028098481635332) (lf 107213927612460) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 106114751783081) (lf 13288529990) (lf 106114751783081) (lf 106114751783081)) (lf 6510256153) (lf 8121131093)) (node (node (lf 7895918115861830975622) (lf 1144021519011135528) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526441) (lf 127552476479496) (lf 12953526441) (lf 12953526441)) (lf 9371954918371161194654) (lf 139105067049149)) (node (node (lf 14966579355) (lf 1035951072684589152) (lf 14966579355) (lf 14966579355)) (node (lf 8523341871) (lf 990879885126402080) (lf 8523341871) (lf 8523341871)) (lf 131407143297191) (lf 9482770506747171700960)) (node (node (lf 11342766217) (lf 9297996777246626889772) (lf 11342766217) (lf 11342766217)) (node (lf 647235) (lf 130857453863016) (lf 647235) (lf 647235)) (lf 9298240007368016167084) (lf 3293515))) (node (node (node (lf 17985536004) (lf 878287699444989976) (lf 17985536004) (lf 17985536004)) (node (lf 8855301943827497320616) (lf 15972810803) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 16846151899) (lf 9298276040562678857908)) (node (node (lf 10404369013426366930962) (lf 1116999921649516590) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 9224227824150620029082) (lf 7305631313796454940698) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 8657838173) (lf 2089087)) (node (node (lf 88521357598865) (lf 139654084452478) (lf 88521357598865) (lf 88521357598865)) (node (lf 70922862567457) (lf 130853695766576) (lf 70922862567457) (lf 70922862567457)) (lf 128108608659657) (lf 3260685)) (node (node (lf 15704899756) (lf 131956429357152) (lf 15704899756) (lf 15704899756)) (node (lf 15906611405) (lf 8707908146763358076998) (lf 15906611405) (lf 15906611405)) (lf 140203907735783) (lf 3375461))) (node (node (node (lf 1812127763) (lf 954870333855924252) (lf 1812127763) (lf 1812127763)) (node (lf 1548469) (lf 122057803939920) (lf 1548469) (lf 1548469)) (lf 123709890863261) (lf 9445854497302812360888)) (node (node (lf 4093911069) (lf 1144021520219095098) (lf 4093911069) (lf 4093911069)) (node (lf 68723570810909) (lf 140747824168986) (lf 68723570810909) (lf 68723570810909)) (lf 140752589652128) (lf 2105473)) (node (node (lf 8264866511433774596240) (lf 117661167124566) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 141300197695665) (lf 8117459208518689669180) (lf 141300197695665) (lf 141300197695665)) (lf 136904835670185) (lf 3457321)) (node (node (lf 15906250925) (lf 12013600776) (lf 15906250925) (lf 15906250925)) (node (lf 184724396580942) (lf 9445732885811436437596) (lf 184724396580942) (lf 184724396580942)) (lf 132507192107185) (lf 3211631)))) (node (node (node (node (lf 4764803079) (lf 3539325) (lf 4764803079) (lf 4764803079)) (node (lf 1450033) (lf 891811143248035872) (lf 1450033) (lf 1450033)) (lf 1108007568553951430) (lf 2056439)) (node (node (lf 2080579607) (lf 878300894658461736) (lf 2080579607) (lf 2080579607)) (node (lf 3825639465) (lf 8191047997842755108872) (lf 3825639465) (lf 3825639465)) (lf 105784551419033653416149022) (lf 70926889492541)) (node (node (lf 86441664369572614550798358) (lf 139651400097918) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 9298023808194401697964) (lf 120957017227296) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 57731273482311) (lf 141304358904001)) (node (node (lf 15503581351) (lf 131954818383900) (lf 15503581351) (lf 15503581351)) (node (lf 98531217821735768159698950) (lf 15972810832) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1639370194860933164) (lf 3350935))) (node (node (node (lf 1188972293469052934) (lf 13422952515) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 132504104607919) (lf 974928) (lf 132504104607919) (lf 132504104607919)) (lf 1549304248285167640) (lf 8389566517)) (node (node (lf 10805780631) (lf 109964250415148) (lf 10805780631) (lf 10805780631)) (node (lf 16711622825) (lf 891787498379329544) (lf 16711622825) (lf 16711622825)) (lf 1843297) (lf 141304224653533)) (node (node (lf 1318945) (lf 1144037463741677664) (lf 1318945) (lf 1318945)) (node (lf 17114341567) (lf 1071944679627030560) (lf 17114341567) (lf 17114341567)) (lf 9076870068535266164902) (lf 9482770504547611443392)) (node (node (lf 12416589993) (lf 1144046258291195948) (lf 12416589993) (lf 12416589993)) (node (lf 1486246157188972610) (lf 140753461313646) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 9298240007367613317292) (lf 3293521))) (node (node (node (lf 11745353873) (lf 954870333587488792) (lf 11745353873) (lf 11745353873)) (node (lf 434227) (lf 17181335680) (lf 434227) (lf 434227)) (lf 9224371956933029675162) (lf 974935)) (node (node (lf 102815008776339) (lf 109964250480692) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738222026781) (lf 7305703371390492999706) (lf 35738222026781) (lf 35738222026781)) (lf 70925010313249) (lf 115457138711704186634616894)) (node (node (lf 123705863954577) (lf 109961364504600) (lf 123705863954577) (lf 123705863954577)) (node (lf 96718788228421268288241696) (lf 8191246178216592326704) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 132506789404841) (lf 3195163)) (node (node (lf 1417261) (lf 139654084493438) (lf 1417261) (lf 1417261)) (node (lf 6376005711) (lf 1044956066809086032) (lf 6376005711) (lf 6376005711)) (lf 131407411994799) (lf 3359079))) (node (node (node (lf 10403111059) (lf 131951864864796) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730989123072213014) (lf 129754385449040) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 139103053652125) (lf 2056315)) (node (node (lf 10478164998020239958042) (lf 1008913531800387648) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 106115557187757) (lf 8707755000186771390490) (lf 106115557187757) (lf 106115557187757)) (lf 1053968771944571074) (lf 70927023808609)) (node (node (lf 8265006124671490523280) (lf 16107765904) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 9445602264933595545760) (lf 9445624781828193304636) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 7449976939) (lf 3309873)) (node (node (lf 61026184060967) (lf 98415418146824) (lf 61026184060967) (lf 61026184060967)) (lf 22549364817) (lf 141303419347177) (lf 3342703))))) (node (node (node (node (node (lf 548869) (lf 3375481) (lf 548869) (lf 548869)) (node (lf 1450159) (lf 12013748250) (lf 1450159) (lf 1450159)) (lf 14430134419) (lf 9445818464107210014896)) (node (node (lf 14295474323) (lf 878294296917508126) (lf 14295474323) (lf 14295474323)) (node (lf 2023609) (lf 130849870561360) (lf 2023609) (lf 2023609)) (lf 9298154428528259072156) (lf 16980599019)) (node (node (lf 14832345243) (lf 1116999922857476160) (lf 14832345243) (lf 14832345243)) (node (lf 139100906021021) (lf 1071941381092147226) (lf 139100906021021) (lf 139100906021021)) (lf 1603345245998456930) (lf 70926889394241)) (node (node (lf 12081004712) (lf 131956428898400) (lf 12081004712) (lf 12081004712)) (node (lf 581699) (lf 13288210502) (lf 581699) (lf 581699)) (lf 16846266603) (lf 3359031))) (node (node (node (lf 13355786375) (lf 3473791) (lf 13355786375) (lf 13355786375)) (node (lf 1369121227842879528) (lf 12617932860) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 6510272597) (lf 1859795)) (node (node (lf 10268893319) (lf 963877533915988008) (lf 10268893319) (lf 10268893319)) (node (lf 3825541145) (lf 103363220307976) (lf 3825541145) (lf 3825541145)) (lf 140202833862815) (lf 114852675792889672658288700)) (node (node (lf 122606352326811) (lf 1117009268907638868) (lf 122606352326811) (lf 122606352326811)) (node (lf 1564735) (lf 140748226822176) (lf 1564735) (lf 1564735)) (lf 108203214755541699262988326) (lf 141304224686305)) (node (node (lf 57727649128457) (lf 1035937876733116456) (lf 57727649128457) (lf 57727649128457)) (node (lf 8486466157489704943750) (lf 130856648556636) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 139104396091621) (lf 3162439))) (node (node (node (lf 110512261177481) (lf 125357412974692) (lf 110512261177481) (lf 110512261177481)) (node (lf 132504104607917) (lf 14899634270) (lf 132504104607917) (lf 132504104607917)) (lf 6241869851) (lf 16712114357)) (node (node (lf 12416393353) (lf 1116999921515298860) (lf 12416393353) (lf 12416393353)) (node (lf 12819341499) (lf 9445624753240890982408) (lf 12819341499) (lf 12819341499)) (lf 6510338129) (lf 139104664395965)) (node (node (lf 53330676293661) (lf 1144039662764933220) (lf 53330676293661) (lf 53330676293661)) (node (lf 17114325167) (lf 103365904662576) (lf 17114325167) (lf 17114325167)) (lf 66527500754985) (lf 3178761)) (node (node (lf 15637749897) (lf 1080987068354265146) (lf 15637749897) (lf 15637749897)) (node (lf 1695939) (lf 8191345269503022563398) (lf 1695939) (lf 1695939)) (lf 13503584176538450182190) (lf 3195229))) (node (node (node (lf 113261375897744) (lf 1116999920173121560) (lf 113261375897744) (lf 113261375897744)) (node (lf 1482805) (lf 1071965570952183878) (lf 1482805) (lf 1482805)) (lf 68725987057693) (lf 2039929)) (node (node (lf 981886983952621714) (lf 1135014320561684532) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 68723570860061) (lf 108861986488346) (lf 68723570860061) (lf 68723570860061)) (lf 141302345490653) (lf 141304358756543)) (node (node (lf 123705863938193) (lf 131951865495580) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115557171377) (lf 120958896275516) (lf 106115557171377) (lf 106115557171377)) (lf 132506789388457) (lf 3244321)) (node (node (lf 1450157) (lf 1080990369439334496) (lf 1450157) (lf 1450157)) (node (lf 14966972615) (lf 1062971565098647632) (lf 14966972615) (lf 14966972615)) (lf 9372026984762366017710) (lf 3539307)))) (node (node (node (node (lf 1597575) (lf 3473785) (lf 1597575) (lf 1597575)) (node (lf 16040468655) (lf 1062947928685772826) (lf 16040468655) (lf 16040468655)) (lf 16443482325) (lf 1153054011597586608)) (node (node (lf 14295670937) (lf 1008913529518686238) (lf 14295670937) (lf 14295670937)) (node (lf 1564839) (lf 140746079264848) (lf 1564839) (lf 1564839)) (lf 53332690034719) (lf 17114816699)) (node (node (lf 121508719763613) (lf 117661167542358) (lf 121508719763613) (lf 121508719763613)) (node (lf 106115557073053) (lf 792721500716531744) (lf 106115557073053) (lf 106115557073053)) (lf 15906676963) (lf 141304359002353)) (node (node (lf 125356406571176) (lf 1080959578281459736) (lf 125356406571176) (lf 125356406571176)) (node (lf 1728707) (lf 129755660517446) (lf 1728707) (lf 1728707)) (lf 1958123) (lf 3522871))) (node (node (node (lf 13355901063) (lf 107212853870620) (lf 13355901063) (lf 13355901063)) (node (lf 106114751783085) (lf 1112510066856788028) (lf 106114751783085) (lf 106114751783085)) (lf 6510272537) (lf 2007157)) (node (node (lf 10671546503) (lf 131954482937896) (lf 10671546503) (lf 10671546503)) (node (lf 12416622761) (lf 9127460872) (lf 12416622761) (lf 12416622761)) (lf 140202699514015) (lf 141304224768189)) (node (node (lf 122608365609119) (lf 131955758227542) (lf 122608365609119) (lf 122608365609119)) (node (lf 8523358271) (lf 8707755003485306273824) (lf 8523358271) (lf 8523358271)) (lf 131407277777063) (lf 141303956250817)) (node (node (lf 89464347826477860678582280) (lf 900818893063749676) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 127556839325832) (lf 130856782774366) (lf 127556839325832) (lf 127556839325832)) (lf 139104127590605) (lf 3162443))) (node (node (node (lf 900812294652502150) (lf 136352529252472) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 132503030800529) (lf 16577790056) (lf 132503030800529) (lf 132503030800529)) (lf 16846135515) (lf 16443547861)) (node (node (lf 10404224882845128286226) (lf 109964250431534) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 138001394393243) (lf 1071931485487497224) (lf 138001394393243) (lf 138001394393243)) (lf 53332689952801) (lf 9445872513900345000124)) (node (node (lf 10625756967207516225564) (lf 1144040762276560998) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738222010417) (lf 122057602613296) (lf 35738222010417) (lf 35738222010417)) (lf 1621361843598311464) (lf 3178765)) (node (node (lf 12550791341) (lf 1135039060378615872) (lf 12550791341) (lf 12550791341)) (node (lf 1925315) (lf 9445723866517553774662) (lf 1925315) (lf 1925315)) (lf 132507192090855) (lf 3277151))) (node (node (node (lf 11879587985) (lf 878300893853155356) (lf 11879587985) (lf 11879587985)) (node (lf 12685090997) (lf 120954265763920) (lf 12685090997) (lf 12685090997)) (lf 12839492372788973043740) (lf 141303956283577)) (node (node (lf 51129505521691) (lf 131954483085370) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723839311917) (lf 127553684439066) (lf 68723839311917) (lf 68723839311917)) (lf 123709958095008) (lf 9445881521099733975230)) (node (node (lf 123708011454617) (lf 131952939237420) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197728433) (lf 130854501072956) (lf 141300197728433) (lf 141300197728433)) (lf 136905372803273) (lf 3375401)) (node (node (lf 1941677) (lf 806229004821676040) (lf 1941677) (lf 1941677)) (node (lf 1827023) (lf 1071986461069115472) (lf 1827023) (lf 1827023)) (lf 9372022478413690945710) (lf 3309933)))) (node (node (node (node (lf 1105927) (lf 3391869) (lf 1105927) (lf 1105927)) (node (lf 1958063) (lf 12013797408) (lf 1958063) (lf 1958063)) (lf 52232641470535) (lf 2056437)) (node (node (lf 116560313385106) (lf 1135014319085289502) (lf 116560313385106) (lf 116560313385106)) (node (lf 9076653869361316282518) (lf 84671522357256) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 69825364451359) (lf 70926889607277)) (node (node (lf 18144022454295) (lf 16107765955) (lf 18144022454295) (lf 18144022454295)) (node (lf 139100905971869) (lf 8707709967489032486944) (lf 139100905971869) (lf 139100905971869)) (lf 16443613413) (lf 141304358969569)) (node (node (lf 11745435815) (lf 900814493943431196) (lf 11745435815) (lf 11745435815)) (node (lf 12027664488512300269574) (lf 14898937936) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 68726792478821) (lf 3522875))) (node (node (node (lf 1188963496369373188) (lf 107214061830190) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 97318524493969) (lf 16577511494) (lf 97318524493969) (lf 97318524493969)) (lf 8120868889) (lf 8121131061)) (node (node (lf 1253401) (lf 878300894926897196) (lf 1253401) (lf 1253401)) (node (lf 12953526425) (lf 129751499767816) (lf 12953526425) (lf 12953526425)) (lf 9371954918371161129118) (lf 141304224719085)) (node (node (lf 14966579351) (lf 131956429316192) (lf 14966579351) (lf 14966579351)) (node (lf 8523341855) (lf 999887084515360800) (lf 8523341855) (lf 8523341855)) (lf 9076870068535266394310) (lf 9482770506747171700928)) (node (node (lf 15637749927) (lf 900825490133614636) (lf 15637749927) (lf 15637749927)) (node (lf 745551) (lf 140753058660456) (lf 745551) (lf 745551)) (lf 8855504637150434525356) (lf 3178833))) (node (node (node (lf 17985536028) (lf 878294296514854936) (lf 17985536028) (lf 17985536028)) (node (lf 8855234388183685070992) (lf 15973376110) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14967070875) (lf 991351)) (node (node (lf 10404369013426501148690) (lf 1135014320159031342) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1548349) (lf 720660608143589402) (lf 1548349) (lf 1548349)) (lf 6510321697) (lf 70927023726687)) (node (node (lf 106113677910169) (lf 1135043458626453624) (lf 106113677910169) (lf 106113677910169)) (node (lf 70922862534689) (lf 140749300564016) (lf 70922862534689) (lf 70922862534689)) (lf 128108608659625) (lf 3293453)) (node (node (lf 128655344124076) (lf 131956832010342) (lf 128655344124076) (lf 128655344124076)) (node (lf 15839494349) (lf 8781713137456840015942) (lf 15839494349) (lf 15839494349)) (lf 132507192058031) (lf 3391845))) (node (node (node (lf 1237139) (lf 963877533110681628) (lf 1237139) (lf 1237139)) (node (lf 16443220149) (lf 122053777408080) (lf 16443220149) (lf 16443220149)) (lf 139103322218653) (lf 1153058410315284664)) (node (node (lf 6241394717) (lf 109964250579008) (lf 6241394717) (lf 6241394717)) (node (lf 95507501207548606221221916) (lf 891797393983979546) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 6913040483) (lf 70927023841401)) (node (node (lf 8265006124671624773784) (lf 123158725263456) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 141300197695649) (lf 8191246184813662093372) (lf 141300197695649) (lf 141300197695649)) (lf 9150666052579048063144) (lf 3522857)) (node (node (lf 130304812916909) (lf 9127780360) (lf 130304812916909) (lf 130304812916909)) (lf 22549241934) (lf 141303419363561) (lf 3260783)))) (node (node (node (node (lf 4764917767) (lf 3359103) (lf 4764917767) (lf 4764917767)) (node (lf 26941189365801) (lf 12013928496) (lf 26941189365801) (lf 26941189365801)) (lf 1108007568553951382) (lf 2023603)) (node (node (lf 2080563219) (lf 878304193193394216) (lf 2080563219) (lf 2080563219)) (node (lf 8120639541) (lf 87970057289736) (lf 8120639541) (lf 8120639541)) (lf 105785658228184424664121374) (lf 70926889361469)) (node (node (lf 10551960982613844549654) (lf 963886881576763476) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 9298023808194401697948) (lf 122056528871456) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 61029942616135) (lf 141304358772929)) (node (node (lf 1035923583082487942) (lf 1080987066340999196) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 127008023060679) (lf 17180917840) (lf 127008023060679) (lf 127008023060679)) (lf 1639378441399517228) (lf 3375425))) (node (node (node (lf 1188972293469052932) (lf 13423370384) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 132503030849681) (lf 2023504) (lf 132503030849681) (lf 132503030849681)) (lf 1549304248956272664) (lf 7852564533)) (node (node (lf 10268893321) (lf 1026927928967725100) (lf 10268893321) (lf 10268893321)) (node (lf 16711622809) (lf 8117459179931387346952) (lf 16711622809) (lf 16711622809)) (lf 6510338141) (lf 141304224653501)) (node (node (lf 18144022470681) (lf 1035953271707844708) (lf 18144022470681) (lf 18144022470681)) (node (lf 12819325103) (lf 1153009474127659040) (lf 12819325103) (lf 12819325103)) (lf 9076870067985174806694) (lf 9482761497348356702400)) (node (node (lf 11879653513) (lf 1035937877135769646) (lf 11879653513) (lf 11879653513)) (node (lf 1695949) (lf 990900775847329862) (lf 1695949) (lf 1695949)) (lf 1957999) (lf 3342673))) (node (node (node (lf 13892968593) (lf 963877532842246168) (lf 13892968593) (lf 13892968593)) (node (lf 483379) (lf 17181892736) (lf 483379) (lf 483379)) (lf 1810525) (lf 2040055)) (node (node (lf 837756402579759250) (lf 1008913530995081268) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 68723839311931) (lf 103364428267546) (lf 68723839311931) (lf 68723839311931)) (lf 8657838161) (lf 141304358985967)) (node (node (lf 123708011454623) (lf 774704907478728732) (lf 123708011454623) (lf 123708011454623)) (node (lf 96718788228421268019740704) (lf 990888681219424304) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 136904835915977) (lf 3490077)) (node (node (lf 4094042157) (lf 8412724221582542372950) (lf 4094042157) (lf 4094042157)) (node (lf 7449747535) (lf 1062970465587003472) (lf 7449747535) (lf 7449747535)) (lf 140203773485231) (lf 3408231))) (node (node (node (lf 10537345171) (lf 131954482839580) (lf 10537345171) (lf 10537345171)) (node (lf 1515699) (lf 129750358917200) (lf 1515699) (lf 1515699)) (lf 9298167940976811344076) (lf 8523849851)) (node (node (lf 10805813403) (lf 1026927930309902400) (lf 10805813403) (lf 10805813403)) (node (lf 106115557187741) (lf 8781541976481743814682) (lf 106115557187741) (lf 106115557187741)) (lf 1876069) (lf 70927023808577)) (node (node (lf 12148121769) (lf 136352864796792) (lf 12148121769) (lf 12148121769)) (node (lf 9445602264933595480224) (lf 990895278289190972) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 8255283307) (lf 3326257)) (node (node (lf 61027123601455) (lf 135798813491208) (lf 61027123601455) (lf 61027123601455)) (lf 6107603027) (lf 132507057856689) (lf 3482023))))) (node (node (node (node (node (lf 155655) (lf 3408249) (lf 155655) (lf 155655)) (node (lf 16040468655) (lf 16577151002) (lf 16040468655) (lf 16040468655)) (lf 14698569875) (lf 1085498367919587504)) (node (node (lf 14295670931) (lf 878307491057238046) (lf 14295670931) (lf 14295670931)) (node (lf 1564851) (lf 135805658841168) (lf 1564851) (lf 1564851)) (lf 9298167940976408625308) (lf 16980598971)) (node (node (lf 121508719730843) (lf 1135014321366990912) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115557138605) (lf 1153006175592775706) (lf 106115557138605) (lf 106115557138605)) (lf 1603345246266916965) (lf 70926620958785)) (node (node (lf 15302230184) (lf 131956831551590) (lf 15302230184) (lf 15302230184)) (node (lf 680003) (lf 120959567364166) (lf 680003) (lf 680003)) (lf 1941739) (lf 3408183))) (node (node (node (lf 1237127) (lf 3539327) (lf 1237127) (lf 1237127)) (node (lf 1369129474381430828) (lf 12617441340) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 8120885333) (lf 1859763)) (node (node (lf 14429659287) (lf 1008913530189774888) (lf 14429659287) (lf 14429659287)) (node (lf 8120639529) (lf 7305757404690416893960) (lf 8120639529) (lf 8120639529)) (lf 140202699612375) (lf 114852565098911132447113276)) (node (node (lf 10805829783) (lf 1135023667417153620) (lf 10805829783) (lf 10805829783)) (node (lf 4362592315) (lf 891800692518862880) (lf 4362592315) (lf 4362592315)) (lf 131407277777123) (lf 141304224686273)) (node (node (lf 10920724719606218145800) (lf 8265105207707556298792) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 128106595147913) (lf 140752253354076) (lf 128106595147913) (lf 128106595147913)) (lf 132507057823917) (lf 3227975))) (node (node (node (lf 756688309946753158) (lf 126456924602470) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 132503030833297) (lf 14899142750) (lf 132503030833297) (lf 132503030833297)) (lf 6376087579) (lf 16980549861)) (node (node (lf 101715631349897) (lf 1135014320024813612) (lf 101715631349897) (lf 101715631349897)) (node (lf 105016045559963) (lf 990866690986868744) (lf 105016045559963) (lf 105016045559963)) (lf 8657838175) (lf 139104127525053)) (node (node (lf 53330676293657) (lf 131956831969382) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114325151) (lf 108863462883376) (lf 17114325151) (lf 17114325151)) (lf 66527500738601) (lf 3211529)) (node (node (lf 128105521225897) (lf 1035937878343729216) (lf 128105521225897) (lf 128105521225897)) (node (lf 1794255) (lf 8560280150977884684358) (lf 1794255) (lf 1794255)) (lf 13503516619794991923246) (lf 3277149))) (node (node (node (lf 113261375897734) (lf 1135014318682636312) (lf 113261375897734) (lf 113261375897734)) (node (lf 11363716799950966136882) (lf 1153030368271532102) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 68725718556701) (lf 8658034793)) (node (node (lf 1286173) (lf 878307492936286266) (lf 1286173) (lf 1286173)) (node (lf 35738221977645) (lf 10335420442) (lf 35738221977645) (lf 35738221977645)) (lf 123710025212065) (lf 140203773386943)) (node (node (lf 123708011454621) (lf 109961767157790) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557171361) (lf 122058407919676) (lf 106115557171361) (lf 106115557171361)) (lf 136904835899593) (lf 3277089)) (node (node (lf 12685025453) (lf 1117024664016584800) (lf 12685025453) (lf 12685025453)) (node (lf 16040714439) (lf 1071978764487606352) (lf 16040714439) (lf 16040714439)) (lf 8855513644349823500462) (lf 3178861)))) (node (node (node (node (lf 1597587) (lf 3539321) (lf 1597587) (lf 1597587)) (node (lf 1433767) (lf 1071955127940530202) (lf 1433767) (lf 1433767)) (lf 134155184283858) (lf 958563)) (node (node (lf 14295670941) (lf 1035935127282958366) (lf 14295670941) (lf 14295670941)) (node (lf 1564823) (lf 1071977669606621276) (lf 1564823) (lf 1564823)) (lf 69825498701911) (lf 16846119099)) (node (node (lf 14832607389) (lf 123158725681248) (lf 14832607389) (lf 14832607389)) (node (lf 139101174472877) (lf 103364830920736) (lf 139101174472877) (lf 139101174472877)) (lf 134706081112293) (lf 141304359002337)) (node (node (lf 3154452519) (lf 131954818351128) (lf 3154452519) (lf 3154452519)) (node (lf 1859779) (lf 130855172161606) (lf 1859779) (lf 1859779)) (lf 1925347) (lf 3359035))) (node (node (node (lf 13356032135) (lf 107213659177000) (lf 13356032135) (lf 13356032135)) (node (lf 97318524526737) (lf 13288128563) (lf 97318524526737) (lf 97318524526737)) (lf 8120885273) (lf 8389599349)) (node (node (lf 14429708439) (lf 1116999921246863400) (lf 14429708439) (lf 14429708439)) (node (lf 12416622745) (lf 120955406614536) (lf 12416622745) (lf 12416622745)) (lf 9371954918371161194702) (lf 139105067180253)) (node (node (lf 10671579287) (lf 1117010368419266646) (lf 10671579287) (lf 10671579287)) (node (lf 4228341807) (lf 8781541979780278698016) (lf 4228341807) (lf 4228341807)) (lf 128108608413863) (lf 141303956119745)) (node (node (lf 10920940896786848227336) (lf 9297969755648862617644) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 127556839325832) (lf 140752387571806) (lf 127556839325832) (lf 127556839325832)) (lf 139104127590573) (lf 3195211))) (node (node (node (lf 900812294652559497) (lf 138551552508028) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 132504104607889) (lf 15839158380) (lf 132504104607889) (lf 132504104607889)) (lf 14832853147) (lf 16443547829)) (node (node (lf 10404368998033204142098) (lf 1035935128356700206) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12819325083) (lf 1152996279988125704) (lf 12819325083) (lf 12819325083)) (lf 70925010329633) (lf 9445872513899808129212)) (node (node (lf 10625756967207516209176) (lf 136355549569144) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35738221944865) (lf 127555160834096) (lf 35738221944865) (lf 35738221944865)) (lf 132506789404901) (lf 3195149)) (node (node (lf 15772016813) (lf 1144046259633373248) (lf 15772016813) (lf 15772016813)) (node (lf 1925339) (lf 8707863110767084290118) (lf 1925339) (lf 1925339)) (lf 140203907735787) (lf 3318163))) (node (node (node (lf 96767761850504) (lf 878307490923020316) (lf 96767761850504) (lf 96767761850504)) (node (lf 1515701) (lf 135804450734160) (lf 1515701) (lf 1515701)) (lf 139103322218709) (lf 141303956185273)) (node (node (lf 4093878299) (lf 1116999922454822970) (lf 4093878299) (lf 4093878299)) (node (lf 68723839311901) (lf 129752707727386) (lf 68723839311901) (lf 68723839311901)) (lf 1153045214564941984) (lf 9445881518900173848766)) (node (node (lf 123708011454609) (lf 109962840899630) (lf 123708011454609) (lf 123708011454609)) (node (lf 141300197728417) (lf 140750105870396) (lf 141300197728417) (lf 141300197728417)) (lf 136905372803241) (lf 3408169)) (node (node (lf 15906349229) (lf 846775145363636232) (lf 15906349229) (lf 15906349229)) (node (lf 1958095) (lf 1153051255569743952) (lf 1958095) (lf 1958095)) (lf 132507192107241) (lf 3342701)))) (node (node (node (node (lf 1543577607) (lf 3416479) (lf 1543577607) (lf 1543577607)) (node (lf 16040452263) (lf 10738393120) (lf 16040452263) (lf 16040452263)) (lf 122609976631495) (lf 2007267)) (node (node (lf 116560313417874) (lf 1144021518340046878) (lf 116560313417874) (lf 116560313417874)) (node (lf 1515577) (lf 693629114774667272) (lf 1515577) (lf 1515577)) (lf 69825364418591) (lf 70926889558125)) (node (node (lf 52229017165851) (lf 136352865214584) (lf 52229017165851) (lf 52229017165851)) (node (lf 139100905906333) (lf 108862389141536) (lf 139100905906333) (lf 139100905906333)) (lf 1099008067021611234) (lf 141304358969537)) (node (node (lf 15503532199) (lf 1080969474154692636) (lf 15503532199) (lf 15503532199)) (node (lf 12027736546106338197510) (lf 15570108496) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 68726792429613) (lf 3277117))) (node (node (node (lf 1188972292462395396) (lf 107214464483380) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 132503030849705) (lf 655411) (lf 132503030849705) (lf 132503030849705)) (lf 8120967193) (lf 8389566565)) (node (node (lf 2214797335) (lf 878304193461829676) (lf 2214797335) (lf 2214797335)) (node (lf 16711688377) (lf 130851011411976) (lf 16711688377) (lf 16711688377)) (lf 9371954918370892693662) (lf 141304224719069)) (node (node (lf 14966841503) (lf 1117015865977405536) (lf 14966841503) (lf 14966841503)) (node (lf 12953575611) (lf 1044923081460154400) (lf 12953575611) (lf 12953575611)) (lf 9076870068535266394278) (lf 9482770506747171569856)) (node (node (lf 128104984289447) (lf 9298023798844391161900) (lf 128104984289447) (lf 128104984289447)) (node (lf 876623) (lf 130857722298476) (lf 876623) (lf 876623)) (lf 9298240007368015970476) (lf 3211601))) (node (node (node (lf 147337511141380) (lf 878307490654584856) (lf 147337511141380) (lf 147337511141380)) (node (lf 8855301943827497287824) (lf 15972884590) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 14698569883) (lf 1040503)) (node (node (lf 87421711769747) (lf 878304193998700596) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738222026805) (lf 8707583863400931000346) (lf 35738222026805) (lf 35738222026805)) (lf 70925010313297) (lf 69827243663455)) (node (node (lf 123705863954585) (lf 1144050657881211000) (lf 123705863954585) (lf 123705863954585)) (node (lf 70922862469153) (lf 891809488611885104) (lf 70922862469153) (lf 70922862469153)) (lf 136905372803303) (lf 3326221)) (node (node (lf 15704998060) (lf 136355549610104) (lf 15704998060) (lf 15704998060)) (node (lf 1695823) (lf 9445795924111591833670) (lf 1695823) (lf 1695823)) (lf 140203907735759) (lf 3457381))) (node (node (node (lf 1269907) (lf 1008913529384468508) (lf 1269907) (lf 1269907)) (node (lf 16443220149) (lf 135804584968272) (lf 16443220149) (lf 16443220149)) (lf 121510330736797) (lf 1121531563521933496)) (node (node (lf 51131384602653) (lf 954870336271843392) (lf 51131384602653) (lf 51131384602653)) (node (lf 95509714830349899919622172) (lf 8117459189826991996954) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 15504023779) (lf 70927023841377)) (node (node (lf 8265006124671624773776) (lf 125357748519012) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 7121298999747529801888) (lf 8707755018878469062716) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 9150666052578913616040) (lf 3440943)) (node (node (lf 15906349229) (lf 16577003528) (lf 15906349229) (lf 15906349229)) (lf 184724396580942) (lf 132507192074417) (lf 3285391)))) (node (node (node (node (lf 1122439) (lf 3383707) (lf 1122439) (lf 1122439)) (node (lf 35737416622125) (lf 16577331248) (lf 35737416622125) (lf 35737416622125)) (lf 1108003719927611542) (lf 2056419)) (node (node (lf 5838725143) (lf 878307491728326696) (lf 5838725143) (lf 5838725143)) (node (lf 4362543145) (lf 8117288043145546956808) (lf 4362543145) (lf 4362543145)) (lf 105785658228184424395685918) (lf 68726792364093)) (node (node (lf 88521357615255) (lf 1008922877850550356) (lf 88521357615255) (lf 88521357615255)) (node (lf 9298023808194401632412) (lf 127554087092256) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 61029808365639) (lf 141304224751857)) (node (node (lf 1384489) (lf 1144046257217454108) (lf 1384489) (lf 1384489)) (node (lf 7896134315035445444742) (lf 122060555403356) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 13429788191944845590572) (lf 3440961))) (node (node (node (lf 92919001325703) (lf 116561319952468) (lf 92919001325703) (lf 92919001325703)) (node (lf 97318390276241) (lf 14765416540) (lf 97318390276241) (lf 97318390276241)) (lf 1549304248956256280) (lf 16980582645)) (node (node (lf 88520954929289) (lf 1035935128222482476) (lf 88520954929289) (lf 88520954929289)) (node (lf 1531963) (lf 8191246156226359771144) (lf 1531963) (lf 1531963)) (lf 53332690051153) (lf 141304224522429)) (node (node (lf 35736342749213) (lf 131956697751652) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819325087) (lf 8191345248612301635616) (lf 12819325087) (lf 12819325087)) (lf 1908841) (lf 3318163)) (node (node (lf 15637815465) (lf 1080987067548958766) (lf 15637815465) (lf 15637815465)) (node (lf 1679555) (lf 999907975236288582) (lf 1679555) (lf 1679555)) (lf 69826438324271) (lf 3227993))) (node (node (node (lf 95668115996806) (lf 1008913529116033048) (lf 95668115996806) (lf 95668115996806)) (node (lf 1482931) (lf 135802974240838) (lf 1482931) (lf 1482931)) (lf 68725718605853) (lf 2089207)) (node (node (lf 981871590655615122) (lf 1035935128759353396) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 33539064504365) (lf 7305757414586021543962) (lf 33539064504365) (lf 33539064504365)) (lf 6510223393) (lf 141304358985951)) (node (node (lf 106113677893785) (lf 864776900026302492) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115691421857) (lf 999895880608383024) (lf 106115691421857) (lf 106115691421857)) (lf 128108608430249) (lf 3440927)) (node (node (lf 59927477755949) (lf 8486511197877514797142) (lf 59927477755949) (lf 59927477755949)) (node (lf 6375989319) (lf 1071977664975962192) (lf 6375989319) (lf 6375989319)) (lf 140203773452463) (lf 3457383))) (node (node (node (lf 12147957907) (lf 1116999920441557020) (lf 12147957907) (lf 12147957907)) (node (lf 1564857) (lf 135805524607056) (lf 1564857) (lf 1564857)) (lf 8265136760400524181660) (lf 8389615675)) (node (node (lf 103914654638235) (lf 1035935129564659776) (lf 103914654638235) (lf 103914654638235)) (node (lf 139101174472891) (lf 990876586591518746) (lf 139101174472891) (lf 139101174472891)) (lf 64328745951333) (lf 70927023611969)) (node (node (lf 15369347241) (lf 138551888052348) (lf 15369347241) (lf 15369347241)) (node (lf 9445602264933327044768) (lf 999902477678149692) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 13355992209000642732130) (lf 3391797)) (node (node (lf 1360147564766552102) (lf 990890333439754248) (lf 1360147564766552102) (lf 1360147564766552102)) (lf 14430150867) (lf 141303419347121) (lf 3359091))))))
set_option maxRecDepth 524288 in
private def p26088 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3844e883d907ba12ec1e083bd171e1b8425a812b09be2c5a070c9d107ba12ec1e083bd01c212c425786e10256137c59140e199560f544e884190cc60da41ed83dd076e0ed425d83c1077a00ac66684b500c2019c37086e503f22edc5298a5714aa2db426f81e3164601b40348b53156e004c02987550e9a1f3c40887ed0ef61d642ce859b044a089c27e819f0342068c1a4834b05ba0bbc1078295013a2bc4080817501c20abc0e6818c813b0344069809d0ebe0472666ccab13a20da41ee83b50786044c095813309be2c8c5908ad1161e03bc0f180550e9a2044665c75901a20afc10a81d88d5b137c58d466d8dc212d221dc6ad0d7218aa1b4c4bb13a232ac1e083bd08761b8425a84af025604d409b841709be332c331802b09760f0c1de83d5142a1afc33683a10bda0ec402d8217052a0da439b82bb057a011a336ca150cc60f0c1e085310a660a541b487370cda18ac165869099970f0c1de85f50a56178a21dc02b09a210ea3e0c1eb064510ee16a89d10de632ac1ee83b709760f041de8bb707aa295c35f84df16460dbc095810d09620184033817509021044036806903f202d42048b53156e07840098c2d00a61d543ab87cf0f361fb43bd87c10b3a166c112843b0c62068c334880d100e1ff440b87d7102a141430886a4999307ac0c34c818fce1fb440887cf0eb21d546404cc79972014a662c1f104a1330e34f81e301f233062ce8cbf9816015265ec36306ea0a5265dc263002132e6605859c996b018c2ea897a9967134426f8b3e985b004c0d28c2c93a30f641ed83dd077a2eb45c4802b13a232be10a806693a30f6c65783d9171200ac1ee8bad077a32cc03189d10bf217d465a8b4c996f02d40a3804d033e08aa65ac3db19562eac0f083d9171200ac52483b709760f041df83bd09be2c74093806902a22ac41d8801300a60e7c3aa841d0f9e0ffc3f684810d2616724e8c3bd07b60f645c4802b1966018c52483dd175a0f0c1df85e70a56137c58e812700d2054c1d8898f073e10cc20e83ff13a132ce1ed83dd042a2eb2657ccab07a932b610a806299570f641ed83dd07a632b46558caf175a2e7c5c4802b0be213644bd8b1d042a2ffc090815115d603c44cd4caf995a32ac1e984bb07860f041de8caf0be21b844bd84b500b617a2656c3d309a213745d34cab87a60f6c6558cac99631f3c3bd4cab87a60f6425d83c307820ef46558caf0be21b8425a85e3073a2e1c09584d9162d32be1ee84d1174932b62688b9e99570f4c1ee84bb07820ef425884af0dc22e9426c812b164532a609584b09807300c65484c509a22fca654cc0317c212f45f44c03898e13742698bd887470e2c60183a107460f9400884050839329e062804c98430f4c6104ca5824e04a414a4ca383222fd2650c4d907f512de3e787ec85730ae406444b3896e0f1c2594c9f8bae173c1e84c9d8156107262bc65f0682315a376c65f0dd9326e03b80109933139c2414c9780a632561f98c938eae1e6c3de4c9186760de2647c307012130f632e8c3c98d71d4401b874990061d2233cc65d0cf12076635881c991b204c3f44c198cba3062645c2bd183132162b78c8499130cec38d837e8587097406582c2990f0974161481f903e2072642c65d057619ca641c16306f932060288003019d31fe606874c987b15cc61e4c7d87fe107a63dc7cb10221ed23c7c81f0f1d31762b28c5c98f3156c63a4c7789ea1402548c0f1152131d60cb853898e714243154c558cba0aec62a4c718cba15a433947838cba3152154c25d0662032c32a82a901361e0a637c56503153106159833b04960de2609c1a904f6304c3b6478382361d7e13d8c410ebd1d063a0878284cf096c1334c6d8cbe1a0c3744c6b903e20123b9c7fd0ee52026405880898d31a0c3654c678ee61ff44064c658efe201a631c2470c1931860a58c5f8e9e204c3b14c5d8c8e169428b861f0d91316e32586cc8f431d043d047df8ffa1f7a62cc65d0c82316414086728fff197432282b10ce51d0e3a187ff0c25316627b85388eff205c3bf4c578d1a1bb23c2c7430f0a09ea3b8c80b0ee11f6e40f87da98ab18fc3394c5384c2197c346862a98a319fc160c25d0581313e34186ea989b161c0e946d1889e037a367c6d10c2a1b3a619c663014e0ffc20e43818cba30ca1bec38104fe0df2625c125189301dc06f4c478c9a145a3f1c71d06761bb21b9c2b502aa03221b0c37306c20a5239fc73f0fc53116146837898870adc33c47778eee3106405878887430e2c1d04c3f8cba30f615d8678987330e414786ee98771854310840e9873197c20e86210dd114ee0cb853a986f0aec33b4c35857a19e2619c2bd0ced30c60cd84f70a6d30be3208670985b014c1128c2b8e9e204c3bc4c2980c2018c0258049015e0d0c15c8c02984f081c2f34c258ea6308e3fb87c69843161c1e84c1f8182024260ec2c70246037260dc01b006d306631f8674982f08140314c15856a0dfa3d2c8110f49304e40f8784982306f40254c05868e1a0c6024c0f817e0a52606c8110eb1302e3f687cf0ea9302623086390d49301e193825d05b20b02602c65f094a1c3c376407d80fa0042601c661032e0a52600c3410d1a0b4a5ffc3ef00cd2ff615a816901912fee32f85df17f3066c29e4bf7832e14da0dbc1c7036e0a525fac4f50a45) (q (ReplayFast.packedGroup 6 0xed45308a65013a2bf41fd810119a9068e0ee83d7034611cc5938bbf19d603cc1a787550e9e1f3c409877b0ec6089c0fc8d3500c6007c6938aba88e707741eb83db16560d3c67580f30eaa1d3c3e788130ef61d8c11381f908e6018c032801f0226347455f476985560dda239c3db19c62caa0d1cb8508e6077410d83d707ba2b4c3b48b2d17aa0d3c675874f10261d8c4b1806f0346345c27181130299258e596834f03ba33ac3aa87cf0ef6089c0fc874f10261d8c56983d7003e32ba3b4c4730f8e1a6c3b481a395a607741eb81a3069e33ac3aa874f0f9e204c3bd8763044e07e455380648ed31f1c34d847303ba086c037801f03460d3c56983d71a5e33aa0d1c3dd08920f5c6848b31165e068c56f84e50dc21d34257881116e511ce2398477970a0f6c5c44473958a07741eb83b715a611cc52f8bc1164e01541a787550f9e1fb43bd859b044e08ac27e81f9033e01940318137026a00a469c818888e72b4c1e181dd07ae0ed41ee847317aa015468b874d022604cc4088ccb15f511ce2398965162e086c1a7895f06fa1cc426f896288e711cc669847707ba07741eb83b7162e0d3c69b8d17022604dc09a8cbf0b3613f410a8063001600a469c8095016a05243b487cf0ef608ac0cf81889a73097c6984d3787ae0edc53180550eaa1f3c3f6877b0b36089c11584fd03f2067c0328063026e04d401481891a6309bc14a4ac583ba086c0378ac51a6234d65938ce381e6338a698c1dd07b62cac0798d30958b2b145c24ccd844e05340fc811300cd2b161ee821b15a601bc00f81dd158a3332671c21b00de007c1eb8d31164e2efc02a834f0eaa1d3c3e788130ef61d8c11381f900ce044c6714d31803e0f5c1ed8d31165534ce5e88bc307c62efa5e8c3dd07b62f42698c34f00aa34be3aa874f0f9e204c3bd8763044e07e4657caa700cd2b166578113162e0d3c5624caf87ae32ba666c21b00de007c1eb8b2f069e33ac3aa874d0f9e20443bd8759044e07e403381130266333457e4d2d88a6162c1e84bd7834a00da5e7c00f07a12f3605a80928cdb13a43364bc5979e330c5e24ac1876e2f5c6618bcc957b0edc55e8ac09a570e3c3154d29816a00ca3cbc8130fee16343bc8797044e0bdc0fc8d249a4f132405c814e9a4b0afc0ec4d1b856a0dda5bac2b306f12dc61da87e70fda20443e787590eaa033c00180568f8f1f1c5ba8b7099c303040244b7599c21f1c0ee8b7507ae346c0778cf902422bd2691c1f90692089a68dcbc119ee2aea5e5c3b717aa330c5e54d0381860a54314841e99c713240a64ce18f8e2dc43e38b7501e62c9a5bbc13319f52b4e5bb813301e603bc5694b7781ce03cc07c80ef165233ec5694b7583ba1f1c1db80550eaa1f3c3f6859d17812be63cd875695bf03bc02a4aa782262a9a3e3c7c702260f6c1da8adf025604845ba8ce11a362be2588c21519dd2b7e3e3811307ba340c1ed83b719c62dd45bb8b110266167456f8c81876a03a46404ce387ba340c1ed8ce316563384690c7ed0f9e1d546754d1d817205223b3c7f70ecd338e68e8ce29a3f1de41134d1d869e1f1c08983dd1a0603cc562c055158a1d3a671c7c702260ed467181a31a3703bc64047c590261f1268cc8110eb234360688cf5842a33c25bdc5f516f316342f44b738eb2198c224813502260ed40d1821519e20344073847f0816107a562c8130ec62a9e26f814c8f8f0f746818cf507b60f5c1db8ac516ea2dec5bb8b790b3a34143f58b730fee1f1c6868b1119f233dc5534d0d87b62dd41da84d908d6039c0768ce915bd2b161ee8d0319ea0f6c1eb83b71a1a33e45628ac115862af66618abc9a2b009c20f4ac587ba340c1ed8d15158a346268bc21500c934561ee8d0319ea345a562c3dd1a06343427483dd07ae2b1468a88130dc21d1c25a83cf19ee004c5e9c21500ce17a400a85f5006e06945e94d1999ee2f3a68bccf717ad345667b8bd49a1b0f746818cf51a19344e26f83fa9a2316341e84d0f889212d2686c21b07ae34241a78ac510261de411381f91a1701940338cdf803e01ba562c3b70fd2167466f4ac3957e2b0c5628d0588921b846824d0987b60f741eb83b716622cac59783090dc22ca4683c4491a0b139425a4d0383b6340c6808b789a07076c0ef8bd51a03085467fc58d03a533f627183fa99f701dc3684cf9803e01a40304cf5876e33d42ce87e910261edc6764cf78026336267ac3dd17aa2ddc1a88b7707ae337c4098779044e07e4033800b003e2b0400980530eaa1f3c3cc8cf301ce03e40778bc90da22bea679c2f719e30afc677c58d03b133b626e83fa99bf0f5c3a78cdf00aa007c079806100d22cb2675c0f300a933a603b8ce788aa037a672c7570f361ef41fd4ce1876e2f3c6708b7499c70edc5968b1119c3077c2ce4cdf8e9e1fa41db859d15823376009805299b732c43dd4cd9876e331a66bc6630cbe12e266ac4bb01c2120a669c3c1077a3346331865f095d333e09b834500cd33361da83bf019e01c400846278512189c29b4cab8382013252bc0510e9a1d3c40888130eb21d1c0678007006d038626e80e094a701b43afc20d00c503863af80e107b60f745dd8baf14a6137c5924a5380560ef44e8c12b195d1d7e07083d909ba2e421b4c013006d0c266618b2c834704ac0998ad2823b024c184809481c3) (ReplayFast.packedGroup 6 0xedc04e81ff8b3a1fa43cb87ea813b0f6434d8b9c80670f5c0398cf9007a0f641388777076e00cc04e8ac719862b2a04ec03d00e609c41ec877707ae33e401983df076e07fc01e807304e20f643bb83d719f200cc1a5834d06a20d2409d83df076a0e6467b8a7914fa2fbc0098aa700aa11543a6874f160620444098cf50eb21d1c04e81a118350e661ec86930fda1a7c5f7801309d21b8402a87390e9e17d4409839917d51fb61ec8be1002613a437080550e721d3c2fa881317b60e663a3880080670d441ef83d907ae00cc5648d05159d00ce1a5834d06a20d241ef83d907322f945f48cf7002613ac02a82dd0e9a1d3c40888130eb21d1c0198b01020233ea019c3d907be29d4538801b02760ed4019439986a20f641eb8d05173909c61f083df07b20edc5f68be70256330c5ef827101ce03bc1cc4271876e0f641f08bed03be0f5c1ef8be7025633e4566801300a61d543e787ed0b3613f43a788130e8e1d3440887590f321dec67b869b17e2330c5ef8d070dbe1b9422484e709621a4c5438a8314d2089c11581f9033e019c01480270312298414a827108fa2afc536c3ff0c5529a61ef83e107b22f9c273801b15022a1409d83b506920d3416e834b14d200ce04e81a1006602d4085817494d32c1408083989003069460d4073807a0f640398b1307be2dfc40080e701d203d45708b7716f9200601e83d900e62e040f083e117060f7c5bf83b500aa1d344088759151a044c0998d0d15c1184e400861294cb1b845bd41a399d22bfa039c1a3007a0f7c1ec83b700e607fe5ec8cc317c901ce01e83d9034629941a783e104360f5c0ff803d07b2068c53283e1076e077c5458113026601cc34f8a8880e729b4534807315fd2a2e01e83d907c2068c5458a8d84360f5c10a8d0a8ec31f443b04a8b876e330c5ef4a65876e2ce46618b328b1333ec583439999f62c120d1c03d034612ec53284e507b2086c1eb8589069e0774079839919d529961ef83d904360f5c5f28b3503c203cc1a78a6507331d543a787cf10261dec3b18227029a07e40898d0a834700f41cc81a28eef076c68041a383460f7c1ec83b717d22f940f0869b197229920d1c3e107b2086c1eb84490b120d3c0d181ff94f229f40ee8ceb0eaa1f3c3bd822703f207fc68541a387c20f641db81df0346044c09987770d362a26690859c8eef2a345448073160d068e0ef834f04360f841ec83d7076e342c25a81f903461a6c2ce87e91026347a0d1cbf1151617640d14589876e2ce459e81df0d3616743f687cf0eaa015407380ef16ee2b521ccc03d07c20f7c1ec83d7073229e45f28a7d17da2ce468281ff822604cc0398b0281d70b4c588407381d60d3c1da81dd19d61d543a6874f0f9e2044409877b0eb21d8c113822b019e03440a4818f065e01cc152827b0eee07fa1ccc3b703be0e642ce87ed0f9e1d5401e858914cb0f7c1ec8ceb1669162601e81df076e0e642ce87ed0f9e1d542c483d907ae3414089813319d62b540778b708b130f841ec8ceb16750ece27e859a873300f41cc869307c20f641d983df07b22e521d9c3d70b122e6a1ccc69307be0f645ca83c107c20f6410d83d714ca1b846828ad3095e044c09985f50822077c1ec83b7076a0ecc58c8ae7172e0d3c0798ceb19021d543ab874d0b361f3c3cd88110ef61eac3ac822b019e150c003839895a71b845694a6583be0edc59d834f01e633ac3aa87cf0fda1dec3cc859b044e08ac27e8a64965f02e401d4b2d81d22cae08b8b2989922c9e05c814a95fb1f143db4afb826633a257bc7e910261eda569c7390e660adc1bb8137043212d41e785e8958b1d5c3cd87bd19412b0e39c8d230bd1162668281350b11068e10a858d03b2342c2f48133180100f60d18b60807700f4000803a86e70a3c1bb40a381460dca560c2bf05e92afe1c7858f07a12af62c8858f0c55258e10a8b788f8f112464c476b8f361daa2c4c44909ca1b8423e84af08e7198c63e43098b16162431541a38f8e0f5c1db81dd034611cc1ee83db06122f2c4b18ac1157e04ac3708aa719f20f3c55e801300a61d3c40987471586330c5e94ac387ae085403385e9002a17d45eb8bc6957f0edc5e24aa7825619b24b1c69b0d3a2f22239cbc10d3e2ef2184c1a303ba086c1eb83b507ba2f2c184834f01e633ac3aa874d0e9e1f3c40888130ef61d643b1822703f211cc6858113026611dc26c8af719e20342184c3b706122ca223bc34f0299068e3e381a312c611dc349844909ce042c241496392c611da533ccbd052a19bc39e496383462e141eb83dd14ce258c5ea812b1a2d258e53384e719a60f041eb812b19f2018403284b5096200a4013834512c6039c681817294cf2e343e3869b07ba139c66984890782077434983d7025601a42588ac30026258c02980e705de1d5424087cf07fe1dec11381f91a2a019a4b1c3d707ba12243e3869b02562b0c0ee83b700aa1d543e787ed0ef61e642cd84fd12c6089c1158a6583f2067c530c3c30312099469282f492c7077402a874f10261d1c3a688110eb21d5c3cd87bd07ae139c1e0812b096a1f1c34d848907861a4c1a682dd06962984033801512c6341453383fb19aa040460081d892c7004c4b181a1006d298602a874d10221d643ab879b0f7a1d543e7877b091207e411281a1042a258e1ee83c10276))) (q (ReplayFast.packedGroup 6 0x1d1c1b44d39833e061a69bc58703d2074a5e2c511178934d6090806684af01b4614820d0c4e04a40938ca5036e0dc412b4d33842a2faa53ec3d30b621abe36086af152e29f43154d2f824233025e2c1f31789349653d8d238e8e3372690c3d30d7616c268acd151a3d1bc639e873b0d061bc268fc06302a2019a68ec3410d1a1bc2639c50f18e5346627b85369a2f0ef41e485b49a2b07e41124c6b98d6015a686c061004e0a52685c3ff083934261028bea981f031c6074af995f20142682c7a504d1340e0fc8bea99ef0cf420f4cf58c921b32679c7a50e89332e0e280468cdb17d433686e1199533c637084ae99d30a54671c0a9015a004266ac19f0449334e34c859c99970f3c2f14cc181fa312265ac621073132be102806499530fa40158ca383f2019a068c44501a132862ce83b908d532760118010872f14641cb4c998ff2171a640cc0d088a32040674c8b881211a2640c0090f1531f628e82688f2b1e541604c798026014263ac209189d31c61f3852b0bcd31660f08cdc989f02ec061829498730f9c1cf45278a16149c27d4c2980da08341f7806497eb0fa40158cac97cf0fa401580668a5b14b40ce4bd188260e52553c4e708920fac25a4a8d8a560e82533c3e9005601824b1c02510530e2c008481787de32d230dc01f1851162630d85888f370f643cd481587b20fd2409c1e119ed0aa609e82a8902307945f3466d87d619b2405c3ef154d200e32c8ca28db7197c61c46d98cb22fd2292c6590a49148e32c85228cd3195433446578cae1b6a1cdc6570db10e5e1c2839a87270e141c94269870a0e5a12dc25b04d10e561c283948ffb03f452b47d18fa22a323f8c3ef12c51f961f68a668fa30f645e847a387d634123cac7a30f291dd63d187748f13202c3c447af90261eba3aec7d10eb91f5e3fe87d68c27205c30947d5902e20523e7c8170fa91e4640b87908f971f3c41447998f9e1e623dfc8030f7d1e9e40187a68f1720443c547b390221fc23d8c8110f9515fe3f2857e87771ec41dd47af8f5e0eea3d6c7b307751e2e3d683ba84f71e2c13d47898f1209ea3c3c78704f5310e32e8c8a9883198463a4c378cc231e2202c405193930d632f8c4e98630aec63845518aa23162617c71b18811f8e32f87e2982f197461a4c018cba30ba5fcc65d18852fde32e8c3697e31984618453b8cc214ea1d2c38b07491ba632f86e88de3197c37846eb8cbe1baa33bc65d0ced19ce32e86728ce3197433846ef8cbe1bba33ac65d0ce914e6330853897df19845fc453d8cc214f229ac6610a692b4e3308bf68a6f198429b439f87160e7a27dc38f09f5106e331841a8847198c211441d8cc61072210c6630841189e1f78ad28c3b18743134beb83da31325f3c06d040a048403283c903a52f6e03687f780560fa460b47f58b9212743fa87cd8fee1f325eac53303392f4e0f281d297970a540618bc984de02425e3c1e5030d2f160df8186952f113454b4bbf837a011a5c1c20905291fe63e787f89703079410281d103a60f242c882d300c92dfe36a85c896fb0fb422484e719511d7e1f7875e96f7042c060817a96f31a1c0eb40238042008a5bbc1bd030d008e011829496e715ec2e44b71885200d23cdc01316e11d2e3cd874a96e301443abc7570f361ef41fa4b3182021b42589c4cb07ed2c261da8b078d3e11aa582c01b06d12b8605c84d5029d2b5600d809c8387070c14a4ad38052085c0314acf856a0242564c11308ed2afe0978294952f112c3154a8d9a660f7c1f08be68393072414a478d84f61e8c3c6475b90261d6a545c58f03b12a2614a8029041e019a542c66b0e792a06205862a94cf11540998a668e8f1d1c3a7c8130e9d28b65158a2d052929f61c683d094f7004c4004a7996ca1a645b74a7583b229ce1308c0094e323ec48486fb120929a6219846c94cf037c005806094c303bc07c8b0894af048467d47ed8d161bb23f5c69f0b391fa600981a500a630ac11547978026295a3becc2b044d1dee10982948eb3007c02342d384c20cfc16946e38036004c0d1458b842a2ffa2c4c61f0b1614e42f6445389b611aa20fc26105a50e66331841e86c718ac184838f07a109c61a7822683471d3c4098747013b02e401a403d8b2218aa019c03d00660f645b1407386a20bda019c073007a0f7c1ec82710066044c095812116021ddc07783b500aa34643a64033807a01cc13883df07b20f5c67c803301ce068c04e80ef19f62a5a0d1c1a301f22f620d1c0e701de03e40d1409d81ce02740778cfb160102761cc83d71a0a0d8c04e439981ce03bc67d8b0286c71ddc34d8cf683ff1e6c3be40eb84de061204ec0e701de1622019c3d700e633e401e83d904e21ddc1ef83b700662b24565809d19862b1a04ec3d719f20edc6828acf0d363302019c033007a0f6403982710eee0f7c04e80eb17b22f9434f8cf681d700f40398033013a0f64138877707ae03ac53d8a7f17ba01543aa87cf0ef61e6411381f900ce00a40138cf30d3a2fbc65e839881d700f40398033013a09c43bb83b703fe0f643bb83d70d361a7c1cc8a6b17c20d8c553845508a603aa04ec3d904e21ddc1ef83d7013a29cc53b8be519ee0154349869b0eaa2fa43e784eb0ef6089c11581f9034a019c5f18029004e17d465e87390dc6299a04ec3d904e20f5c6828b990eee) (q (ReplayFast.packedGroup 6 0x1dc06e86d518ae260236dcbb9176e139c5d586d5130226cc36d8a6712e6104c5c6482988ba0b5434e86cf12fd1d7e4148ab51b5a007c035875f12d139de07380f301ea03a45b58ba315de09cc03b83231ceb11bc04b497784e60c8a4b4c53f12d120a625d8b9912ee01b41fd8b210f6e1ee4009874f0e92014456a809d01d22e3400a8aef00ee20a24bbcdad12ee17e45dc86670a7e25f43ff8c01031125de29f8dad12d3180c395853f12d225f42a3854512ee25e427b8bf11bae14d2739c3e11c8539c627b85349b2f0b2403b83cf01c500de6cb80369b5b08dc126819f173206f46d68ab49cdf0fd46cb83689b5b33cc6eb8b8c99e720546cb8b0498372bbc16480771b59047e00d8c1b19e631f203dc07b023e037a736c0f708ed39ae0ed81dd16d60714734c27303092a360158a8c9ccf2bbc5d58e6582062bea731c10906de0c8a730c1b30309397e07880ce984b309402a4e5d83ee161c6f54e5b8a2a143431547f580c2018c08981f90fe9172e1f487bb0f6a1fe43d8849d0932044c2088067074a07e428c85ca9cb3019c0ad806287f312fc1fc40e187ea03841fd4e5787ba0f6c5d64e558d3e15ec65c4e538322149627a85248a630fbc0158531074139461ee83f69c9f0b240ea4bcf88b20b345e74e4d8a2a143454b4e4b83da075a724c34f0455391e07b84c308862c1a722c0f300ad2bde57b859a9c87006c1344e4183c2014a71fc1e119b105e60308179004e00a465e4e3d87fe2be6057841c8f9311ac57c87c89c7704ac5334df598fe01421b2c365037609626adcdf500a900b60168d5a9c73324c40a4e3782a612c25bac24916e938d611c81d29c6732540284e3180560fa41cf4e2f814e0e625e7cbcf01c538b66d780349c5709a46ca83f49c53090c1be4e2787b2389626f83f29c47192c32381889c2b1b1c3628516950b043c04c49b788de192436449b3894a0d1c37749b184c2097c70a49af8d6e2a124d5c10d063d26a64d489b7135e0b5c4d949a9935226c417089aa93530b7417589a89c4307ac0e940a599de29cc2f640a1814a02840084e1f84c22c4270ec25f0311386e2b381889c33043470bc6bf09013856086836f0d7e0c72709c10b090138463ab80528b0317c42c04e0f8a122a5a706c5310749382e1e781d69c130d0c19f8cee9c0f19f46ea86a50faa2082702c4c507f30f6c1fc4e03808a06226bdc6351af53806330865f0bc537fe03a80909b1f089c0198cb11b1d02c605880ab002137f65c68b5114f62ad26fdc57b07ba1e2a24fc1130822127a6cfcd9f07ed37e60f0859c9bef03c422280ce9beb3094234448788860f6c3d7448189020f042434df389a20fca6f8c0e903c20152168c2cf05a21baa6f7c767029510e62098438997332e402b4ded8b0e075a6f5c2c903ad37a600d83949bcf01dc16480e29bcb06140c385610ffd2fde37786e904fe185433a45bb8ae62fda2d9c5b3078616ea6f1c5d5033614da3f1c68309421f8a6f0c2bd0191377e199839a9bbb086409480649bb716345e94dd98d061c3c36446398c72119c3524dd780560fa40314dd58cfa0e6a6e9c70d068a176461a4dd18df2373e196835a9b9b0cac1ad4c9f993e1baa6e5c7b907e916062c085b69b931a0c3764dc788920fac1e84dc587ba0fd26e1c01b1b83370463e4b8190222e026e0cd95102936fe07a8d931b390fc626b83f09b7b005403047e78f161f9c2ce4d798ee61e02624cd79189136ee036812b02f1095e2fb82569b2311246c84db98202113c23f4db78f9e1dba678c4e519e136d66d98c931b3936ce0098db181ea01426d7cd9707e536b622780e299e30fac6784c4b81fa312a0b9c06d024205ca6d5c65d0ae936a61f6812b00c1369e09581769b4b1aec2758483079e16c26d1c74f1b461edc1f94da380361d343a887a50e920e5421680349b4312dc2cd4d9f8f161ed26cec4d907e5366e3da83f09b3320546cbc74b0f7936563d387b89b27324c0284d9187da12c26c7c7bb07e93636009859b1816014a6c5c0131b13205464980529b0f11143d74d85825630a2655c0c5195532662c085e88f5b32643d64d838d0e107a6c0c0b5012935fe0e080469afb04d403043bb8f4e0eea540c40d1501186e1f480250742186c1cf4d7b853a19a2342c48308fe1924342862a9af30cfc07146a38faa1a8a6bbc413093535d61e985b4839302bc21041b9837207226b9c449184135ae22383e30f152efe00f806b1ad62efa5c1c0611706018a10bc21704320a526b8c40b0b0535be6998d46977f007c0358bbe8ef7083c3bd4d6d826a04dc14a4d6b80c2018c06280bd17070d0c5c14c11803e01ac6084d69820a01dc0714d67871635960158010979b01c45e64d63822e358622380ce9abf009c6aec029052931f61f08c7c957f04c455f4d5b805e0a526acc57b0b351b061e986c1081a1212546c3e71519350e3228d429aaf024432880929aab04ac1f68cf89aa701a41f78627194a33e2656c069003e0fbc6564d5189d6120a6a7c5190749294e1f78a528b0b0f8428e83928b0716142c1862a9a8f0f4c6a34d4d8122024c6a5c279081d352654b862b0b0a0f42293c3ef0bde160428885269a8f16d42dc86bb0c1535160f485b49a870ac433a4d419a7200da691cd231609149e2938a7c9a7f07b40c34d3d889a113c20f4d3b99ba) (ReplayFast.packedGroup 6 0x2e645db80350a62181a30dc1dd01f20152302c0490ae2011a298c75f0e9e08a455a803516a239ac02a80e70a6207ac5b580f901de03cc5d18aef14ae2c82298c229156a071400f8185030e09cc2b18b6b009603cc0348b208453004c5cc8229171a205467987b70e9e186c02942299732004c36d85310e9e1edc11485f50c0908a601883b1045114c63bb8052845300d45a88bb1034a183436d802b07ce08a4018853107420e7c6f1881700ce01bc0898127024204ac0ad8aef1756111c3cb80ef16d6342c70c46db806a2d444b881dd16d6076c30482290db625cc59046db806a2d444b881dd16d608a436d87b70e9e31e407380e918351b6e36d8b9892e71afc1b7810d12ed25c65cc896f976e25a6009896780a61de63a7875f8f6e3712362c6c50c55186e01a8b5103ba2dac0ed843c8b970a543bd82c503a108a65d1803516a208a45b581dd19ba1d3c3db87510e92172c5cc83f91756186c5d88607034a30b472481f906d22c8400a812b17fd186e01a8b5104522dac0ee8cdd0e9e1edc5cc861b0db737145db46b985920372114c1eb0451186e2fa8b990c0b33b45dc43198206379a114cba3006a004c0188229079e0c641398deb030a062c577856501e22ec402887471bf90c6622083cf079600ac18c443d833e39a218cc0131bd6075c0088aef057e01c40788df501a508a65d185cb006a2d44009803104e6062c0c2819f0aca2ec418c80e702060144577874d0ea230343a48dfd0c360afc0eb81d10b1a163c0fc86050a2e08a435c843c8c370e2c22280d300e2359218cc273030a067c0c58ba30026379c57780f1088a01443a68751181a1d2418c82bf01a601c40038d2901210c6618c83210e4e31722e5c03516a2004c3bc874f0b962e8c029805103b6077407380f116d62bbc6cb8dea8b97004c01a8b510ef21d3c02981dd16d6014407381db04e6062c0c285650c1a1afc30d85cb0641186e35f8e628b9b120c23f83d10d8a1acc2058d2a8b970b24590851f81d22bba184c62b06120e3c6e3443d86920c6a1d1c3cd0bd906b61a78ae0806f006c01b8814815700ac0d680ab0746085401a8607074e32aa055c02b07d200d421e8607074e0e7c0558962887b08540d643a3835a293c528877a835b06b45cc80691642137c01583e9149e2944033843d0b960e8c14a8131026e147a23dc47b07ed0e8e1d1802b07d200d42e683a10a5e14cc30345cd806a0e9c5ea86068b9704bc09a851f95de2eac07483fb08f71edc3a7875b00a2000c6b1443d80560fa40d68b9900d22c8426f83a3006a0a0c65383a700860fec30387b70e9e09bc21e8e0d074a173423d8aef01d201540ed81d288f7010c03b8095188e380a21ec02b07d2019c528839d087a107420283ff012910f625584218b1a17b21d1c1ad00d22c845cc802b07d20e2c01a8a4f14a201141cf83a10822156c0cb86070c1a17542e985cd17fe02bc2108bab026e04cc25184a907462bbc1e884df05660aec07483d5133211ec39b44218226293c52883db099a0fdc3da87b10936111c0e08aef02620a520d6cdd7006a06b41d382150c0d06b6527861a82e700ac3dd85cb0ff20ee42e1413f87ba135c34e83f115fa11aa05fcb6b15de09cc03b8090806b04fc5cc8dad006a091c036806b16422ad40b989690e9e0f743db8bb707f617e42718bb8806b2e6409f8dad149e294401a8b21017e06b43db874f02e62ad45df875907da0fa405e8bab171a10842668413130506b61fa881507ba2e345db820d1bad05ce00980311b5a31e402980f303b62dac13983b10ac6063205fcb99006a2c8409f8a4f14a212ec1fd87b70e9e02fc55a8c7901ce03a41d88aef0c021f9427840bf977e0fb41f484f10c020ea201acdad006a02fc55a801f02e6081402f417382ae1d6205fc035097604fc5cc8dad0062004c1fd87b70f6a1d3c3d88c7900a6076c05f811302ba0484095825115de2eac10680f1088e0f6c5db8ba3093a13ac36a8bb8817f299c1d540359732293c52880bf002606b41fd87b70f721d3c3a48c7902e602d401a801b171a375c1058c7482e7039c0bd817306d62bbc0778b6a835b1b6c5cc40bf97322ad46aa8bab098a2ad409f80bf1b5a1d6205fcab5003e294c5db8d55175636b410d8a4f14a202fc0638b8307d22e341d48421082614fc2b1856d0ab227744f189a713be18c415385210a3e06b46db8500827f04fc123875f16422e646d6896712d20f5c1ee83d9176e2e342fc8a8d00560e7c5dc8bb10822137433380b919da10f43df87b892d32c841fa87b70e9e31e40798e6916d5259e0358ab4905309ec3b981a6827f1d7c590813f1732137c4ba475f827e2e6403689750db71d7c55a88290db604ac6dd83ed04760192414c01300da2e6405a8829175636a471d8015171a366401a4829898a2e623afcd550db713145d5413f827e304455a413f89762e641fd87b70e9e1b6c59089690ebe2ec430085f7105225c409f8c78905312ec5cc83fb0f6e1d3c36d8b2112d21ed43d2875f176217dc5db83dd0c0208ec4b78dd7171a006c13485c1130220a44adc33b07da1bba09fcbb9027e050c4b3895b1366260437e86f912fa310c4bf496980d6091c1278ab51cee31e2414c981136632ba36dc75f176218045dc85f7176e01b436d8ba310522dac084896101e22bbc73387e50242)))) (q (q (ReplayFast.packedGroup 6 0x3812024c0c100913bfe19181cd06393bf626289849df71afc39e4d7f87160fa46eb8a67194a00440cd84050749012600f8069018e0124023838b07d207cc53381b31d2a04a468640c7818e35fa77cc33906f13bde06081b3038201246528a669deb001c04e4ef380ea0042778c35116793bbe0898cfa9ddb19342074eeb8af60f843c54ee98e620df2773c41312193b9620d890c8fcf077c34f87e69dc70cec37740a583d60292184c6ab0d6e0c226d7cdaf15a93b861d883a09dbf01dc09c4edd89a20fea2e5c0750b9512761f782150fe212740334edb8ef6074a75ac3db1d693b660cf8b2e9daf0d5c36a87089dab14ac1d24ed383be1a7c768c57b0b39335666a8eae9943077c34f80f719413b3e2ef83a49d9b3244765c7df10193b260cf826f03113b1e1d8897a9b03052c0388d8088430fbc32f8661042a10825e4c0c517913b160cf854a9d870c440c44ec1888a37ea75fc413125901260248ccb07513af61758c6498cf319c0d54b5b87b20f6c5ad40bd817a01d40494a85803e162a136c0c504da2a121cac00107293aee0e081b305290ece0ed83b29d7310343154eb78206038a75ac57b1d1909c60ef82709a0b1ed40008d049d67004403a877a9d6302f403a80b281b7018c1e283c907da00440ec805f015302a406d4eaf83d639a2756c1eb1a013aae0f581d681d707040754ea9822632a2753c1eb1cf1086610c8be69a63041467d8077012e04bc0988d3083e70fa40f94ea58dc21fc23f5c1df0fd53a8e20280109d4309cc5b147e78af61f9a6cec1eb16c505361ab84cf0299070e2228d9d1bf61ed20dac1b50385205e6ce8c810f691fce2bd87b70fe639442e486d3102d3a7e22784848f23045c223849a8f0f1e443c34e9d80ee040c04845eb88aa17aa74dc5130c553a66202896281b70cfc06d813895ef2bdc6554e9781e605326b4c44f1ad13a5600f8cba9d27097c0c54d41802a35026bec0f301f22cca68bc5eb02212e0e0138d7c95371114078846a86e309cc084837087830e2c1d6883c86e30dac191425987820f3c2db425580da00ac5338127170507ce330866300560e920e3c1f30bfa14440df8dab031a097c0e3420b888a110c54d41c780da345c12a8209041634341b881c704b10956036806300ca09540138129036d1d6606087589a8b161c6a24b43897e135c5a14e918752012a6a4c3d31a9137a61f08de89d1f0f6c746c4470f153a2e222844316013a262c382051c9d3a1e12f826106413a16131826101c52fce26684e317e5127608986d3093939ce28e8e729d07113c18c4e8180ee040c139809699c3007c0348ce099ef075c67b81d29cff04cc67d4e7d8212048435c4e7b8f6e0fe273cc2730315048e091802f179510fe333843e9cef0fb409580649cd70fb40334e67877a0f242dc4d0d994a34326d5c6611b55397e0848c4f02e11ece3d987b496ff0f8c5bf4e5583c6395252bc0f114ad36961e98da49ca70f741f8466d87d619b2632c29d18c904b6274812c9c8b004c7224adf83c62b7a5c0c06d1701376e0f78dda98bb0a7462e4c11865a304270cc5431ca537ae0f58dea9bc313ac70c40a7814e37826eec3ef1bb9200e2a18802999f0fb46674e4b8b0e392a27dc58f09f539260538472880b198c2024c318c8230c24eec3d313b9371e0f68dc69c87113c08084829c771b1c6f14e0b87a61b1c2c385b698f731ec24e4ad386320b240f38e0a8aab193c28b44f789ee155456946b980ee1ae2706c44908ff139c23f4e03888e035267dc10519f537f63908c429bcf0f647214de3889e041c2424c1d81fe3072101c1e7058a080c0e84ddb8b0e0b140ea4dc7838a36ee2888186857b0af433a4db78a3a261a6d6cbc906f136a61ee8e249b332dc41ca4d758b0e35d2655c3db195534c60178d309a570e346954d978c8619c26bbcc2d03f2375a53dc74f0f6e03823a3c01314f61d1c7204d65870a110c1ef878a989711546254d298e921ee46f94cf38036178266dc01b0e9a1e942f04caf80da38ea655c4cd07e517ae03b80e48b13162420f45e58bd60f242f24c6598ba31946bd4bd180ee0372017c38b005e00422f0c3df17a117762ee85e107a1329e1038dda8d4b19fc3524c918c62151c63fc2a70cd131463c78c5098eb15bc61f4c5d8c6a099a4f1c10d13c530ae33f8c8698370d143774c118df22f5633e8656977f30fc0c44afd821e13ca546c4e702e9295e2228e5f18fe01524f1c6bf09050ac632282b10ced277636385b693070e2c1c68e2e92e7210c0084531856e1c5c6484439845630ac02a42298c860e02096c6e5025a12d2055c30d06f900d61148ab501562e345cc897313ba2c8421c8bab006a04cc57780e9017f38e402a4035973225cc4c180bf04522ad40558b8d13ba2c8421c8bab003e14c401a8b510f462ffc5dc81f909c60d5c1fb89df99b6089a21cc983099a0fdc3db87b90e9e1efc02a80e701d203cc5778b6b00ee09cc0488097016a102421c49dd84522ad42988a4f14a2269e0348d53018e07043ac498384522ad41ec89a6817f2e645d1897313062c842688229156a0fdc3db874f0182015407380f101f202fa4d3c0ab1719260e5cc897312ff36743db874f12e925de2218d7692eb03d402a49738eee14c24b8c26b0382061240bc4bb09691d7e112829f044d1b6e0ee8b6a8a63) (q (ReplayFast.packedGroup 6 0x1a4c33284ab049e1cda053c01301d23b64028407d933601f44c7409d802626bc73f8ae701d201443a987670ea21d243aa84b7043614fc0538a37147602e4597809d0032005c1b082b90c020ecc5ce42b980560fa41d28419033e28ec51b8a390a7e01ac73f8ae701d215ec2948b9d05720a0410480c917ce26344c884ab0b82264a1b0ca3b146e28e429f80510ea61d9c22483e903e615ec1ce85590aba14bc2948b9d09ca0d8409a84b08a53086c1d9c4e113790d8627283611df60abc5b1869303c6331a15cc02b07d20e9420c84e503e60d84157869305721afc2ba8b6309fa078c2cf42b987d207cc337870b1ada341a157c73d0e7219bc3728294814f004c03589af1cfe2b9c07480510ea61d9c01583e903e615ec79483a10832105c29785290172029c3008b9d09c2052c089823d847a299a053ca3900a21d5425b89a516c6043c359896513160ae40648bfd055e029c19183b30aed269651c81e3178a32e45ce869309ca0d844d249af802626bc57380e900a21d342bd8b9517c22b9a4d7cc7d01e626ba63eccfb0226004c02887530ece2ca45ca4be1981a2f846b54c1383c63cf25f0c0091ac62b9a5e2c1e31e5508f611e8be68a6f39443dd87bd0ed61fe40a58ea90b8d13e627c853693eb13544eac7530ece27540a549f18c9e18aa4eac1131e8d271e5f084c317d126f60a7814b053e0cac60949af95a62d8a4d2c739135e3d8a4bcc01d00d62a7400e8979134a370c58f49a5934a00746848b20934b3cc400e89a503c62c3a4d2c96912f3007458c48299a122ad2129c1e31d5e2a9200ec39100d62f141d68e7b04a616f410d8f6f03b62c144fa89f11566147440a89d512f21ed4126824f047a1e944d289c7137a31f40c7829f065200744144f6f9b422aca5e2c2531cf62f147b74f4b81e63d2c02a4e0f8a1e383a7b7cf6f00d62ad27b7c1bf1d5e3d6e0358aa503c603cc3bc80549cf7094c739c06b15592c1629d8e71030d094e1f08f6704a51d2e0748ae884a734245cc81e5040a074415f825316c63abc0df874a84a7004c07981e300a21d543a684b70f321e9479e8e73173a2e5c30081bf030a094c1328f5a8f570f1c242474b972e39cc3d5874b087b10f45824487890e39ea7b6cd591e7712dc79d4f6b955e3b0454a4f698e861f4c2824f6780261f3277dc36d1df51b161e986c49d3f3a7c6794f658d7616ca11ac067046a01827b1c6df0c5536be1f68d728f9b137c6d747a987c2104c67986d50f521f3424c45eb826617aa744c1f51d113d861c2844307770eec6794f5f854e06a27aec205063101ae0de806b04a3079412845838b062a7a035c01f00d6081406d47f78fee2e3a6f7c75309be37ba713c74f0f6e389a792c74f0f6e32aa2f0c0010bc13b1627e8ec49e033c946554e9f8f4e3c026d0c3dd1c2200046e04cc589fa36825f9c4f113d52e0e1f68b82962b081466246c58d8e3a7a359c6b30d892b8e26c8bf289b7136c5ec41e783ce074a54cc40b00f2024a548ca9101ea03a454c4ad7962a2b8c0798ad69eb70d2417a41238216048a21fc4dd087d3d660dd81b105293b663a88bc70e923b627abc01103320a527aacb7919ed1b3631f86cc9ea707a42db447f8892042c23f4da387b2368a7a8c3cf09093d3e03b80fd01213d361d3839e9e971d3c3db8e24953f1b1c1e985b895232a4454f4f49867617a2779c25f03092aa607980f5155100b61018eaf03620e2c75781bb052a00b47794f43983219d432184849a831d246a041a3834601426aec2fd0121107e0f28bd303a23abc0c283cd0b220cfc20f80a9002209bc0978d5c9bd337a43d2874c9c9f18047a1431986320f3c7274c5f81d2052c62f80509e8f08145f34f4587da01927a1c36d04a53ce60368205037e3ce27a0c26103b13cfe07c80ef15fd3cf634d8ed09e771eec6e24f3997020dac6624f3780da3cd61028e7694230eac4b5425180da2e041b5820504a1283e5078a110529142e3ff818889f7142c27d4f338606075a27dc52909f508060d8820104a116662bd85989e6306fc7574f2f83ca075a796cd430311048e227807b0216113c660807702453cae34d80ef19711cee32e865f0e753c5e0fc8f1686e307c41b8402f805e0a5207fc12501fd395607c8e549e5300ac1cf414d81d2045c0a644538d32114a6c0cf11022e360274fc44f020e120a74ec2731d39366600d8d989517041474f403d83b22a2c01e4f27992631e2792c0e91b252a0603b8d691d023c4c1668a809e4715ac1d84f2194e62c426bfc069003e031c6aa838b03e63a546bf4f1f802a02725b8cde900362dc278ec10f017919b6095866c9e371d3c3db8e04962b03bc0748b149c2f043c70b4f1980de2fd276fc0751dbd3c5e0f5810d03a60f0c2414f1587be3a3208fc1a5023d37d60748df51e213c4e1c780109e2303a46b14f0f8af6014c3aa874d0e9e1fe46fd87b70b86122c1fb45c787ba171a786c4fd1cf125ee1d6897a8ab7156c3034f0b80f2103a784c3ed0256019a2e3c57b0b8d3c1e0898a669e0b01840058091055605c26cdc4d11d8236561ee8d9a981f38146ca85e08967198c32f84b2837314744a3404f824e06e4607804e9a0304ac3d1454b8a3a152a052c215014a34024e8cdc50f671ecc2e446b987da274207fc0ff0d713c0e0908b30836b06d40c44f018f72) (ReplayFast.packedGroup 6 0xb0e19882c2866b124419a8bd490e321c40084d95808636521d1c3c5074536560b4806e9af3007c02f4b29854e2ca26b3c16d1dd11eae58d84cd17250ef61de87aa996713146594d5b81f22d12530ca6116cd354607980ef15a133de51480f91481337e1e18f5099732bb40778b68993b197432f873294f3327453c8b6a993b1a7434d8ba298bf317c4a74c7d879a076262fc547115911962338465123d313e01480da841300a4104805e8a671094420452d8af6330a0cec19d0a5a14cc7484c498ab2181a36dc1e10db530060098c5e94d311145348a9a88af161c0f68e4b0b6a16dc28a850d1eaa1a1c695862b08ae0f42338c671180218fc2d84bfd8d121ba2342c0ed00a9163e1e1858f0d092f8615b8f428d4718d46bd86a3100d1a3e3478cf68393128c0e44bc587be3d8253dca7b13212d0e34f8a9a846b08d43a94b319bf636524fcc01b13f12cbe2c38cf6902f151c40b4b29831e08740d44b2784be0ab414a49c185b20bb417389c095c300ac6eb8aa99e1201ba4d2c3d3134908060f2820095270e1478a4a9189b22d0a1b2c1f106c909560f9825493170adc4c54a3f80ee3122010c0211d611d6603487589457164c6c745cd821e17323fac3e30fe905ce1f181728d0b0f3c3424a1b8d120f42507c4d51ab5283636e85e28da304840368a66867f1b446b48bc9067e3272504c3851dd5281602a8a018e9e1edc76e49ff842a04cc4c6450998962b72029c50900a509662ff86bb04b226924fcc3d91c5927d61ab8b6e93df15ec6fc4171818204240b849ed9a8602424efc30d137b0bf40eb49af9d86061a3e6c5d9068a1baa14dc29b0f9913e611982b31df1066603080650332313c7828d0c88b3176c0cd84f8859b116416649a58d7635424cdc06d12f104960928b3093270e2c1d4883c894f129c767499181e231e24c7c01300ad263600f8e6a93171cb42b08672902f1c0c75e47cd84ce35e40d546298c521864207477d80c60d0c030425587d20952372c0f100a119de07781dd00ad19d632186748cdf0cdc348461d84c2180e0f281d0874300ac1f483a081bb0984131812101fa03722f2c6190c52097c131840f012d06c62f28a4e813b040404e40c98bca293c0d88e95071628c471c81b101923a541e58a1503c201546f880e71d0a28120d8c0c903c209f4145825f04c6180c3db874f00aa039c0d84603902a08f46898a1a807f00fc00845eb87de2ffc66f80648bcb0984725459f93be0fd22ccc77d00a915de0ed85368a9307bc29bc2611bd914be47082d711d911ae0d2803688a70ee4236441f8026384218cc10f06310ece0f281bd1de503260648a14873b0f647b343198d8e3a1a064c319143a032426f806b13e609846b48a0501d231e43a787b707e60f7420f8a5486db137c1ce40c986da01ac13089f3148a293c51f85eb09b203d46d98a050ea611143b38c2308d611a43498409147e27cc13e828b04c2097c064809915c204441a481f506350db60168a3f00d6186413e826109b227cc5228a551b6617ac07a820d0e9a1d4c50287a51846111454d84530d261a7c52d8a250bf20db437085e50e6a146433b8de70a5628c218cca1d06320a1c145848902720f6c131852f034614dc6b383b28a6f098420f41a3802637d40748007034514be03589ed00260a24143827d051614bc507820d17ce1f34504452f805a342450643b380d6280c00e89f8863328741d9831907f21edc035852f0a6e342450045378f8a01ac7238ad313dd14be1d983190a530f6c6da441f841a33ba1d9c2611ad10e7664a8c788633287403589ff099a0f6c00983f30f6e1d3c02880f315a628aa129c3d91b6908f6015838b1975041e083809c83630324048409d889e3a1203ec01f0021014e2878d48805b25e403e802d013a014a076cc0b1ab102760358aab07ba36d45c38e7f073a2b92029c02d00fa25e40358aab00262e246558f010f6e2b943a78c7900a603cc0ed8f5d16c100b611e831900fa00ac1f4806b005a06c404e83b10742146454a8aaf09b203b20d8c02b07d20f742de806b1cfe0ec41d0861d1c4a2a543db80e90e9e01540d88252805b0f746da802d013a2ba41cec3f501d23c9a016c02b07d207cc1ee85bd00d639fc1d883a10c3a0fd44b487b703c61d3c63c80e9005a2b7211ec3190479070e01583e90716070a11ec06b00560fa41c583b103873a8c79440ed81da0f742bd839d038614dc089814114ce2f9c11e823912010e760768816863301f4035839d083e14a46d487b70f6a1d3c1d98e65063200147b543b395520eca294c41f00d639fc6d487b70e9e3cc41d980f301d22a4a20fcf3100260f746da841f16ca078c708441f9cfe37143db874f18f203cc0748adc873b3cc41ce431980d60814029805103b60c64548439d873a3d6a1d9c05503c62a921cecf3107ba36d40f983f50f6e1d3c63c80f301d22b7451281bf040a107c67d8b6480fb25e403e8b84846b1d9c594407d80fa39ca0d8c02b07d207cc0d881bb04690d860048d62859b01dc1668eb6846b35b411a422f845e2f9a15cc2731cd213dc0c540a782262c9a03ec07d172602e46d980f513e902760998f4680fb004c01583e90716164c2de806b135e39fc57380e900a21d5425b873f013a0ec479483a10a322e5c05c807d0c06139405384fd17e216642a48be71bae))) (q (ReplayFast.packedGroup 6 0x243c57e887099d72dbc75d8cea9e2b245c775c42b1219379e42c8437122d01360068c17187e01326f1c38d0716213421b842b105638bc4204c27877e0e3c1c686b31bc500760f5801c95e70f2c1e289830971297620d888a94b729747828b2514b60efc07a80e9184e2e9c5798d2b1dd610346f14c279e0a2c941e683bf078a039c0748bcf15e500767828b25173a2dbc0ed80f3003a2d545b7834f01e601543a987670eaa32c400683c5044e07e4033811309be11da00ec1db00aa1d343d283cd078a0e2c0358f1517222ae400e8de7177614646134f15801a0f14118824700c50c1618281d69e17324c0c242e385c60b6416e88c685c722e4171890685bf3c2c45c82df11b13c2e16c82d711693b3676688029e0b3c141c58b9d17220f647858b5500d22ae4009846b176a384401b81db03c2067c0c3851117713c2e0368f049ae30f341df81f51ae13c167828f0987160eac41e4f05932600340608cca9df724344c188589dd70e3c1c68a5b14ba1aca492c91f124a3ba61c6838b086e10ac42d8e2f12393b86323851697ab2f544b94d4d871a003c0608d4c9a5b21bc47382e5120d29961f68d2c8b1300947a643eb87d62992103c2070b113b660f781d69da311f404784829d9f026478580909d871c8c6c14ebd95721e6c5c84ebb96de07745aa405f840a017a758c6830c7e1c2c3654c9f8566092c64446398dea19f431c4b298a8e2ca2628c30b0e4e0aac11d8ef894370ce411c898b82d2346a4b8c1eb12e1234e32085168657235438188d28137026c19587848eaf3144402415f82be346a344c2ab060e0dda2ebc641131516ae3ab8054895b3b0c2d58689095a0d9c2eb495b9436327a2ebc71b0676197c0c68d5f0bae256a08dc0cb0235357e6af80668d170bec0ec4689849e1c6c25685ab1d7a17642f544ad895a16ac17d8eba895b0cec127871b19ce16ac1868ea90dd6173c344868b049e1c6c77184ad1d613b0e2d5871b049e176475ec1ef0c11339e0b48c148b9f003c04845ab849e0cec38d83790b9e1a2c3448621190638a40ac8ce7050605bc75d8ee30b560fb425883d107160e6275dc5d919dd3ade21b88609d630f442d5c5ab0c11173e127871b0676320c71487cd0dd6056467385cf03b1339e3468c5714e61f343758ce700162ffa754c2ab060e0de2751c56307513a4e2f1819b0bd13a1e78985389c7f1a6426b8e3e86c7102c20683628c1f17ec7b2450782fe074a21cc34f01e610e2281c5030c1e141a731c20703cd16262c68cef03ce29cc2c44cdf8d7a09cc0fb8e6293bb1b1c4ee458383ee160a4eec9dd0d82337a742c511141938fe71f8c949cff09cc0f58e629cf7100472d49e793ce27a438189ca99ff26942fd8cfe9ce7131464a4e6b87b6132c64a4da583c2384264acc951c8133fe7078da48b6707ac67f45ad8b0e07bc4ee405383de161c6108053153d168e35e85fb0b65112e2d185ad07a1014e22583c700a5387e1e683371c330ce40ec4deb83b638426b8c6b10b6d324e18081d699171ac40fb8da8941b07dc73c4513879a0e3c1c683c50a26154c506862a989b19242074afb8d521ad469546b18d621b0c6954af9841e313254bc4a915f11d860c985c10db1046e1988c8702361d843c9418f831e08840d4405f80da3c0c090800b00bd278e22489e294f7085457047c595f62d9a38bcf550b6d114638b86ea804302c4010403f83c200fc59044079d5e01d475d44018b220b2c755403f83ba076c01f8d7080fb01e4203403f8a6e161c58c8b0f1432392c28a850d1bd60b2c5688e5b1a56100403c85871bd62b4401f8b1d1b5e2c6c1f683d114f601f454e403f807e2c6c203c10f04e6102c04b403f888e03c425f83f90f6e1d3c3e28c8b007d100650c8451152e101c2008b1d16360fe4649803f8dca004c7578273012a00fc54e4d7183ba3a9c58746c1879e1b046b841398efa04e26c6c1c51d5d360e15b867299d30adc3978674983f0d0c674463b8c760bac1334bfd8c860af25e2c3051b052a0e5fe8c6d0b6d0446049809504e604423d4c4c70f51298e2bd8bc4940711c420749fb88de103a30eca1d0aef081430e41d182ba01820c6c57703a206340ed825f18de06340ed8ef283a307440c681db051209f40e58ef28aef06340ed8ef3038a27ec2bb818c93f7074470f860683a306340ed826103a115e601583e91dc1156e1f684e70256343a1d9ce310ab20e920f2cf3b1da106361d98a0313f6156c130825f03ca18747978237036215e460f818c83a33bcc11b81d09407280c0d8855b14c613f47b64a639c3a09047494a039c3e298c1d98a0294c7387c54180c90ab633743a787b7102a2f6c53143b38766156a60fc4fd1b19047e009811e946303b466e4a058b521bd4483455b940a387c0d885930c0e156c2b881c5074228c2547ce1914ab13d43ee87cf0a0928b61a88226940b28e470f80c9140a042c70f80c904c627cc4b48a54940b0324144828704fa0a2c54785e501ce04245028a2c84c7097c1318c1e951f39cc0d88a8f0d3e03e402a8755096e39ac2d04e738362179407386851cd713f470e4e6580d62872518c9f31472362c5184e2d89560d1c05786ed0c42108a66fccdf13b937e619c823906fd0cbe19c823b06fd0b0619782c09bdb08ec69b474b8e962c6a6d4c3bf079a16e25eac4311099) (q (ReplayFast.packedGroup 6 0x13602683a30be716a42d2819d1496293435883c5077e0e3c1e686af0316392c3438c5a874700740ce81b9169e292c52686b116d20d441d189028aa323dc21388f8874706e410fc3cd032b3be433c8378809b00741e683bf009a3d442db8f2b1c3e06e40f78378809b0c2c0ce8a4b149a06e42a885f3009a30bc64f8bc7032a354c0e54125801a0f14031815900cd01362a885f3033a06e45a7801d009a17641d18b1f18a20d445b4812511aa087c5fc41258aa217cc02685d9033a06e45a783a3024a2c7a628c907024b067400e83cd001e074c0ec81ef14e6315c5b481250d3a2e821d1c01d06ae20e46f688f4809b06742a885f3061606e45a78a4b149a00741d181950396269c58f83571212241c41c86f5008a01344824bf983de231a2a8c19d03722d3c5258a4d003a22c42a88f3d113e19cc1a8864119162da22a8c5510372007470f83790be62f1c2ec88b30dee229c0b7882e978f0f340f781d28cf30cdc0ec4551833a06e45a7801d163e0d5c44f837d06fe0cbc6ed430b871e0e2c62088ad06160e2c33c819d1496293400e8bf90aa2322a185c38f071614e414682810a3206740dc8b4f003a2da41bc830a8cf314640ce81b9169e292c526801d0d623dd45b4830b86a23dc20cec53f06162f1c33c819d0b521694628838f07162524620818698a32f1c0ce85a50b520634185853f03720f341df838f078a3dbc2a38c510cbe1a0c35786b118b6062a2e9c5d30a6931462d285a9031a00747b986fd1ee23dd462883a30c153146628818a9eeb0e3c1c586610a721ac4622c28118893dce1c7838b129a31044594f71871e0e2c47f8c41113d3dbe2d2818d003a0e3c1c5893d0cc214d429c85d30d620a04146894506f21bf447e419d8cf22f1c185853f037200741c7838b1ede067c7b885350a7217542e98f7319d60eb40ce854712861bd44a2419d851a0a0400e800d12aa255c37c86f7120a24dc1bf816f03393dce1e6838b0a7e0e3c1858bc70cf23dbc7b885350baa169c0e94f71871625242a3893d1d46244a7b7c679178e0c2c29f81b9003a2fe44a48f3b129622ac37a8701056625344998c8902de211a5fcc38f071614d41c7838b1882174c45788b10dea22ca33cc53f071e0e2c5fc8539050219e27b0c8b10df222ca5fcc53f178e2fe42d485a518aa061a5fcc53f061600744a58f61129a1be45fc88fe9ec30c2c4a58bc70a7e0f341df8f6111fe175c2dc84ad108d3d8600e838d07161c144998c171b2e2184490842912563d4e250841a978f14fc185838f0716251c29c82811ea22f1a338cf53129d0c2e185853f079a0efc3388f609ec7150c4564f6186162f1e5e3894e9ebb0aec7a84bc78cce0072185c53f003a06345e38f5d1ec636a40c58c550c960c2c7b28f610a821bf44a28f6b8cbe1a0c6954f65920a150447e430b978e3d8c7ae853f1b52062c28c81b9061630bc3054f639eba2f1c28c853f037200742d481f71ec215044a187030c1630bc47e4f619eba2f1c29f8f6108ae37b4426463b853218ea617c4f9185e0e8a64fc3cd078a327c159832f0bd9115e22b89109ec331d47aecbc70a7e0e2c7ae4bc78a7e06e45e3860a9e9b151448b4bc7978e2faa230c46110ed2f1e5e385a7030a37942d281b9003a17647a682ab1df20be47254f4d9e7a15144aa8f4d12ad2f1e5e38c310b4a00747b08f6310a2213c37a884c9ec714fc00e8ded19d53d862ec8bea9bdb0e2c02283ac99d7245c48c86f512352f1e29f85f38372182a1bdc38b146a147452c42378656232a0dcc1b91ec208dc0dc8bc70b4a169c1c5837b071e17cc29a8ceb003a37946f68f3d1eca2da41718f631ece22e438188c69ecf0e3c1c68f6b11e2241c17386fd11ca3d9c4ac4f6b871e0e3417882ed0dea236447389091ecf193c6294f639ec623127b2ce7b1a6e15147b14f3d9e7a22c27b1c95505da241269bc38b16c214745b6423783722f1c2d285a707160dec1c785f30a6a34dc00e82370476379479d4bc783722f1c7b0c2371a6d3d767ae83a912213d761c585430752228222bc541122d06e610d861d077e0dec2f981b919d60f1422b41b987160e3c29a8a35149a06e452c4f5b929e251c7a9c54511593d461e683bf0f0619cc32085b08be70dec2f9838b07522452675c37b003a0f341e28ceb149a3d4452c85f31c013d461c58a350cbe1974330851d1292253437e88ff06d625e279dcf3b129539ee46288bf0a8a2262675c1f5079a0efc675818d0d6216e41c68e7a9e9b1be44824f3d913e1c0c4574f3b92921c0c47f4d71875a2dbe47a89170e0624621bdc01d0bfa0dec5b78ceb8a9235c25b7c3cd077e07d42db865d0cbe2dbc4a9894f0dfa240a5b7c2ff19d50dee2fe801d079a0f2c1e28b6f050a0a4432e865f1c0229644a9894f0daa1bec37e8a49126a240c66b815d06f53cc6121884a9e5725444a7870312053c16782893496df17f41e683bf16de3d4a794c84f1e4f059449c4f0592a21c044a74ebd8976325a5b7c21b0c3a2dba6a2c9530dfa253a5b7cb6f19d70f340f481d696df17f41df838d0d0e31cc6a24afd92a61be44a84a5b81e22b7200ec01d1e0a2c941c58a5b16de03cc57e4a5b803a0e2c52d8afd9d7a2e7200ec38b17223c145928b9d07b2137c1f987b70e9e01ac7828b25003a0034007838b19d639a452d81c50752) (ReplayFast.packedGroup 6 0x1a0c754837904fa0ad43578cf50129027e28181ef0a06058404f804d033e06740dc801d117208744658903031a154452686b1120e379448286f510d224222a8c19f1b75140e0f6804d033e36ec04f804d03da22e4481819f033a00741e68b691bca061c0eb89050b4a0afc7b344ad871e0e2c2ea8bee894318f4281825b8fb21d0412d431b81962b72156c0e915b10586156816103da36a20b0c2ad013e01340b086531a7105860dc8a1d143e1ac41be83c5077e0e3c1e686af003a087c15b82ab02c10ab60dc8a1f143a06745a783cd071a31cc15685af16f10ab60dc819d169e143c04f801d079a0e3c1c681af055a0c6c2b085a70d4e33aa18dc01d013e06740dc8b4f035e2454156c1b9033a2d3c1c6850f003a0f341e583bf071e003c2b385630b6e253c4a886f512a60cec6298ea911da23841708b45061a21f40718ad901d2032c0488b0b02aa22420d7c8f50552159c795409f833a06e400e8349055a027c5a7811b035d0b462b3891882370aa408d41af871606e404f8b47055a36a40ed8b491b1601340cf8189013e06e415683cd077e16c40ce8b4f0bde0c6c5a2829f0b2606bc3b78d430f9e0b44281894285a3007438182dd0ad223bc1688a728637287c50e8c8a8553158c2b08b6e813f06e400e835106ae215404f8b0f0d9a144450a8c8a813f21540268223055a007404f8afd0aa215a42b689190df2246a04fc855055a0d2400e83cd077e027c2d8811b9e56159c48a409f855a215402685ef013e350c18d409f803a0d5c1a8822106920e3c1c5823717f61f3460d8f3b0cf61a34244819111360aa45fc8703095a128442688ef112624bc0b2809f023621fa154c955109e23c449c816502b605ac44088950552219a44dc7050e0e255242ac01d009a088415683490372215444d823710d23caa44ecbf912aa1c1c49c489b982e1ffc6cb8885801e0252434c5d90c15215600e804d04460ab400785510ad21ffc6cb82d9982e0252156c19d037200741568a4d14962d3c358835116d10ab602681b9003a0ab440c825f0c9621544348d2b0d061a1c4428223168a0b6447786fd11e522162a888c50b52253a2a8c6fd0aa22322434ca1f06a228a242ac3cd06263cca40cc04d0637067c18d46cd943e0d5c50c416196960e342698c4d071a003c1c58095012e38bc0b08937124a14062138928863714440c4404d86360134156c63f0cba0f341df838f071a0f140078c191a86310c13e86af081e0252026c2ad06361404026819d0b2600741e683bf071e0e341c586cd1032374c5fd83450b6a15d46e481cd02fa21543838935094224b42138565124521564a0894911de238c27a829905ae18f446a4819803a013415686cd103221544578571122d215637e88b30ae2246a40cc3cd077e16d42a8894e8d9b0ab418d801d0b4a351418d85af009a143c1e6838f071a1a9e62981d6855b0ab4026889f120619d62b888f48ca716a448145658c9227ea18dc2ad009a00742b2831b0be73cac2b88b6e8ad3255c37c89548acb0ab4026801d1e7a22b42b688a08a030ab40268501113e0f340e981d9178e15942d488ac8acb00747b08a73115a17bc16845578cba0f341df838f078a1a1c35786cc8a0301341e6838f078a3d040ec8bc70a0219742b78569063629f434386cc8a032f1c1e681d903a60ab4026801d0a02155c53982d10bde240a2abc905121228144814501809a0f340e9801d0a0215444ab894f0df216a44aa45518e061bf44ac85a912a514065e383cd03b20f1453982d10bde179c2af8914895b00745fc87030df226cc4ab4467803a241c48286f50e0224244d988fa86370f341df856f0ad216c2185c30b168a0d5c587430b86a20d4c58542ff8e062132156c1b9079a0ab41598195009a0ab417f81ef079a0efc2db85651b510bfe15682b303720f3470f82f186f20aee17f830f03ad0ab615688ad0b5216940c342ad809a06e400e88b1115a17bc15688af0dea1c0445988a706761bac37789b30cf61a3424484a1110a2274452809f05760ad4217885485770cec64483790276059c16a811b10d10ab602681b9115a22c40ce8593079a0efc2ab8561056e22ac2dc88a909ea18dc28087d71032087c15b82d5061a0bec434889d0cfe1a9c23386751145013602682ad05e20c2c1a482ba861700747958f5d11590bc6156804d033a06e45a78a4b149a00743588b6906a20aee45682b312050ab62f984ad061636a41568c311bc90ab600e819d03722d3c02682bb1b520e3c1c68f3d055a194c48288d911721bd438082f1121223ec5b4831b18ae314c250864d0aa1194e1ab83510e062fe458f8b690646059442642bb9162241c15d82ad06ae0d444aa8b1f16d2213c3838f2706450c2e256804d052e0c2c0ce81b9169e164c00e85a711360aec1568f3b0ca62554483894311ca18d41a884f511a9194e02684ad0b4e226c15d801d0ca62fe44828c518e0223ea5fcc7030e0a24da329c01d095a01342d3889b05760ab40ce81b9169e2fe41c7838d06a21a7448288d917421bd417982e1121221bc47384710ca6314a5fcc19d03de2da244dc04d052e0c2c0ce81b9169e164c00e88ab1e7a227c45888a90ffe0d4427a86371136235628087d90e82099a256c04d003a0adc15988af0be622c437a88b311aa12b441748d5809a0acc1d1c2ab0309))))) (q (q (q (ReplayFast.packedGroup 6 0x74026815514f207ac12d42c1987a2452155c38d07163d4a12dc01d009a29e41e68f0b003a013453c83cd04b630c4649818a84b700743818693013e0f3479582ab0ad105561e681550156065602686cf02bb0c5c182415582aa02ac04f804d003a3cac01a82bd04b606540ae81db061626bc27e8cbf0b41096e4aa82a31e560e3c1c5817d02fe30dc47289431e7618d42a084f504b6141215ec01d12aa1bf44ac809f1e560f3415541bd871606fc0de8d70822b231c00e89550dfa256432f82a30caa027c795818d113624e4026838f071a22c40c381850446193c28b8d2b18a614fc2a7867b11e23cec12e832705c606440d4876d0ee21e3c3c2879f190e0b041ac8237022a17644d988948557074c118c3cd0f9a1a340eb422d846213e20cac89b1e510576123884e82ab05540ae41678c86103a0aec04d071e057432082d10a2d05766a18189187a24620aac0ab009a0f34367863f0d921a1c18b81d68157055443680ab1a8621fa0aac00f04ca0244055887f182e0af4320887d0ade0622055c0ab013e21bc026801d0e061c1c37e888110ee220c6ec864910e610d442984f310ee05ac41640ab813e21bc00e800d078a02ac0aa887f0e0e1bf443b888310fa374c602806682ab027c43780ab009a00741c7838d0cba055443b86ff10fa220c0c686b31d61055604f886f015637f4429846f10e60f2c1df838d07163d0c1418399085221d2055c01d07960efc0078881090a1c0c43f8bfd13d9027e0aa80ab032a059c007809f067605b46d680ab032a059c00783cb02ba037c0aa809f14e60f340ec80ab032a059c00783cb02ba037c0aa809f14e60f3411681d6813f02ac0ca816d02aa027c026838d07160aac36784e708de106c4918863085224b2155c0ab032a055404f804d003a0aac0b383bf07961214674894f12a61bd44a84195832a055404f804d003a1b3c155ca7912a10656055810b013e212c0aa80ab013e013400e83cd0796003c0ac8169198202446ab825f0556065449a887d11da22440658aef140e2b74695869b12a21a0c6a189530df6253a0cac337032a0de20aac0ab013e0be41e689bd060e02ac00683c5001e02440b4815500c10c1e1e6850285f30c1c186830f003a003c048809702da2ff478240ab879a0be40e9809f015608e442542f98156027c79842b5879a0aea092c3cd078a0ce47a440ab801e0df409280ab060e0bec15a8acf06fd0ad61e68e18824b0f34092837f0672074a092c37d05560ad41e6800f1aba075a04fc125001e0f04190832f056a0aac04f80ab0121027e092809f07820be41be44f98bb21822190c125013e0f041be82f9079a1a2a092c09f024a0c8417cc3cd1d560be463781848747192404b4321824a0f3419081250a6213e41d18ef88a6304941e681d2824b01341228609024a073458844518bb207620dcc4a518ad027e04f81b9078309141e683218476074a17ec38f0716174a0dcc04d0c1a027e425838f0716027c0dc8243188a14e402682fd128e320c43e800f079638a40ac80df079a32e419084f90cf22dd2190cf630ce224fc3208d8285fb090c30641b9809a06e4127860c83730f3471a809f009a230c36d8b5103c62d1204fc3cd13be027a0cec93f0b2e254204fc09f009a003c0dc819d049e092410e82810ffe360c32180968503317c49f421d871e145c13a8184833b06e40ce809f079a087417e82811bf2074a140c38f07160a0415985391eb50bf6026860c843b1ffc15b878303a30c8419b837e83730134121800f061e0c1c63189510122007460b8ce7129e0cec37a8952833b003c0b18169191e0f3400785030121027e02683cd07960efc1e2800f17622934525809f06d6058c0ac816902de2d3c06f8aed033a078443580f10b9a2e820cec00f191d027e0268bb1013e0674026816118c621f20cec3cd02c221ac0f08b4f032b08e45e94161963e292c52680e901ea2bb45d082cd184e1034695409f879a277a026c01d0372067404f8161032a0ce40268ce7172e074410e837f0556173c17e8550843b292c52686b107960efc007816302b205bc24180df17422bb426b80f110ed07460dc809f032a0ce40268ce7001e3be464182ab012101360b0804d033e07420cac09f03720654092809e83a300341c58e91078106565e3837c82c30654228821d02c2063404f81b9003a0e3c1c6855705f60cdc6d4850f18a614c40e8837f050a0b2c6394557832a15461e68ed88a6314c42a8893b0dea24e22a8c6fb0e022562298c95512ae1bdc49b41d1801a0f140b781d08a070be40eb4195813e06e41e6881905560652250c38b075511460b0804d033e16a46dd421d82c206341e6865d043a16a4358855703ad08760b0809f0bae19740c681b9079a0efc00785b9043a34ac321864508a202ac04b4451813e0adc0dc83cd032a058410e809f0bae0f341df85b90ada17bc1e583c5061a0d7c5f08451094205640b784b51806243a250c161052f15b441e421d82c2027c2eb83cd077e16e40dc81ef056e0f341e585310cde0de20b0c3cd077e058428885b082c301340cf8dbb013e06e41e6830f02c20adc0ca41618372027c1878c45009a067c2d7819d0b260e3c1e2838b0aea058429e8c9906723be4754829711c2128449f4161809a067c2d78dab013e0c3c0dc83cd077e0e3c1e2800f0676) (q (ReplayFast.packedGroup 6 0xd434c86950d360f3407d888708a2119a07dc8e701ce0f2c1df80cb05862b745748793063a12143ae80fb027a023442b418f8156039c00e8115113a057406f809f031e08b43e08a72845b063c08a80ab01ce027c18e8274831f02ac073801d022a22740ae80df013e3cac026818f04ea0c7c116815d031e31f213ac0ab01ce007408a889d02ba037c04f8f2b001a0f1408d89b30bee176472c830a823709d438188ef0236224a13ac8f1023622520c7c38f071a29cc13b8c5281bf0f2c00780e30372037a0aec5690e061bf44ac4115822a055e13a8093809a06bc055809f003a024c0aa86ce8127097c3258f6b001e039c1e580e3079a063c48488e70df623ec237809302ba23ec0ab8d5102d620e20abcadd019603a44438157161d063e12f864b1ed6003c07383cb01c61bf416888f308de0b6c049815515ba046c0c7889684eb02ac073809f003a003c1c5809701221924724825b08de09d438382d1126a0a6632f8683031a34aa13ac8f9085623ea12dc0ab0483039c00780970c9206f61c6840e82370b6c18d41158156039c04f801d001e241408d8115034f11bc04b801d0156027c482811b08de01340d780e7001e069c04941af8c961a1c18186ca834f046c07383cb001e038c47782db02aa2b740658893031f055c0748b0e82ab0f340ae4115871a313402686cf01560f3408a868702aa057618981d682ab039c0078096822b013405580e7001e0454364411b81ce003c16889370cbe1a0c171818d1a56192408ac64b012d02ae04f801d079a0efc1c7838d015605540ae811b022a063c0d3847508f20b4432f8683035e24dc171818d1ba61acc6958e23037e09d20d7c01d013e02ac0aa815d023604540c781a708ea0b44341865f0e0e24d40c68d2b1c4615c448741a79e5617cc1548188831f045408d815d013e013400e83cd071e06bc28b86150c8e3cac0de88e312aa15a414c863b05fa1f343c08f3b06561dcc0c785071e79063e0c9838b0442063c0d38f4d00620eb20dec04d003a046c04f81af071e145c3238f2b02ba1c0c15e8c63109d06be08a811b02ba0554055809f009a00740c4818b04b606f4383838f0716310423a8317035e24d449982410a820b645b4425b822a062c0c4811b02ba0554055801d079a0efc12d847508f20c5c16889370d060b8c3e6824104eb0c2c6dc8a7484b704540c4811b0316027c026801d037b3cac120860c822b046c0ae81550156027c026801d05f23cac01a825b1e7a06f408a87030d3615a417e8f3b046226bc4a0854316d108c61c78554822b007408d809f009a02ac0aa815d05f2096c44e8f2b022a0c44118884e837b096c00e815d02360134055815505f2227404f8f2b037a193c13a81870462213c00e80ab02ba046c04f804d02aa0be4795889d04b606f413a864f030e08c417f425b809a007408d809f015605540ae82f91e5600d40c0817d057a1c0c4a08597118906f629f804d003a046c04f80ab02aa057417c8f2b006a0e3c1c68f3d053e06f40c1854f022a3cec3818695032215a44628c53044623bc0d4876d0f1e301a0dec89d1e5600344d78187011208c466581bc84630594123830a837b0e2c1d58b6e8237013412d811b1e5a0e3c32085610a2d046e0de815d02aa02ac026801d023611d475882308237096c04f804d003a0e3c160811b03110b0600e815d15fa06f40aa80ab079a0e3c1c6864518a6042c797830a84b731d416041bd84b6007405581bd013e01341c789af0237190408d851684b702ac12d82c085f3007423a83150c9631a416842e38e0e253a16cc351169d0b46168893b0dfa24da168c7070dfe255a118c9530dfe24d20dec65d02aa0e3c1c686b304fa30620d7c9310e0e25020cac38b0ada0ea20aec0ab02ba06540de81af062a0c5c0c541bd815605740ca89af05aa027c47e804d006a06f446c863d0462241412dc2e3187d06f618a8311120e165c45c4195813e057447e81550156013400e8383071606544838637035e00d434d86950b2e16545b08a23144e22e40de89050e0223ec23888f7046205f444f854716d2096c47f855911e9096e27a85050fa62d8c3a183d907fa367a118c8fd071e0e2c46c818918ba30dc3c088ff0fae150427a8504837b06540d7815d02aa0f2c1df81bd08fa190c6a18c85031106f604f815d02aa02ac0078471037a1ffc16c41bd85f23cb20d7c09f02ba007479581af1a86096a0d7c7ff177d06560ae81550156027c23a847911f623dc481809f032a10c44828c550a15065604f8195086224120cac56d11e905760aa80ab013e013400e838f02ba065423a86470d9623ec28b868312121bec48185611209065604f804d003a0e3c0ca8f2b0c8206bc28b4195813e013400e81af120e00d434d838f16d2145c320866712090576055809f009a00740ae831703e20b440d7860c82bb02ac04f83cd02ba06541808eaa832b241c00e83cd030a30c44828f2b0dea2424118850682bb0f340ae4155815605541e6809f037a065448342f98ae623d20dec01d009a29e4349809f05f23cac0de8675035e26ba0dec01d009a1a4c04f8f2b006a1a6448286f512122e8417e88ff0a8a3cf40de860c85f300740268a79071e0b4417188d3003a01341688a7918ea26ba171c5610ade26ba168c09f1205096e00e81af11ea15cc0c441558156) (ReplayFast.packedGroup 6 0xe343268a02824b109c21a8efa808f212c0ca8047024a20f2023c24b008d0496425838b075200341d586051306049211dc5a50ac6145a0cbc38f0716065a0c7c25f0c9618aa0b0c2e7116d046e0e688ec808f212c08d801d008e1c7c0c74125909a20fc21388408237046c0b08839024a210a0b0c0470c7e0584421421f82b624944c184310a0106f631885410cd1058608d8839008e1bfc425829910a10496383884c823708ec0238125107e192408d800d001e06f4237897302c20a1413f821e82c3003c0068161008d0a1611d8047024a20fc324811b003a0de413e82b71ed6213437d885084770ad40234233850a0a441bb411b808e046c393884a8237086c023861d046619247b58851023608ec421424b808e09161c685648477011c1c685650467049441f416d871e0e2c1688534824b0034007812502da25cc42580470d06197c1c7838d031a18ac31f8de282db011c09287e31082212c0ca842710990496428884b008e0e3c09286470b4a145c2b1883c824b08cc08d8843032a2134092838b108a20f42a3816d106a08ec3b08307108d08ee0b68835032a21340928845008e1f843ba8b29086a20cc4158245061e359a0b6c233032a213411d833902da10d44154195832a20f208dc01d008e1bec426884b052e046a119c047001a003c394872317a9049641781250466212a0b0c7290e460582119c04704961c9c41e85710c1504964178047079a0e3c1c58125186e1c9c15d8c2e824b20bc1e683c5024a0b4414d85e2824b049411982b3008e0f3438882f084670f341c783c50716092c11985e718820a6e2af883c8527254c2e0894682cf0a4c1448afa809725042a2893c808f213c0268167001a3c24023804b0062212c4c1831505f61cac39682d90ada0ac41c0862d062e14cc453893111ba23ec0c8854305350c5e0b3800d1e12011c025884b05f615b4114883e85370bac14d42fb85f6213218ac84b02ce0034784804b108e0c2e1c583078ab20ea2182c38b0bf60ea217dc2fb02ce3c24007800d12e6011c4c1842b10810bee0b3800d1e12011c4c1804d0096212c1c587311d460ea429f82fb1072013442782a702ce00347848047109621044228305102e20b40448836860b0bbc379862f0cd2201c3ea871910a218e4217883f105631940468836860722bc2a088a886030e346a542ff879a0efc2d881830b6d0bee0b3882e82db05b460a42f983223d7a071c3cd07960efc1c7838d078a003c0718bcf05f60af4315421d861a0f341df85b704390b8e4a888e105d6240a16cc641001a012c023856707010b461e6800d078a003c1c58e931d0e178a154c04d0de60e3c1c588e1129e319429f8c4105510b0e1c7838d04be27c2160c8b905d622d215ec65d0cbe1cd2157c94f0553251c2a0893e82cf059c4254197832e157c29c4275922e10bc486415b924a056c21a8433126d056e42f815b10c906e613a885d0372216a13ac275037210b448f4275925210cc48e425b8e5a1c6c12cc241045b09641168929086e24ba12cc85f10ca10ac42e424187960e341e2838b08360e6405784b4846f0e341c580af084508b6217842d126d06e6214842510bd059e0b38992835f115c48941a78b82377a0c7c00d001e05820b3c571107905866f1897282bb0674461415b88623ba20abc4e513c505561278d94827b083c62741238dee0cd208dc63f1d8504562018a9681f703a46c040df8e760aba065c3d304b100b609d802c813b027409140ab885e218a04fc38d08e2059a049c38f0716244c61b88a0809b024c02680ab01ce003c04b8bfd0121024e6a1804d8156027c026801d027a037c04980fb019604547958955006a046c11889410b2e2314631884c8237227447782db001e039c1e580e307160c7408d8b6103921294497841316cd032e0ab80fb003a1c0c049813d013e0e2c79582fd1e76032c2a089431d462dba065c0fb0156037c47882db027a007444e800f01ce0f2c0718aed16d2032c0b0889502b6213a07dc093001e02ac07383cb01be038c09e809f009a00741c7838b120a239c32a825d02aa3cac4838d2d006a0bf431786950d321c0479d88fb01f6221c23383471c5a12942de85d911f21bb411b86150326145c47e8f6509ea1b645c58ba90fba10543094155813e055c4824093813e00740aa890512121bd4483809304b6027c0aa8093120a007448486f5120e063c05580e7001e39d2049c01d013e055448289090dea024c4834155803a02ac06f813d02ba055437e88f312a60b6c0c681a7035e199c5b441af871e0e343598e150cc229344a285411299069e049825a82ab00740ae809f031e02ac06f81af034e055412041a78156039c00781a6835f02ac073804d001e069c36740df8156039c04f804d003a003c06f818f037206bc0ae41b9803a027c06f818f0156039c026800f120a242437a8907035f1a1c0d781b8831f0b4453840df813e00741c7838d18a6037c0c7889d120a3144483418f8156039c026800f035e0e8a06fc68d0156039c026800f01be29cc0c78303037326dc04b418f8156039c06f8a73079a1a341a086eb1cc604f404f804d003a1834795413d813e00740068115031e241448386f50e02242447d813d06821a340dc858b0dd504f605580e7013e063c00e8115120e241438088fb0dea242406f804d1e56))) (q (ReplayFast.packedGroup 6 0x164c2dc85b5036217c42fd8afb06f62932049c1db003a01341e683bf0126048c0498125033e076c00e804d071a08ec35486711de614445268e5a82470c142db4093824a067c0ed8229030a048c04981a90586076c02683cd0a060af20d4c1db079a3cca091c1db0452253a049c1db024a067c0c28ef30452024c0c8804d0de60a9c0d48775101e19a4319862f12a2048c491808d048a09620d4c6db035104960ed8125039608a600e82df0ac608c20e5c01d008e22b42b58dec824b04940ed801d009a0f341df81670b6e22b42b58a4b149a2bea0d7c04d0d7a28945148afa82cf0074182804c824b076c00e804d01260c1404dc53f009a0f341df838f071a0f1433885b70c8e1af40c0809b1c020b4457d871118a60584512409b809a1af40b3853f003a011c1bd8d3715f6098413e81cb02c1024e29f81db003a011c11880450761007648a804d0602024c396801c812724541c7838b024a30dc04d853f035e024c2d282da8127049448a819f013614fc1c7838b186e06bc48b83011236024c02686f3123219f414c8731049623d2092c229013614fc48a804d0de60e2c45089171e9a151c4898911095a0bf473888cd123616f42f8833305b6246433e81251ba908a648a804d0e5a0a6c00ec72b04520072126c0f303c6015204dc24d066a0c7c04d838d0716106c1488321071a0e2c20d890d122a013430085f50fa20fd43da832b08262d1a148c09b122a013426f890f0e4a1cac38c82908657245402685fb006a1bcc1c1832b0e4a1cac38c87311232245c48d88f50c5e124c196834f1bf6381a18fc24d063d0cd6126809b0276117419b8b9509860cd219bc45d0276136419ac4ed121d0cbe11089048587100416142918e620134379829086032454180804c849b2454026824d06031c4c38c8298849b122448a804d0de60934392872b0e620a4648d8919122e23d413ac62f0601026e04d8275009a13a448a804707960e341e2838b049a1c4c1488e2f1c6d09d613a831f972a0e341c5841b063d0c867738b8a863f0e2c7738b8484eb026c48a804d008e0c7c20883210e5605ac13a885886430c7c190832b898a243a190c411122a01345d48601169a243c78a872d053608a218fc38b071a3b9211bc04d0c0217e45d940e5809a2d3c2fa8b5281370e2c58b8b1f0136039458e82371dcd039604d8915009a2c642fd80350bea2c8c1c180e5097613941fd8b1b0f6a3b040998ad081cb026c48a804d07160f2c1c683c5026a0e64257890f0e263c5204dc915009a17ec01a85f5164615ec1c58b1707c22c643008b0b079600341e2806703f20c7c64680e5013612d436989d081370e2c58b83e1142e284c48a804d0de60f2c1e284bb0e561c6439884e507f612e45798b1b0f6a104447a8ed30f4a0e4c444891710b20a8c6e6852101361e72072c383122a01342fa8b23163217ec01a857b07162c5c1f0831f0f5e0f14006806703f2039419087b307f50c7e1e2800d122a01342fa8b23163217ec01a806703f20e2c58b83e107961edc3f983f709760c7a190cb1d071a0e2c249849514b90c7e58e83c5001a245402685f516462c642fd80350af6019c0fc838b162e0f841c1831f07f622343db87bb0f5e1fe424a8b72863f2c742628b1881cb2c741e5800f0916111c246889715a234740724307860e240a18dc29311a10c5e3558d2a815702ac4a74315809a0e341e2838b08360e6405786df1a0d0c3e36f8399051634aa183c22111a10c061518669103a304217cc8ad05f2251a17dc3cd077e0e3c2db8c470ad60612141c28308e608b2178c38d071612ac20d408f811e120c18042ed85da249c440846312710bb6232846110e5090e02383cd077e093c12185b6823b003c04a811d0ed10a0e1418372823b003c08e421f871e0e2c1578c410501056e1c6838b043e24940ad8937084a38bc49742db871e3b82124c8ff05b623aa0e5c0450492072a174c38f0ace145a15dc2610d0e0aea025c04b0a8e150c4a4423b8c8e08ea173c85310fe10bc43a42df808e15c46f6423b871e08ea16cc04707160ea41d580450ae90aee32e863f1a55058616f88e702c2235a15bc00f01220ad6023838b0567010c1d542b18f761f2c38442318462061214fca1b03a50a5e398825a850b0a14446848f11150a162488497125109361e583c5048212ba0c7c38f071a063a0a3c38d1dd9048e3238f6a803b23d44878123122e1c1c00e8737121e245c383801d031a011c1c7838d0862242c32481471e2a198c57d843b168a091c12686010a2e061a0a3c2970521048e47a829b12361bfc1968147003a1c7c48c812305da0bac41388bb11b61e840be828511420a7c1ae429b8e26013214cc299121d08a647a890f123608a414cc9171bce243c1c58431121639247754297801a003c045808d10e20ba446d42919bce243a114c6ff003a1c7c48c814705da0bac16e88bb11b623a40be88a10442073446641478dfe007438f89190246209c3d088210faa19f4006800f1812242c1148dd1028a051c438808b10b108a614f82a1114221642b78228824730440918489091e222411b890c850b00340078145028e21c40448858849704940d3824b1199049602686f30c5e0e3c1c688210faa0494485864d081e311c22e85930d41092e023838d07163044244841b00b6243424b8888832b) (q (ReplayFast.packedGroup 6 0x10c27581651a99010e049838b003a0eac5c2804b03b62c64055874d0f4a01ac5a487530ece1d543cc8a3d011e12ec023804304ca01341e580e300662d8c1c980f3069e104420982f508ee0b9c5ca82bf0226139468b40e3947a097c026838f071a10ec188827701c621f40748ae6815701540798ea0813720546828d888127024c0c1801d07160b641d5866103b601341c5809b011e02ac1ee83db171e3a945c440ab897601341c583f30f6e1d3c139805516c2093407c8b1709d62e1a04dc3d9003a011c021804b011e12ec1f987b50f4a02ac1c9408f84be0f2c1df815b04fa023a049c1db00960074023838b171a2e641ec83ab0086024c1c982690822000475e822c81270e2c5c683d914a2097c3d387b907e612ec2688279045a2e8c18a8d2a8117087c5d8404b8a320394045809b006a012c5d881670126026c07280351185026e0a3808b0126007402686f3079a0efc1c5809b03da231446381230b6e0604317856311320eb40c882a718fe00c463341478116097c28c804d02fa026c57d8a4d0bf614440a3812282fb022c07280930a3200d40258bb11186059e0c1814782fa15d2045c147011606740de8519009a011c1e683c50d761ad435e816705362bec7b58e0114b21cec0e5831a833b007400782450339072e0b182390465022e0de80e7012601341c581470136022c2fd8b97017e2e2a045c1bd0396051c00e800f033a0efc1e685b101160654023804d07161cf41218163061a0a0a0a3c1bd01ce03940498519003a011c0078035149e29440258bb103ca15d411b8ab5008602543268195028e34ac18a822c846f1464072804b176200d404981bd01ce07942ba838b171a2944527801d009a004c2898bb707c238445cc41e587162e3400e8047033e011455a801b002631aa0e5c0e50126013437988c5116a231c31a81cb006a012c6bd8c65101a0b5416087d703ca31dc45e41e5803a011c1e6800f05f60a7c04a41cb803a0f341df85b705be0612025c0e5006a024c025867102fe230a04dc04b0126146400e809b05be169c73d409b8096026c0bf8670837b0adc00e41a7879a0efc324864d0b61046e1c583a90039039600e838b01ca3a8c28c80e5129e024c461818302fe19c4456819111c201343798d7b101a1dcc402881f0fb60a7427e8c6505f206ac10d8031037a1a4c2d087ef03fe069c481830705ae046a0d3c519009a1bcc1a48711044e254c14981a70c22148a0dec8e1008e254417182f310fa06a60b1806e833b0ad404a412589420072072c1a9003a0e2c1d5804d039617d40de8125009603945a2824f04961edc3a7819d049a2c2a0cec069008d039600e80470086013407281250b26024c1c58033046e15ec11f819d04b20a8c2e486d30e6e09d448381e5069e330c14b42a3808e1fec3fc81ff0f7609c46e28069163109d634f859304e90a5e0268b9309d62c6213ac38b003a011c019804300d209d448288b910ae363c46584351726073447b84711a5909d61a782ef0b562c6212cc04d039617d400e8047008608dc0498125047e06742bd838b0b2600cc025865916c2288c5b185210496079451587bb0f6a32c43fc87a50ebe17240348b0f1b12178412c419d803a0b7c072804d0b82067438c81f9009a00341e28737045a0bc4033423f852e013211bc01d008e010c0e5804d0bea0b7c0928b6d1736092c3dd8cb1046e0a5c13a4237808e09c40348b22839706f400e82df008e04940258593012614641c58b69169e072c5cb83ad0c0e16f413a8d8f069e01a458f41bd803a0e2c0de806b0759039602580930d26039410d81a9049e079411b41bd8126146402680470c02230c11f857481cb04940258519009a0f341e282a301ca28945b48b6d0bea178c370870f1ed62d9c49a86b716c612fc5b240e585461a4c092804b0b26024c28c801d009a1bcc1c582a903520b7c386872701ca09d40198a2b07ea0d341a587b70f763234658859d0b4208942be88030fb61f7c4028825037a0e6c4ab42a9809a0f341e28b97147a2e6c2fa85e30dba179c4618711039a063c297890285471a4c0928093035207945b1801d147a0b7c0c6857b009a388c69586ab19862e4a0d4c51903510a4600e8ded008d09f6026838d0c920c5c20741258096049413e8290853718a40ad4299879a0f147008a588523013416a80930de6253c461831318ca238213ec04d0d7e0f2c1c78383071a0f140c687250876293451e8cd1148217d45248a59097e110c5984275809609d419788ae84eb0134379827511fa3b3444f4275832601343798221054622a40de8ecb0db10966196867d009a1bcc32b82751046219405b8788849f01345cb86011691092e1c58dc507ea0f645c741cb809a1c6c023824f0692164c1e683c507162e2c3038b97169e17b41ec81f90b3d0496092815d05aa012c0498519039615d40be82a883970074023838b171633240cf80451a462aca0cec8b304422422092c01d05be3322049c519003a076c0498123024a092c0e5819c849700d40d4c2d900390496049804b03b6048c28c8125049615d40d481db079a062c0df8a1f16f2063a0d4c1db031606a436d424b8126076c00e81cb85be061a025c519003a0abc02582df060504960ed801d009a0e3c1c6838b149a292c5d8843b16d2077c5a78b770759048e02683cd077e) (ReplayFast.packedGroup 6 0x34c28d86810662048a103c06d1852377431383ef0242081a121c06d1b4d090607f8aee847f108412b423b9d122d920ebc1d71ae908e62758efc846f067c3ac42339e421fc2118c0131b4908b61ec822983c216aa110c5d102b9087e6cd8ab6843b1aec64e8cfe8423329c5d241ad83ee168a07bc0f7035907961f7816683af383c0af41d58b0e07bc54f41c983922d541a98b4483a301ac5a841cb82262a120e4c34f13e906f60088e091dbd026e04d8b1683730b2c0eb41af89ae38ca006c00d14c9014e0068052834f0034225419d801a256a0cbc00d19c506560068c1e832300347ab40b1801a02c2050c00d0141063e0068dae830700347594181801a3a520bfc00d1a9105f600685dc82db00346b94167801a34420b0c00d1975057e0068c2082bb00341e84011801a00420a1c2c50426075204dc09b028601ac54e41438136050c0ae8a9d161600fc1ec8e110002057c7568b2282bf37046c68b1e82bb2a7400683d90192286458781e30b56039c6a880f900ee0cfc58d415b95222d020aac0eb03a20c8a0a1c09b153a050c590414780aa1d3c3db814587b237ca0a1ca1901920506006801f03da2fac0758eb2824b01d476d41238f2a15fa010c00d17d603ac1088217183e008208ec68f03ad046e2fd8d2081cb161c38b409b8136038e653808981122c8a05fc44919e1026e04d8b0a813f20543db874f18b1026e58b803f1b15022e07c8b06811325e458b404d801a326a025c0fd17a1011e0348d7880871934536401d9b2633f2007c3d91c550036007801d009a0f341df838d0716010c023872b0752159c2d8804b0912106c0068ebf17190036025804d001e011c39583cd0e2a0f1400e838b075215742f184bb070600342098b8f170a254c2498b308097013400780470e5600741c583a90cd61cbc15a838d10c6012c04f840f09ca13ac58e8903028621f2025c04b009a003c023872b003a0ad443184291245012e026800f008e1cac1e68715078a00741c583a90aba178c1df80430ace16c425d800d171a2eac5db8b9907c2139427483f317462c843db87b501ea1d3c3d2839500a10036026800f008e1cac1e68715078a00741c583a90cd6159c021865d07960e34006815d009607241cc828b1a561a440e680668097003c023804d0e5624b2023c047001e0074026811b0ada19ac044804b125a24d4216842510c602344914089801e1974026838d0716106c1878240808f003c00e8047071601142b983ae8097003c70d801c8087003c00e804d0e4618fc02185bb1c3a003c00e804d0e421c2c120865d008e0e2c13e82b30371010e007863f0576197400e804d05d21aa40d785af031e0582007c01d079a0efc1c580430112003c02585b10aa60ea2025c00f008601341c7838b0be217ec29a400f8112003c021801d009a012c182873c8097010c00e804d060a012c00e82b510c225240078089009a1cd4155842f125502260078043009606bc04488ff0116097c13088df05ae23aa045c04b0112022c4998043009a1ad41e583c515f63dac3318cd1129a24ac2478a488117012c0448949008601342c982450362248457d8663084e24aa044c043009a164c33081b115f5003e021804d001e1ca435d80890cc2022a044c04d001e1c4402186bb0e521c9c023808904720c6c14d829915f50226026800f0e22012c4a680430d7a1aec394808901170a6c57d4089808e0f2c1e2866319a208cc52481590509003e021804d079a0efc044871b0b6e16c404d800f02fe3d6a007c089077e0f34021804d0e3616c417f808b0676197c121801d071e0034007838b032e14d474386dd051234ac0d381bd017e011a04dc089077e0f34021804d0e3616c417f808b06761c7432f8243003a011c1e5838f0716292c04d81970a6a1b7469581a708fa2e8417680bf82c608740af811c8137010c02680890e360bfc19d82430096011c1c7838d1296237c04d82d505e60b844c5887911d6058c62981a70239026e0258949009a1bcc02180890e360bfc46f8d7b100e1dfc14e894b0c5e099a045c0430b26012c00e804d0de60e3c1c6853f0a1e154c62989491296237c475867f05c21a8a044c01d056a010c026808905fe17ec08d4089808601341e683bf001e221408d85fb0b621ccc0ca809080870074021830b0086011c025838b011622fc1238089168e2d24047c3d9013502260218089009a1cc4023801d02aa096a044c04b129202244a5862f008e010c04588bf048e007416f88ab009a1bcc47f8221119e023c0e685d911d6181c16e83270a7e1d5c63f408f809623fc4a58949003a0b7c45582a7009a1bcc1c5894d0e6e0cb415a8861011e050c177835b0f3e3a8c4048c911279023e00e82b510c2011c1c5887902ca016c4478141163202fc58b40898086012c04588bf1292007416f88ab054e0134379823b0e1a1c9c392893d129a24cc648880f0f42023c43c818901123ada047c8ff065a013437981451b9e0d741248221039a233a045c01d05be076c11481868087012c00e8043032e251a021c08b009600740478043030d022e021804d071e0e2c14882310502022c0718a4d030a057429a816d0dba063a071c04b128d02ae1b7873c812701ac5a34043803a0e2c1d480470096049402280430312023e2a989468087007402680470716024c51e83ab011e)))) (q (q (ReplayFast.packedGroup 6 0xf9c1088218843f3cfc5b14211868e0d0c2f4418b83da062a100c349138226a20adcae302b507c60158dd71a6a01ba0f3c1150b1507161ed8c7b07e50706208849880c72aa40314139827201820ddca010dc906e60388010834f0d3c74b40bb84e6042405d8dfe816702cc0d3419183de06e20bbc0f114d105c6090804a82df25d458c416b8dca36c4568415586ae33320a3c409024703d450740b380f201dc22d409f96c607247788b0c811f078c0f08b44806f03c454a40019c720f640a3800080172db45698af08003002c0008cdd00360da40cf8037011e02cc5c0408f80020e441ce809a806f027c091400b8002004c6d18001072231e400581551a12023c5b5400b800231e40d8800b0722055401b8b4501e603bc04d87fd15b100de0008cdd03b6004c005846b0db607745b483d314521444293860f0b0e063c5b68ebb0b722d9c01b8dc50d26132c36a8223056105561ec80b3028f1d246e540b3800233740ed843c811f03cc007cb8101350006000808f156e02cc4bc8b810002003c55a80b3011e2adc4bc899b028e0e440f88a10828f27dc4f981e3154a05161b582050406094410081e703760f2468640b38002003c55a808f156e002c1c88145154a1de405941458002023c55b800f156a2a840f08dc50f6e07ac6468f0d1ab1023e653808e8167093456f809b0ffa2a52047c001001e2ad455081e100160f641c88229011e1464059809b01e6040e7568aa481671ff4052400f9a6634240008ab700162a840078ab30a2237143dd8beb03da075465881f90c1e2a9455c80ad83ba28b2007c001156e002c6e287b50f4a063c2c284131561002e007821b0c3a02cc0818a41028a1e6c0058ba51b863ce45d0400b81ce01b45298c291bba189c00580ad17950516081800f12f20842081c00f01661e6c1c883d91b6a026c081806d01e2039c1f983f9097609241b5824302ee04845754103801e0e4405983d91b6a026c00d87b90e920da40cf82508167003c0008aaf01662ad4000821b0c3a0e140a381450f6e1d3c0aa80f901e2040c55241558436187402a81e3154a329c10f8102828f00044bc8ca7156d02ce684800f80020f6400780b316962d9455781dd083d02ce00780b300020e4407a80f901362a9474f824881671e6c007800115422abc55281dd028d003e0008391001e05540b580f501ce03c404d85e50206004c04f80b3016a13444fc416b801e1e6c00083d904522a820aacb4b013e2aba007c001001e05545d18b4b155e004c2358e85174105560d88001072203d4078809b0206055473e8aee82ab0f640fb8d290879040e4fb8a95024234bc03b8e9d078e307405d80c30322357a007c00107220eac3cd8aaf156a134400781f704e604244cc896102de05ac19186c31d9d003e0008391013601bc1298aa1156a3a140008391075a2acc4b081550206003c54a400180d60002059c0f901e202ca091c1db03c639a45a2402183c616aa000c123038a1d6409181c5000200841c8809b1c4e09347578b44824705c400083910062048a0b8c391013600040108b4f102a1edc3a7801f02e209345a241718002287c50e817101ea03a45a58a8115b105c60008a1f143a05540118b52800305c40e28759000103ae1398109012100060b883910136071401083d901d6039c07980e91b4a00047578add181e1f120b8c25702e1065600f804c82e303ac0b8802103c20e4404d80f301d203240e08da1032a2db456e89ff0379065604d80e9019208b47418194845b29040118ba4838329345d08b6915da007c540417181d60e441ec802103c225fc04d80e701f203c40b84195940e008c578417184c600840f08815003e1d6403487bb033e07040d9804d196208ac5038add069232940b840eb845a0082039c69b00e5008603580eb16a200840e280eb07b20e443ac809b1d5e06545b5402181d6093c01085bd0c0e0e445d88dc104960054008806900ee147c04d424f81d600840aa8bb0849716f41ec83911b8236dc0008deb1609049675786da81d701ac075407580ea0042075cdc7024a039c07583d3004216f40d88dc50f761cfc5f58e4b03da161c19e8d4709fa1454286824f1a7a092c6e0854b002a067c008818500ee021c7aa8484849f01f475784010c56067c2a58a4c824b371c12740eb9b8e093c01081b103da03ac125858703da37143dd873f0a3a370400a801104b233dc09242599d5e3b14506424f804206c40aa824b949a05020aacdc11b8a00046c9402180d600840aa424981f203c42848b668043371c0108155976e29445a881b107b20e444d3809b032a0922010c24b036200841ec839102aa093c04d42578722093e1d48ce082ab05540ca8d3316d906560ee8f4a82ab04ec0ca81f70d8e0f4c2c08273021e0552010cb53143e0082125c1b10722092c04d8cad14b201a400f8ef71d21092e1ec824b16a22edc5d1897f1d5a1b6a125c1b11a66065652c814081672b6474e8b4481630f4c71d40a180fa3a041668eb8804709cc2c681eb1d5625c47108e61058a085c0ca8023080e028405880b284933ab45b541bd803e06f454240a58b1a0fbc052402183da0082123c3ed0892057408586c108fd09160e28758801f0f64078800f03ba16aa091c3a919c22a82007c8150f6e1d6c3a783d9070a03c42228d870dca0004001800f1bee) (q (ReplayFast.packedGroup 6 0x7a678d8cdc8393001424341c1802632520dcccdb19b905ce0dc8a56829b0f9c015814c812f10140b98096832703e4612808a815713ac35f80aa815302a400841238886048a0b9cc330121050e66d8c58823313b426489d2809f2d345d58b95009e00045c481431752046401583e9175e2ac40f0801318b202940d287e9185a34ec7088cd90eaa12ec1a481f9000e1a4c39f8be703e2347c39e8113024e2bac0b98a5709022e7a0b9c3e9005619942a68d0b1a9d059e1f4802b0b1a1fc40a6816704221fb20a6cead0fe208542c58b110dba34d41694143972a04640008d7f171104665d58b950002013c08c806f175207845c48d77156104665ca8001163a2e240128d130f6e1d3c6f8804d15d502966728c58809f2d345d58b950002050c08c8baf1712013c5588c590e9e1edc0098001171213ac0f089691b4a03845d688130a561a4c72180a482872eac5ca8143173e2ac45008c58828704640a1804f874e01a46eb8a6703e62914109820f009d050e5ca8001171104fe2768cb3130904665a68bab172a2c740f08001171204640378ab112da375c62c81f90eaa32c413881eb16cd04660008b8907d216240008e99171103960f08968813f027c5ca809f038204fc07281430231039609f83d301ca050e2d6813f827e1bcc27781c109c6050c0b9813f0de613bc0e084e3013e032452482371309050e04f8b950326027c09f86f3028607040a6811996ce0d4c2718cfd0f7a1dac08c4143813e04fc58e81c916ce35440a141c98b5a064a0e0c13f013e2c720c9c13f013e2c745ca8b9f01ea050e00e801300d62ac208cceef1d2d027e684809f023204fc69986f309e2050a0adc22f14cd053627886c48287133c3798b4917360d5c36a820a813f046409f86f31a662cec36a814d028616b41be809f043e273a0a1c13f02321bcc6998b3b0daa053426381e907a6050a0a6c6f309de056c6998b3b0daa082c4f586ef1a3a31b460d89c513d20b746ed8b62823304fc08c81931a6607041e980c9029a132c65587bb0f963b5c349827c829b00041e98b8f14b20fa465587bd0ed60534578844f020a0984360815c8383026c26581c11645064e08c821b099604fc3798d3309de064c4c286d500de29640a041c182ca0fea0c9c4cb0de609520a1cd33028505ce1be81c9139505961f4802b0daa0f6c265824e823304641ed84cb1a6605945a986d500020fdc5a387b500560fa4115416587b6132c09f86f31a6601ac0b286d512f209741fb87b70f6a1d3c3d881f504be00ac1f481c1032605ca12fcb61155603cc63c41f587a634cc0fa814284bb1b541ed84cb013600ac1f483f7049f1ed4115c1c102e61ec40c9c1f90a322f9c24f83a482cb2c8c52c8ab7002638cc0798b6d03ea099a0a1ca8317e50466265813f0de634cc27781430daa27ac10586ef1a3a1ba46368c1b051e0a341928347138a188430f89e9137e268412e82dd17ce026c211853d06aa046408b89e113ca30ac32d81930f0d050e09f8d3307b62c8c5a98ba500d636d455b413f827e1ff409f82830b5a04fe0a18b951a66050c09f8b9f1cba2d9c1248165169a08ac30d416580d61b44558879b171104fe0a18b95028634cc0b28b6714c204fc0ee805504571d3c3db8e5707e22e7a09fca6116ce2d345cf806b0d3a04fa0b2c1431a662eb45cf8aeb1ca603c43db874f0212093c0348964828705943fe814282cb050c1e980e50b5a050e115827f04be1b54699814302ca0a1468e8170850b2d8c0ee81ed137505960a18b6306a21b546998165043f34747254165843e267c4e781631311050e72e86d50de634cc0b2858703de050c3778a6b14de0a120b2c6d50de634cc26085870a9207bc0a186ef13d605944cf80f114160a1611b898882cb05944c4428387a6039213fc25f1a122d2212fc6f31a6609fc3778ee318da306c12f812917ce2fdc1d589d713b21c0c4e4427f8456132c36a89eb050a09fc1414285899600ac1f48e5903f20fec0e0c3e90056132c1f186d50f761ed40b987f90f6214645bf83a507720702141c3ab13b50a060008b4684bf01a412f427f80d2262212fc6ef183604a46bc4255841627ac1a48c6d17ee279a115c22b1a662e6a11bcbeb0802097c753422b84aa34cc13f83db09962db41a881dd07ee1edc3dd874f196233741158237156d09fe69984cb07b607dc13f8e0b174909fe1fb87b70e9e00045c783e9005607dc52c8593036209cc13f8ab700d2031c67c8e61194909fe4c88e5d15e1095612a8d3317022d4a12ac61d1a662d4c035806d06ca071c12a897a841727ac77189ca83af07a40eb41af80262ab209fc4d7027e1f241da81ae827f004c552820b027e2ada13ec58703da16da083c6ef0dd209fc30a867280e7077c03940a1820e0282072c1ed01c905060c0814084cf0c64133420797b6081a021c663008504761e7811c84ef06044d341918b22064213ac3db1e1d09a61ee87f284cf043c4ee426383ba10e2130c1f31a61014e2a480528107020c0c4425b84b6004212fc25b00b2004212dc0791cb509666ad8b5884af27344cb82e51385094e07c8b8684a32b940778b6084970f6c2d5422d898a2d320adc15b045a092c26d8b34849f31e4558415b82b6271c59e424b899e1304599422d89c62a442658b3e844703e45a54219936a26b417589b88423) (ReplayFast.packedGroup 6 0x4c458d874b005a03cc11d8ba2826300045ed8b86825f04341b584e7048504666f78c78815300ac1028f4717b602a4301400f801e2a8400781190002004c097809b158a36c2097c12f002606ec56d412f98962d6c000845d1be636d43db809b0e9e05c463c82c904b10466007812f02320f6c53d8b4c825f003c5a983dd0233003c22e8db51be62c2c3db874f18f226441118ad91cfa2d1207dc1e30119030e3b187650eb61d2477a80ce818308fc10340a7805a2f6c54e407580da1fda007c075001e2e0454e8ca7156e00b4414400f801e029c1ee8db4814f003c6848db30ea6308c3b380f509b200040538b61171a2c246da40a789b200ac060820d014e2ffa060c02b176e0134060400f801e030c01580131b8a1edc3a78b81009a05aa061c001194e2e3c5ed8b2280eb18740008eaf0406048c7ac802700e902ae37985f50049023666183b9032501fe34f87550ea612dc61184530fd501a603f8188809f1834699860a808f07742cc403d86ce0d7c14a402f805e2d940778ae8805f03e452d4025804a000c5a84025807a013c01780250006011c1408069161600ac0f98aa10346028456c406987b62c2c5508db51695011e0018025005e1874000812e807b011c01e804f005e0f6c012800316aa01a435f836f09d61ce4550822d0026325c0ed89ab029a3472034c03d005e013c012800316962a840098e050f6e1d3c73e86e515b1011e0178003050100f6001802f000200f2017c003169100960018b55009e2d240128b45005e2c2a012c02516922a8404781e8804b2d2401284eb00d23bf201ecd7f168d00be792824c804b00bc5a28025169500be0478b4516ba110c25e8192804b023c22184bf0325000e0278003004a2ee45cc83db005e00f459084cd1d062bbc074847a807b03ec017cb9916d61b6c0178b2101e63c9402a402f973200bc5778b6b01de1b6c125402f973200045c68a5101390096027802f008e00f403780ab07d200ac5338025009e00bc023803d011a000a055c00107b6026c55584cd038102360378e830db6023478d80c6811b0f6c114896d0002016c6eb81cd1ad1016e04d80f316c100f6023804f07b600bc00180c3007a08c455c403d8d7e13ac1b78739193a02ac6f08643136204347568d1d063a02340ba817b0816016c01e40c3808e013c1ed802f0db6030c20f8ab88187000c08c8047009e00bc36d80c301ce092a094cae51d6a2e3a061c4eb1dfa08cc000812309d604c412883e900560044061812902b21bc42028e31074a15741d840c3847a00ac5f3818306ea030c0ba4131898a267208cc7fd0005011e0178003009e2ab40f08cdd0ea61d9c0238b1902322cb45734119805e013c00180471d062c6455681e119ba1d4c3b38b63069e03cc6934047955a078466e874d0ffa2b9c22381191d5a07ac023411995ce2d8c11980ef088e2ab40f08cdd0e9a30343aa84b717360f8c2bd89ef0f160024424887b01a606a416e8900808f2e6c1f1857b11821e2a017c047000200bc08c80c9025f048c092c273003e07ac4b880111cc2172a091c1f3146900be023804f07b6000c36d8119005e13141fb87b70e9e031e02a80d701d2354456e402f819200041ed844f098a0fdc3db874f018e07cc0828cfb00ee28fc0978bc9005d031e063809a8233011c0008003009e01a46bf82391721035e6a88b0e818f09345b04047809e000c5ce80471632007c06381bd17360f8c2bd80d715ce03a46f8874d181a0d8474640d7947a028603b8f130141031e0f08b19003e2d8c1a780f300aa1d543a684b719621e6460681bd173627bc6ac827104c61a4c27e81f9033e0624008818704ca01c417a82bf03b20f24788806715ce035c098868904ad011e51e84eb023235fc13b8033173615ec12280691afe2e141c28a3d04ee2e6c00f80c714722e5c748851d036614ec65289e5008e268c0fc848d0f59046603484eb06de2dea07dc6bf1cfd01161ef83ba8007013c0018ba3008a03ec5908b990a522ad207dcb99156a0f6c6f987b70e9e264466e8aef1cfa1b6a022c0fb16422e645d18d13027e04643db80450e9e04944ba40fb973200046bf8b8c81832bc45a18b6c812f0f9c76a408b8b1a08546384025832e04e2001c04f0006009404583db00022e1c55584bf0381022e0128003009e0f6c0f08001170e12fc22183f912fe064c3db809b16c21d3c06082731e9e01540788ae4804b0094001804f17262e141ef844303c2007c0458b1902de130c3a687b1141212745cd408b87be110c034838503c228f413b8b9b0fce36744b640258006013c55681431709000e04b808b009e009407d8d7f07b62c6c3d58cab192a1edc001875b1e22013457440fb83c20f6c25f844307f225fc64a87b7000a1d3c598861b1afe2c8c7568b0e812f013c04583db07aa025c07d87ab03822aba07dc1e107b612fc4bf8c9500262a7204bc3db012e2abc0098e72812f0f6c25f8443192a00140098b3102ce2ada045c08b009e2e4c0f08d7f163205bc26181230e9a1d4c2048c0d0ece308c7238b631d0209cc07d8ae68117013c045806f14ce2e4c5568b19022607840b780f50469022e0b9804f07d200ac5c981af1c82110c3a98c23097a022c5b182730212025c71883a50abe154c6644173972e0fa40158b93155a078461681f903e22f9c573811302e5))) (q (q (ReplayFast.packedGroup 6 0x2e2403083db171e15ec51880b313de07ec31b807d04ea170c1c483870dae3da2068c0030016000401a80e5171e31643a787b701a2344c04d40d198b21d3c3db80011dba33b45c38d01172102ce0f08a3118b21d5425b89ef0c6e1fe465880010b8e0894045c1a100f9016e10d8a7a806b01ec0058003043631640f08755196200d40378dd703f2089c02d8a671bae00ac1f48c590eaa32c40f081f9044a06843a787b7096e14fc000841f01c20edc409859b0c6e01f4045852b012e261c25482208117344c59140358006002c62c874f0f6e078410d8035083e164c1ed8e57015633b45d7403580f6000c005821b15c2078462c8755196207e4113812b0e9e1edc01583e9083e0fec07088130d261c14045852b006a19b455384d1174d022e25d83e9177613445d284490ab6055c7218ed102ba29cc5b681cf040101f652a852480f7000c072800a80c3164c10d8b89015639ac5c8405b98b21d3c3db859304360fd41fd83db1cae204c0558705175d00761ee81651625000e000801d00062aaa00ec01d0002000c5c6401d9a6600040018b8f003a002c1ee80610002000c0d8821b146a107c0ed81dd0b0e2d846b7819100fa396a00ec0610002000c51a80130a22063c2c3807b03aa046c04d805b003901ee0ea807a80c334cc0008003171e2e1c1ee80131b7e026c0308b89097e38cc12980f116c239f457240618006002c0008b871a662e3c1ee80131b7e026c51a81b107da04ac0308b8b034a39bc06b8dbc80c314446998001171e0f745c380131b7e026c51a81ed02560fb400983dd07ea035c3dc8d4100c100f622c815c8007000c0d88ab507d207cc005821b007a2abc09a8e4d02bd00f60f9802b001613441fd87b70e9e186c55280210802096a01ac4a702f900be20f8c2d1cae07e45704003805e002c10d803507d200ac00182150b161fc457081f102261b4c5d5816b15de111c0e24003805e002c045801304362edc0b889671b8a076c001857915c22fc473c4003806a086c001402f811606c40058d330232395c0a2802f027e107c5d281dd007a2db2017c119028a002c09f8d331cae0fa40158061005e044c01e8b9f174237140d28e4b1cba1edc73782bf15d21d6c0038e02807b34cc1f4802b00c2044c72b80131b7e107c01f81211c960afc01e8c791c661d3425f8c0d01a22baa01ec1f31bae083c1f4802b00c232941358401024e00f43be80e717963bfc0598130828b34cc72b800b03e600ac09f816f083e077411b8b6c827f0fa40f98d33028a04fa0b7c237005f37143db874f009a00ba08cc00b1a66086c0f9802b0af22b840cd8d190041035e2448dc512ce1edc0ee874f00a208dc1248b648117022c08c8e8500162edc00983dd006a086c6e287b70e9e13ec06b80039756059400140d794a206c40b780d7174505be6df86e504822c8208cc119011734cc01a808a8233002c08c817082d7086c01a8bab0996000a08cc16b03e60fa408c416b82e605ac0d8800b002605d40ee8511145205ba0bace571c2105ae0d8816b02e7002c0b8c6db12dd05ae0b583dd0a2229640b7c02b004105ae005821b02d601bc1fa87b70e9e0474017416b98960fd43db874f005f00bc63c41679872025c1d841598242012c69780fd059e0f1c0cc414d9a3215e20a2c57903de07540298af91a3104ce5f58133004101ee2c3813903da0f1c7338f55020201ec094413f87d204e67258beb02be0cf469e41358b0e07b408c8d6e826714445f88578826300ac0f98020825307b47258beb1a7e062c57c833d164d04760998a66820f03bc54a402197d6062c1378182801f01b473b400b80162a840058107001e2d2c3bb8cdd0e9e1edc6768e0516aa2d343d18d01022604cc58582ad0041041e005828116a60f740078b4b020e2d4408e83b1083e0e840ed858717d62fc46b7411d8016287c0078b4b05020fa40838b51023307b4725815f00a604741678d3c820f002c5a9828112d2023c7538eaf1e4613dc1d040d788023a9c03e8e9a814f0434706400b8016029c065c0011555029e0058ca71052029c55b4075813a2a5202fc06d028a2e02010c0b90231002e653800f0c3a04c4010800b00022e3c5c58dc50f6e1d3c63c80e70f721efc00983dd1c22076c1d6812300be2e341e980750136016c06b80e901721b1c2ff8ae517222a2c204843e80eb2e2c5c7806d1e6e032c5c48b910cce1b544be81071301017e0008b8f005a017c04d400b8252000403a8b23001634245db401d87ba007471984cd175d04a61d88e3107ba004c1fa8e110f6e1d3c63c81c301ce076c0008123082e08147a381d30946163a010c1310002048c0948021171e026c1ee802d171a17f406bc0010026137c7128c970f6e076c3a7826704bd0086098812900422c8c000812307d2002c06b8bb68017004c26f8f47026a395c5d68c970346078c00541358172137c089813318022bc2010c1310042000409183e901af17f40eb4021826204a401080131e8e044c06b8b2117563c045778ad316d603cc11a8c7881af08140168b1d1c0a25a40b281db03c62c9458781bf1c9d008600081231e8e04dc09a8133036e3abc1ee802116422b5c1b6402187ba00b458780d7004104a60008bdb00be071c5c6405f80023cdc5c4806d0756381441d87b500be04a2098cba507ba0fd43db874f18f2) (ReplayFast.packedGroup 6 0x3de0b5812480f70274092400d80f603d426a800300de02e46d987510ea61d243b38ad5001902ee08480a3816601bc26a80f501ca004c05c8db30ea21d4c3a4876715aa052c028cf0701a100ce0af817500a2057c019807b01f62d42019c6db02be01543aa874d0ea612dc3b38c23024e135407b8e6d022604a405d8033014632840b940a381760d3c26a8ed3026a0564051898c82b31ec4098804708863594209818682670354769809a825304fc7698092824f0574769812680a30144084c09d028101460af817500a2039205dc1dd00aa1d4c3b384d5034e044c5f380a383f20662028c031002601bc02887510ea61d243b380a300f6135456a80b9001b0034783814a8147004c02887530ece03dc05940598196028c05d805881fb1e943e8878b0af606bc09840bb8136047406a81590af607840098cc70d261a6473f80c68147026c02c8109009217940ac827319be07dc0518109017607dc7258e7d08023a9c57c82c502de396c03c8bca8147004c084844501e21b943a687510ea6031c3d287491846134c54d84690d2610245b88323013203440b480a314cd016602c80fd0195034e07780d3019e0b740898ca9008d03f604d815f01fa06a40be8b5081fb057c02480fd0a5a04fa07ec15f0db633743aa84b71da6035202cc0cb02be04a402483ab03da392c5f58537023a0cf407c81dd12d6265402c80fd02c62f1404e818304de0862094c049047a07cc01581328043008401381288377057c7418062836f34cc06a41b383be28b20d8c34f0d3e0bda0d7ccf3026906a60248002828f03bc031409183c2051a03bc44f020a01dc51f809112b9068e630805483433a0c0af40fb89aa03ea0cdcca70135024668d86890121066607a834f008d056602480e4808b0e1402240dd81ba05620cbcd33015506061ef8976824b0604092419189d606420c9c1ed165d017e2bb805e832317ec10e418b8d260dc2047c08f19b9061e2df849882fb004c72a417b8f322b02000c0011d1505d60008d7c82e700045f64171800227f20b7c001141505ae0008a7e82cb0004537415f80022d8a0aec0011675055e0008a86828b000453b413f80022b2a09ac001178104c60008be4824f000459c411d80022d2208dc001144104660008bdc820f00045ec410380022fa2072c001155903860008a3681af000451d40d580022e62068c0011709032e0008b92819300045ca40c780022e7205fc001172d02ce0008b18814b000451c409d800228f204dc0011735024e0008acc811b00045ef407d80022d7a03dc001161901d60008b3280c70004573405b80022c0a01dc001160100de0008afe806b000457a402f80022f8a011c001166d00760008bc28033000455d401780022ef2006c00116ad002e0008a5e800f00045634003954600060008123000e05040014007800e002c0018001171a01245908a510362137c0928b6b0db603cc1a7804700aa07e43a98be70ece2b22005c00703a2000a003c0190016339400c80010246001c1268df1000601240648003003e04940268adc8017137c003c00300920004091801f03c2002c5918007002e0fea003c09b07d200040918003003e032425d84d10d5a131426e8b1d164a112405f8417000e1d3c3db80e1001a0c241b1847c8017000c024801f03c237147b687b709fa1d3c753800a803300640f9800300d6012458584df1cca0fec3db874f049a04945a240198002024c00140178f6e1d3c003c0c9000e000a005c04d018d001e0268023018d000e00380cb000e007455884c5000e007455883db0032002c00181e1002e00bc4fb83f70f6e1d3c04e8055020e040a00ec00b00b6005a00cc00b00fa005e00380191562005c54e84c5000e00645588ab707ba000c2bd802f13ee002c7288c950f6a00147478074802f00ac1f480190006164c005821b000e2ac455b801d004a181c1d9841107ba15ec2668cab0f6e1eec3da8c8d19621fe43d88791152a07c40f089ef03f2005c57b4019805e11241f28007156e0f744f989f70006002c10d8ae103c207e400c8213006a156c5be812b0da610641348a8916e632343fd8d5903fe13f47648224806b2a7403780e9023a2a5200bc637002d00be0038aaf09a2001c5578003001600bc01a81e1011a040a01ac00715620f6c001800b156e15ec0e48c94805f001c557802f0006002c10d8ae103c202345528035042a2ada01ac00707ba006407f8036805f002c0038a9d0006086c03781e112fe0f745fa8ab68033002c1148002802f002c000800303c208942e38543151d001e001800b0436000401a8007171607840d2841f185a34ec1eb83db03f200540318b88800f000c0058c590ea21d243a68c0d0eaa12dc00981e104360fa401781a50fd2107c0528c2d17ae00ec15083b5076e0f6c66c81f90652001c00b80190b361c145f38ae103e213fc0898a43148e2bac3cb80d50f1a37dc177881b0d4900be001800b18b21d3c3db8035005e38145d4402f805e0fa4001800b18b21d3c3db87551962004c0f0803504362b842bc80b30baa176c2ef8ba11c220fec71f8cd909762ed43498ac2805f002c00181e1006a086c03d802f176502ce01a800b04362b842bc85d50bbe156c0378ec680fb086c78c406188e612c201ac00b000600d40688c590eaa1fe425b81e1002600045178a330a7e)) (q (ReplayFast.packedGroup 6 0x120423e80e7078600e4059855b021a040453a40518016047400280e5003631643aa84b703c215ec2de859303f2003406480c70c12304c669815f019638840f583c312da029c037401b801a03240db80d5031e000a006c4890016047400280e500a2035462c87550e9a12dc3fc87a519e603441f4802b00ce01a404d857b13de0094202800d00e2044c0318be714ce00240fc806f02be006c6f080c6804b0f8c24483a5073e146462485c30daa0092006c00b023a0014072805101aa31643aa84b700d2026c4f786930af60f8c3a687a519e6034403387b10912004c208840500e2018c223800d093602cc25d8e1280e3002c08e80591e0600e40594009981a111c6b5800901a501a6002800b00a2047407280d518b21d343d28cf301a2019c015848902ce2fd42c580af00de05440a98a990839019e015800307aa07940f3816680b3016405980f501e60684065405980ba39f40af40519a66013c031800300a202cc72e815f00ba040402c405d81f21ff40654053813a02940d28021017d013e027803480830104063404f80a202cc699809b0016047400280e500a602fc08f81a501a20fa4015805d1bc2013c2d6405d80160144059805d023a0014072801302be077433b87551962345402c405380160144059805d013a014c0858059801604740af81dd00b1014e08686c7077a014a02ec09d014a039c07880ef0196057c1e986c71bc207542d684851c1e013a028c00b023a00e4074805d00c5002e0cd800b0166011e01680668017016c031819b00da342406a857b00a2057c0f180ef001e1d340238c0d1ad62a4c004883101a2002c6b040518336342406a857b00da016c03185bd000a039400980690192111c02880cb1bc2031c36a8019098e03441f4802b0fe9014622383e30af603c4372874d141201446404069825e000a02dc19b00b6019e68480d480bb03d407980cb0162057a02dc02d102202ca023cf35019100e604e80a5000a00e40ed81e103ba06dc06a815f00422be404d80e5017e047c068814d1d4d00e600280e5131e1d546588039008e012e1128d0301a9011e01c80d5000a03944c787551962069405f80471a06089a023c51106ae0d3c06381ad02bd00ee6eb80d10ea61d9c3a6813b0292053c08985eb00ca026c1f68a09091a032201cc593000a03944c787510e921d5465884b70e9a04ec10d806f002604f4023809b1ab215ec27e8ea702be0d3c099827104c6032c0fc819f0072375c0c4806301a209bc006803b1e8a0322023c13b000a01bc072801317ea2b54068403b813a02946b68abf01922a4c0314005800a072c0028d3301aa007c1f7806b009202cc08e81e1008e01543aa8cb10ea61d9c02580c70076032c26a819500c611143a68c0d0346033c05a80710221012e27081548077011c025803b02bd012e0028d3300d60124059811d01aa011c0ca806303c201543a68c0d013a029400f810f1e3a09b470b8217097613945ff80c90226358c5e681a2808f012405980f501d203cc0dd80ca807700145428113042a34cc035811d01aa078402480b300aa1d4c3b3874d181a1d543cc834f034e33bc0a484bb057e02d40d882f705ea032c3498265090203640318095006301c406640058006016c01d804b00620424073804901aa1b6c059809b019215ec08283e300aa018c3a68e8d000a0032018c05b02be00ec073804b0092063c059834f008e07e44c681130096016c0af80490166098c01d80e7069e1b6c02a87530ece052415287551962007c0d38cb70136011c0fe81fb01ae038401880b704f61dcc02e853f0355017604d804b01aa016c36d803b01ce012405980550eaa12dc6ac84fd02be098c0cf83a90106258a02dc045007501665f581ed027201744ae4041809e027a01dc09d024a01240ca80630096027401d8079003e058405e815f03ba016404c80c50ef6036c020815f00c6026c04e814100d2035400784fd01d9016602480b302be0d3c0ee80e9013a007c0b08265028209e4137800f157a060c3aa817b03b1012e035811c808b043c001403b803e004201cc10500ee257a010c511004100de756815e802b08542c683df082612f41f784430f4a1ec40c0849902261b4c03385ed002a0e5a01acd330005005e0f08016803b189430b850d0b05006e2bd8b7e802f015460589ee801f2b7c06a400782160f4c1f6812b0892156c3e38cd7134a30d414383d3048d000e001800102ca0234007801712f2266c06e8037002e25e403580071a1204642bd80191e6e041a00cc4470089003e5ed808d00ea00b468481188003000c0008d090032022400780131b661d443a48ad5003a00b409a40198006342400d84d501ea0064035813f005a024a00dc0010165006605c89d51b65003e035809312f20062005c11302b50006036821b0c3a01ac6848b8106d6000436881211896012c16382091cbe055c0b58171028a298c00540019a122e04000815700bd0006035800102e2017a000c205001e00045ed801b00b600d4531803a8037004c036836b162a067c102800f17b601641c2801b01fa1d143e18039031605da02ccbdb0016017a001c003019500ce0ee8e44801b37d40048d6a8007016405180330006046c09240038006004c00640a380b200cc05180bb02ae049205dc0a3006602cc05d80f501ee3a9c27e81e10d09) (ReplayFast.packedGroup 6 0x9800b005600340008003012e007c002400380060124072800100560fa43fe800f01aa005c064809b000a018c0f0857b18b2009c3aa874d00121fe40af8007080a30cc075400f801a003c0c6801102460082007c00d0002027c69980a5018e000c0858190801b002c024800f001a004403380d0801f00d4006c017001a003c009c01101a1003e009803f00920ec40f0800f01a9004e00980490015004e01583e901ca0ec471880150016001461680011c7a328a007c3d3001e004c00c40158046004e00081c28023002c000804901ca00740018777002206e408340119a660124072800100260edc1ef801102623494013802f0d32006c0814013809203940098d3300023ab40af80f900ae1d343a887a5002a1d2401281311b3201fa013c04901ca004c663401d800200b40148027003900b602480e50002035400b8143019100a608587fd134a337c2268192804f000406487fd00c6111c052810b00920394699819101361ea40634025809203940008cf30021007e71e858a800f001c012401d800e010200dc00701550066003806e802f001c08e4011800e01f2007c3e91c620e846eb8a67022a00f2003cd09000e002c000814500bd001e00b8011001e001c071401781aa0044007821b0c3a01ac07280d1003215ec060809a80231224054400f80b6018a003c0e900d6039400984471656045c06140018022001c22e8000800f005c32f86d30036001c0088d5502560fb40078391005632bc5f38ccf03f21bac31086150c3e000c0bf80c70136047406a80e50af6078462c8013198e30b43aa8697096e32c43fc8d59044a022c2e2400f80220074001801716fa0474003801107da01b45c18cb5001d00766aa80e50196139c2248013002e1b4c0038011031e031c068809b01aa0f842bd81e118b2331c3aa86930d361fe40af8f1716e5005e00880168037001c00882870c461bac00bc55b0005001e0528007000a005c00d8e49082204ac27484b3002235541f6817900da0072003c01f000a005c1ff8011000e103a00fc01107da007c0b68002803f04ac27484b307da001400b801b1c9218640bc806d082200446aa801d81ca035404d811d01a237a462c401b89d204ac1f68017002232bc0018d0f0dbe11240968be703f2106400283ff0966355411e801b0c56010c328816d01ca035408e81e1185a06d405f401b847a0fb400b801100061124096812b083200ac00284e909663c4c0428081151a0dd4544401789d204ac6c880030023004435c8027005200ac6c28d55002e110422a80e500c606dc08e80a5013a03440658c590e8e03c401b8753017e1024611846908da12ec3498699018e32f42fa80de802f00dc4058d3300221ae4013802b1aaa04ac1f68017018e11cc1d58c3b036e032c25c89b70d321b9c4ec83d50339005e35c8027005604ac1f6806080231ae4013802b16fa11cc002400f8dd604dc1a28064801b04ec005c00f01ca005c66e801102be02cc00780e5002e36cc065810f0016026c00d80d1075625e4037800d12c1006e0ed801e802f00440af800f01ca002c05987510e92006c00b81db003a034400fc273030a39e415c8f2307410076059800f0dc6039200dc013013a03d407480cb00c63c7c05040178036005c08e401b8022057c007800b043601bc0f5804512b9005e008815f0166002c04d8005013a02944bc802d01a203541f480030816103400e817e802302cc005809b0022011c08e40118166003c072821b03ba00cc0378755196200442c98053009500460198755196207741a7821b01e6035411381f9017200ea007c00b01360014059809d00d6007c08e807b02be07740a0804d0022035403180870af6003c1318755033e33140c4400b801634cc00280b3002e032c1ea801b0882079200dc06b023a02440db4017801601ac08e801f036e02cc00b874d181a3ab410a8a8519de057c026801102260afc079803100c5005e0f0809d1be2015403180f30142057a005c0e5036e3ab46538215011e0474037805900261d445fa80c70e9203440058801017d003607480f500c63a0c065400b87d6065a002c0050016047400680c9002e02cc037803901ce03a43f28062802f0034064800b023a00140728013002e1d54720805101aa057c72e818f00c61b9406540178016047400b801b001a032465880ad02be03fc031805d03c2013c06a405d8016047400d8017196202b466a815e802f002c08e800501ca004c063805d002e057a02ec0c71bc201a200bc051002e1d52028c1dd00ae19dc02e8062802f1fe465884b7001604740ee80370136006c00680c9000a0394028806301de01a40c7855b01aa1b4c6ac857b002e2dcc61682250b8a18dc1f0808a80d300dc0014051801a0324274803700ba000c01b809b001a0324005811d031e040406a84810d26005a01bc01b001a0324005811d000a039401b80c70dc21fc40db81e10bea30b405f40378016047400280e5036e31643aa8cb1003606cc01b401b8016047400280e50036003406481f915c203443a380bf00a2026c1f580c70b66016608e8c590eaa1e640af8cef057e01cc02c814680a3002c08e800501ca006c62c8755096e1d3400680c903f22b840688013141227bc220869300a201a40658e5508be11140af803900c603fc0594069801a0324005811d09ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26088 : (runProg 6 (evenMask 217) (s26088,get4 s26088 0) p26088).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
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
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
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
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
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
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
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
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h6 h8 h34 h36 h38 h44 h56 h71 h74 h82 h85 h98 h104 h108
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u70 := (R u6 Z247 6)
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s26088 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3835,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u85 Z1175 85),Z6018,(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R u121 Z2096 121),Z2903⟩,⟨⟨(R u74 Z489 74),Z4184,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u91 Z1380 91),(R Z6621 u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2378,(R u57 Z3123 57)⟩,⟨⟨Z701,(R Z4539 u56 56),Z701,Z701⟩,⟨Z1532,(R Z7372 u104 104),Z1532,Z1532⟩,(R Z2562 u34 34),Z3276⟩,⟨⟨(R u82 Z924 82),(R (R Z4867 u8 8) u36 36),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1658,(R Z7709 u104 104),Z1658,Z1658⟩,(R u101 Z2729 101),Z3568⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1206,(R Z6464 u104 104),Z1206,Z1206⟩,(R Z2221 u108 108),(R u121 Z2940 121)⟩,⟨⟨(R u91 Z541 91),(R Z4276 u36 36),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1400 27),(R (R Z6819 u34 34) u98 98),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2414,Z3179⟩,⟨⟨(R u71 Z752 71),Z4604,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1551,(R (R Z7450 u34 34) u98 98),Z1551,Z1551⟩,Z2613,Z3302⟩,⟨⟨Z995,(R Z5294 u56 56),Z995,Z995⟩,⟨Z1814,(R (R Z7755 u34 34) u98 98),Z1814,Z1814⟩,(R (R Z2779 u38 38) u56 56),Z3619⟩⟩,⟨⟨⟨Z184,(R Z4020 u8 8),Z184,Z184⟩,⟨Z1240,(R (R Z6548 u34 34) u98 98),Z1240,Z1240⟩,Z2276,(R u121 Z2974 121)⟩,⟨⟨(R u74 Z602 74),(R Z4355 u56 56),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R Z1469 u21 21),Z6853,(R Z1469 u21 21),(R Z1469 u21 21)⟩,Z2438,Z3201⟩,⟨⟨Z783,Z4684,Z783,Z783⟩,⟨(R u91 Z1592 91),Z7478,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2649,Z3339⟩,⟨⟨(R u82 Z1029 82),Z5596,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u101 Z1891 101),(R Z7773 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2824,Z3732⟩⟩,⟨⟨⟨(R u71 (R Z348 u69 69) 71),Z4104,(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6593,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2341,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z668 u69 69),(R Z4456 u56 56),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1507,(R Z7345 u104 104),Z1507,Z1507⟩,(R u44 Z2454 44),Z3245⟩,⟨⟨Z816,(R (R Z4758 u8 8) u36 36),Z816,Z816⟩,⟨Z1641,(R (R Z7688 u34 34) u98 98),Z1641,Z1641⟩,Z2684,Z3465⟩,⟨⟨(R u6 Z1111 6),(R Z5819 u56 56),(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨(R u37 Z1970 37),(R Z7807 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2852,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3860,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1180 71),Z6258,(R u71 Z1180 71),(R u71 Z1180 71)⟩,Z2117,(R Z2909 u104 104)⟩,⟨⟨(R u74 Z497 74),(R Z4216 u36 36),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1384 91),(R Z6625 u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2382,(R u121 Z3142 121)⟩,⟨⟨(R u74 Z709 74),Z4552,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1538,Z7383,Z1538,Z1538⟩,Z2568,(R Z3288 u56 56)⟩,⟨⟨(R u82 (R (R Z933 u66 66) u81 81) 82),(R (R Z4900 u8 8) u56 56),(R u82 (R (R Z933 u66 66) u81 81) 82),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z7736 u34 34) u98 98),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u101 Z2738 101),Z3575⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3891,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z6496 u34 34) u98 98),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,(R u44 Z2227 44),(R u121 Z2944 121)⟩,⟨⟨(R u91 Z550 91),Z4292,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1404 27),Z6833,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2421,Z3186⟩,⟨⟨(R u71 Z758 71),Z4624,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨(R u27 Z1558 27),Z7455,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2623,Z3306⟩,⟨⟨(R Z1011 u18 18),Z5431,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R Z7759 u34 34) u98 98),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,Z2794,Z3647⟩⟩,⟨⟨⟨(R Z189 u66 66),(R (R Z4035 u8 8) u56 56),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1244,(R (R Z6552 u34 34) u98 98),Z1244,Z1244⟩,(R u101 Z2304 101),(R u121 Z2978 121)⟩,⟨⟨(R Z616 u108 108),Z4368,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u85 Z1481 85),(R Z6858 u104 104),(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R u44 Z2442 44),Z3205⟩,⟨⟨(R Z798 u8 8),Z4700,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1606,(R (R (R Z7644 u34 34) u98 98) u104 104),Z1606,Z1606⟩,(R (R Z2668 u36 36) u56 56),Z3353⟩,⟨⟨Z1035,(R (R Z5713 u36 36) u56 56),Z1035,Z1035⟩,⟨(R u101 Z1896 101),Z7784,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R Z2830 u56 56),Z3749⟩⟩,⟨⟨⟨(R u71 Z384 71),Z4128,(R u71 Z384 71),(R u71 Z384 71)⟩,⟨(R (R Z1331 u10 10) u18 18),(R Z6605 u104 104),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,(R Z2351 u38 38),Z3074⟩,⟨⟨(R u6 Z673 6),(R Z4476 u36 36),(R u6 Z673 6),(R u6 Z673 6)⟩,⟨Z1512,(R (R Z7356 u34 34) u98 98),Z1512,Z1512⟩,Z2471,Z3258⟩,⟨⟨Z820,(R (R Z4789 u8 8) u36 36),Z820,Z820⟩,⟨Z1645,(R (R Z7693 u34 34) u98 98),Z1645,Z1645⟩,Z2688,Z3473⟩,⟨⟨(R u85 Z1125 85),(R Z5848 u56 56),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 (R u71 Z1997 71) 101),(R Z7811 u104 104),(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,Z2856,Z3811⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z3866,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨(R u85 Z1187 85),Z6288,(R u85 Z1187 85),(R u85 Z1187 85)⟩,Z2170,(R u57 Z2923 57)⟩,⟨⟨(R u74 (R Z506 u66 66) 74),(R Z4240 u56 56),(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u91 Z1389 91),Z6764,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2392,Z3155⟩,⟨⟨(R Z721 u70 70),(R Z4568 u36 36),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1543,Z7435,Z1543,Z1543⟩,(R u82 Z2580 82),Z3294⟩,⟨⟨(R u27 Z945 27),(R Z5047 u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1765,(R (R Z7740 u34 34) u98 98),Z1765,Z1765⟩,(R u101 (R u85 Z2746 85) 101),Z3591⟩⟩,⟨⟨⟨Z141,(R Z3991 u8 8),Z141,Z141⟩,⟨Z1231,(R (R Z6534 u34 34) u98 98),Z1231,Z1231⟩,(R u44 Z2235 44),(R u57 Z2948 57)⟩,⟨⟨(R u91 Z558 91),Z4308,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1424 91),(R (R Z6843 u34 34) u98 98),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2430,Z3193⟩,⟨⟨(R u71 Z764 71),Z4652,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R u27 Z1565 27),Z7460,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2632,Z3310⟩,⟨⟨(R u82 Z1016 82),Z5443,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R Z7763 u34 34) u98 98),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,Z2800,Z3665⟩⟩,⟨⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R Z4048 u8 8),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨Z1248,(R (R Z6560 u34 34) u98 98),Z1248,Z1248⟩,(R u101 Z2313 101),(R u121 Z2982 121)⟩,⟨⟨(R Z642 u5 5),(R Z4408 u56 56),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u85 Z1493 85),(R (R Z7297 u34 34) u98 98),(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R u44 Z2446 44),Z3210⟩,⟨⟨Z805,(R Z4716 u56 56),Z805,Z805⟩,⟨Z1621,(R (R Z7649 u34 34) u98 98),Z1621,Z1621⟩,Z2675,Z3375⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R (R Z5757 u36 36) u56 56),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z7789,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,Z2836,Z3763⟩⟩,⟨⟨⟨Z406,(R Z4152 u36 36),Z406,Z406⟩,⟨(R u82 Z1348 82),(R Z6609 u104 104),(R u82 Z1348 82),(R u82 Z1348 82)⟩,Z2368,(R Z3099 u108 108)⟩,⟨⟨(R u6 Z680 6),Z4508,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨Z1518,(R (R Z7360 u34 34) u98 98),Z1518,Z1518⟩,(R (R Z2486 u104 104) u108 108),Z3263⟩,⟨⟨Z824,(R (R Z4849 u8 8) u36 36),Z824,Z824⟩,⟨Z1649,(R Z7697 u104 104),Z1649,Z1649⟩,Z2692,Z3510⟩,⟨⟨(R u82 Z1132 82),(R (R Z5989 u34 34) u98 98),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z7817 u104 104),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,Z2887,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3877,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u71 Z1194 71),(R (R Z6312 u34 34) u98 98),(R u71 Z1194 71),(R u71 Z1194 71)⟩,Z2214,(R u121 Z2934 121)⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4256,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u27 Z1395 27),Z6773,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2403,Z3172⟩,⟨⟨Z731,(R Z4584 u36 36),Z731,Z731⟩,⟨Z1547,(R (R (R Z7445 u34 34) u98 98) u104 104),Z1547,Z1547⟩,Z2594,Z3298⟩,⟨⟨(R u91 Z979 91),(R Z5150 u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1789 u36 36),(R (R (R Z7745 u34 34) u98 98) u104 104),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R (R Z2774 u38 38) u56 56),Z3603⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4008 u8 8),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1235,(R (R (R Z6538 u34 34) u98 98) u104 104),Z1235,Z1235⟩,(R u44 (R Z2245 u36 36) 44),(R u57 Z2952 57)⟩,⟨⟨(R u44 Z583 44),Z4328,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1428 91),(R (R Z6847 u34 34) u98 98),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2434,Z3197⟩,⟨⟨Z773,Z4668,Z773,Z773⟩,⟨(R u91 Z1584 91),(R Z7465 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2644,Z3314⟩,⟨⟨Z1025,(R Z5471 u36 36),Z1025,Z1025⟩,⟨(R u37 Z1885 37),(R (R Z7767 u34 34) u98 98),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2804,Z3691⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4084 u36 36),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1253,(R (R Z6564 u34 34) u98 98),Z1253,Z1253⟩,(R u101 Z2322 101),(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z647,Z4428,Z647,Z647⟩,⟨Z1502,(R (R Z7333 u34 34) u98 98),Z1502,Z1502⟩,Z2450,Z3233⟩,⟨⟨Z811,Z4732,Z811,Z811⟩,⟨Z1627,Z7654,Z1627,Z1627⟩,Z2679,Z3441⟩,⟨⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R (R Z5784 u36 36) u56 56),(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R u37 Z1959 37),(R Z7803 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2841,Z3783⟩⟩,⟨⟨⟨(R u74 (R u65 Z441 65) 74),Z4172,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u82 (R u74 Z1353 74) 82),(R Z6617 u104 104),(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,Z2374,(R Z3103 u108 108)⟩,⟨⟨(R u6 Z691 6),Z4524,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨Z1527,Z7365,Z1527,Z1527⟩,(R u121 Z2525 121),Z3268⟩,⟨⟨Z828,(R (R Z4863 u8 8) u36 36),Z828,Z828⟩,⟨Z1654,Z7703,Z1654,Z1654⟩,Z2700,Z3546⟩,⟨⟨Z1148,Z5994,Z1148,Z1148⟩,(R (R (R Z2036 u8 8) u36 36) u56 56),Z2894,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 Z1176 85),Z6022,(R u85 Z1176 85),(R u85 Z1176 85)⟩,(R u121 Z2102 121),(R Z2906 u104 104)⟩,⟨⟨(R u74 Z491 74),Z4188,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u91 Z1381 91),(R Z6622 u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2379,(R u121 Z3132 121)⟩,⟨⟨(R u74 Z703 74),(R Z4540 u56 56),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1533,(R Z7374 u104 104),Z1533,Z1533⟩,(R (R Z2564 u18 18) u34 34),Z3277⟩,⟨⟨(R u82 Z927 82),(R Z4876 u8 8),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1659,(R Z7710 u104 104),Z1659,Z1659⟩,(R u101 Z2732 101),Z3570⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3883,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1212,(R (R Z6493 u34 34) u98 98),Z1212,Z1212⟩,Z2222,(R u121 Z2941 121)⟩,⟨⟨(R u91 Z544 91),Z4280,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1401 27),(R Z6821 u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2415,Z3180⟩,⟨⟨Z753,(R Z4608 u56 56),Z753,Z753⟩,⟨Z1552,(R (R Z7451 u34 34) u98 98),Z1552,Z1552⟩,Z2616,Z3303⟩,⟨⟨Z1006,(R Z5303 u56 56),Z1006,Z1006⟩,⟨Z1815,(R (R Z7756 u34 34) u98 98),Z1815,Z1815⟩,Z2784,Z3620⟩⟩,⟨⟨⟨Z185,(R Z4024 u8 8),Z185,Z185⟩,⟨Z1241,(R (R Z6549 u34 34) u98 98),Z1241,Z1241⟩,(R u37 Z2278 37),(R u121 Z2975 121)⟩,⟨⟨(R u74 Z603 74),(R Z4356 u56 56),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1470,Z6854,Z1470,Z1470⟩,Z2439,Z3202⟩,⟨⟨Z789,Z4688,Z789,Z789⟩,⟨(R u91 Z1596 91),Z7482,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2651,Z3341⟩,⟨⟨(R u82 Z1030 82),(R Z5659 u56 56),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u101 Z1892 101),(R Z7774 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R Z2827 u56 56),Z3742⟩⟩,⟨⟨⟨(R u71 (R Z349 u69 69) 71),(R Z4108 u56 56),(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6594,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2342,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z669 u69 69),Z4460,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1509,Z7350,Z1509,Z1509⟩,Z2455,Z3246⟩,⟨⟨Z817,(R Z4761 u8 8),Z817,Z817⟩,⟨Z1642,(R (R (R Z7689 u34 34) u98 98) u104 104),Z1642,Z1642⟩,Z2685,Z3470⟩,⟨⟨(R u6 Z1115 6),Z5820,(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R u37 Z1972 37),(R Z7808 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2853,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1182 71),(R Z6264 u104 104),(R u71 Z1182 71),(R u71 Z1182 71)⟩,(R u74 Z2150 74),(R Z2910 u104 104)⟩,⟨⟨(R u74 Z498 74),Z4224,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1385 91),(R Z6626 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2385,(R u121 Z3143 121)⟩,⟨⟨(R u74 Z710 74),(R Z4556 u36 36),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1539,(R (R Z7424 u34 34) u98 98),Z1539,Z1539⟩,(R u82 Z2571 82),Z3291⟩,⟨⟨(R u82 (R (R Z934 u66 66) u81 81) 82),(R Z4917 u56 56),(R u82 (R (R Z934 u66 66) u81 81) 82),(R u82 (R (R Z934 u66 66) u81 81) 82)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7737 u34 34) u98 98),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u101 Z2740 101),Z3577⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3976 u8 8),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1227 u8 8) u56 56),Z6510,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,(R u44 Z2229 44),(R u121 Z2945 121)⟩,⟨⟨(R u91 Z554 91),Z4296,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1421 91),(R (R Z6839 u34 34) u98 98),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2427,Z3187⟩,⟨⟨(R u71 Z759 71),Z4632,(R u71 Z759 71),(R u71 Z759 71)⟩,⟨(R u27 Z1559 27),Z7456,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2626,Z3307⟩,⟨⟨(R Z1013 u18 18),Z5432,(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R Z7760 u34 34) u98 98),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,Z2795,Z3651⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (R Z4036 u8 8) u56 56),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1245,(R (R Z6554 u34 34) u98 98),Z1245,Z1245⟩,(R u101 Z2307 101),(R u121 Z2979 121)⟩,⟨⟨Z621,Z4380,Z621,Z621⟩,⟨(R u85 Z1482 85),(R Z6860 u104 104),(R u85 Z1482 85),(R u85 Z1482 85)⟩,Z2443,Z3206⟩,⟨⟨(R Z799 u8 8),Z4704,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1608,(R (R Z7646 u34 34) u98 98),Z1608,Z1608⟩,(R (R Z2670 u36 36) u56 56),Z3359⟩,⟨⟨Z1040,(R Z5734 u56 56),Z1040,Z1040⟩,⟨(R u101 Z1898 101),Z7785,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R Z2831 u56 56),Z3750⟩⟩,⟨⟨⟨(R u71 Z385 71),Z4132,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R u82 Z1344 82),(R Z6606 u104 104),(R u82 Z1344 82),(R u82 Z1344 82)⟩,(R Z2353 u38 38),Z3089⟩,⟨⟨Z674,Z4496,Z674,Z674⟩,⟨Z1513,(R (R Z7357 u34 34) u98 98),Z1513,Z1513⟩,Z2477,Z3259⟩,⟨⟨Z821,(R (R Z4803 u8 8) u36 36),Z821,Z821⟩,⟨Z1646,(R (R Z7694 u34 34) u98 98),Z1646,Z1646⟩,Z2689,Z3475⟩,⟨⟨(R u85 (R u82 Z1126 82) 85),(R Z5849 u56 56),(R u85 (R u82 Z1126 82) 85),(R u85 (R u82 Z1126 82) 85)⟩,⟨(R u101 Z1998 101),(R Z7812 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2857,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3868,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u85 (R u71 Z1188 71) 85),(R (R Z6309 u34 34) u98 98),(R u85 (R u71 Z1188 71) 85),(R u85 (R u71 Z1188 71) 85)⟩,(R u44 Z2175 44),(R u57 Z2929 57)⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4244,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u91 Z1391 91),Z6768,(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2394,Z3158⟩,⟨⟨Z724,(R Z4572 u36 36),Z724,Z724⟩,⟨Z1544,(R Z7436 u104 104),Z1544,Z1544⟩,(R u82 Z2582 82),Z3295⟩,⟨⟨(R u27 Z954 27),(R Z5053 u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1786 u36 36),(R (R (R Z7742 u34 34) u98 98) u104 104),(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z2753,Z3595⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z3992 u8 8),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1232,(R (R Z6535 u34 34) u98 98),Z1232,Z1232⟩,(R u44 Z2236 44),(R u57 Z2949 57)⟩,⟨⟨Z560,Z4312,Z560,Z560⟩,⟨(R u91 Z1425 91),(R (R Z6844 u34 34) u98 98),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2431,Z3194⟩,⟨⟨(R u71 Z765 71),Z4656,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u27 Z1571 27),(R Z7462 u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2639,Z3311⟩,⟨⟨(R u82 Z1018 82),Z5452,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u37 Z1878 37),(R (R Z7764 u34 34) u98 98),(R u37 Z1878 37),(R u37 Z1878 37)⟩,Z2801,Z3668⟩⟩,⟨⟨⟨(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),Z4052,(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38)⟩,⟨Z1249,(R (R Z6561 u34 34) u98 98),Z1249,Z1249⟩,(R u101 Z2316 101),Z2998⟩,⟨⟨(R Z643 u5 5),Z4412,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1496,Z7298,Z1496,Z1496⟩,(R u44 Z2447 44),Z3211⟩,⟨⟨Z808,(R Z4720 u56 56),Z808,Z808⟩,⟨Z1622,(R (R Z7650 u34 34) u98 98),Z1622,Z1622⟩,Z2676,Z3376⟩,⟨⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),(R (R Z5770 u36 36) u56 56),(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R u101 Z1939 101),Z7791,(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2837,Z3775⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4156,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u82 (R u74 Z1350 74) 82),(R Z6610 u104 104),(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,Z2370,Z3100⟩,⟨⟨(R u6 Z685 6),Z4512,(R u6 Z685 6),(R u6 Z685 6)⟩,⟨Z1519,(R (R Z7361 u34 34) u98 98),Z1519,Z1519⟩,(R (R Z2487 u104 104) u108 108),Z3264⟩,⟨⟨Z825,(R (R Z4860 u8 8) u36 36),Z825,Z825⟩,⟨Z1650,Z7699,Z1650,Z1650⟩,Z2693,Z3512⟩,⟨⟨(R u82 Z1134 82),(R (R Z5990 u34 34) u98 98),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z7836,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,Z2889,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3879,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1201,Z6314,Z1201,Z1201⟩,(R Z2217 u108 108),(R u121 Z2935 121)⟩,⟨⟨(R u27 Z518 27),Z4264,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1396 27),Z6774,(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2404,Z3173⟩,⟨⟨Z747,(R Z4588 u36 36),Z747,Z747⟩,⟨Z1548,(R (R Z7447 u34 34) u98 98),Z1548,Z1548⟩,Z2597,Z3299⟩,⟨⟨(R u91 Z980 91),(R (R Z5153 u36 36) u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1791,(R (R (R Z7746 u34 34) u98 98) u104 104),Z1791,Z1791⟩,(R (R Z2776 u38 38) u56 56),Z3613⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z4011 u8 8) u36 36),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1236,(R (R (R Z6539 u34 34) u98 98) u104 104),Z1236,Z1236⟩,(R u44 (R Z2247 u36 36) 44),(R u57 Z2953 57)⟩,⟨⟨(R u74 Z592 74),(R Z4332 u36 36),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1429 91),(R Z6848 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2435,Z3198⟩,⟨⟨Z777,Z4672,Z777,Z777⟩,⟨(R u91 Z1586 91),(R Z7466 u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2645,Z3315⟩,⟨⟨(R u82 Z1026 82),(R Z5505 u56 56),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z7768 u34 34) u98 98),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,Z2805,Z3694⟩⟩,⟨⟨⟨(R u71 Z334 71),Z4088,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6566 u34 34) u98 98),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2325,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z656,(R Z4432 u36 36),Z656,Z656⟩,⟨Z1503,Z7334,Z1503,Z1503⟩,Z2451,Z3234⟩,⟨⟨Z812,(R (R Z4741 u8 8) u36 36),Z812,Z812⟩,⟨Z1629,Z7655,Z1629,Z1629⟩,Z2680,Z3443⟩,⟨⟨Z1095,(R (R Z5785 u36 36) u56 56),Z1095,Z1095⟩,⟨(R u37 Z1960 37),(R Z7804 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2845,Z3784⟩⟩,⟨⟨⟨(R u65 Z443 65),(R Z4175 u56 56),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1377 27),(R Z6618 u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2375,Z3105⟩,⟨⟨(R Z694 u10 10),Z4528,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1528,Z7367,Z1528,Z1528⟩,(R Z2537 u81 81),Z3270⟩,⟨⟨Z829,(R (R (R Z4864 u8 8) u36 36) u56 56),Z829,Z829⟩,⟨Z1655,Z7704,Z1655,Z1655⟩,(R u37 Z2703 37),Z3550⟩,⟨⟨Z1155,(R Z5998 u104 104),Z1155,Z1155⟩,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z2896,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3858,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u85 (R u71 Z1177 71) 85),(R (R Z6254 u34 34) u98 98),(R u85 (R u71 Z1177 71) 85),(R u85 (R u71 Z1177 71) 85)⟩,(R u121 Z2106 121),Z2907⟩,⟨⟨(R u74 Z492 74),Z4192,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u91 Z1382 91),(R Z6623 u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2380,(R u121 Z3136 121)⟩,⟨⟨(R u74 Z704 74),Z4544,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1536,(R Z7375 u104 104),Z1536,Z1536⟩,(R (R Z2565 u18 18) u34 34),Z3280⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),(R (R Z4885 u8 8) u56 56),(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R (R Z7733 u34 34) u98 98) u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u101 Z2734 101),Z3572⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3884,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z6494 u34 34) u98 98),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,(R u44 Z2224 44),(R u121 Z2942 121)⟩,⟨⟨(R u91 Z546 91),Z4284,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1402 27),(R (R Z6829 u34 34) u98 98),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2418,Z3181⟩,⟨⟨Z754,Z4612,Z754,Z754⟩,⟨Z1553,(R (R Z7452 u34 34) u98 98),Z1553,Z1553⟩,Z2618,Z3304⟩,⟨⟨Z1008,(R Z5377 u36 36),Z1008,Z1008⟩,⟨Z1817,(R (R Z7757 u34 34) u98 98),Z1817,Z1817⟩,Z2790,Z3642⟩⟩,⟨⟨⟨Z186,(R Z4028 u8 8),Z186,Z186⟩,⟨Z1242,(R (R Z6550 u34 34) u98 98),Z1242,Z1242⟩,(R u37 Z2285 37),(R u121 Z2976 121)⟩,⟨⟨(R u74 Z605 74),Z4360,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u85 Z1475 85),Z6855,(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R u44 Z2440 44),Z3203⟩,⟨⟨Z793,Z4692,Z793,Z793⟩,⟨(R u91 Z1597 91),(R (R Z7633 u34 34) u98 98),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2656,Z3351⟩,⟨⟨(R u82 Z1031 82),(R Z5689 u56 56),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u101 Z1894 101),Z7782,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R Z2828 u56 56),Z3743⟩⟩,⟨⟨⟨(R u71 (R Z350 u69 69) 71),Z4112,(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨Z1307,Z6595,Z1307,Z1307⟩,Z2345,Z3052⟩,⟨⟨(R Z670 u69 69),Z4464,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1510,(R (R Z7353 u34 34) u98 98),Z1510,Z1510⟩,Z2464,Z3247⟩,⟨⟨Z818,(R (R Z4764 u8 8) u56 56),Z818,Z818⟩,⟨Z1643,(R (R Z7691 u34 34) u98 98),Z1643,Z1643⟩,Z2686,Z3471⟩,⟨⟨(R u85 (R u82 Z1122 82) 85),(R Z5843 u56 56),(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,⟨(R u101 Z1995 101),(R Z7809 u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2854,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3862,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1184 71),Z6282,(R u71 Z1184 71),(R u71 Z1184 71)⟩,(R u74 Z2162 74),(R Z2911 u104 104)⟩,⟨⟨(R u74 Z501 74),Z4228,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1387 91),(R Z6627 u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2386,(R u121 Z3144 121)⟩,⟨⟨Z713,(R Z4560 u36 36),Z713,Z713⟩,⟨Z1540,(R Z7426 u104 104),Z1540,Z1540⟩,(R u82 Z2574 82),Z3292⟩,⟨⟨(R u82 (R Z935 u66 66) 82),(R Z4975 u56 56),(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7738 u34 34) u98 98),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u101 (R u85 Z2742 85) 101),Z3579⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3980 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1229,Z6512,Z1229,Z1229⟩,(R u44 Z2230 44),Z2946⟩,⟨⟨(R u91 Z555 91),(R Z4300 u56 56),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1422 91),(R (R (R Z6840 u34 34) u98 98) u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2428,Z3188⟩,⟨⟨Z760,(R Z4636 u56 56),Z760,Z760⟩,⟨(R u27 Z1560 27),Z7458,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2627,Z3308⟩,⟨⟨Z1014,(R Z5433 u36 36),Z1014,Z1014⟩,⟨(R (R Z1867 u98 98) u104 104),(R (R Z7761 u34 34) u98 98),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,Z2796,Z3661⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4040 u8 8),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1246,(R (R Z6556 u34 34) u98 98),Z1246,Z1246⟩,(R u101 Z2310 101),(R u121 Z2980 121)⟩,⟨⟨(R Z639 u5 5),(R Z4384 u36 36),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1483,(R Z6861 u104 104),Z1483,Z1483⟩,Z2444,Z3207⟩,⟨⟨(R Z801 u8 8),Z4708,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1617,(R (R Z7647 u34 34) u98 98),Z1617,Z1617⟩,(R (R Z2672 u36 36) u56 56),Z3372⟩,⟨⟨(R u85 Z1070 85),(R Z5748 u56 56),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1899 101),Z7786,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2833,Z3754⟩⟩,⟨⟨⟨(R u71 Z387 71),Z4140,(R u71 Z387 71),(R u71 Z387 71)⟩,⟨(R u74 Z1345 74),(R Z6607 u104 104),(R u74 Z1345 74),(R u74 Z1345 74)⟩,(R Z2354 u38 38),Z3091⟩,⟨⟨Z675,(R Z4500 u56 56),Z675,Z675⟩,⟨Z1515,(R (R Z7358 u34 34) u98 98),Z1515,Z1515⟩,(R (R Z2483 u104 104) u108 108),Z3260⟩,⟨⟨Z822,(R (R Z4809 u8 8) u56 56),Z822,Z822⟩,⟨Z1647,(R (R Z7695 u34 34) u98 98),Z1647,Z1647⟩,Z2690,Z3508⟩,⟨⟨(R u85 (R u82 Z1128 82) 85),Z5966,(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,⟨(R u101 (R u71 Z1999 71) 101),(R Z7815 u104 104),(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,Z2858,Z3816⟩⟩⟩,⟨⟨⟨⟨Z88,Z3874,Z88,Z88⟩,⟨(R u85 (R u71 Z1190 71) 85),(R (R Z6310 u34 34) u98 98),(R u85 (R u71 Z1190 71) 85),(R u85 (R u71 Z1190 71) 85)⟩,Z2181,(R u121 Z2931 121)⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4248,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u91 Z1393 91),(R (R Z6769 u34 34) u98 98),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2398,Z3160⟩,⟨⟨Z725,(R (R Z4576 u36 36) u56 56),Z725,Z725⟩,⟨Z1545,Z7441,Z1545,Z1545⟩,(R u82 Z2585 82),Z3296⟩,⟨⟨(R u91 Z967 91),(R Z5092 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1787 u36 36),(R (R (R Z7743 u34 34) u98 98) u104 104),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2758,Z3596⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z3996 u8 8),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1233,(R (R Z6536 u34 34) u98 98),Z1233,Z1233⟩,(R u44 Z2239 44),(R u57 Z2950 57)⟩,⟨⟨Z565,Z4320,Z565,Z565⟩,⟨(R u91 Z1426 91),(R (R Z6845 u34 34) u98 98),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2432,Z3195⟩,⟨⟨(R u71 Z768 71),(R Z4660 u56 56),(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R u27 Z1572 27),(R Z7463 u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2641,Z3312⟩,⟨⟨(R u82 Z1019 82),(R Z5454 u36 36),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u37 Z1879 37),(R (R Z7765 u34 34) u98 98),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2802,Z3689⟩⟩,⟨⟨⟨(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),Z4060,(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38)⟩,⟨Z1250,(R (R Z6562 u34 34) u98 98),Z1250,Z1250⟩,(R u101 Z2317 101),(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R Z644 u5 5),Z4416,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1500,(R Z7299 u104 104),Z1500,Z1500⟩,(R u44 Z2448 44),Z3219⟩,⟨⟨Z809,Z4724,Z809,Z809⟩,⟨Z1625,(R (R Z7651 u34 34) u98 98),Z1625,Z1625⟩,Z2677,Z3378⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),(R (R Z5779 u36 36) u56 56),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R (R (R Z1957 u70 70) u98 98) u104 104),Z7794,(R (R (R Z1957 u70 70) u98 98) u104 104),(R (R (R Z1957 u70 70) u98 98) u104 104)⟩,Z2839,Z3776⟩⟩,⟨⟨⟨(R u74 (R u65 Z434 65) 74),Z4160,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u82 Z1351 82),(R Z6611 u104 104),(R u82 Z1351 82),(R u82 Z1351 82)⟩,Z2371,(R Z3101 u108 108)⟩,⟨⟨(R u6 Z686 6),(R Z4516 u36 36),(R u6 Z686 6),(R u6 Z686 6)⟩,⟨Z1521,(R Z7362 u104 104),Z1521,Z1521⟩,(R u57 Z2490 57),Z3265⟩,⟨⟨Z826,(R (R Z4861 u8 8) u36 36),Z826,Z826⟩,⟨Z1651,Z7700,Z1651,Z1651⟩,Z2695,Z3515⟩,⟨⟨Z1136,(R (R Z5991 u34 34) u98 98),Z1136,Z1136⟩,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z2890,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3880,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1202,(R (R Z6454 u34 34) u98 98),Z1202,Z1202⟩,(R Z2219 u108 108),(R u121 Z2938 121)⟩,⟨⟨(R u27 Z524 27),Z4268,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u27 Z1398 27),(R (R Z6783 u34 34) u98 98),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2406,Z3174⟩,⟨⟨(R Z749 u7 7),Z4592,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨Z1549,(R (R Z7448 u34 34) u98 98),Z1549,Z1549⟩,Z2600,Z3300⟩,⟨⟨(R Z985 u81 81),(R Z5174 u56 56),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1799,(R (R (R Z7747 u34 34) u98 98) u104 104),Z1799,Z1799⟩,(R (R Z2777 u38 38) u56 56),Z3614⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4012 u8 8) u36 36),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1237,(R (R (R Z6540 u34 34) u98 98) u104 104),Z1237,Z1237⟩,(R u44 (R Z2248 u36 36) 44),(R u57 Z2955 57)⟩,⟨⟨(R u74 Z593 74),Z4348,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1430 91),Z6850,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u44 Z2436 44),Z3199⟩,⟨⟨Z778,Z4676,Z778,Z778⟩,⟨(R u91 Z1590 91),(R Z7467 u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2646,Z3316⟩,⟨⟨(R u82 Z1027 82),(R Z5546 u36 36),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u101 Z1889 101),(R Z7770 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2806,Z3696⟩⟩,⟨⟨⟨(R u71 Z336 71),Z4092,(R u71 Z336 71),(R u71 Z336 71)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6568 u34 34) u98 98),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2329,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R Z665 u69 69),Z4444,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1504,(R (R Z7343 u34 34) u98 98),Z1504,Z1504⟩,(R u44 Z2452 44),Z3239⟩,⟨⟨Z813,(R Z4753 u8 8),Z813,Z813⟩,⟨Z1631,(R Z7661 u104 104),Z1631,Z1631⟩,Z2681,Z3456⟩,⟨⟨(R u6 Z1109 6),Z5817,(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨(R u37 Z1961 37),(R Z7805 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2847,Z3786⟩⟩,⟨⟨⟨(R u74 Z486 74),(R Z4176 u56 56),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u91 Z1378 91),(R Z6619 u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2376,(R u57 Z3106 57)⟩,⟨⟨(R u74 Z698 74),Z4532,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1529,Z7368,Z1529,Z1529⟩,Z2541,Z3271⟩,⟨⟨(R u82 Z920 82),(R (R Z4865 u8 8) u36 36),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1656,(R Z7706 u104 104),Z1656,Z1656⟩,(R u37 Z2708 37),Z3551⟩,⟨⟨Z1157,(R Z6000 u104 104),Z1157,Z1157⟩,(R u57 Z2070 57),Z2898,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3859,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 Z1178 85),(R (R Z6256 u34 34) u98 98),(R u85 Z1178 85),(R u85 Z1178 85)⟩,(R u121 Z2109 121),(R Z2908 u104 104)⟩,⟨⟨(R u74 Z495 74),Z4212,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u91 Z1383 91),(R Z6624 u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2381,(R u121 Z3138 121)⟩,⟨⟨Z707,Z4548,Z707,Z707⟩,⟨Z1537,(R Z7376 u104 104),Z1537,Z1537⟩,(R (R Z2567 u18 18) u34 34),Z3283⟩,⟨⟨(R u82 (R (R Z932 u66 66) u81 81) 82),(R (R Z4894 u8 8) u56 56),(R u82 (R (R Z932 u66 66) u81 81) 82),(R u82 (R (R Z932 u66 66) u81 81) 82)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z7735 u34 34) u98 98),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u101 (R u85 Z2736 85) 101),Z3574⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3886,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z6495 u34 34) u98 98),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,(R u44 Z2226 44),(R u121 Z2943 121)⟩,⟨⟨(R u91 Z548 91),Z4288,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1403 27),Z6830,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2420,Z3183⟩,⟨⟨(R u71 Z755 71),Z4616,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨(R u27 Z1554 27),(R Z7453 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2621,Z3305⟩,⟨⟨(R Z1010 u18 18),Z5390,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z1854,(R (R Z7758 u34 34) u98 98),Z1854,Z1854⟩,Z2792,Z3645⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4032 u8 8),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1243,(R (R Z6551 u34 34) u98 98),Z1243,Z1243⟩,(R u37 Z2291 37),(R u121 Z2977 121)⟩,⟨⟨Z608,Z4364,Z608,Z608⟩,⟨Z1476,(R Z6857 u104 104),Z1476,Z1476⟩,(R u44 Z2441 44),Z3204⟩,⟨⟨Z796,(R Z4696 u56 56),Z796,Z796⟩,⟨(R u91 Z1598 91),(R (R Z7643 u34 34) u98 98),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2662,Z3352⟩,⟨⟨Z1033,(R Z5712 u36 36),Z1033,Z1033⟩,⟨(R u101 Z1895 101),Z7783,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R Z2829 u56 56),Z3746⟩⟩,⟨⟨⟨(R u71 (R Z352 u69 69) 71),Z4116,(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨(R Z1330 u10 10),Z6598,(R Z1330 u10 10),(R Z1330 u10 10)⟩,Z2348,(R u44 Z3069 44)⟩,⟨⟨Z671,Z4472,Z671,Z671⟩,⟨Z1511,(R (R (R Z7354 u34 34) u98 98) u104 104),Z1511,Z1511⟩,Z2465,Z3257⟩,⟨⟨Z819,(R (R Z4774 u8 8) u36 36),Z819,Z819⟩,⟨Z1644,(R (R Z7692 u34 34) u98 98),Z1644,Z1644⟩,Z2687,Z3472⟩,⟨⟨(R u85 Z1123 85),(R Z5847 u56 56),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 Z1996 101),(R Z7810 u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2855,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3864,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 (R u71 Z1186 71) 85),Z6286,(R u85 (R u71 Z1186 71) 85),(R u85 (R u71 Z1186 71) 85)⟩,(R (R Z2164 u98 98) u108 108),(R u57 Z2916 57)⟩,⟨⟨(R u74 Z504 74),Z4236,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1388 91),Z6666,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2388,(R u121 Z3150 121)⟩,⟨⟨(R u74 Z716 74),(R Z4564 u36 36),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1541,(R (R Z7434 u34 34) u98 98),Z1541,Z1541⟩,Z2578,Z3293⟩,⟨⟨(R u27 Z941 27),(R (R Z5017 u36 36) u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7739 u34 34) u98 98),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u101 (R u85 Z2745 85) 101),Z3589⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3988 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1230,(R (R Z6533 u34 34) u98 98),Z1230,Z1230⟩,(R u44 Z2233 44),(R u57 Z2947 57)⟩,⟨⟨(R u91 Z557 91),Z4304,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1423 91),(R (R Z6842 u34 34) u98 98),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2429,Z3192⟩,⟨⟨(R u71 Z761 71),Z4640,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u27 Z1564 27),Z7459,(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2630,Z3309⟩,⟨⟨(R Z1015 u18 18),Z5441,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R Z7762 u34 34) u98 98),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,Z2797,Z3663⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z4044 u8 8),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1247,(R (R Z6558 u34 34) u98 98),Z1247,Z1247⟩,(R u101 Z2311 101),(R u121 Z2981 121)⟩,⟨⟨(R Z640 u5 5),Z4404,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u85 Z1487 85),(R Z6862 u104 104),(R u85 Z1487 85),(R u85 Z1487 85)⟩,Z2445,Z3208⟩,⟨⟨(R Z803 u8 8),(R Z4712 u56 56),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1620,(R (R Z7648 u34 34) u98 98),Z1620,Z1620⟩,Z2674,Z3373⟩,⟨⟨(R u85 Z1072 85),(R Z5749 u56 56),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u101 Z1901 101),Z7788,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2834,Z3756⟩⟩,⟨⟨⟨(R (R Z405 u70 70) u104 104),Z4148,(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨(R u82 (R u74 Z1347 74) 82),(R Z6608 u104 104),(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,Z2367,Z3096⟩,⟨⟨(R u6 Z679 6),Z4504,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨Z1516,(R (R Z7359 u34 34) u98 98),Z1516,Z1516⟩,(R Z2485 u104 104),Z3262⟩,⟨⟨Z823,(R (R Z4816 u8 8) u36 36),Z823,Z823⟩,⟨Z1648,(R (R Z7696 u34 34) u98 98),Z1648,Z1648⟩,Z2691,Z3509⟩,⟨⟨(R u85 Z1130 85),Z5986,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 (R u71 Z2000 71) 101),(R Z7816 u104 104),(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,Z2886,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3875,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u71 Z1193 71),(R (R Z6311 u34 34) u98 98),(R u71 Z1193 71),(R u71 Z1193 71)⟩,Z2207,(R u121 Z2932 121)⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4252,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨Z1394,(R Z6771 u104 104),Z1394,Z1394⟩,Z2401,Z3169⟩,⟨⟨Z728,(R Z4580 u36 36),Z728,Z728⟩,⟨Z1546,(R (R Z7444 u34 34) u98 98),Z1546,Z1546⟩,(R Z2588 u98 98),Z3297⟩,⟨⟨(R u91 Z971 91),(R Z5144 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1788 u36 36),(R (R (R Z7744 u34 34) u98 98) u104 104),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2771,Z3602⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4000 u8 8),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1234,(R (R (R Z6537 u34 34) u98 98) u104 104),Z1234,Z1234⟩,(R u44 Z2242 44),(R u57 Z2951 57)⟩,⟨⟨(R u44 Z572 44),Z4324,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u91 Z1427 91),(R (R Z6846 u34 34) u98 98),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2433,Z3196⟩,⟨⟨(R u71 Z770 71),Z4664,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u91 Z1580 91),(R Z7464 u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2642,Z3313⟩,⟨⟨Z1022,Z5462,Z1022,Z1022⟩,⟨(R u37 Z1880 37),(R (R Z7766 u34 34) u98 98),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2803,Z3690⟩⟩,⟨⟨⟨(R (R u6 (R Z272 u5 5) 6) u38 38),Z4080,(R (R u6 (R Z272 u5 5) 6) u38 38),(R (R u6 (R Z272 u5 5) 6) u38 38)⟩,⟨Z1252,(R (R Z6563 u34 34) u98 98),Z1252,Z1252⟩,(R u101 Z2320 101),(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z645,Z4424,Z645,Z645⟩,⟨Z1501,Z7304,Z1501,Z1501⟩,Z2449,Z3225⟩,⟨⟨Z810,Z4728,Z810,Z810⟩,⟨Z1626,(R Z7652 u104 104),Z1626,Z1626⟩,Z2678,Z3380⟩,⟨⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),(R (R Z5783 u36 36) u56 56),(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨Z1958,Z7795,Z1958,Z1958⟩,Z2840,Z3780⟩⟩,⟨⟨⟨(R u74 (R u65 Z437 65) 74),Z4164,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u74 Z1352 74),(R Z6612 u104 104),(R u74 Z1352 74),(R u74 Z1352 74)⟩,Z2373,(R Z3102 u108 108)⟩,⟨⟨Z687,Z4520,Z687,Z687⟩,⟨Z1524,Z7364,Z1524,Z1524⟩,(R u121 Z2516 121),Z3267⟩,⟨⟨Z827,(R (R Z4862 u8 8) u36 36),Z827,Z827⟩,⟨Z1653,Z7702,Z1653,Z1653⟩,Z2699,Z3539⟩,⟨⟨(R u82 Z1139 82),(R (R Z5992 u34 34) u98 98),(R u82 Z1139 82),(R u82 Z1139 82)⟩,(R (R (R Z2035 u8 8) u38 38) u56 56),Z2892,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3881,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1203,(R (R Z6456 u34 34) u98 98),Z1203,Z1203⟩,(R Z2220 u108 108),(R u121 Z2939 121)⟩,⟨⟨(R u27 Z531 27),Z4272,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1399 27),Z6787,(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2407,Z3178⟩,⟨⟨Z751,Z4596,Z751,Z751⟩,⟨Z1550,(R (R Z7449 u34 34) u98 98),Z1550,Z1550⟩,Z2606,Z3301⟩,⟨⟨Z989,(R Z5189 u56 56),Z989,Z989⟩,⟨Z1813,(R (R Z7754 u34 34) u98 98),Z1813,Z1813⟩,(R Z2778 u38 38),Z3616⟩⟩,⟨⟨⟨Z175,(R Z4016 u8 8),Z175,Z175⟩,⟨Z1239,(R (R Z6546 u34 34) u98 98),Z1239,Z1239⟩,(R u44 (R Z2249 u36 36) 44),(R u121 Z2973 121)⟩,⟨⟨Z596,Z4352,Z596,Z596⟩,⟨Z1447,Z6851,Z1447,Z1447⟩,Z2437,Z3200⟩,⟨⟨Z780,(R Z4680 u56 56),Z780,Z780⟩,⟨(R u91 Z1591 91),Z7474,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2647,Z3326⟩,⟨⟨(R u82 Z1028 82),(R Z5568 u56 56),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u101 Z1890 101),(R Z7771 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2821,Z3727⟩⟩,⟨⟨⟨(R u71 (R Z347 u69 69) 71),Z4096,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6572 u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2339,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z666 u69 69),Z4452,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1505,Z7344,Z1505,Z1505⟩,(R u44 Z2453 44),Z3240⟩,⟨⟨Z815,(R Z4757 u8 8),Z815,Z815⟩,⟨Z1635,(R Z7662 u104 104),Z1635,Z1635⟩,Z2683,Z3463⟩,⟨⟨Z1110,Z5818,Z1110,Z1110⟩,⟨(R u37 Z1969 37),(R Z7806 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2850,Z3789⟩⟩,⟨⟨⟨(R u74 Z488 74),Z4180,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1379 91),(R Z6620 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2377,(R u57 Z3112 57)⟩,⟨⟨Z700,Z4536,Z700,Z700⟩,⟨Z1530,(R Z7371 u104 104),Z1530,Z1530⟩,Z2552,Z3274⟩,⟨⟨(R u82 Z922 82),(R (R Z4866 u8 8) u36 36),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1657,(R Z7707 u104 104),Z1657,Z1657⟩,(R Z2722 u21 21),Z3564⟩,⟨⟨(R (R Z1174 u7 7) u21 21),Z6006,(R (R Z1174 u7 7) u21 21),(R (R Z1174 u7 7) u21 21)⟩,(R u121 Z2093 121),Z2900,Z3833⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26088 ok26088)
