import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s34630 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375413) (lf 57349) (lf 57349)) (node (lf 12416589993) (lf 1008922877850550356) (lf 12416589993) (lf 12416589993)) (node (lf 869299194305118368) (lf 98415686975500) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15503777959) (lf 8781442900588476366880) (lf 15503777959) (lf 15503777959))) (node (node (lf 1237139) (lf 3293535) (lf 1237139) (lf 1237139)) (node (lf 35737416605737) (lf 1135012668878323776) (lf 35737416605737) (lf 35737416605737)) (node (lf 16040845519) (lf 107761535320076) (lf 16040845519) (lf 16040845519)) (node (lf 61030076833839) (lf 1062970465587003472) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 33537051025421) (lf 125357412974692) (lf 33537051025421) (lf 33537051025421)) (node (lf 1466519) (lf 9150395795362336374814) (lf 1466519) (lf 1466519)) (node (lf 16711852185) (lf 13154385988) (lf 16711852185) (lf 16711852185)) (lf 974935)) (node (node (lf 18144022470681) (lf 878307491996762156) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115557187757) (lf 1144050660901109880) (lf 106115557187757) (lf 106115557187757)) (node (lf 140202833862871) (lf 891789700623810572) (lf 140202833862871) (lf 140202833862871)) (lf 70927023841377))) (node (node (node (lf 2617368583) (lf 3506491) (lf 2617368583) (lf 2617368583)) (node (lf 1450157) (lf 131956428505155) (lf 1450157) (lf 1450157)) (node (lf 11953940559313576148996) (lf 87966299349024) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15369576617) (lf 8781641058972081029152) (lf 15369576617) (lf 15369576617))) (node (node (lf 2080579607) (lf 3244397) (lf 2080579607) (lf 2080579607)) (node (lf 132503030833297) (lf 1144050654458658936) (lf 132503030833297) (lf 132503030833297)) (node (lf 51132995625029) (lf 122055320911886) (lf 51132995625029) (lf 51132995625029)) (lf 9372026984762365821102)) (node (node (lf 121506572230797) (lf 954870333587488792) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953526453) (lf 9371846801737359360040) (lf 12953526453) (lf 12953526453)) (node (lf 6376087635) (lf 129757271130206) (lf 6376087635) (lf 6376087635)) (lf 8523833403)) (node (node (lf 123705863954589) (lf 1026927929101942830) (lf 123705863954589) (lf 123705863954589)) (node (lf 139100905971869) (lf 10737836064) (lf 139100905971869) (lf 139100905971869)) (node (lf 70925010329681) (lf 693632416530776078) (lf 70925010329681) (lf 70925010329681)) (lf 3514795))) (node (node (node (lf 9887652997285959254020) (lf 3293509) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12684992653) (lf 139654084452478) (lf 12684992653) (lf 12684992653)) (node (lf 8486430125394151096454) (lf 1112519961656279088) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726115) (lf 1071953475720052784) (lf 15906726115) (lf 15906726115))) (node (node (lf 1261038684137005078) (lf 3408249) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1482931) (lf 8265006119719660945432) (lf 1482931) (lf 1482931)) (node (lf 16443416773) (lf 103364830920736) (lf 16443416773) (lf 16443416773)) (lf 2056437)) (node (node (lf 34636831121435) (lf 1026927927893983260) (lf 34636831121435) (lf 34636831121435)) (node (lf 12685107355) (lf 9371846808334429126708) (lf 12685107355) (lf 12685107355)) (node (lf 68725987057749) (lf 7231817308207136849932) (lf 68725987057749) (lf 68725987057749)) (lf 70926889361469)) (node (node (lf 123708011454609) (lf 878307492936286266) (lf 123708011454609) (lf 123708011454609)) (node (lf 8523341871) (lf 13289021510) (lf 8523341871) (lf 8523341871)) (node (lf 1876069) (lf 1062927585975828494) (lf 1876069) (lf 1876069)) (lf 3375385))) (node (node (node (lf 783713206245908614) (lf 3490133) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 16040468655) (lf 1008893187614048286) (lf 16040468655) (lf 16040468655)) (node (lf 1794255) (lf 135802974634054) (lf 1794255) (lf 1794255)) (node (lf 1639378441399468076) (lf 1062957271447371844) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 85232590957988797898440714) (lf 3539327) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 2007221) (lf 8264952078723155656732) (lf 2007221) (lf 2007221)) (node (lf 122609976533143) (lf 130853695766576) (lf 122609976533143) (lf 122609976533143)) (lf 7852564533)) (node (node (lf 122606352326799) (lf 1144021518340046878) (lf 122606352326799) (lf 122606352326799)) (node (lf 35738221977645) (lf 9371900862525073948744) (lf 35738221977645) (lf 35738221977645)) (node (lf 9298167940976811278492) (lf 8117360102938608271372) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 1139548160517701820)) (node (node (lf 1368103) (lf 1035935129564659776) (lf 1368103) (lf 1368103)) (node (lf 70922862567473) (lf 15973376110) (lf 70922862567473) (lf 70922862567473)) (node (lf 2007269) (lf 8707745992987516633114) (lf 2007269) (lf 2007269)) (lf 3178785)))) (node (node (node (node (lf 90119) (lf 3506485) (lf 90119) (lf 90119)) (node (lf 12550791341) (lf 1117009268907638868) (lf 12550791341) (lf 12550791341)) (node (lf 565315) (lf 792718200235491354) (lf 565315) (lf 565315)) (node (lf 16711999717) (lf 882793493264105504) (lf 16711999717) (lf 16711999717))) (node (node (lf 14161240211) (lf 3514795) (lf 14161240211) (lf 14161240211)) (node (lf 1369129474381414440) (lf 1144024266179592264) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 184724396580936) (lf 122055186694156) (lf 184724396580936) (lf 184724396580936)) (node (lf 1648378493627318318) (lf 1071978764487606352) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 51129505521677) (lf 16107724944) (lf 51129505521677) (lf 51129505521677)) (node (lf 9076653869361316282518) (lf 9297996769550045495326) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16711753881) (lf 129755660517446) (lf 16711753881) (lf 16711753881)) (lf 2023639)) (node (node (lf 53328528793625) (lf 1008913530458210348) (lf 53328528793625) (lf 53328528793625)) (node (lf 103916399665309) (lf 9395658764) (lf 103916399665309) (lf 103916399665309)) (node (lf 140202699579551) (lf 1071933684510752780) (lf 140202699579551) (lf 140202699579551)) (lf 70927023611969))) (node (node (node (lf 11208351879) (lf 3309885) (lf 11208351879) (lf 11208351879)) (node (lf 1548461) (lf 1144037463741677664) (lf 1548461) (lf 1548461)) (node (lf 1026932878649893058) (lf 1112511164489383968) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16711753897) (lf 7231970450385677025328) (lf 16711753897) (lf 16711753897))) (node (node (lf 10268893331) (lf 3162479) (lf 10268893331) (lf 10268893331)) (node (lf 132504104607889) (lf 8264843990133075312664) (lf 132504104607889) (lf 132504104607889)) (node (lf 1531287651155091538) (lf 87971265249306) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 132507192107185)) (node (node (lf 14832378013) (lf 1116999920173121560) (lf 14832378013) (lf 14832378013)) (node (lf 12953526425) (lf 1080987067414741036) (lf 12953526425) (lf 12953526425)) (node (lf 14967087323) (lf 15838740588) (lf 14967087323) (lf 14967087323)) (lf 16980598971)) (node (node (lf 106113677910161) (lf 1135014320159031342) (lf 106113677910161) (lf 106113677910161)) (node (lf 9298023808194401632412) (lf 12013928496) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 53332555735073) (lf 720654014295048206) (lf 53332555735073) (lf 53332555735073)) (lf 3424519))) (node (node (node (lf 112160656195725) (lf 3162443) (lf 112160656195725) (lf 112160656195725)) (node (lf 1433647) (lf 711654512695427100) (lf 1433647) (lf 1433647)) (node (lf 44535120453701) (lf 990895278289027123) (lf 44535120453701) (lf 44535120453701)) (node (lf 16846282987) (lf 7305793462074738245692) (lf 16846282987) (lf 16846282987))) (node (node (lf 10805780631) (lf 3506553) (lf 10805780631) (lf 10805780631)) (node (lf 1387141674337476658) (lf 9150620972045170425880) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 14832804037) (lf 120957017227296) (lf 14832804037) (lf 14832804037)) (lf 2056403)) (node (node (lf 52229017165839) (lf 1135014318951071772) (lf 52229017165839) (lf 52229017165839)) (node (lf 9224227824150620029082) (lf 9298276004821570879540) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839492374438441861204) (lf 8781343810401557757964) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 114852675792889672658288700)) (node (node (lf 8265006124671624773776) (lf 1008913531397734458) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12953575583) (lf 1466448) (lf 12953575583) (lf 12953575583)) (node (lf 1603345246266892386) (lf 8117288053041151606810) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3490073))) (node (node (node (lf 927837191354310790) (lf 3424599) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 11745419407) (lf 1144001176435408926) (lf 11745419407) (lf 11745419407)) (node (lf 1925339) (lf 122057803939920) (lf 1925339) (lf 1925339)) (node (lf 139104396091621) (lf 8707854102468317904964) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 120409073885339) (lf 107212853870620) (lf 120409073885339) (lf 120409073885339)) (node (lf 516147) (lf 9150422815860589019164) (lf 516147) (lf 516147)) (node (lf 16711868629) (lf 12617121852) (lf 16711868629) (lf 16711868629)) (lf 16712114389)) (node (node (lf 105014032031887) (lf 900827139132686376) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723839311917) (lf 9371972920119112007752) (lf 68723839311917) (lf 68723839311917)) (node (lf 69825498701915) (lf 7305757406889440149516) (lf 69825498701915) (lf 69825498701915)) (lf 70927023726655)) (node (node (lf 11745435815) (lf 1135014321366990912) (lf 11745435815) (lf 11745435815)) (node (lf 70922862469153) (lf 2023552) (lf 70922862469153) (lf 70922862469153)) (node (lf 15906676933) (lf 999883785980477466) (lf 15906676933) (lf 15906676933)) (lf 3375401)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128655344124076) (lf 1026938375871692886) (lf 128655344124076) (lf 128655344124076)) (node (lf 1614019) (lf 135800021450778) (lf 1614019) (lf 1614019)) (node (lf 16175128745) (lf 891800692518862880) (lf 16175128745) (lf 16175128745))) (node (node (lf 14295670937) (lf 3539301) (lf 14295670937) (lf 14295670937)) (node (lf 97318524493969) (lf 1026943870007279712) (lf 97318524493969) (lf 97318524493969)) (node (lf 184724396580936) (lf 84671925010446) (lf 184724396580936) (lf 184724396580936)) (node (lf 140203907735783) (lf 999920072146010204) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10805813403) (lf 139651064135806) (lf 10805813403) (lf 10805813403)) (node (lf 3825639449) (lf 1080987066475216926) (lf 3825639449) (lf 3825639449)) (node (lf 1117010369560772760) (lf 14898937936) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 1693423836756623416)) (node (node (lf 53330676293661) (lf 1116999921515298860) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115557138605) (lf 9529876494) (lf 106115557138605) (lf 106115557138605)) (node (lf 9371954918371161194654) (lf 8781641047976964751372) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 70926620958785))) (node (node (node (lf 891803995751956615) (lf 3408193) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 15906349229) (lf 1135032463510175844) (lf 15906349229) (lf 15906349229)) (node (lf 56630687899719) (lf 846773490995847216) (lf 56630687899719) (lf 56630687899719)) (node (lf 1117024664419893416) (lf 8117450194722365145136) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 14429642899) (lf 3309935) (lf 14429642899) (lf 14429642899)) (node (lf 8855301943827497320592) (lf 9297870665461944008728) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14295916741) (lf 108861986488346) (lf 14295916741) (lf 14295916741)) (lf 1007733)) (node (node (lf 12684861581) (lf 878294296783290396) (lf 12684861581) (lf 12684861581)) (node (lf 9150449853405299277976) (lf 9150422825756193669166) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14967070931) (lf 6936615359831718608908) (lf 14967070931) (lf 14967070931)) (lf 16846119099)) (node (node (lf 106113677893785) (lf 954870335466537012) (lf 106113677893785) (lf 106113677893785)) (node (lf 4362592315) (lf 12617932860) (lf 4362592315) (lf 4362592315)) (node (lf 15101321437) (lf 8117450176030667472910) (lf 15101321437) (lf 15101321437)) (lf 3260685))) (node (node (node (lf 1171471) (lf 3178833) (lf 1171471) (lf 1171471)) (node (lf 61026184060943) (lf 1134992877669023772) (lf 61026184060943) (lf 61026184060943)) (node (lf 1646789) (lf 1112519962461585468) (lf 1646789) (lf 1646789)) (node (lf 1941613) (lf 8781541995173441486908) (lf 1941613) (lf 1941613))) (node (node (lf 1515673) (lf 3391869) (lf 1515673) (lf 1515673)) (node (lf 1387172460931489842) (lf 9150296715071022415900) (lf 1387172460931489842) (lf 1387172460931489842)) (node (lf 12618104422856248672278) (lf 10738466848) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8389599349)) (node (node (lf 86441664369572064459407374) (lf 954870333990141982) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738222026781) (lf 9150593969139103825978) (lf 35738222026781) (lf 35738222026781)) (node (lf 12839492374438441811996) (lf 720652911562194956) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 139105067049149)) (node (node (lf 15369347241) (lf 1116999922454822970) (lf 15369347241) (lf 15369347241)) (node (lf 17114325179) (lf 14765416540) (lf 17114325179) (lf 17114325179)) (node (lf 1876195) (lf 7231970438291049119770) (lf 1876195) (lf 1876195)) (lf 3277083))) (node (node (node (lf 97317584773261) (lf 3178845) (lf 97317584773261) (lf 97317584773261)) (node (lf 16040452239) (lf 1008900884195442732) (lf 16040452239) (lf 16040452239)) (node (lf 13758931085) (lf 135805658841168) (lf 13758931085) (lf 13758931085)) (node (lf 139104127590573) (lf 1062957272789778500) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 981871590655615122) (lf 107214061830190) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 93696104730989123072213014) (lf 1080987066340999196) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15101255833) (lf 130854501072956) (lf 15101255833) (lf 15101255833)) (lf 16980549813)) (node (node (lf 122608365592719) (lf 1026927928699289640) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723570745373) (lf 1080987070099095636) (lf 68723570745373) (lf 68723570745373)) (node (lf 52232909938719) (lf 882782498147827724) (lf 52232909938719) (lf 52232909938719)) (lf 140204578824415)) (node (node (lf 1035923583082487942) (lf 1008916280780783688) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 106115691421857) (lf 806232303625043980) (lf 106115691421857) (lf 106115691421857)) (node (lf 13208400242012121219142) (lf 8191345245313766752282) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3522857)))) (node (node (node (node (lf 13020315782) (lf 3359035) (lf 13020315782) (lf 13020315782)) (node (lf 33538393350157) (lf 1144031966183538774) (lf 33538393350157) (lf 33538393350157)) (node (lf 1613893) (lf 846764694902824992) (lf 1613893) (lf 1613893)) (node (lf 16175112393) (lf 1062937480238071840) (lf 16175112393) (lf 16175112393))) (node (node (lf 116560313385106) (lf 3457383) (lf 116560313385106) (lf 116560313385106)) (node (lf 132503030849681) (lf 1144037460319125600) (lf 132503030849681) (lf 132503030849681)) (node (lf 14430134419) (lf 107761669537806) (lf 14430134419) (lf 14430134419)) (lf 140203773452463)) (node (node (lf 10537361549) (lf 878297595049787416) (lf 10537361549) (lf 10537361549)) (node (lf 8120705081) (lf 1144046257351671838) (lf 8120705081) (lf 8120705081)) (node (lf 6376104027) (lf 122060555403356) (lf 6376104027) (lf 6376104027)) (lf 8523849851)) (node (node (lf 10625756967207516225564) (lf 878307492130979886) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139101174472877) (lf 10335182874) (lf 139101174472877) (lf 139101174472877)) (node (lf 1843297) (lf 1071933685718958092) (lf 1843297) (lf 1843297)) (lf 3162371))) (node (node (node (lf 1155085) (lf 3178821) (lf 1155085) (lf 1155085)) (node (lf 15906250925) (lf 1135033563021803622) (lf 15906250925) (lf 15906250925)) (node (lf 12027736550504384708614) (lf 96762392371248) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8255283307) (lf 8781541988576371720240) (lf 8255283307) (lf 8255283307))) (node (node (lf 7895918115861830975622) (lf 3473779) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 434227) (lf 8264979098121896673304) (lf 434227) (lf 434227)) (node (lf 14295916741) (lf 129752707727386) (lf 14295916741) (lf 14295916741)) (lf 1007735)) (node (node (lf 8117414157133615939724) (lf 900827138327379996) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11585104751532957909018) (lf 8486340042399976734772) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16846119067) (lf 8781289767206029213708) (lf 16846119067) (lf 16846119067)) (lf 68727732019293)) (node (node (lf 123708011454621) (lf 131954483036212) (lf 123708011454621) (lf 123708011454621)) (node (lf 4228341807) (lf 13154803780) (lf 4228341807) (lf 4228341807)) (node (lf 123709958095008) (lf 891790800135438350) (lf 123709958095008) (lf 123709958095008)) (lf 3211535))) (node (node (node (lf 9961448981879698046982) (lf 3293521) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 91277957943850287122137102) (lf 864777999537930270) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1679555) (lf 1112511166905303108) (lf 1679555) (lf 1679555)) (node (lf 1639378441399517284) (lf 8707755023276515573828) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 50029859676187) (lf 3539325) (lf 50029859676187) (lf 50029859676187)) (node (lf 16443187381) (lf 9150341751067296202780) (lf 16443187381) (lf 16443187381)) (node (lf 14430134471) (lf 11811815472) (lf 14430134471) (lf 14430134471)) (lf 8389566565)) (node (node (lf 122606352326811) (lf 1035935127282958366) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723570860085) (lf 9371954901322555981888) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103053717661) (lf 720652914783420428) (lf 139103053717661) (lf 139103053717661)) (lf 139104127525053)) (node (node (lf 15302230184) (lf 954870336271843392) (lf 15302230184) (lf 15302230184)) (node (lf 1581121) (lf 15838576691) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 7305793443383040573466) (lf 16443613413) (lf 16443613413)) (lf 3359007))) (node (node (node (lf 96767761850510) (lf 3342685) (lf 96767761850510) (lf 96767761850510)) (node (lf 1450033) (lf 131953073455150) (lf 1450033) (lf 1450033)) (node (lf 1062970472097415308) (lf 84671790792716) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9298240007368015970476) (lf 8191345269503022563398) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1286173) (lf 109964250185800) (lf 1286173) (lf 1286173)) (node (lf 1515671) (lf 1144046257217454108) (lf 1515671) (lf 1515671)) (node (lf 16711950549) (lf 120959433146436) (lf 16711950549) (lf 16711950549)) (lf 9298276040562678857908)) (node (node (lf 8191210140627843104910) (lf 1116999921246863400) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 95509714830349899919622172) (lf 1117024664016584800) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 12913153249393756520478) (lf 8781532961585907662860) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 1148555360443547838)) (node (node (lf 1333096279248805926) (lf 1117002671837872200) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 106115557105825) (lf 999897532962947084) (lf 106115557105825) (lf 106115557105825)) (node (lf 16040911075) (lf 8781713113267584204826) (lf 16040911075) (lf 16040911075)) (lf 3522863))))) (node (node (node (node (node (lf 90117) (lf 3391797) (lf 90117) (lf 90117)) (node (lf 1450153) (lf 1026937276360065108) (lf 1450153) (lf 1450153)) (node (lf 869299194305052832) (lf 1062947927880466446) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 131407143297191) (lf 7231970441589584003104) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1269907) (lf 3318163) (lf 1269907) (lf 1269907)) (node (lf 1369121227842879528) (lf 1144019868133081152) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14966972559) (lf 108861046964236) (lf 14966972559) (lf 14966972559)) (node (lf 69826438324271) (lf 1071977664975962192) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 51129237069837) (lf 126456924602470) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564839) (lf 9297969747952281223198) (lf 1564839) (lf 1564839)) (node (lf 16711950537) (lf 13288210502) (lf 16711950537) (lf 16711950537)) (lf 2040055)) (node (node (lf 35736342749213) (lf 900827139401121836) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557187741) (lf 1144052859924365436) (lf 106115557187741) (lf 106115557187741)) (node (lf 123710025162911) (lf 990868890010124300) (lf 123710025162911) (lf 123710025162911)) (lf 70927023841345))) (node (node (node (lf 4764852231) (lf 3522875) (lf 4764852231) (lf 4764852231)) (node (lf 12685025453) (lf 131956429316192) (lf 12685025453) (lf 12685025453)) (node (lf 11953940565910645915652) (lf 98417028759584) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16712081609) (lf 990879887542419488) (lf 16712081609) (lf 16712081609))) (node (node (lf 5838675991) (lf 3260781) (lf 5838675991) (lf 5838675991)) (node (lf 106114751733905) (lf 6641530511643681980440) (lf 106114751733905) (lf 106114751733905)) (node (lf 64327672045637) (lf 129751902421006) (lf 64327672045637) (lf 64327672045637)) (lf 9372026984762097385646)) (node (node (lf 121508719730843) (lf 1008913529116033048) (lf 121508719730843) (lf 121508719730843)) (node (lf 12416622761) (lf 1080969475228434476) (lf 12416622761) (lf 12416622761)) (node (lf 6376087579) (lf 130856782774366) (lf 6376087579) (lf 6376087579)) (lf 17114833147)) (node (node (lf 88521357598865) (lf 1035935128356700206) (lf 88521357598865) (lf 88521357598865)) (node (lf 139100905906333) (lf 12013797408) (lf 139100905906333) (lf 139100905906333)) (node (lf 53332689952801) (lf 6936696425724523053070) (lf 53332689952801) (lf 53332689952801)) (lf 3547567))) (node (node (node (lf 95118293082253) (lf 3342661) (lf 95118293082253) (lf 95118293082253)) (node (lf 15906349229) (lf 1135043458626453624) (lf 15906349229) (lf 15906349229)) (node (lf 8486466154191170060422) (lf 882808893070671932) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846266603) (lf 8191345257408394657840) (lf 16846266603) (lf 16846266603))) (node (node (lf 153935386189846) (lf 3424633) (lf 153935386189846) (lf 153935386189846)) (node (lf 1532083) (lf 9371846792941266337816) (lf 1532083) (lf 1532083)) (node (lf 1745093) (lf 107762877497376) (lf 1745093) (lf 1745093)) (lf 2007251)) (node (node (lf 52229017165851) (lf 1035935127148740636) (lf 52229017165851) (lf 52229017165851)) (node (lf 16845873339) (lf 1080987067951611956) (lf 16845873339) (lf 16845873339)) (node (lf 53332555767837) (lf 693631313797922828) (lf 53332555767837) (lf 53332555767837)) (lf 68727329366109)) (node (node (lf 7084274890716363292816) (lf 900827140340645946) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 8523341855) (lf 13288529990) (lf 8523341855) (lf 8523341855)) (node (lf 59930162520133) (lf 6936696432321592819738) (lf 59930162520133) (lf 59930162520133)) (lf 3408153))) (node (node (node (lf 927828394321764486) (lf 3539285) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 105015240155279) (lf 1026907586123563038) (lf 105015240155279) (lf 105015240155279)) (node (lf 1925327) (lf 120952453726259) (lf 1925327) (lf 1925327)) (node (lf 139104396091627) (lf 1071964470836330564) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 85232590957989897410068490) (lf 3211649) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 466995) (lf 8412526031313100505116) (lf 466995) (lf 466995)) (node (lf 9076798001593970114710) (lf 11812208688) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 7852433461)) (node (node (lf 122608365609119) (lf 878300894658461736) (lf 122608365609119) (lf 122608365609119)) (node (lf 35738221977629) (lf 9371909869724328706120) (lf 35738221977629) (lf 35738221977629)) (node (lf 9298154428528259072156) (lf 8707655913298387664908) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 1139544861982818492)) (node (node (lf 3154452519) (lf 131954280783936) (lf 3154452519) (lf 3154452519)) (node (lf 70922862567457) (lf 16577839214) (lf 70922862567457) (lf 70922862567457)) (node (lf 1876165) (lf 8781532969282489057306) (lf 1876165) (lf 1876165)) (lf 3211553)))) (node (node (node (node (lf 155655) (lf 3522869) (lf 155655) (lf 155655)) (node (lf 15772115117) (lf 1135023667417153620) (lf 15772115117) (lf 15772115117)) (node (lf 581699) (lf 846761396367941658) (lf 581699) (lf 581699)) (node (lf 15504023721) (lf 8191237162221244547104) (lf 15504023721) (lf 15504023721))) (node (node (lf 12147990675) (lf 3375461) (lf 12147990675) (lf 12147990675)) (node (lf 106114751783085) (lf 1008923973939626070) (lf 106114751783085) (lf 106114751783085)) (node (lf 184724396580936) (lf 129751768203276) (lf 184724396580936) (lf 184724396580936)) (node (lf 1648386740300103726) (lf 122054381387856) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 51131384602653) (lf 136352529252472) (lf 51131384602653) (lf 51131384602653)) (node (lf 1515577) (lf 8265006123018195828766) (lf 1515577) (lf 1515577)) (node (lf 1117015867253227720) (lf 130855172161606) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 2039929)) (node (node (lf 53330676293663) (lf 1026927928967725100) (lf 53330676293663) (lf 53330676293663)) (node (lf 139100906021045) (lf 12013633548) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202699514015) (lf 76974404534284) (lf 140202699514015) (lf 140202699514015)) (lf 70926889590881))) (node (node (node (lf 13355835527) (lf 3326269) (lf 13355835527) (lf 13355835527)) (node (lf 1417357) (lf 1035953271707844708) (lf 1417357) (lf 1417357)) (node (lf 1026937276696404162) (lf 1062947929088426016) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1117024664420122824) (lf 8707709976285125509168) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 10671562903) (lf 3211631) (lf 10671562903) (lf 10671562903)) (node (lf 7084346957107568115856) (lf 9150287705672744402968) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1531287650685304900) (lf 96767358402586) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 16175194289)) (node (node (lf 103914654638221) (lf 1135014318682636312) (lf 103914654638221) (lf 103914654638221)) (node (lf 16711688377) (lf 1135039059036438572) (lf 16711688377) (lf 16711688377)) (node (lf 14832853203) (lf 15972958318) (lf 14832853203) (lf 14832853203)) (lf 17114816747)) (node (node (lf 123705863954577) (lf 1144021519413788718) (lf 123705863954577) (lf 123705863954577)) (node (lf 9298010295745849426076) (lf 11812134960) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 70925010313249) (lf 7231916388498450808846) (lf 70925010313249) (lf 70925010313249)) (lf 3178765))) (node (node (node (lf 112161729937549) (lf 3195211) (lf 112161729937549) (lf 112161729937549)) (node (lf 26941189316623) (lf 774704907478728732) (lf 26941189316623) (lf 26941189316623)) (node (lf 13490512069) (lf 990895284127760444) (lf 13490512069) (lf 13490512069)) (node (lf 1958123) (lf 8117450201319434911804) (lf 1958123) (lf 1958123))) (node (node (lf 1253527) (lf 3539321) (lf 1253527) (lf 1253527)) (node (lf 11363716799950966136882) (lf 6641539521041959993372) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16443482325) (lf 122056528871456) (lf 16443482325) (lf 16443482325)) (lf 2056371)) (node (node (lf 52228882915343) (lf 1144021518205829148) (lf 52228882915343) (lf 52228882915343)) (node (lf 1548349) (lf 1080969476167958586) (lf 1548349) (lf 1548349)) (node (lf 12839366271999406669852) (lf 6493974566855176880140) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 114852565098911132447113276)) (node (node (lf 8265006124671624741008) (lf 1026927929907249210) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 17114341567) (lf 974928) (lf 17114341567) (lf 17114341567)) (node (lf 1603345245797105732) (lf 7231916395095520575514) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3522841))) (node (node (node (lf 88520417992845) (lf 3473751) (lf 88520417992845) (lf 88520417992845)) (node (lf 16040452263) (lf 1008898685172187176) (lf 16040452263) (lf 16040452263)) (node (lf 1053962173398220994) (lf 135804584968272) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 132507057823917) (lf 990899678751719492) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 102815008776339) (lf 107212988088350) (lf 102815008776339) (lf 102815008776339)) (node (lf 417831) (lf 8265006121918684200988) (lf 417831) (lf 417831)) (node (lf 14430150809) (lf 120958896275516) (lf 14430150809) (lf 14430150809)) (lf 16712114357)) (node (node (lf 122606218076303) (lf 954870334661230632) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723839311901) (lf 9371981927318366765128) (lf 68723839311901) (lf 68723839311901)) (node (lf 69825498701911) (lf 8117414146134136815628) (lf 69825498701911) (lf 69825498701911)) (lf 70927023595583)) (node (node (lf 15503532199) (lf 1144021520621748288) (lf 15503532199) (lf 15503532199)) (node (lf 96716463925156082222497824) (lf 806222408020246540) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16443547845) (lf 1062934181703188506) (lf 16443547845) (lf 16443547845)) (lf 3408169)))) (node (node (node (node (lf 1204359) (lf 3473719) (lf 1204359) (lf 1204359)) (node (lf 15704998060) (lf 131955758227542) (lf 15704998060) (lf 15704998060)) (node (lf 1630403) (lf 990876586591281178) (lf 1630403) (lf 1630403)) (node (lf 16711999689) (lf 891800695740088352) (lf 16711999689) (lf 16711999689))) (node (node (lf 14295670941) (lf 3359079) (lf 14295670941) (lf 14295670941)) (node (lf 132503030849705) (lf 1035951069262037088) (lf 132503030849705) (lf 132503030849705)) (node (lf 5839167571) (lf 87970459942926) (lf 5839167571) (lf 5839167571)) (node (lf 132507192058031) (lf 8781713149551467921500) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 88521223397517) (lf 878287699444989976) (lf 88521223397517) (lf 88521223397517)) (node (lf 8120639541) (lf 9150593953745941037086) (lf 8120639541) (lf 8120639541)) (node (lf 1117015867253129368) (lf 15838576720) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 2040053)) (node (node (lf 53330676293657) (lf 1135014320024813612) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557138589) (lf 12013649934) (lf 106115557138589) (lf 106115557138589)) (node (lf 9371954918371161129118) (lf 999876091680899084) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 14167680482238421467232))) (node (node (node (lf 106507) (lf 3440961) (lf 106507) (lf 106507)) (node (lf 15906218125) (lf 1144039662764933220) (lf 15906218125) (lf 15906218125)) (node (lf 12027736550504451858498) (lf 882803945067020336) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1117024664285675688) (lf 8191237171017337569328) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 10671546503) (lf 3342703) (lf 10671546503) (lf 10671546503)) (node (lf 8855301943827497287824) (lf 6862999526919656341528) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1745107) (lf 10335420442) (lf 1745107) (lf 1745107)) (lf 958563)) (node (node (lf 14832345229) (lf 878300893853155356) (lf 14832345229) (lf 14832345229)) (node (lf 1531963) (lf 9371846805035894243374) (lf 1531963) (lf 1531963)) (node (lf 16846151899) (lf 639588118269378572) (lf 16846151899) (lf 16846151899)) (lf 9372081034554964132026)) (node (node (lf 123705863938201) (lf 1008913530995081268) (lf 123705863938201) (lf 123705863938201)) (node (lf 4362592303) (lf 12617441340) (lf 4362592303) (lf 4362592303)) (node (lf 123710025212065) (lf 8707745986390446866446) (lf 123710025212065) (lf 123710025212065)) (lf 3293453))) (node (node (node (lf 1215988393071165446) (lf 3211601) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 61027123585039) (lf 1144000076923781148) (lf 61027123585039) (lf 61027123585039)) (node (lf 876635) (lf 891820490371940420) (lf 876635) (lf 876635)) (node (lf 68726792478821) (lf 8707854098070271393852) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 12416458905) (lf 3416479) (lf 12416458905) (lf 12416458905)) (node (lf 12685090997) (lf 9297870667660967264284) (lf 12685090997) (lf 12685090997)) (node (lf 12618104419007622332438) (lf 103365904662576) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 8121131109)) (node (node (lf 88521357615255) (lf 963877533244899358) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723839311931) (lf 9150620990736868098106) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103322218709) (lf 8117288045344570212364) (lf 139103322218709) (lf 139103322218709)) (lf 139104664527069)) (node (node (lf 15369412777) (lf 1135014320964337722) (lf 15369412777) (lf 15369412777)) (node (lf 12819226783) (lf 16577691740) (lf 12819226783) (lf 12819226783)) (node (lf 130307497681093) (lf 8117414153830718210074) (lf 130307497681093) (lf 130307497681093)) (lf 3326235))) (node (node (node (lf 87970662170764) (lf 3195229) (lf 87970662170764) (lf 87970662170764)) (node (lf 131403384938639) (lf 131952939237420) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906611405) (lf 12013535312) (lf 15906611405) (lf 15906611405)) (node (lf 9298240007368016167116) (lf 990900775847329862) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 981886983952629915) (lf 107214464483380) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1515699) (lf 9371954881531346681884) (lf 1515699) (lf 1515699)) (node (lf 16711868617) (lf 12617515068) (lf 16711868617) (lf 16711868617)) (lf 16443547861)) (node (node (lf 7010483411371519295630) (lf 1035935127954047016) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 95507501207548606221221916) (lf 1080987070233313366) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 69825364451359) (lf 8117450174931155845132) (lf 69825364451359) (lf 69825364451359)) (lf 140203773386943)) (node (node (lf 1384489) (lf 1026930679290298440) (lf 1384489) (lf 1384489)) (node (lf 106115691323553) (lf 1112477078286237708) (lf 106115691323553) (lf 106115691323553)) (node (lf 13208400242012121219110) (lf 8707854079378573721626) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3408175)))) (node (node (node (node (lf 4630618117) (lf 3391803) (lf 4630618117) (lf 4630618117)) (node (lf 59927477755949) (lf 1026943873429831776) (lf 59927477755949) (lf 59927477755949)) (node (lf 55531042054213) (lf 846775146974248992) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175112361) (lf 1071944679627030560) (lf 16175112361) (lf 16175112361))) (node (node (lf 116560313417874) (lf 3539303) (lf 116560313417874) (lf 116560313417874)) (node (lf 106114751766697) (lf 136355549151352) (lf 106114751766697) (lf 106114751766697)) (node (lf 14698569875) (lf 108861181181966) (lf 14698569875) (lf 14698569875)) (lf 9372026984762366017742)) (node (node (lf 12684861595) (lf 878300893584719896) (lf 12684861595) (lf 12684861595)) (node (lf 3825541145) (lf 9298275992726942973982) (lf 3825541145) (lf 3825541145)) (node (lf 6241869907) (lf 129757136912476) (lf 6241869907) (lf 6241869907)) (lf 8389615707)) (node (node (lf 10625756967207516209176) (lf 900827139535339566) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139101174472861) (lf 12013748250) (lf 139101174472861) (lf 139101174472861)) (node (lf 53332690051153) (lf 6936669404126758780942) (lf 53332690051153) (lf 53332690051153)) (lf 3227907))) (node (node (node (lf 1206980094170578948) (lf 3195205) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 103915728511117) (lf 1144040762276560998) (lf 103915728511117) (lf 103915728511117)) (node (lf 127008023060679) (lf 135801497845808) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449960547) (lf 990888681219424304) (lf 7449960547) (lf 7449960547))) (node (node (lf 1253401) (lf 3539315) (lf 1253401) (lf 1253401)) (node (lf 483379) (lf 8486340027006813945880) (lf 483379) (lf 483379)) (node (lf 14832804037) (lf 130852219371546) (lf 14832804037) (lf 14832804037)) (lf 1007667)) (node (node (lf 1302559) (lf 954870333855924252) (lf 1302559) (lf 1302559)) (node (lf 12819341499) (lf 9150422829054728552500) (lf 12819341499) (lf 12819341499)) (node (lf 9224371956933029675162) (lf 639588121490604044) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 70926889558125)) (node (node (lf 106113677861009) (lf 1116999922052169780) (lf 106113677861009) (lf 106113677861009)) (node (lf 4228341791) (lf 13154312260) (lf 4228341791) (lf 4228341791)) (node (lf 6913040483) (lf 8707854072781503954958) (lf 6913040483) (lf 6913040483)) (lf 3260687))) (node (node (node (lf 87420906365063) (lf 3342673) (lf 87420906365063) (lf 87420906365063)) (node (lf 11879702695) (lf 900806796556959774) (lf 11879702695) (lf 11879702695)) (node (lf 1794253) (lf 1062957276212330564) (lf 1794253) (lf 1794253)) (node (lf 1639370194860933164) (lf 8781541999571487998020) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 85231410240267290920763402) (lf 3359103) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1548469) (lf 9297933718055750565916) (lf 1548469) (lf 1548469)) (node (lf 14967038151) (lf 120958090969136) (lf 14967038151) (lf 14967038151)) (lf 8389566549)) (node (node (lf 88521357582479) (lf 131954482855966) (lf 88521357582479) (lf 88521357582479)) (node (lf 33539064438813) (lf 1117024661869101120) (lf 33539064438813) (lf 33539064438813)) (node (lf 9298167940976811344076) (lf 7231916387398939181068) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 1139548161054703836)) (node (node (lf 15302295720) (lf 963877535526600768) (lf 15302295720) (lf 15302295720)) (node (lf 70922862583841) (lf 15839158380) (lf 70922862583841) (lf 70922862583841)) (node (lf 15906676933) (lf 882790194729222170) (lf 15906676933) (lf 15906676933)) (lf 3408159))) (node (node (node (lf 96767761850508) (lf 3162463) (lf 96767761850508) (lf 96767761850508)) (node (lf 26941189365801) (lf 1008911879311720512) (lf 26941189365801) (lf 26941189365801)) (node (lf 14966972615) (lf 87970325725196) (lf 14966972615) (lf 14966972615)) (node (lf 9298226494919463764140) (lf 990900778263347270) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 18143888236557) (lf 116561319952468) (lf 18143888236557) (lf 18143888236557)) (node (lf 2023609) (lf 6862999530218191224862) (lf 2023609) (lf 2023609)) (node (lf 15101239449) (lf 122058944790596) (lf 15101239449) (lf 15101239449)) (lf 991351)) (node (node (lf 8191210140627843072142) (lf 1135014319756378152) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 95509714816837451367415836) (lf 1135039062526099552) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 12913288357932669026334) (lf 882782501369053196) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 1148553160883421374)) (node (node (lf 11879653543) (lf 1135017070347386952) (lf 11879653543) (lf 11879653543)) (node (lf 106115288670369) (lf 1112511163147206668) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007367) (lf 7231916398394055458848) (lf 15504007367) (lf 15504007367)) (lf 3211569))))) (node (node (node (node (node (lf 155653) (lf 3424565) (lf 155653) (lf 155653)) (node (lf 1515689) (lf 1035944475614822484) (lf 1515689) (lf 1515689)) (node (lf 869299194036617376) (lf 98415821193230) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9076870067985174806694) (lf 8117414157129253093408) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1728659) (lf 3342687) (lf 1728659) (lf 1728659)) (node (lf 1369129474381430828) (lf 1008916277358231624) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16040714383) (lf 9395896332) (lf 16040714383) (lf 16040714383)) (node (lf 69826438291503) (lf 120954869743696) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 51131384569883) (lf 16107307019) (lf 51131384569883) (lf 51131384569883)) (node (lf 1564823) (lf 8486340030305348829214) (lf 1564823) (lf 1564823)) (node (lf 15101141145) (lf 120959567364166) (lf 15101141145) (lf 15101141145)) (lf 2089207)) (node (node (lf 53328528793629) (lf 954870334929666092) (lf 53328528793629) (lf 53328528793629)) (node (lf 139101174472891) (lf 135800423866400) (lf 139101174472891) (lf 139101174472891)) (node (lf 140202833862815) (lf 999876089399083020) (lf 140202833862815) (lf 140202833862815)) (lf 70927023808609))) (node (node (node (lf 9666409167489918418951) (lf 3195197) (lf 9666409167489918418951) (lf 9666409167489918418951)) (node (lf 11879686285) (lf 1117015865977405536) (lf 11879686285) (lf 11879686285)) (node (lf 125908377215173) (lf 135800424103968) (lf 125908377215173) (lf 125908377215173)) (node (lf 16712081577) (lf 999887086797176864) (lf 16712081577) (lf 16712081577))) (node (node (lf 2080563207) (lf 3309933) (lf 2080563207) (lf 2080563207)) (node (lf 132504104607913) (lf 6862891440528599253016) (lf 132504104607913) (lf 132504104607913)) (node (lf 12544308438262509879364) (lf 130851414065166) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 9372022478413690945710)) (node (node (lf 10805813389) (lf 1026927927625547800) (lf 10805813389) (lf 10805813389)) (node (lf 16711622837) (lf 9298023798844391161900) (lf 16711622837) (lf 16711622837)) (node (lf 6107586587) (lf 14899216478) (lf 6107586587) (lf 6107586587)) (lf 16980599019)) (node (node (lf 106113677910169) (lf 131954482987054) (lf 106113677910169) (lf 106113677910169)) (node (lf 7084401006900703232156) (lf 16577200160) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 70925010329633) (lf 7231844330904412749838) (lf 70925010329633) (lf 70925010329633)) (lf 3358983))) (node (node (node (lf 112711552868493) (lf 3162439) (lf 112711552868493) (lf 112711552868493)) (node (lf 15906218125) (lf 1144050657881211000) (lf 15906218125) (lf 15906218125)) (node (lf 8486466157489704943750) (lf 882808889044140092) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941739) (lf 8707854091473201627184) (lf 1941739) (lf 1941739))) (node (node (lf 1261038684137005078) (lf 3449251) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1466515) (lf 1080987066072563736) (lf 1466515) (lf 1466515)) (node (lf 2007253) (lf 108862389141536) (lf 2007253) (lf 2007253)) (lf 2056439)) (node (node (lf 18144022421519) (lf 131954482839580) (lf 18144022421519) (lf 18144022421519)) (node (lf 12819325083) (lf 9150620987438333214772) (lf 12819325083) (lf 12819325083)) (node (lf 68725987057693) (lf 8117261023746805940236) (lf 68725987057693) (lf 68725987057693)) (lf 68726792364093)) (node (node (lf 8264866511433774596240) (lf 954870335869190202) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12953575611) (lf 16577511494) (lf 12953575611) (lf 12953575611)) (node (lf 64328745918533) (lf 7231844337501482516506) (lf 64328745918533) (lf 64328745918533)) (lf 3424537))) (node (node (node (lf 927837190414786694) (lf 3359063) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 131404458762415) (lf 131951999713310) (lf 131404458762415) (lf 131404458762415)) (node (lf 1794243) (lf 120958292295760) (lf 1794243) (lf 1794243)) (node (lf 139104127639781) (lf 107760730112068) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 102815008792731) (lf 3309953) (lf 102815008792731) (lf 102815008792731)) (node (lf 466983) (lf 8486313007608072929308) (lf 466983) (lf 466983)) (node (lf 15101255893) (lf 107764756545596) (lf 15101255893) (lf 15101255893)) (lf 16980582645)) (node (node (lf 87421577519247) (lf 878304193193394216) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723839311925) (lf 9298167929425630068808) (lf 68723839311925) (lf 68723839311925)) (node (lf 9298167940976408625308) (lf 8781442889593360089100) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 2089087)) (node (node (lf 6912548903) (lf 131954483134528) (lf 6912548903) (lf 6912548903)) (node (lf 70922862534705) (lf 1048627) (lf 70922862534705) (lf 70922862534705)) (node (lf 134706081079493) (lf 891797397205205018) (lf 134706081079493) (lf 134706081079493)) (lf 3277089)))) (node (node (node (node (lf 548871) (lf 3359031) (lf 548871) (lf 548871)) (node (lf 12483674284) (lf 1144030866671910996) (lf 12483674284) (lf 12483674284)) (node (lf 680003) (lf 846775146571595802) (lf 680003) (lf 680003)) (node (lf 16712081639) (lf 8781532972581023940640) (lf 16712081639) (lf 16712081639))) (node (node (lf 12147990681) (lf 3391845) (lf 12147990681) (lf 12147990681)) (node (lf 132503030849709) (lf 131955757809750) (lf 132503030849709) (lf 132503030849709)) (node (lf 22549241928) (lf 130851279847436) (lf 22549241928) (lf 22549241928)) (node (lf 1648386740300070958) (lf 129750962896976) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 51131384569869) (lf 138551552508028) (lf 51131384569869) (lf 51131384569869)) (node (lf 4362543157) (lf 9371846796239801221150) (lf 4362543157) (lf 4362543157)) (node (lf 1008923978503880856) (lf 13288603718) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 13872528070710259515448)) (node (node (lf 35736342732825) (lf 131952938606636) (lf 35736342732825) (lf 35736342732825)) (node (lf 103916399599773) (lf 9396215820) (lf 103916399599773) (lf 103916399599773)) (node (lf 9371954918371161194702) (lf 8191345237617185357836) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70926889590849))) (node (node (node (lf 13355901063) (lf 3350935) (lf 13355901063) (lf 13355901063)) (node (lf 1941677) (lf 131956697751652) (lf 1941677) (lf 1941677)) (node (lf 1026937276964839618) (lf 1112519960582537248) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1080990369708572840) (lf 7305793455477668479024) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 10268893319) (lf 3260783) (lf 10268893319) (lf 10268893319)) (node (lf 8855301943827497320616) (lf 9297861658262689251352) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1531287651155091524) (lf 103364428267546) (lf 1531287651155091524) (lf 1531287651155091524)) (lf 16175177905)) (node (node (lf 121506840682637) (lf 1144021517937393688) (lf 121506840682637) (lf 121506840682637)) (node (lf 12416524441) (lf 1144046258291195948) (lf 12416524441) (lf 12416524441)) (node (lf 16846135515) (lf 5903597691702104670220) (lf 16846135515) (lf 16846135515)) (lf 17114816731)) (node (node (lf 123708011454623) (lf 878307492533633076) (lf 123708011454623) (lf 123708011454623)) (node (lf 9298023808193998979228) (lf 16577331248) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 70925010214945) (lf 8781442890692871716878) (lf 70925010214945) (lf 70925010214945)) (lf 3195149))) (node (node (node (lf 918828892453732493) (lf 3293515) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 61026184060967) (lf 864776900026302492) (lf 61026184060967) (lf 61026184060967)) (node (lf 13490512069) (lf 990895280101228604) (lf 13490512069) (lf 13490512069)) (node (lf 1925347) (lf 8781532987974186729532) (lf 1925347) (lf 1925347))) (node (node (lf 12416458905) (lf 3187075) (lf 12416458905) (lf 12416458905)) (node (lf 11363716799950966136882) (lf 6862900449926877265948) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1761367) (lf 129753110380576) (lf 1761367) (lf 1761367)) (lf 9224480056518695862450)) (node (node (lf 86441664369572614550798358) (lf 878294296917508126) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35738222026805) (lf 9371846811632964010042) (lf 35738222026805) (lf 35738222026805)) (node (lf 12839492374438441861148) (lf 6936696424625011425292) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 139105067180253)) (node (node (lf 8265006124671490523280) (lf 1035935129162006586) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12819325103) (lf 2023504) (lf 12819325103) (lf 12819325103)) (node (lf 15906676963) (lf 792718202181648410) (lf 15906676963) (lf 15906676963)) (lf 3162395))) (node (node (node (lf 97316511015053) (lf 3490135) (lf 97316511015053) (lf 97316511015053)) (node (lf 12819226767) (lf 864785696119324716) (lf 12819226767) (lf 12819226767)) (node (lf 14832738501) (lf 135805524607056) (lf 14832738501) (lf 14832738501)) (node (lf 139104396091565) (lf 8707863109667572662340) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 120409073901723) (lf 107213659177000) (lf 120409073901723) (lf 120409073901723)) (node (lf 417815) (lf 9298023790048298139676) (lf 417815) (lf 417815)) (node (lf 15101255881) (lf 122058407919676) (lf 15101255881) (lf 15101255881)) (lf 16980549861)) (node (node (lf 122608365592731) (lf 963877533915988008) (lf 122608365592731) (lf 122608365592731)) (node (lf 68723570810925) (lf 1144046260170244168) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332690001951) (lf 8781496932788888633356) (lf 53332690001951) (lf 53332690001951)) (lf 115457138711704186634747966)) (node (node (lf 11745419399) (lf 954873085252239432) (lf 11745419399) (lf 11745419399)) (node (lf 96718788228421268288241696) (lf 1112467182681440268) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892455) (lf 1071941381092147226) (lf 1892455) (lf 1892455)) (lf 3424553)))) (node (node (node (node (lf 1597575) (lf 3506487) (lf 1597575) (lf 1597575)) (node (lf 15704998062) (lf 1117010368419266646) (lf 15704998062) (lf 15704998062)) (node (lf 1728707) (lf 84670985691162) (lf 1728707) (lf 1728707)) (node (lf 16711999657) (lf 990879885126402080) (lf 16711999657) (lf 16711999657))) (node (node (lf 98966516727954) (lf 3408231) (lf 98966516727954) (lf 98966516727954)) (node (lf 106114751783057) (lf 131956428898400) (lf 106114751783057) (lf 106114751783057)) (node (lf 6107603027) (lf 96766553096206) (lf 6107603027) (lf 6107603027)) (node (lf 140203907735759) (lf 1062970466929311836) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 103914654638235) (lf 878294296514854936) (lf 103914654638235) (lf 103914654638235)) (node (lf 4362543145) (lf 9371954882630858309662) (lf 4362543145) (lf 4362543145)) (node (lf 1117015867118911640) (lf 15972810832) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 2039993)) (node (node (lf 10625612834976808796184) (lf 1144021519279570988) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 139101174472885) (lf 9530433550) (lf 139101174472885) (lf 139101174472885)) (node (lf 9371954918370892693662) (lf 8781713105571002810380) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 14167680482238421270592))) (node (node (node (lf 122891) (lf 3522881) (lf 122891) (lf 122891)) (node (lf 12685025453) (lf 131956831969382) (lf 12685025453) (lf 12685025453)) (node (lf 12027664485213765386246) (lf 891809487940640816) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1925227) (lf 8781532981377116962864) (lf 1925227) (lf 1925227))) (node (node (lf 14429708439) (lf 3482023) (lf 14429708439) (lf 14429708439)) (node (lf 8855301943827363070096) (lf 8486313005409049673752) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 121510330785989) (lf 120956614574106) (lf 121510330785989) (lf 121510330785989)) (lf 958547)) (node (node (lf 14832607389) (lf 878304192388087836) (lf 14832607389) (lf 14832607389)) (node (lf 11585104751533025091634) (lf 1080987067548958766) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14967070875) (lf 8117206980551277395980) (lf 14967070875) (lf 14967070875)) (lf 2072701)) (node (node (lf 106113677893777) (lf 1026927929504596020) (lf 106113677893777) (lf 106113677893777)) (node (lf 4362592287) (lf 16577429564) (lf 4362592287) (lf 4362592287)) (node (lf 15101321377) (lf 8781532962685419290638) (lf 15101321377) (lf 15101321377)) (lf 3326221))) (node (node (node (lf 1215997189164187654) (lf 3244369) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 11142112670088899641358) (lf 774706006990356510) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1486246157188874250) (lf 1112497972765573188) (lf 1486246157188874250) (lf 1486246157188874250)) (node (lf 68726792478765) (lf 8781641074365243818044) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1269787) (lf 3441021) (lf 1269787) (lf 1269787)) (node (lf 12685090997) (lf 9371657643955939688476) (lf 12685090997) (lf 12685090997)) (node (lf 12618104422856248573974) (lf 107763951239216) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 8121131093)) (node (node (lf 88521357615247) (lf 1008913529518686238) (lf 88521357615247) (lf 88521357615247)) (node (lf 33539064504365) (lf 9298276008120105762874) (lf 33539064504365) (lf 33539064504365)) (node (lf 123709890928797) (lf 8191075021639542636556) (lf 123709890928797) (lf 123709890928797)) (lf 139104664527037)) (node (node (lf 15369412781) (lf 1144021520219095098) (lf 15369412781) (lf 15369412781)) (node (lf 17114325167) (lf 14898937907) (lf 17114325167) (lf 17114325167)) (node (lf 15906676963) (lf 8707709964190497603610) (lf 15906676963) (lf 15906676963)) (lf 3391773))) (node (node (node (lf 96766755192972) (lf 3277149) (lf 96766755192972) (lf 96766755192972)) (node (lf 131404458745999) (lf 1144008873016803372) (lf 131404458745999) (lf 131404458745999)) (node (lf 14832738445) (lf 16576938064) (lf 14832738445) (lf 14832738445)) (node (lf 9298240007368016167084) (lf 1062958370958999622) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 981886983818403986) (lf 107214867136570) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1564857) (lf 9150611967044938924060) (lf 1564857) (lf 1564857)) (node (lf 16711868569) (lf 108864805060676) (lf 16711868569) (lf 16711868569)) (lf 16443547829)) (node (node (lf 8191075032088930599054) (lf 131952670171176) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 95509714830349899919687724) (lf 9150621006130030886998) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 69825364418591) (lf 8191237151226128269324) (lf 69825364418591) (lf 69825364418591)) (lf 1148555360443678942)) (node (node (lf 1333096279248805926) (lf 1035937878545055816) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 106115557171377) (lf 846753699786547212) (lf 106115557171377) (lf 106115557171377)) (node (lf 13208400238163494748198) (lf 8781641055673546145818) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3440943)))) (node (node (node (node (lf 1105927) (lf 3440955) (lf 1105927) (lf 1105927)) (node (lf 59926672416781) (lf 1035951072684589152) (lf 59926672416781) (lf 59926672416781)) (node (lf 11953940565910847266882) (lf 882803943993278496) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16711983305) (lf 87969520812064) (lf 16711983305) (lf 16711983305))) (node (node (lf 116560313417880) (lf 3178861) (lf 116560313417880) (lf 116560313417880)) (node (lf 106114751766673) (lf 138554572406908) (lf 106114751766673) (lf 106114751766673)) (node (lf 8043744303020015894674) (lf 9530114062) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 9372026984762366017710)) (node (node (lf 14832345243) (lf 878307490654584856) (lf 14832345243) (lf 14832345243)) (node (lf 8120639529) (lf 6641611585233067819048) (lf 8120639529) (lf 8120639529)) (node (lf 8255152219) (lf 130856648556636) (lf 8255152219) (lf 8255152219)) (lf 8389615675)) (node (node (lf 88521357631633) (lf 954870335063883822) (lf 88521357631633) (lf 88521357631633)) (node (lf 103915996946589) (lf 10335739930) (lf 103915996946589) (lf 103915996946589)) (node (lf 70925010329693) (lf 7231817309306648477710) (lf 70925010329693) (lf 70925010329693)) (lf 3252619))) (node (node (node (lf 1206988890263601156) (lf 3227973) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 130304812916909) (lf 136355549569144) (lf 130304812916909) (lf 130304812916909)) (node (lf 8486466157489772093634) (lf 990888681219186736) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8255299691) (lf 999895880608383024) (lf 8255299691) (lf 8255299691))) (node (node (lf 1261038684137005078) (lf 3252619) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 417827) (lf 9150422813661565763608) (lf 417827) (lf 417827)) (node (lf 16443482325) (lf 10335813658) (lf 16443482325) (lf 16443482325)) (lf 811091)) (node (node (lf 18144022454295) (lf 963877533110681628) (lf 18144022454295) (lf 18144022454295)) (node (lf 105016045559963) (lf 9297996781644673400884) (lf 105016045559963) (lf 105016045559963)) (node (lf 1810525) (lf 5903651734897633214476) (lf 1810525) (lf 1810525)) (lf 70926889492573)) (node (node (lf 123705863905425) (lf 1135014320561684532) (lf 123705863905425) (lf 123705863905425)) (node (lf 8523341883) (lf 16577495108) (lf 8523341883) (lf 8523341883)) (node (lf 15504023779) (lf 990869991937769486) (lf 15504023779) (lf 15504023779)) (lf 3293455))) (node (node (node (lf 96216999387271) (lf 3391829) (lf 96216999387271) (lf 96216999387271)) (node (lf 12819243183) (lf 954849992085504030) (lf 12819243183) (lf 12819243183)) (node (lf 1925325) (lf 1112519962998456388) (lf 1925325) (lf 1925325)) (node (lf 1639378441399517228) (lf 990899676335702084) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 85232590831888008332066826) (lf 3383707) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16443220149) (lf 8264925057125391384604) (lf 16443220149) (lf 16443220149)) (node (lf 14967038103) (lf 122057602613296) (lf 14967038103) (lf 14967038103)) (lf 8389566517)) (node (node (lf 122606352326807) (lf 1116999920575774750) (lf 122606352326807) (lf 122606352326807)) (node (lf 68723570860077) (lf 1135039060378615872) (lf 68723570860077) (lf 68723570860077)) (node (lf 8265136760400524181660) (lf 7305703363693911605260) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 1139548161054703804)) (node (node (lf 15302295724) (lf 1008913531800387648) (lf 15302295724) (lf 15302295724)) (node (lf 35738222010401) (lf 15838666860) (lf 35738222010401) (lf 35738222010401)) (node (lf 1941733) (lf 8117450182627737239578) (lf 1941733) (lf 1941733)) (lf 3440927))) (node (node (node (lf 1204243) (lf 3211615) (lf 1204243) (lf 1204243)) (node (lf 35737416622125) (lf 131954281414720) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040714439) (lf 96766418878476) (lf 16040714439) (lf 16040714439)) (node (lf 9298240007367613317292) (lf 1062958372301406278) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 33537319477275) (lf 117660831580246) (lf 33537319477275) (lf 33537319477275)) (node (lf 1564851) (lf 8264952079822667284510) (lf 1564851) (lf 1564851)) (node (lf 16711852233) (lf 129755526299716) (lf 16711852233) (lf 16711852233)) (lf 1040503)) (node (node (lf 8191210140077751713934) (lf 1144021519011135528) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 95509714830349899516968988) (lf 1144046261780856928) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 12913288357932668993566) (lf 8191246158425383026700) (lf 12913288357932668993566) (lf 12913288357932668993566)) (lf 9408965512754617893054)) (node (node (lf 1384615) (lf 1144024269602144328) (lf 1384615) (lf 1384615)) (node (lf 7121298999747529801888) (lf 1062947927746248716) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16040911047) (lf 792721500716531744) (lf 16040911047) (lf 16040911047)) (lf 3309873))))) (node (node (node (node (node (lf 548869) (lf 3473717) (lf 548869) (lf 548869)) (node (lf 12416589993) (lf 131955624009812) (lf 12416589993) (lf 12416589993)) (node (lf 869298094524989600) (lf 720660606197432346) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 16175128805) (lf 8781496943784004911136) (lf 16175128805) (lf 16175128805))) (node (node (lf 10403111059) (lf 3375457) (lf 10403111059) (lf 10403111059)) (node (lf 1369129474381430824) (lf 131954818285640) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1071978770998018190) (lf 120955675049996) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1648386740300103782) (lf 1062971565098647632) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 33537319477261) (lf 16107307075) (lf 33537319477261) (lf 33537319477261)) (node (lf 2023615) (lf 9150422816960100646942) (lf 2023615) (lf 2023615)) (node (lf 16711950489) (lf 122059079008326) (lf 16711950489) (lf 16711950489)) (lf 2023655)) (node (node (lf 35736342749209) (lf 963877534184423468) (lf 35736342749209) (lf 35736342749209)) (node (lf 103916399665325) (lf 135802302988339) (lf 103916399665325) (lf 103916399665325)) (node (lf 140202699579599) (lf 1062926485121794060) (lf 140202699579599) (lf 140202699579599)) (lf 70927023808577))) (node (node (node (lf 10134610055) (lf 3277117) (lf 10134610055) (lf 10134610055)) (node (lf 15906250925) (lf 1135030264486920288) (lf 15906250925) (lf 15906250925)) (node (lf 954875284611965122) (lf 990879885126164512) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 16174882985) (lf 1071944680835235872) (lf 16174882985) (lf 16174882985))) (node (node (lf 5838725143) (lf 3342701) (lf 5838725143) (lf 5838725143)) (node (lf 132503030800529) (lf 7084252369413516525592) (lf 132503030800529) (lf 132503030800529)) (node (lf 1531274456545771588) (lf 9530507278) (lf 1531274456545771588) (lf 1531274456545771588)) (lf 16175194349)) (node (node (lf 12684894365) (lf 131954482806808) (lf 12684894365) (lf 12684894365)) (node (lf 12953526441) (lf 9371846803936382615596) (lf 12953526441) (lf 12953526441)) (node (lf 8255135771) (lf 130857722298476) (lf 8255135771) (lf 8255135771)) (lf 16980599003)) (node (node (lf 123705863954585) (lf 1116999921649516590) (lf 123705863954585) (lf 123705863954585)) (node (lf 9298023808194401697964) (lf 11811577904) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 70925010313297) (lf 720654011073822734) (lf 70925010313297) (lf 70925010313297)) (lf 3383707))) (node (node (node (lf 94568470151309) (lf 3227975) (lf 94568470151309) (lf 94568470151309)) (node (lf 130304812884109) (lf 1144052856904466556) (lf 130304812884109) (lf 130304812884109)) (node (lf 1646665) (lf 891816085010481203) (lf 1646665) (lf 1646665)) (node (lf 16040943843) (lf 8781641067768174051376) (lf 16040943843) (lf 16040943843))) (node (node (lf 153935386247193) (lf 3473785) (lf 153935386247193) (lf 153935386247193)) (node (lf 1482805) (lf 9150593950447406153752) (lf 1482805) (lf 1482805)) (node (lf 134705007206597) (lf 10738073632) (lf 134705007206597) (lf 134705007206597)) (lf 2056419)) (node (node (lf 52229017165847) (lf 1116999920441557020) (lf 52229017165847) (lf 52229017165847)) (node (lf 16845856923) (lf 1144046258828066868) (lf 16845856923) (lf 16845856923)) (node (lf 68725718556701) (lf 8191048000041778364428) (lf 68725718556701) (lf 68725718556701)) (lf 114852675792889672658419804)) (node (node (lf 8265006124671624773784) (lf 963877535123947578) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12953575599) (lf 655411) (lf 12953575599) (lf 12953575599)) (node (lf 13134604257418382426180) (lf 720660608143589402) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3473689))) (node (node (node (lf 927837191354318991) (lf 3408215) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 131403519221903) (lf 1134993977180651550) (lf 131403519221903) (lf 131403519221903)) (node (lf 1925315) (lf 135804450734160) (lf 1925315) (lf 1925315)) (node (lf 139104127639725) (lf 8191345268403510935620) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 102814874558611) (lf 107212585435160) (lf 102814874558611) (lf 102814874558611)) (node (lf 466967) (lf 9150395794262824747036) (lf 466967) (lf 466967)) (node (lf 14430150857) (lf 108864268189756) (lf 14430150857) (lf 14430150857)) (lf 16712114405)) (node (node (lf 122606218076311) (lf 878307491728326696) (lf 122606218076311) (lf 122606218076311)) (node (lf 35738221912093) (lf 9371954905720602493000) (lf 35738221912093) (lf 35738221912093)) (node (lf 1826911) (lf 7231970430594467725324) (lf 1826911) (lf 1826911)) (lf 70927023726687)) (node (node (lf 6912598055) (lf 1116999922857476160) (lf 6912598055) (lf 6912598055)) (node (lf 70922862534689) (lf 1466496) (lf 70922862534689) (lf 70922862534689)) (node (lf 16443613413) (lf 990876586591518746) (lf 16443613413) (lf 16443613413)) (lf 3326241)))) (node (node (node (node (lf 548883) (lf 3408183) (lf 548883) (lf 548883)) (node (lf 15704899756) (lf 1008923977362178134) (lf 15704899756) (lf 15704899756)) (node (lf 811075) (lf 84667764465690) (lf 811075) (lf 811075)) (node (lf 16175128777) (lf 882793496485330976) (lf 16175128777) (lf 16175128777))) (node (node (lf 14295474329) (lf 3457381) (lf 14295474329) (lf 14295474329)) (node (lf 106114751783081) (lf 1144031962760986710) (lf 106114751783081) (lf 106114751783081)) (node (lf 22549364817) (lf 9396289548) (lf 22549364817) (lf 22549364817)) (node (lf 140203907735787) (lf 8707863122861712195676) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10478164998020239958042) (lf 139647641436171) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 3825639465) (lf 8265105202209998159902) (lf 3825639465) (lf 3825639465)) (node (lf 1117015867253227672) (lf 14764703824) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 1693419988264583224)) (node (node (lf 53328528777241) (lf 131954482970668) (lf 53328528777241) (lf 53328528777241)) (node (lf 139100906021021) (lf 16577036300) (lf 139100906021021) (lf 139100906021021)) (node (lf 8265145767599913156766) (lf 8707854071681992327180) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70926889394241))) (node (node (node (lf 13356032135) (lf 3375425) (lf 13356032135) (lf 13356032135)) (node (lf 12684992653) (lf 1117018065000661092) (lf 12684992653) (lf 12684992653)) (node (lf 1630279) (lf 87969520574496) (lf 1630279) (lf 1630279)) (node (lf 1117019166727536808) (lf 882802289357127728) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 10671546515) (lf 3285391) (lf 10671546515) (lf 10671546515)) (node (lf 8855234388183685070992) (lf 8264852997332330070040) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14832804051) (lf 107762474844186) (lf 14832804051) (lf 14832804051)) (lf 132507124990128)) (node (node (lf 121508719763613) (lf 878288799225069596) (lf 121508719763613) (lf 121508719763613)) (node (lf 16711622809) (lf 8486313017503677579310) (lf 16711622809) (lf 16711622809)) (node (lf 14832853147) (lf 6493893502061884063756) (lf 14832853147) (lf 14832853147)) (lf 17114816699)) (node (node (lf 88521223381137) (lf 900827139937992756) (lf 88521223381137) (lf 88521223381137)) (node (lf 1564735) (lf 12616958003) (lf 1564735) (lf 1564735)) (node (lf 12987084341976450695200) (lf 7231970431693979353102) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3244301))) (node (node (node (lf 112161730035853) (lf 3342667) (lf 112161730035853) (lf 112161730035853)) (node (lf 61027123601455) (lf 131951865495580) (lf 61027123601455) (lf 61027123601455)) (node (lf 1646791) (lf 999902477677985843) (lf 1646791) (lf 1646791)) (node (lf 2056427) (lf 882808889648119868) (lf 2056427) (lf 2056427))) (node (node (lf 1319065) (lf 3219847) (lf 1319065) (lf 1319065)) (node (lf 1387172460663054386) (lf 8264852999531353325596) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 52232641470535) (lf 130852622024736) (lf 52232641470535) (lf 52232641470535)) (lf 2007157)) (node (node (lf 86441664369572614550765582) (lf 878307491057238046) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 35738222026797) (lf 1080987068354265146) (lf 35738222026797) (lf 35738222026797)) (node (lf 12839492372788973043740) (lf 7231844329804901122060) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 139105067180221)) (node (node (lf 12148121769) (lf 131954483085370) (lf 12148121769) (lf 12148121769)) (node (lf 12819325087) (lf 14764703795) (lf 12819325087) (lf 12819325087)) (node (lf 15369789637) (lf 8707655920994969059354) (lf 15369789637) (lf 15369789637)) (lf 3195163))) (node (node (node (lf 97317584773263) (lf 3539287) (lf 97317584773263) (lf 97317584773263)) (node (lf 16040583343) (lf 954857688666898476) (lf 16040583343) (lf 16040583343)) (node (lf 15906480325) (lf 130853897093200) (lf 15906480325) (lf 15906480325)) (node (lf 132507057627309) (lf 8781713136357328388164) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 837756402579759250) (lf 107213927612460) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 319511) (lf 9371846795140289593372) (lf 319511) (lf 319511)) (node (lf 16711950551) (lf 129754989428796) (lf 16711950551) (lf 16711950551)) (lf 16980549845)) (node (node (lf 122606218043535) (lf 1008913530189774888) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723570810909) (lf 9372081006510169096264) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825498701855) (lf 7305793435686459179020) (lf 69825498701855) (lf 69825498701855)) (lf 115457138711704186634616894)) (node (node (lf 15503581351) (lf 963880284506996808) (lf 15503581351) (lf 15503581351)) (node (lf 106115691421873) (lf 806229005090111500) (lf 106115691421873) (lf 106115691421873)) (node (lf 61029808365639) (lf 84670985928730) (lf 61029808365639) (lf 61029808365639)) (lf 3457321)))) (node (node (node (node (lf 1597587) (lf 3522871) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 1135024766928781398) (lf 1417261) (lf 1417261)) (node (lf 1859779) (lf 792721498770374688) (lf 1859779) (lf 1859779)) (node (lf 16712081637) (lf 999887084515360800) (lf 16712081637) (lf 16712081637))) (node (node (lf 116558702772370) (lf 3424615) (lf 116558702772370) (lf 116558702772370)) (node (lf 132504104607919) (lf 1117015862554853472) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430150867) (lf 103363622961166) (lf 14430150867) (lf 14430150867)) (node (lf 140203907735727) (lf 8781713150650979549278) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 121506840682651) (lf 878296495538143256) (lf 121506840682651) (lf 121506840682651)) (node (lf 4362543129) (lf 9150611968144450551838) (lf 4362543129) (lf 4362543129)) (node (lf 1794139) (lf 1048656) (lf 1794139) (lf 1794139)) (lf 2056315)) (node (node (lf 10625756950164884652056) (lf 878300895061114926) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115557073053) (lf 16577052686) (lf 106115557073053) (lf 106115557073053)) (node (lf 9371950412022486253726) (lf 1062926486464200716) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 14167680481138641207360))) (node (node (node (lf 221195) (lf 3547567) (lf 221195) (lf 221195)) (node (lf 11879686285) (lf 1117019164512288870) (lf 11879686285) (lf 11879686285)) (node (lf 12027736542807803314182) (lf 1112497971423395888) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449976939) (lf 891809488611885104) (lf 7449976939) (lf 7449976939))) (node (node (lf 14429642887) (lf 3391859) (lf 14429642887) (lf 14429642887)) (node (lf 1466419) (lf 9297969744653746339864) (lf 1466419) (lf 1466419)) (node (lf 14832804051) (lf 122056126218266) (lf 14832804051) (lf 14832804051)) (lf 958515)) (node (node (lf 121508719730829) (lf 878307490923020316) (lf 121508719730829) (lf 121508719730829)) (node (lf 94905178124558541550665754) (lf 8264979113515059462196) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14698569883) (lf 8707502790911056789516) (lf 14698569883) (lf 14698569883)) (lf 70926889607277)) (node (node (lf 123705863938193) (lf 1035935128759353396) (lf 123705863938193) (lf 123705863938193)) (node (lf 8523358271) (lf 13153894451) (lf 8523358271) (lf 8523358271)) (node (lf 15101304993) (lf 882783600880680974) (lf 15101304993) (lf 15101304993)) (lf 3162383))) (node (node (node (lf 1215997190170861578) (lf 3260753) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 11142328850567662002214) (lf 810734804009386014) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1695949) (lf 107764152664132) (lf 1695949) (lf 1695949)) (node (lf 68726792429613) (lf 8117459212916736180292) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 32437673631771) (lf 3473789) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515701) (lf 6420223628153316507676) (lf 1515701) (lf 1515701)) (node (lf 14967038163) (lf 108863462883376) (lf 14967038163) (lf 14967038163)) (lf 8121131061)) (node (node (lf 105014166282395) (lf 1026927928028200990) (lf 105014166282395) (lf 105014166282395)) (node (lf 33539064504349) (lf 1080987068756918336) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103322218653) (lf 8781370831999322030092) (lf 139103322218653) (lf 139103322218653)) (lf 139104664395965)) (node (node (lf 12081004712) (lf 900827140743299136) (lf 12081004712) (lf 12081004712)) (node (lf 17114325151) (lf 14899634270) (lf 17114325151) (lf 17114325151)) (node (lf 15369789637) (lf 8781496940485470027802) (lf 15369789637) (lf 15369789637)) (lf 3490077))) (node (node (node (lf 792721505079378060) (lf 3293533) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 8781505959783715618958) (lf 963865987433283630) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15906480269) (lf 78074720927756) (lf 15906480269) (lf 15906480269)) (node (lf 8855504637150434525356) (lf 108860241739846) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 981886983952621714) (lf 107215269789760) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1515687) (lf 9298194926834138529820) (lf 1515687) (lf 1515687)) (node (lf 15101239497) (lf 13153992772) (lf 15101239497) (lf 15101239497)) (lf 16443416757)) (node (node (lf 8191210140627843104918) (lf 131954482937896) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 95509714830349899919687708) (lf 1080990369439334496) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 12913288357932669026390) (lf 8707745985290935238668) (lf 12913288357932669026390) (lf 12913288357932669026390)) (lf 1148555360443678910)) (node (node (lf 162731479343142) (lf 131954818703432) (lf 162731479343142) (lf 162731479343142)) (node (lf 106115557171361) (lf 1112496869495832588) (lf 106115557171361) (lf 106115557171361)) (node (lf 13208400242012120989734) (lf 8707863086577828479002) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3457327)))) (node (node (node (node (lf 1543626759) (lf 3473723) (lf 1543626759) (lf 1543626759)) (node (lf 59927477723149) (lf 131956428505099) (lf 59927477723149) (lf 59927477723149)) (node (lf 11953868501719538221060) (lf 891800691847618592) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16711983273) (lf 8191345248612301635616) (lf 16711983273) (lf 16711983273))) (node (node (lf 1237015) (lf 3195245) (lf 1237015) (lf 1237015)) (node (lf 132504104607917) (lf 139654084034686) (lf 132504104607917) (lf 132504104607917)) (node (lf 1744981) (lf 120955809267726) (lf 1744981) (lf 1744981)) (lf 8855513644349823500462)) (node (node (lf 103914386186381) (lf 900827138058944536) (lf 103914386186381) (lf 103914386186381)) (node (lf 8120639513) (lf 8486313014205142695976) (lf 8120639513) (lf 8120639513)) (node (lf 6241869851) (lf 14764998748) (lf 6241869851) (lf 6241869851)) (lf 8523833435)) (node (node (lf 106113677910173) (lf 1008913530592428078) (lf 106113677910173) (lf 106113677910173)) (node (lf 139100905971885) (lf 16577151002) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332690051105) (lf 693632413309550606) (lf 53332690051105) (lf 53332690051105)) (lf 3416479))) (node (node (node (lf 1206988891270258698) (lf 3260741) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 130304007577741) (lf 138554572824700) (lf 130304007577741) (lf 130304007577741)) (node (lf 7896134315035445444742) (lf 999895880608145456) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040960235) (lf 1062946276331094064) (lf 16040960235) (lf 16040960235))) (node (node (lf 153933775577110) (lf 3375481) (lf 153933775577110) (lf 153933775577110)) (node (lf 417811) (lf 9297996766251510611992) (lf 417811) (lf 417811)) (node (lf 1810645) (lf 96767761055776) (lf 1810645) (lf 1810645)) (lf 111830139851395718072385586)) (node (node (lf 18144022454287) (lf 1008913529384468508) (lf 18144022454287) (lf 18144022454287)) (node (lf 138001528627387) (lf 1080969475765305396) (lf 138001528627387) (lf 138001528627387)) (node (lf 68725987057755) (lf 6936669403027247153164) (lf 68725987057755) (lf 68725987057755)) (lf 70926889492541)) (node (node (lf 123708011454617) (lf 1144021519816441908) (lf 123708011454617) (lf 123708011454617)) (node (lf 4228243487) (lf 13288128563) (lf 4228243487) (lf 4228243487)) (node (lf 1053968771944571074) (lf 8781713106670514438158) (lf 1053968771944571074) (lf 1053968771944571074)) (lf 3326223))) (node (node (node (lf 113811198713999) (lf 3473749) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879702671) (lf 963857191340261406) (lf 11879702671) (lf 11879702671)) (node (lf 1695939) (lf 1112511167039520838) (lf 1695939) (lf 1695939)) (node (lf 13429788191944845590572) (lf 999906875724660804) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 85232590957989897477251082) (lf 3441023) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16443220149) (lf 6862999529118679597084) (lf 16443220149) (lf 16443220149)) (node (lf 14430036119) (lf 129754184122416) (lf 14430036119) (lf 14430036119)) (lf 7852564565)) (node (node (lf 105014166282383) (lf 1135014319085289502) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570860061) (lf 1144046259633373248) (lf 68723570860061) (lf 68723570860061)) (node (lf 9298167940976811344028) (lf 792710505600253964) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 1139548161054572732)) (node (node (lf 125356406571176) (lf 1026927930309902400) (lf 125356406571176) (lf 125356406571176)) (node (lf 35738221944865) (lf 16577822828) (lf 35738221944865) (lf 35738221944865)) (node (lf 16443547845) (lf 8191237158922709663770) (lf 16443547845) (lf 16443547845)) (lf 3490079))) (node (node (node (lf 1812127763) (lf 3277151) (lf 1812127763) (lf 1812127763)) (node (lf 35737416622121) (lf 1116998270368809024) (lf 35737416622121) (lf 35737416622121)) (node (lf 13893165199) (lf 103363488743436) (lf 13893165199) (lf 13893165199)) (node (lf 1957999) (lf 999920069864292432) (lf 1957999) (lf 1957999))) (node (node (lf 51129505521691) (lf 123158389719136) (lf 51129505521691) (lf 51129505521691)) (node (lf 1466535) (lf 8486313008707584557086) (lf 1466535) (lf 1466535)) (node (lf 14295834777) (lf 130855037943876) (lf 14295834777) (lf 14295834777)) (lf 974951)) (node (node (lf 1318945) (lf 878304193461829676) (lf 1318945) (lf 1318945)) (node (lf 106115557187765) (lf 1135043461646352504) (lf 106115557187765) (lf 106115557187765)) (node (lf 12913288357382577635358) (lf 8707754992490189996044) (lf 12913288357382577635358) (lf 12913288357382577635358)) (lf 70927023841401)) (node (node (lf 11879653543) (lf 963886881576763476) (lf 11879653543) (lf 11879653543)) (node (lf 869299194305118384) (lf 1112519959240359948) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040911015) (lf 8191147090228696973344) (lf 16040911015) (lf 16040911015)) (lf 3326257))))))
set_option maxRecDepth 524288 in
private def p34630 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15842ae87290dde40321a4c2c3079e0d2253fca7f020e03f40858d4494ff29fc08681051a7929fe6a981011b9129ee5418a7b0f0a29fa814c5ab0a99409e1618348a04b1cfc3a28dbca0470f7c14250218c9e1b3280fc22b0425225e4628896a03b192c10847ff905a1ffa80dc1c9038a0ca41ff501985ae075a7eac4970d992bb62d88fd4916f22dc35f4a8195022bb280bc2711f7140561f08e1c8fbf22243ef501381fa350a806c4b7201a1b32808c5c10cb5403e2a590039fb2214a7dbc16b1f6d227e44f88cf10a512d623684110ab6131c25a900290d32314434500d882e1934235500b8c9e402632686cca00f09c47eb4f818a523e02802c85b0fcf20b43f3500388d6400632486470d993ffe1ef81989ffb033c0e24f17897e156a42ecf1710b93fee2948f330b253fe636685330c9211aa7fbc1290ab93fd629a80f29fe71dcc2c94ef188da3bc27f8c4170d993fbe2948fd29fdb192c7f5c22b041d3f8e0898fe30091209646788249fd316742a64fe7864e0ffa7f2c2d701313f8e22d80f09fc30f641424fdf819e072a7eec53501ed209e45788269aff086c10c8d7e8f6b20b43da4fdb8456013a3f2c8af0fc93f6646788729faf192c3504fd5897e15727e9c64b08d53f4611581d69f9f14a42c94fcd80f6019a7e5c2711f93192c1074fc78b6611d409685290b2615742b087710dde1d727e2c10b0a993f0620884711f813f0e0538ede9f83178c2144fbf81061d827dec4bf012d3eee1998fb98c9608527dbc083164b14d40784a81964a010c5404fb58e121c142cb4fb388b6115c7d8c7090e0a16327d7c45d04d2083a7d6c17107aa01a27d5c26700c93ea604b839301311f4645787d085b30b640ed4fa79f2e00f27d2c0cf0986025a7cfc7451f3d3e8e06784c31f43020c04b4f9f843e043432e8ead007d3e7632e8f9b914a21da7ccc2c500313e5e756865c9f2b3e2c7514f938bfa11342204f9184e201923fec8830ff93e3e0b0858e9ec3006c7b04f8d88ee013a7b2c46d1ec93b362398ecc9f17056c0af83089d33079474c4f898b5212427c3cead0cb5229644188a48b2b11c402745918b2a11842c84f8588c611a42c746958d2a1a3c2354f0d8e0a0f4478647798e0a1de27c1c0cf03993e062d98560909f213c22a4f7f9076214a7bec01b007a122c7bdc7b5105a216a7bcc3cb07fd3dde3dc8f75919e227a7b9c6250a250cde15d80d7066d3dc615d833691b7237446d4f6f8a46052c06e4f6d860a10127b5c1b908053da60da84029ecf210c01e483b919e20ea7b2c4bb084d3d8e3e687aa9ec300ec20f88438f6a20b44214f5f90f623344284f5d8dfe3a6241ac835106e2362402c8c51009206646e88189eb7040c6544f599e220b32401c0cf012d1e7e3cf880305993d5e2e686cc9eab029c24984d29ea73c9c1664f51874619da7a7c7050b021de418284e290170aec1dd80d70df60c7c050880a9e9b136c2c74f4b895e1b327a4c3c908090b2e37d831305953d1e06780949e8b0f5434f4f2d8dda3cb279ec32707960a941ff4edf8df61b54754870f10cb3cf4432480b829a0bc476f87dc8f471e8c40542cd85720b327a1c7050e461dd27a0c8d310b93cfe79a80c2901b0bc4387880d1e7b237445f4f3b8f3e206c19a4f31863a1bec79847ef916a1fba79cc66d080d230e46288c29e6f1bb43af4f358f422322799c7230eb93cc60fc870f1e5f1fbc45a88c69e5b19a43ae4f2b863a3ca637d82b90dae0b2e38782cb1e4f3c3c4604f2587ae05ca0bcc4bf013505d60ba830502f13c8e3d68f21919e1f8a78fc6f10ebd3c761e584048f8b23143e24f1b90d6226645a88989e333c440604f1791a61f0a78ac7c101813c4e77c87c09e231f0c787c8d310053c3639787788f4f1e9c40682f08fdb23143f6489391ba224a785c0c11d6f0bc475b87c09e131b2c1844f0786363c160fc80c50f8f1fbc45a87c6905f20bc1f547c988922f023d0c7a10f913c0e16187050e5e1b32780c3b91dff1c7419ac2bb06693bee77d81f69dfb10c467a4efb912623743f44ef991ba219277bc7230eed3bd66428c810892320a779c645041d1d8e2db80cf025207323b0c52f01e1101e3b186c10ec1100e20382f508052dfe5ad8b7f0f062e02778c12909921572777c1591ddb020c0784eeb825a0122774c3cb0ef13b9e09280489dcb136c21f4ee3848a3b8623b804a9143228441ec8bd1079135638084d48feb11d4099804884b3096417887f51dbf231440844418826110276ec47100950cb6193832d03953b6e11b804a8fef22d43fb4ed988d2163276bc2830ff71eb446787fa9dab098434f479d807a1ebc3ce883d08413b4e19084009da31ec4767c8af10e93b36322846a9d9708cc33b4ec98e4e1d7a763c5310d990cf619e815701dd3b160118ec384a20152760c53508d500f6019803c80ab00d402a4ebf84be019275ec32908093aee26886bf10ce3ae646988b6908b23344224eb791ba203275ac02300a93ace1eb87231d4d3ac63d587b7919a1eda3e6c8cd0f993abe3e788cf0f713ab645288830f653aae1d882bb069e0cd2754c49309a13a9e38285850ef13a961e8872f06913a8e24280689d4311c42144e9f8e0a1a6474ec1ef0c09081e18682b906c20b2a0ffc20703fe0c2274dc6ff0e022dd2598c3b107662cc274cc5bb0be5) (ReplayFast.packedGroup 6 0x109623785d30bca109481a85630cca11aa159c5370d99056e0378ef104ce40f40af815b1f1607fc1fd82b2a1df09c483a50ed912a21ec2e450eb88e619cc727c7530e9a40d472786cca1d3055484450e7847217aa872c4730bb2173481a85610aba1d347a546a98c7e08e435450e38296014a870c5e920b9437e23e8d3ca15f191411390aea1bb1cd433950db8f56010286cc5e90859435e7ab867aa1ab01940ce80688efb0f44397877ca1a722343e14f578bb23d5a40ac5c9111e2052868c45708c619da867c899101d43362ed8428a197018c01383088d531aa433b50c98c7e1a9c33b50c78bba07cc0ec50c584be41d2861c51f01c1430627080b8a17f1ed401d50bd8bba076285dc845086d42e635690b78bba19da85ac24920e942ce1e6902681d303a410950b18dde1d7a857c46f0d5a176c33b50ad840a0cc21a4c731069102ce05780b3003142ae3db80528fa31f443dd8052a15307cc14150a7844a410a852cf0d0d49428e2fe843ca143147c40845d78852109c25886f30bad3b062408ec0a13f01543de87fd050542762618426a1371cf432e509989b610f284bc475025a3f6a7e3c4811f8d42561158046a1270894023509188e20122847c2251db942360928046a117223444a508982223bb2843c5b50b1d10e635285910bda133421c50858a32213a841c47f0056092403450818a3e037a83fc0830031238641188e09007127c401507d8cba41ee229854ca0f304447d0507791621a227f9c7cd0a3e3fcc06e50738a321152806c7a911bd401e28c88109ff71f3428f80e11fe7003c4084f93819203341844f6f88fa10fa2fcc5d10bf216fa778c06f04ce1214033483588fe00ac7c84749906a1d222ffc47f005601a2263cef1098e10b4295852d0baf175c36641f18bfe07c27b0c03d000201527aac14b11723d3600580529dcb18dc128868a9d5316cc29484810b253a6622784409a7b17f422048e5805620b246ec47f0056018a469c47b0a523d32468c2c31a79233e2408ffa919b00cc7b0479d80361e72405c18110150b2e36b82ca918b088483948bd89023fca45dc7011ea922e601b8f6e916f1bfc74c48b588f63b922fac6ff0be917de37f85f68be31bfc2f845f38dfe17ca20fc409083d108e2048422883b102420e44218812108219cc2bb0671134638084d091531c0475447118df61c42386c6fb0e191c3e37d870e89a71c04269476f8dfa1dba3b6c6fd0ed910e6205843881c700dc07140db806e036a070c03701c1037e01b80de8867102c2194437881610da06ec03701b9015e01a805685a30ae416842c985720b22167c2b9059d016601a805880a700d40294435881610d201dc033007500fe019803e808300cc02048898222403241bc485200d20b623e8f92904720dc41147f9906e1fe23f8c8370fe11f2e41b87ca8f5323143d4479b918a1e6a415c82d10551f4e41687d28f7f20b43df4455919e1152436c88910d9218644488608faf22243eb488f916a223a446c8d3116d220e46988d090f7234c446481b91a6206a3eac8d30fa9009646e80248fb323743ec484d91062392414c8831051004645e8010908f22f44234811919a20423ccc8cd0f31212e46688a89093233443d46bf91761afa40ac8b90d7d115642584549027213422a481190921152178c81505e1203e40982f08f53204417847a5901e0bc2012c7a500491e6e3d4802480231e6c00847998f32004275ac0351d693bde3828ef69dd31c1477444458826111221ec41308791dd638287748efb1c143be47778e0a1dda24ec4150939109e20884268ef71c143bd4e9d8e0e3a72302c7070c09081e37082068887104c221443f882610fa2dfc4170b7d10b6208842c8857104421544e38e12138a263c411098d40f6242903ca0eb08b47794e9b8df63a6a750c4111d4141ce037825f02aa019c231820e9d7f127c2ae48af80de00ac23f8ebe915b1a2c2bd88ad10ff22bc43f50718442083a837c309019a0b5c04a506d84420762835c5fb0d9917ae10181d8898f11b426385eb085941a623e846aa06b14b481a506783e641962e081d89ecb104c2258f64a0c711ec7a6506188ae11842ae48b1910622c282fc5cf0bbe1b3282ec46d20b7104425d842ca0b3088412f820d041e118c327834900cd415e3b3868a9f1f120c29485b31f1d415620884511ec93eae2428faaa0a71ca410950518c6e1a2a775c0711dd5413e24085290b66163a450c8a10cb53bae23a8eeaa097112400d904b0919413608b8760a097214c3d6803aa093168424750478dda1d72822c4111ec9410e3258261041d41063a2854c9d730bc435f8eb9101d40fe1028308a07b00a41398064a0770c8404a50398652025281bc165061140d629586cca02704e45254dc79b8e041c8094dc79aa204046e3481785e220dc40b47cf919e1f3a790c22b1f95381632682149b870c24014826900d121ce79088728b7b18cc31885bd0c0935ae372875c9a7f370c6a68d3f01fe35aa6e1cdc301f604246e94dc39c0a040c6e147ad919e1eb2727c41508d510a620884289c97392c39e8e4ea067085c7e55031842a3a961618ea4a05f27744f5878513cd21d643a88af107d40b60098062a05740ac6c681051a8d40ae080810d1be140360aa8fbe9b931cb43bc4d538e8a19723fdc7fb0509351613683089a7b)) (q (ReplayFast.packedGroup 6 0x31c17380bea24300bc890513d805a44f2953c471084d4a961eb80f6a5473d543d552a191961c3a94fc52908f616327f3c2a31fcd4a760808f54a537472424752998836124294bc2a9080512a624984a8a52b478c16746658f5a1992834c41320d13ae62dd8eb8a52703ec9155291805611fc21f5151814e4542851c47d21454a3e1948400a51b1c3c43d88c0a517211c2465289853a100a943c46d08594a16115804aa50704d404e52818aa61bbc3ad527f8b0a0f5c3bd527d88ea04dc027527b8df60c7c05087a882f30b041628178a4f304bc1d447f98ff2226a056cea50d4902a605680a9003149de00d803ca4eb09ac1378308a4e72144246527190a2123a7aac7cd0f6e3d52937c7ad24db214c246519d8e3a0eec8ce88bea4d7173481a52698e121c0c28748438036210a058c0b10031499e1e983cf1f71236e25e9034910f236c44352659efe12328cbc6d7232d498e3d188d8a4c3006c7b3841ea4bf11a4230925d8e0e1c1434d525b820200fa92cc08101291e76204879c95972b4c5658359159922e675788b8a0ef027404b82c120ed10ee271843b0a29495e31b8810a15742ac3d55255827613342be5253843a1972928c13b0b1d493e01588b4a49b147c2a6524b8f5e1eb441e8853083e122c24f85990abd159601184368abf157c22d8564a49303ec10e803ea46b1eb43db92350075491e00d91cea48b1d9c2bd5243826e08ec0264f979f2e0102920c023086948fe119923d8c8a084a43ac41f10ea152a91dc477009148e67bd848ea46f11247c452358002014a919c45d24630d04109522f9efe107a916c1032457006c01d5229802614bc090846b01ea082c0275227810648961a080f49e230b3c78880c2a44707940fb467d8c2e076233ac67508ba19f2910c0a3062203043e087c31df23c3c26886b505990316050818901891c9e392872708d5487e22590cca43b0f043b6521b84ea057c03352198892122a90bc41108da11aa90ac475025a1572909c64b20e14846391875aa41f1b5c387520d878a409a905c1b907261002904c02b08fe0192903c6db062e48161b282cca4070f5434b8ef6a4031ca481383cd20e90fb63c183b707d947fe348877aa3fb028406051fb89123d7c2bb51f9891a472402a51f78e461de27f4c5191fd147d6294848108d547ce2f185eaa3e3166c2445059918a41628f7c22108d214bc296820f0426097481351ed8b4e12228f5c6350e6a19e28f4c55d0aca145c39a91e79022227432e4897912e21a42f986bd09a147967c2858d07ae1dda8f1c7ef100d46368c68eeca3b707d48ed85c8a3c301bc0b081ca82b71aac0ad51df88d219da8eec1170a5e15728edc87b0fd54766234855ca3af04cc02751d5895e12f488751d38a6a474608c8eeca39f042401d51cd8a5e03d2777c1111ddd439e2ee90e6a21b19f433b872522190ad610182390569004600887aea397120c0b08062a3931efc42d51c7827e014a423c84710a947167bd803aa387216424651c18cb63ab401e51bf9ef600f28dec51f08a93bc60b08ef0a377215424451b98f6e468a8dbc53502f546d625986cca0ef020418440d181a2025a409d077102546ce3038678a3631ca4813408b8032022c0ee51ab80da46aa8d7c3b904b146ae11291aaa35b05bc03151ab84be012c22e820ea30f14cc8c351a98a6614c42e9509d88e242728d3c8a510254696299846aa347008c02951a189be10fa8cfc45d203d467640c833495db14a40998aeca13b114484e5181898646028cdc25100ad4666233901ea32f0c4c38651958ac2157437787250d99464e22790dea32300ac8c7c413089e22d21e8c72f07a21dda8a2c0f7228a165a8c6c3cf01e9462e29c85370ba7174c2f286cca3131efc43c51878c9e11aa8c2c8b10f79460e0368edaa303112c213517f844a013a8bec47109761144213517b8b62156a8bcc4730ced45de28b8810a2eb04ec77651738a3a3dc28b8c5291d9945be20d89dea2db12dc8874d4584d235128b5c16f02e20c228b4c637109d459e08e808301e9459628c8578a2c718dc32d482390461afa8b0c1430a4603728afc3091fcb03447f2515d804e456e0148308a06f05a481b515988fe104c7665157a21e11aa8aac88f10bd454e22c8018a2a3124c26884a91e82219a8a7c0d1013145367a680dca297147c09f87d101b945263d387e903f1451e8008ec0a28b0d141a38776a2871a8430386a4a28303440658308a27f1f943dd4fa1823a3e8289ec02f061144ee2c791398276014a89bc14900a544d626b849ca267008c09f80fb2263014c758803aa25f12dc24e44cb88e61d4c26585629087210c01d512d8c963b02895c20f042607a4894c3cd04ed449e2ce8548a24b01ac773462d8bfa18b2891c4770466013a890c601088543f63a686cd221e43f288fc4cd093e144288ed1111d69446e12d820ea233052c02b5117812a1bdc04b5115878e0ffa7c8c4851f21444e25f809c9087210c21051118f721eb401e510f8c86443632086cca21710dc12485ed0d3d44263da884ea20f40d4366864308d543de24286a70c7e177487b510588aa21f2881c6e50ebd440629c834701e943fe1138676a19b11bc86650fd8bf616fa87dc085093943e63db90b51d6943de2fc90eaa1eb14b42979026a1e70924878c645044e083a332c2170079) (ReplayFast.packedGroup 6 0x491c08485a90f621eb400887e51d9e214c2a692370a321e6c01287dd0f8205440618196a7ab2f949ea8b9082af055c9b4906ea7bb48e401d53db8906058403344ad857e0aec00d80fb095a036a865cf8b21954f662578562875b1c2405a8308874f0e9c07283aca7af0c849a453d58c8a097c10753d3909621429e8c01b08923dfa7cbc21f1f2d3c461888f108baf11442eb514b81fe452a074c46901d13fee01b8ffa9fe700dc7f953638dc64d8a971c10325c548a623a9228a3fb0c448fe4f9f80663e7a8cbc313232d4d8636c9360a79f1b4c387525b843e496a15ac6ad056941660379058a4170c8490550c1805a430285cc23921710b2e15c82caa72f08c49cb535786264d5a7f1c06b1fc54b4e36b92d2a79b08a4918524388ea490a8f9c22123e548061c59200a41f0c4c907521b890a486a89ac5312269228645084209f5b120c7d652c58c8a4b129e5c4710859191e32685be8bf3191c2fc53c988c619e29e3c5dd0cf53abe88c8eaf01c53dfe7bf848ca68b11cc9a24be5845a19145f2847321ce01442ee9075258a43249e2c3cd04ee07f40ec4be597ca2f3a9e1c52f20d13dfe7bf8420a78302ac0bd53bf81f6040460c53bd88f6104c8b853bb8a5e045c2b053b9878e09da9dbc75927354ed63228678a76718dc34446838a32166c34192d51ebe15ea5f2cbc717ca4ec692393af8f5a4eae429931497cb4eac5d38f63178e2e645d08eef17aa166c28c93ad175e043491587b11d9e15343a08be4a75b489c1a0822308d2084a9d5cf63178e2e649d58ba11dde2f529d5cf630812006c5cc80350a324b5442987ad08aa00f431a8217043248c45d753a98b3a49129cec219273922d620988b49ec7040c9168f6327494e9e13092c6a74b0afc15d90c280230afc15e801b002248aa7a2cf450d354ca60419328a74714a49d0c5b30ab94e7e2d3848e9d7f4adc75f922a919b10244664fbf823a3efa9cec2bb0572041c1ef8372a2f714a48bd539b8a5e048c2b1433d822a0cf29ccc2230676097410653978c8a0cec1085395843a4e4e98a8f7b26752bb623a8aec9187230c40e539188f611aa9c7c1a121294e36239855ca2f319148bc538b89b6113c85153898056464a9c3c2390c8a42e29c2c46b1fe310547f85383848a19ea9c0c06d1f5546ee41e91baa6ff04647db537da6363ad29bdc5c122c54de601586b4a6ef192c3558ed4a6eb1a7c34e83d70c923a9a9b9c5db09864dc2777c5351ddd4dc6237842ca1b308cc76e434988de4362076c0ed06914dbe10b820ea6db168c24548e189764a9a3b6c08301ed1c8626d850c8d470ef4390833511c21db234ec6a308c61a728cbd3571e4e465a95cc59b24ae21c495c536b810603ba9b4c413005e00629b3c0711dc54d9626e858ea42709849094d3f8dc20b3253fca7f1a7d031e2b680c6a6c7150c254470d8da60c74386536186da0b329afc3c9016a05f29aec0a301814d6e40c8efea6b31b7416653578dae0b329aac71d1ee14d4e1ea877aa5e303fc9785351a3924462971c51f25c63d8c01f534f8b82127c211534d891a3dec01f534b803e00843d45349879210029a3c04106f6209e41387b0a68b1d6433c534391fe00627bcc32b1ef13f8e0aa81131fc60124009845700c54d06234922683df07bc13b48858f7e221299fc39708054cf61f087410f294cee084803ea3af11d48eb53398b32164a94dc5a725354cde141831505094cd610c810d007d4cce9379033007948962979224a6631d5c366532f85b6077a996c3091a8a0cec106532b82aa0454994c34101dd489e08d9226a51b4a342e3532791821c3a992c1dd0c36075a991c2d3040a075a990c11900914c7e8528fb8a63b1edc939531b84923fb298cc13326253fbe2098feea62f04dc23a930ea62b16a4247531388ea3f6a988c4670d494c3e120804ea61b1a5c357530b8e6a0f641d652f587c24bd2984c47f0056237421f813b099a15e2983c64b0d494b6e015885925b622c42298686a13311ec84c52f7a5ee0152982c4db253d451626d853500264512981c34504194c06801854ca5ff01c484952fd88ce0062927c413249d45260f183150766452297dc3cf06114be600f814500a54bde3de88b10d154bd63a083789ce3169c73852f382420122978c13f03321f843db805681bb002c06e4153810e054c07852ef845e04ac02352ed82163ffa975c2db03ad4ba6114820ea5cf00ac86f52e582363eda971c10301b94b86768803ea5bf090c96ec645246122b603180650276092445652db88fe216442888b1109215ec2bb813b099a01a422282490bda1a3296cc1b70342237296bc0690356019296ac59b091d477e22d91dea5a70c4c1674f978e8a18dc7cb52d185760eec40b52cf83ca4b362dd85f4a5970e6420352c988b614e42eb52c786820842962c22d0425205631b863d1029237e46f876ea587177423b82452191442e01187b7108a442c02a4ee1844a3b82960c477048e013295fc3df05114af628f80ff01b94aee085859f2573146482052b78036107a95ac5bb0c72422c7ae52b3908a1edc011924100a6133492852b188e611a43318562a55f087401e4ebf81f23afa956c5dd0ce94aae08490bf8a9a42fc43c52a980d6058446e46b58826112c45a44ad9ec600ea253c4ad0d6a129a173c3110181031e05388a8817f))) (q (q (ReplayFast.packedGroup 6 0x48cc67492bb2792343a9f6c41b0a9d4fae28793e9891e16b468643a7874e2f242248bc111ab104c0158f98874f0e9c46a8c849f5f17040a848d59a26235466c8d1308124dfc659803715da343c28f8faf19d2086c3a28f211a2a479e31b91e69f5f090405c8131261e3ebc99c8205265920ae1be865d1056229a9f2c87727c3229433053d3845e083a46accd908123c849e98cc71a2232cc68a80370286148c31b8811109e21c43e993191a1e167c07f92bb11aa4204674873506664f5612082db02620eaa9e9ccc71a22345431b93c922a6343c7cecce904363e728a9c11904824c3c023845b23a2016c8a953c988ea04847ed51538106454a9e1c0ab010e1d82816c3e90b4a06621d3c3a708321024224902d1dea143c684937f19623c8468593bf15da34129dfc0370a3e4c549ced25710a14ce612092eaa07f07f481f5067a62a3fcc428468b8c6e214c455848f0d161d9499c502d88920e9c20c84091dea143c6848cd71a0e0ba4428902d196200dc291910724ae18d468582711fd540b617488590ffa214c7ba8f211a1648cc1158ce704364afc8339162a0330d04114820c874f00ac81683a7231e40628dfc037237d4d1e0a185230af1406623f8447005610fc26f90189f3b4aec3a28f9ca46708bc08f9233009d4a6640d87a4a37f148c40951ad8106046404b51758106046c04a4d518a5e03ca1d3c47f088e00ac22085fb0bda10fc973807b1aa2361c6af8d8911ba482431b80b5049209b46a2918f09b205dc34488ab11663dd43ff8205074e085c10d8ce9279a0b4c32791ad03bd0e9e32e82850e6a0f641ef8ce904520b4c1d35107806e2eba3b6c5350ed940b623f8447005611042f692e7205a45d46708cbf231e33742d182e925b61d9c67150198456441c6a28205203145d623f8447005611042f692e722ea3334693918f1a42168c17492db0ece34a28bac02b231e4b9c015847f087e11042fd91750bda137c8df9298a56316b469252998c6e08ac88382491a8a1a2410288ab03b2075c7ba85c105a6196c10d8ceca37f46fc31b822b220e09246a28689040a22ac0ec81d71eea1704169865b043633028dfc63705d2216445886890492441e01584130456441c00c5175899a11fc0158ccf1a46137c26c85a305d2214c4288f75109245d422986350af204ec0a1806919763514115901f040a0d1c0ec91ad8bc21b328bac02b082608ac00c91071a8a08140ec81d70b820b4c32d821b19e140b6015807b191a322c63d92090c6e463c124902d1911459e8ca846aa20f17fc10680eb879e03ac0bb50ff8216167c95d88731ffd42ce23a93c2a05b1a249e982e891b7158446d855e9ec7041c0cc4ed18a5e459a748c5ab1c4b0f8c0cc4e2184020b5c0ef4c638eda04e2627ced10081311e01391ac987f147c081854c987b34342d08d069873116c2348678986b1c1c384802b088930c66188101021a37d2618cdd702063952617c4730cea4ac433d4c279c0e04347104c218a3e146465b4c1f8b36169c6924c19847a1d6433a4c17803630568df848c982733442d38cc8981f191487f450f889233120b7c5850b12143a05cc02702de137404080cb0171302e2cd85a71c49302611e9344980f11cc8834be588ae4f225d7c52310212e1e1598cb2970b1ab495648d58a9a147c28c8de891a3148c0a180de904f191412f82108f374a642a847478c8a097c96346bb85820b0c1d546b7858a0b0c07a45398b4616b474844ad88921232008c22d00222f945c8437b822e0554816876085db14bc91342e3823645d2159c08302360b6c04d40258a720aca008c5dd004a004423982e285d7084c859820e85c7191496282b783ba480433d4011804a2224012815127aa006c0088c3919d20b8c61040118a7a4f545f282ed057e1aec17586b705760af415c8651003610240198827056e004410c803d0f661eac4148799273a301c9df837306f60f843a3904b0f362352008c01b081200cc60c8c0b277e12b401d801102861eb400e8c4f10a612348258447116a311a15bc52f27aa209c239801b010604747df80f502ca0adc10c803d0f661eb44148853273a2e14247848d0b321124468847f183d0ade15b8b8720ea220e0ee82d71a89209e00d8409006630c460b8107007600443d6801d10a60ba461f848d2096111c45a8c348fb705ac7df42e98b46123a012c15127aa00941748c3919d2318c9a38f630e6a303c9f290e885d300940a893d5104e0ba47b187db18164d1c3a08c148fb743a422d84690cf61cd49a38bae85d305fc5f282ed057e1aec17486b705760ae4328801b1892086401e87b30f5620a43e68c091826040406d80e106f60dcc29183e1029e1d1c44187da9813006c2048033057a0afc6248219007a1eac3cc801d21d2020c2328018904f006c6188c3d1812043477793e1007500960a893d5184e009461c8ce91842491c413939c804b4f540a88c2717ca00940a893e90f5a214c24785a70b5230ba9f4c01b007a00ec923837118314f9e8dd841e981330247b18c3ca653049c0aa9328a7cb116c234867aa7c7111c45a53e18f5a30fc42992d4a7bf16b4247534785760ae400d9346804b0aec15c801b184e009460b8c19268f08640869346984f006c6248c3d184e0b8e10c939d104e00f20a8c2db03b900967b182ed05c60bac17484090066) (ReplayFast.packedGroup 6 0x31e4082893e919f120c0b08eef00d231e42468851206e09c464643a7991601fc20485b7111204a40679283097e31e4830855f18fe025c04e80370e6a086c00982d705c2233c644852323ce32345c58b8f04e23f2c0e783a6919f058429488cf0b263eb477b4b878b42323a427c15520990e9e0f88f9481c31c0c289407f874e01fc0709152907f1cd42af482b82763efa3d2cf3b0f49128e31b84548943128c2508eba81c320fc66c8d13198e3e742048003000a03846888f21045634548eb86371a1e20ac28c859f200e0774427889d10e217043e98c47083a1964674849f0a8e45845c340e1800a000c2048aed26fe343c659851f01fe3c841158d150c6e2044427882b113a1f4c0ee80e10b820ccc8b1865904361cd49ea8ce89f3b344c66384210b823c8468a8637283e34447ce93191a1d3e76a0c8f9ca83f344c204937f19662bb401b8d0f0a3e5064674941784361d148f3540f83e64feaa05c44f2611500e53e8a9f27930f2c3bd530b889e500a89ac1f303b520ae16382db19d2086c1ef8745021620aa259c4b322694a0e25f9282a2a701fc64250a5a7f633a2056c229015a3ee2143c64b04e2429480b407f874e01fc143930b1e42102465f8ce10c6e502c66e936d10a2441c655936d10a63f649e48cdb2576454c669540ba8162bb466d540b881216a42448851206e4dfc655537b89ae1b32985c28719bd4c1e0a185230af544d60429134a1a71704869526582624c3a808d2d110dd3ede22e8fea9a8b13349a34bb581fe4582143c409050e2f7c5d2848d10a63f647ba931917a616a46238bb5260e2f8c9df9233173d0a1e1438ccd202233247908ccf24ca123431b8ba30812214c4289037195204640418fb7199641cc001841f0842127c2e08fdb20fa025c22e8205019635147f55037806e502a808cccd1e42333c31b93171982086c24688531eea197439f8cd09e2300ac1be4bd98bfa1112143cbd91e420a1c246437d89b61112143d31910b21ff4429837d00060a1c80886371e22503c67850119eea102422a8517202241cc28f9037043633b49bd8caca06f102432e865b0e8a170481b501199d6505c10d9010a153086c3a288258c6e1972143c85310b24c643fe8fd9104a0a1c22986370caa34742d492330a9a03fc65d42879eea04c4987845d05b609049f993fb1fd617040f982490cb24c2c1434825904a3c4412490a927f520967ba81710cb50df642988592632216c3f387fd10762094204841f08421b7c2e0941f282e16a481b821b07be0df281bccf117624efc115907d195a077419181fd023240dc7ed845b23a1505ea0b8ceaa83f10842e09418a837170483e541784364afc869c1f320fb08ac0ec4f118c6a3faa623c21b0e8a2f76085907c86fb1d14976810b03360df40508f1097b310247908d27091a214c3e7941b0002000c002822b23ae346ca0b84530c6a407c1998bd91a12104c0158019010632e407f80e097b318f4229822b23ae346c2d4848d10b61f9c428884510b21ff4429883b0f9e3f645ee8bd9086a10dc2f78681188e33bc1ef92ed02160a1c053854b0336128c249831b21a6030a623d3f3188e50762e0841ca837123442c87fd10a620ec20484210b82506467783df045607640f9828704923fac8eb863508ba346c7ed9417023200dc65c541984820542a0bc45520e6145c28f8d2119724dee0b591d0988f124c24f8bdd17b24c5c62382b31a36029c65c84a302863aea623d3171a364af462350ed8b7643b42f94c47856632e203fcb8f00fe31f2386c70d1132231a03fc07f18f5243e0f982d703b505c62e093f280ff01fc645807b074e10245c58c8d0c6e123442c88510ffa05c4124902318fe09b41348229188e243c031802726463512487cc8b191a18dc03d84092646243a623c46309064f34a0b490f97160c2481b8c47282d05c6646848d10a2211442c87fd10a618dc03d84092412320c9fe801d086a10dc0b88fcd08c6120c1078215191208a43be8c7f121e1a14811490f921e29a42b8845482e300a4013848d10a63dd44288637171610240b88309207e4fec16b8c7f03b6086c9bd417182e205a4a0bcc89220e31e203fc07f18f550564468895116d01fe138807b207a12141d380651f9a004c0138fcb24ce3ee410b822905860c2424688590ffa214c41d8333027631fc95f807f03e60b5c63c81db01ca17049fa809aa827224c45f870ea60f1214382870704e24c1aa08c7650d49503e1249022a20b00dc2919105268d50361ce81daa817147c92b52b98a324ae28cbc365232d50261208372a80f0b141608098a80b001495e54038d5e2a1a1b9c131008d06563e792bc81b71334000843480ff0f7c42d87e710a620943e780fd01b60de40ca837300fe1b7478854018b86422a1bac3e10e7e0dd2811c21b204542ee42880012175215641e885509594ffe00c80811a894ff6032845f08c6120c00c821500c203ae05780eaa7f708a497553f182864fc29fcc2291f954fde81b8fbea7eb127c20e50838276420a9f9c22902a14a0e16d9282a7e303f47ff53ef84ea17fa1d3c3a7108242865e68c3588922f12420c47f186920fe41f8ecf1072210466c8d13114a102479093ef1a2a18dc9f88cb315da00dc8508d0ea7e348cc9e48ce91a1e354e10d8d52a7df344c2048cc71a2a344431b91071966)) (q (ReplayFast.packedGroup 6 0x22d2012c02501ed40b638f908aa053127c810d22f09193e5e0868f969f97178437881de9e9711f42fe93769d7f1eb441d8ebe9e7712f47a54ed7805610fa715c1091b9d381607d81432059373e39e90289aa31bf437f86869a7b14bc0918560986b0b6c8ba4bc38e260b8426286f8975f085470290208edf18dc8e0424f826a157a069c47f00560e9c2278601087e137c069407f849e01fc66c460b822e354213ac5b7097e157a03fc07f0c16093c13a801b255e1ecc452821d1a2a18dc8b192530b824fcc674873f1a2d09d603f801b0c164abc3d9882904ea0874127876f002609c47dc8fcb04520ccc67488871a1e043497a8d16910f033c25f8f3a8edf01fc00d92af0f561f34242824f081209c47dc8fcb045201a43b7833319d204ec0aa845327aa32ca3b7d16100d234440aa9107196509d603f824f110e093c305807f00364abc3d7883d007201ec81e8485179a2f243b785c10846127c5d78013004e2f0c7e6827522bd2f0e5e48bcd1f96499c0ea914f06112ebe01c807b1f21221e01c807b090a2f345e48f91004e40fc13a92671f991dbe03d903d090a2f345e48f91004e076c1388fb905ae4bec7e6460b849e344a2bfc3e903350dee18f870e85a714bc07b424f80fe006c2048baf088e11241278cd719be00ac23f843f088222d49c4860109be17b466e8ce106f60b4c1fbc637006600f43d987ab0f5a22c492b885317850b4e5d48bad042e087c66980d3a65a0b4c1fb80d30e2a42b21bdc03900f632fc90482e90492216445893b285b300ec3d6885305d1093e03f8baf088e006c01984091b9e05fc16c802b08fe11042f6837b043a4abc3d987ab0f5a229445888530c16123c12785a10ede1684424847f005611042f6843f099a10242bf476f84924ecc695457f8bfe04ec0aa857f0ad2495c695457f8afe114c29186871975093ea10863724ae4ecc32e86870e36093c29f87810b5f1dbc44385ae978738ac247460b88fe111c0158d3c86f7111c00d847f0056110430088b51a4210fc26f884106f61eb4429848f0b4234a21bdcbdb007a085c10c8cef26564cb4305860901a60fdc1bd42d980fe2ebc2248dcf1a120b6400d92af0f5a214c3d988b1114a1eac10e8bc3177e00cc2048d0b091e18dc92b91630b32197438d85c50b8614fc6828c351a0e15a429090510d0e22341268895259930d628b863717862efc24181610d16164c124824d0eca45843438013259a213c44a8cb10a4a223216cc07f00362ebc2248dcf1a124abc3d6885305b230f424742d9889217e42428bc1186a00e416c4e459dae4aba6e7c07f175e111c00d80391b9e4abc3d987ad1162214c03d8e45005611fc2209209271217b412493b3199e0ba4a104e45975e112403f801b1b9e4abc3d6885327d538ae2b486869b9f01fc5d78449088e00e46e7807b1a1233346939209005611fc8c88441049234842f685a305d2216442888b110921a2422993089b9f2ebc2249152975f01fc99991e71b9e38ac9c48ce10c6e305c10f8cd3265232ac0198409091a21448c88baf19b938ae999807f23ce373c66b8c17043e334c0b893d0919f033c4674dcf8036123460b8853042e1eb441d803b084217046e78e45021a05447154dcf911205446e781011c55479e03f9333007201ec8f3930b2849509e2f68688a84b00cc65f8cd72096041c07d810919a632ac1768cdaa66701fc00d926f2665508e097855ea8434644691541f9f5e1082a0cc64f041d4f5608080dea66701fc00d848d10a61eb441d803d084208642e0932ba7e633ba937d26f255d199600d93d1091a1704429866503b1479e00d9332a37f1c542894f9d914a458a0e5c125012901fe03f8f9d03954586241816100d1072e0e58c849ff34f341a0811508d203ca16cc41902c209c47518013002a0b6423c80cf09663fe426282e101310b6601480270b6a05842fc84851f1e14a426b8593117a1dc4184903f0d9a178416c48138c6e204a8a9d3891a114356266813b22c942360318013012a0c840e14fad85ae02720e5c07f1f3a072a198c2d706613e76035822b21193e5638487050b213e2e10d87450cc12e1e42991f086f70b5419841cb80fe072c6458f95088e10647ce8fad005611fc22085ed06f6321c646859b25aa4b6c3b38c8e86f711fc01584410bda10246468637170e48241bd8249237e31e25c3c63708fe00ac22086010bda21047c585ff04921a244588859170e123a7c5cb8b0b6e068c7c58715097e14527d6c4191de93e762238ef5005622d46444f95888e10649738ef48397072c63e40ad84e202b47e54f3b8252025a75dc16104e217fa74cc0cf16cb049c467c2db013920563a281050a990e9e23f8e98865b028c45442878c7620520e5cc8b00fe106420483a708f2321c4678013003a00ac64181cb191247c442988511eea211421b85ed050e323431b90371aa631e49958c7e850f121414341cb805201fc0678c871716322c5c784090906058477785b518f2147c75d93db039607141e381272196323c20382d7065a169c39e81db16ca18645bd4ebb98f200dc241802b1906007402e848d10a6214422a84a3108a18d46469017041e10e41148ea4919f233c644859b23e2214c4288f751d76323431b90371aa631e49948c7e9d7712141388fcb1f723a8c86a92d7045203b40aa8c7f1fa6) (q (ReplayFast.packedGroup 6 0x16642789105013a32cc16a93f6a68f33a48c88d11268e50dc7b28d0ea86f087c08380330c6e4aec4388879200e1ed40038040a68f087c0838cf7003651fa0cac59f028644149a3800f032a21f2a17c10b285d4fd610f83faa7d3001c01d5083a766420c2bc528ba7be0ba4692515f8dea1b32745ce8b0b3e3a12897c7ad10a64fa2852c4d9225d143e8d580db28e2036c63d8cc7085e143ca3e8cc28a1f143c85640dba356036a7c3d03710a112262e090fa81b747cc06d842f09123bd4852844919f23e1c101915e9f0f1124a37933a8913036c7c382030912320467c81091f12214c3d6803f22bf457c8628cfca2bf087c9fd8ce48913102c2448f7b215a431468d44898406321c2d490c5191618dc244885310a23dd441d903718f24a2c63f915f056617049fa528b8e8a49ae8ba86589f0f3214a3b8cf6914320eca0f40dba14a439c06d45d18bb249aa06dc0db0ba2322a421c01b089230522e8ccfd0892080c2e8933319dd1746083884281b7080c9fd80db19ca31fc2e7c4492159036e1018637085e41b42e080db1dea041c10f8f87007d036e110820304be41c43278467286e41b42f085d101b6087c5c785cf0d9a13340428019003a4a2c21a40db84060884a1b906d0b8218dc32d9475113a2e3c64088450b9e036c4505475820e4d32852cc8519ee51d400d90a5020e087ca3fc0410f6622941fd8d16a8fb178c87d547b810604e287dc4c30bbf114421544c984be088c26445cf8442080c83891ef03ae193c32682e10d9a12dc87d44c9826a4114264905d08da18642e785df0c4240d41568563072a1d44042809a884b11bc20881350eb24114264905d084a11842b1544d84065132a3cc203286d2e1e8398b86a25f02248975477a15a51d68628d12a8e7164c2728596a3cb118c2d884d723c951c68628ccca2e3120c8b8546f8f5a214c9ef8d00a8db16b46804747847a1d1aa35c51f01fe373a532ca9f24fe2992a17c7450aa14036110942e87bb0f748065469a356355a413c227104d519e07d82d8a737227c8b1437384760dca998c5b716f934f63ac84731a7930be00d87ad107600ec210841f01f230ba69ed39b09ee34f27bdcf7b246d34f63ac8d3c8ea31d4499845398b5214e2a32c5ab1cfd3c26111820e8d8b1b147845463a47200f2a30c12705b60e927fbc4b7010a025a7adcf5b021203ec65a4e5388e63fda13ac1270eb209d26eacdd5020204346f94dd59baa040c72941578252055a981d1b701e94af612e93029e9b04fc7a692bc985f170424f8c2ea4f3022407a41ed803207b41845009a71634723abc52f025e0d0493c80f50ea21d5c04490090425517e0818f54a0a7414c1754721889e1c8260fcc1f1a32168468f545d844e19e29d0c52902524e82627c01b021a313ca2c545b8b4e329aa2cc7411fd11c862da87209b3f050c6cf545788d2158aa24d0e7289151563a08550a8935124a2b810728a9515e1018843a2ea210aa2ad449215a04040868ccd1972479c68d54538106044404a5451827e4af274ac5ad1d29513e29a9226a89b17748af51bba3761082a25c5ad1a3d51269998203289217748365449a15a33baa23c75908e619eaa22c61f0ce93d6e7ad8cc8a887049c52752458a46052c92254418eb230baa1ac7b728693c6e2b2924123463ad40f38f5d1e36031aa1fc22104ba0abaa1ec3cf02f550ee08d8eeca8731c1c3818630a86f0b040eb54359f7e04ec8d14ed58c963b5224ec49f09393dee7bd9246a44b048c9125433820e0424675515b86fe100280cc25f20313f5e1308fd6a04f0e0c04a40eb844241c410693fb03ae119c32783cf204e03ac00c82d702ca456a963d22708d24b1aa18c25f0bfd07c601481f0a0cb085c83253db8eca29ec3c38789152d478668b84491a19379e08681011bcd41be088906e87f71cfc412426380de4f6c13185b502c23e548e5802909060fea3b7c221040650bc3b743fb9f26432c1fd91e0a3874ecc45891c2a85f01bc82c83f904be0aaaa16c15920c550ae39e88248c5b17f48c9847d214618b431884d90bc21c54800942a8edf484c3b7542b9e8a44f2a14c223208544ee7a58c9a8edf44ec3b78d14a27750a4856801b08921dbc6528d0b1a5600f43d587ad0f6e214c24785990b4e168468e8d230a5211ec8c784db003a44ea3b7d42900361dbc2e085eb844217aa9f0d3e10f653e767ce87b2a853484c10f933319d2087c9998cf3215a111c224821f042e33c4673820303b21704a148ceb0b4e1cf4247889f284150a606781290b6e12fc44390610a2a004c3048440a84b058c2c754238ba2191a257c7510eae40d436684af09b2418424e8013087d191e2fd864683f707ec12d82aaa84318dc32c53eb825209d29eac6370e7a19629cec5190a914dde9ce848ca45f17b49d950ada15a48bc856821f21494cce10193faa65f3e4c28987152279429610190a4a15b1e742e0820322be42b297dc5b7284542b600d92fb007a1ecc4528c1519d21cfc856865ca65b0fe43b1530b891a472402b530988a61522837c08320dd4bee60a8d16a4cf0884109522f842e080c00d81d90b823dfa8f3c083110d18b6227862ca3830b5c89e51758b8241b20abc52f02a6055a8afc235265d055e094852f2112020c0ab5153893e41e28a7c159022a0d047fa50ad8c6e484c68a508ba27a) (ReplayFast.packedGroup 6 0x76aa63cf2324551a0e3418056a98b51d476254c39d4a450aa60c0cf098641e290ac52924293c6e3db88451e3552fe04181190a6a04ec07854bd82920ba48e4919aa12701c484954bb8ada33b290dc0350f6e20440069136a07b1214035903d2436432aa5cc40b24ad52de081813f1fe61eac8e78001000a452aa5ac16d068a1db2a41c85329062142a59c13f159d173612291d6832b17340ca54b180da01faa57c08520bd52b632485d6a127049484954aba3f209247f554a3890a528a8d3c637234e458a7bbd1631eee3b12a54c69b1e8a3722a53c3e919e5494e31b9252a94b0ccc96254a39f22192c138801508d6019c0768fb88ec312fca4a443f805a021c21f80b50ec14e9e11193a6a94308a4109549f8706084aa06d40d03b1527634b83d50eed526e5bf949b17071e1c5c1549b8efe2d725c1c78d1705526614783272229525e08c9122a92b14bc08e855ca92708bc2ca54918b824f2aa47cc390ac1523603f8074a91701bc287548998c63fd29c8c53508264e42a43c24724f952160929122a9071f3c3db8f4ca903006c20480330a3e20443d5928a91c3111c470504d82b2413299dc3a3080d311e2d4931510a63f647ba8c469c57087499d87b30f622294767909b08a638aa83dc13f2345197e01f87b30f622294767907b0cbd4a8605092d12541465e3c69196a8ff0b348f181f6a8ef0c4416754158dfe16eca0a5407a7b62a629f4c6410b7d4ebe208846d23e94b0676191c909214a2e081803a8aff16ac2bf4c5781b6315a91ec3cb078a1cca892c0db11aa1dbc9fb8bb8a0cf0b0c7b0c22104193b9e015847f0881312e09480cf222530ae0928c0d85820b147a34c058472080c2ee81de8c63113c31841cb85820b140e546318bfa18c2601c47722492fae09592c097a3045c8334ba38c7e11cc8fa48d598962f6a1fec06b08e23b9a06dcc4b17b6036c1fe821d04f2312c5f5807f05820b1446a88530f5a00fc07c8bb90986026a46ac48d17d623542238c03091e2e8c2d4904517a1300e9f4848c97fb1ff481143fd87fa2e2a5f7c2c3202d2fae5c98beb0492036c16182511f722f825f5cc4b07fa036c13c8aa7042e2fac5fe8c2b17de300a5f5cbeb1745300642988510f5a1edc7b04bf1a3f2000460a4beb97e2123c06d8279154e085c5f5885310b21eb43fe803f20460a0ca078c0c97e3036c13c8aa7042e2fac5f785ad18092fbe5f78f6100ae1ecc3d687fd10a60a140c5848e97df1ee43de87b70f5a1ff4428803f050a06442474beb87fa2fc45f58bef1802015a5f7cbeb027e2fba7e6c4851f99467e8028198a3333a7c3184c4b85864b12606c2c3021203ec6258ed11819316e3fd803e983b085c5364ac1846229b6161923c87fb46647cc83fd04562b021fec0db04f20bf4179919f07fa4274771928b183a316c62183df043629b2945cee301b609e403f923f84562a9a8ccc2c32331467e84e82c1058a09040ee81d70c3618848cf801908264fa44fb519f84820b0c5608aeba33e012a560c0db04f20b0c91f4aa785fe0bf4161820d0426192c13b4185830a06240c08aea830b2b040c28aa6a47f083402e8078a36f0b0c91f42d388a6153a06dcba901b62e8c8db82d31725152e11b947885a7152c16980fb275e111c945922b00762ee40008005208a452c5e853af8a960b4c09f82fd060203540b980392892501c21782ff060201cc01893aea80f01cc5e08bb90896296a91ac853246a21429d7c8eb1f314a2e169813f0a9603ec3d587b700a600748d18f551782463c5eb4fdd88925122169c2d3085e152c5ed82ff06020b14018928b17632ee4208801885a72e6c2a582fd06021adc5d887ab0f5a1edc4298bc11fba0074169918f02f50b4e169931517a13f7616182c51fb92ec607c803f17b6046c10f8bb085a70b0c16282d297f304249d7803a8a97152c5c58bf90232152c5cd510d88e246025fcc6b71735152e886813f17a216a407f851f17f21f8443881970a9602ec24f9406a8eb1edca38c851262944368868b8aa8df08948eb4c018f6e49c42d68c00a36f50dc5d446bb826a1aea5fcc7b70f9a3d325f7c13b05860b145f58bef029203dc29a8bf88d6f0bf418082c3058a03bc8db86b6a37346e43d54fdda26e014c7ee8bd6a86f0b0c113923ca7ef0b042f1820303b5036e06d8ba2a7d31f245dc53478e6a153235dc7590d754a2e3e490ac81b72ea416188d51782036c5f082671f713f7609d8fdca21b04cc0bc4805900a0b32536c22b14d9441603f9073848e3e32833c52f0d6d406609b8759048e1aea76bc23d040617745c283a103bd1806239910d0ea619d20cac5d9180d03ae287819501d61804641947d19ea006c76b93b11a093b5e3ed8cb101f644bc01d460181d606542878c830c6e00cc68382e910a61eb430090551a0a04249f490728c03341c17488530f5a33d491581072666339a2afc2f706061002264c0ff20cd03ae075819480130024006925681d700ac8c7928b10b222c401583a70bda4ecc12485ff0056210420982031f3203aa0cac50f1a0632148c893470c6e34442af8bc908fe210422684c91dae343c2668195203232ca2afcd110c6e33dc300855f1a1d18062048033200e1eac923455f805611fc67b90ad088e110430085fb1dae10249a38637026a13346888bc91082136425f87510abe))))) (q (q (q (ReplayFast.packedGroup 6 0x551e22c9264aa8b4f5c0ee55438cda2792aa0c5dd0ce51d3e3a787551fe154fe2298658a24f146439e9126aa7b08cc1388ef2a36308cc23b86450cf6448c83a92c504da04648d8553b80d62faaa9cc47702324c84a988078aa6f047c11d85948523083c14893fa8d0b079c3428f5caa6b0eec7b8814d0fbf1f7c410553383c609fc0fa406180de213c0aa801300c148a602991c91f1147ae792918f08f648a222acfd908aa47ac2a65531847e3e327f4c73d27ca3fa2a97c21d22c6227445387b70f6a3b0c00092aeaa5b0004945552b823a14bc7df918d02f54b269649088aa53414c33c52538c8a11dc23543ef8e3a0cda1d2c39708010cfe16d809b02a24bac042808120be07fc1f7833f0749177e2f185dea01f403c247516d80f25022327c21d22da33321a1c64f068652828b6c5dd22d912de042813505b612dc04d516d84324fcc66045e98e523c7a265c469099645b215bc64508de4b142f482b68c0700bc30184408a7f14fc9295527a39212b2004c251113a229c452800910961ffc42c8ee5050a1e2424751fd8c8a11dc85c48758036040c28f88749eb31d3c3664749806a20422d7c7810b5d0fb618c86d5030e3d648fe4191832215143a483ecaa4b1b54249888ca40b1b7490245338a6616329ebc3a11e3d02de1c993d6816302dc0585523872a0ffaa48c6df28ee172c4478806a91f028c0614f138146124c2698f1301854a56370929503ed46c61c791b0a8f34a7c7a18678a7ef127ca48534b848e04dc3ac948e9f9f3f3c2a58bb8a24b1704211454b91aa2f245d480db0ede2e2c2a58ba8a0cf05245244fcfa7ee2ea260ec0fb027e2922553c25f20cd237e7e78c1d11be085c55386ae983b307446f4fcf91be085ca3c4c2b890616cc0b08fce976311fc01592910c1e111246fcbc911be30ac06d48df976244945c543b783ca51fa004c637113a212c6a888a70ffe1edc1288ee51d86015c1429337076e00242b9934b0e3e237a5d8cbb111aa19443574c1b84a2427a5f8c3e107d2306a5f3c91117af1e1c4854aa797de2a9a5d8c6ab17622fbc91f45798b42123c7af857897632fbc5e48b8b17ae0bfc1808031058a2f044218bb097af0b0c7dc824917262f9c5f88c01091e111c2d090a309b62f5a41fc89f091d19263d98423114a127c41f8660892f16241eb80b50ef21b242714427889a428c22e8649084e10a424b905ea2af0efc05087a68bcb17948ab4b5196a2035c5894f6788ba193c2eb48c391861c3a211c01b1ece108aa90c7331fe1547e2ee86aea51f4a3c9a2551d878e0a54202551b878e0a5c2025519863a1c3aa8bc3b9066954562ce814ca96703fca5946bd918e23044478f410b961af4252429b85b60a6a6f8ce1f1b1a03ec6f8551388b2119c33d5511837e10122d7c7190ade0f0c2d7433787760cdaa87c94100314c4622f93109e5f3cbca86c31d03c607daa85c31d16fd542613d943eaa0f1fbc0fb5505837e100aa81d4b100f10a6e14d80cf0805540665a8c87020233aa97ec35f29fd2a3e22b845b0b252a2e5458a8f14d215ac52f502ba05633b2547c56d0ade2a3a6dbc25b25fa085269dcdb7289234eaa7fc78b19e5371608381011b89515e22c84650ab950fe0f18f3085370a6c14f829729fe0832947c45d28ad371e6e38ce89533115c220429b819e0a6a545ca99151615d45304e4ba51e392c677528f8e821cfc734429b85364a3c1e394ff2a0250fa14dd28f078e53fc14d820caa030a74106530382e64c0c07753fd88ce0852014c02927f953fe1e280cf251d53f631b8f9e8fe7206c3f94fe98e7a3fa282dc47520b54cbe26d88b5265e418aa7dc10320954cbe0b1932ea4a300d43db881100a6145c92854f9848a0762888c01b222244daa7bcf4523ed14de322822d258a19dc33c85e70baa414c3948ff10d9a14dc235532fa2424cbaa7acf93237d53ce09f947500a553c60a4919aa9df4e2c67354ed84c24072900c72924021d72a75c3571a7d2bae1158aeaa53f1cac3ba41e983d209da792c5b10a52136c45a9063253e00b47924f9d9f3a00fa8ecc45d23b102be78683d702ea05ec6e480af01e953a62ab839b080d539e3228210a9cb1cc417551a9815616140bb5073826241ca8abc4112352455aa49d4831f11509609894928e43136c23d80cf0b6a12cc227918f0e42426428984c50bf61c54366913d0a665092825c03320954e168d191c924313fbe23d8fee8cc71d34331875327094e8625f93a0a9af12e4a6b54ad871619eaa1ec129295910fe7df8ed1023a10fca1e54e181f65382a71c01b28cd49c692b9270a9c33d543d59292a9bf4b0c03f54ad819e312c9f585b70ec607141ca8321285b0f241ff53af8b6a14d4a1651a5a95a11c424091a4a7374e6c2475001a0024ebaa6ec4bd22f5536e32282eaa9b3116c8d2c411234a175aa56c45d2959535e8c3905ea9ab4a2c08192a2a9a714cca4e4b7f83c609ec0fa41fd83fa2dfc5c18b5ea9a34db48e49136a99f44dc8e482e8a93700ac904916100f507f63b2949a83e307f40f841fb844207ea5e1c5e11785302e2d48c0aa453005491452158b6648528c6c083231951de3719476a14b14dc85243a780560e9a9d3c64b274d2e1611c8b849847036c6114439890210e295ac5c5256946562349194a99b2cd49a98b7ca9971eac91554c98de2) (ReplayFast.packedGroup 6 0xeec557c0d7155d2afe1958a89036a2bbc5b78ac7018e2b0c0bf81a9161a02840e08b670a8a4fac6268c4916da18941548b2106362afc78a4ac786960dc41af8b27169a0a741e283fe81e70c440794abf87fe44541d78b3303c61e9a063cac7018e0a6c5a040c7818e2b24590830f0a0e2d9c1958501080213d45b0834b16c61b8c166880910c24d8c2548aef0a820e6c5b740c795922c84187850716ce0f1c1e483c516662c345a681e30a0213d455f8b6116c6031c3809010959318945b64ac783762a22173c0a305cd2afe05080a7158613d45b14abd859a1ac419b4abb8aae3ce255ccb6d05522a2255bc1c125112abe5579354808b0114337872d293a11a44db4ab588623412559cad315452ac638082f110da1352557c821155b1f5c0874aab863e4f3a552c0d72a69250e8ae80688cdf250c33749b787020852337c3cb0eee1cac9e482a921c201141cb89b70d5e19bc123846b090601d23e2c7c501812a8e1889358936f0aa41e580a5136d256606b8aa28b17011411782a90b16011403b868f0d2e3f322c5c58b128701141c0895890171b84a3f458b87960aa40528045072e43843bb89b70b151a56460920e8b171cac39682a92792162c597468f84621aba2c3c6ff03ce455a052c1bb1d79011615483cb21c24a241ff8f791ed205fc0e081bb03520c2c022868f0e4602942c38acd0d2a2cdc5828ab88d2b1a5456f8b0515491a5634a8abf15651a560508695167a1b4457d870e8b0f2cec55e8b0715d22d5405080f386de3c649ac40bd8f4202f2052c9430d1e0aa41e590e11e7a3da494481bb035201141ff830b03823de405280f312b24f22079c72d0e461c5c0bf85670ee21bfc07986af0ca219ac33785610b0e2b645688af515ce2aac0f285bb0dc22b2444885c88b0f202c2c38b1316a22b1c551c0a12a69202e1af83571691161e6798ce9155a169c06b8b1716022c6c37094eb24c61d2a052c94305520f2c79e90e107fe0bdc34786c70e5a1cac5a287230e2e3da494481bb0352011418581c11ef225649e48b090ace0114079817f0ac22ad42c384830d5e09dc335862f088e202c5518ab719e6334c0528aaf0f162ac2052cce901ae54d46eb8d9b155a02949604ab786be0d5c55b4aad99e633a42d38dd295472ab455183590595202e15d86ff10162aec56583bb01422b3c3d388bf0e1e483c3698ae2959f07940f38ad6959302849684abb8dfe2b745678ae103ce455c45f920e90172b244058abb15fa2c3c1ab922095772c0c55d4ac985de07940f3869516392ad623589b7802e02524a1c2a907963da494481a9008a250c4acc6971f71250e15483cb21c23de479e8f69251205fc0dd81a907fe0c2c02282f70d1e1b1c396872b168a256439193c90ace1abc337894308d6161c2418277156a2bdc4db8ac924422dd255acaff156a2c7a4dbcaf71e51250e4a18a37147226dc1af8f28968b1a448ff8605082611ec597c46b161319bc3574af786ae0d6457b4abf965e2afa57dcf3501812b3657d8b07159a2c241b78f28967322dc44a8f0f25a51a3e15483cb1ed24a24a4e8777035201143474b2f8f160dbc679468f8d1e0852569d35b10012b2e5698acb29fd2c0e1ab8f2895cb3d4c9074abba5fa2c0a55acb2f168a2b9455a81e3101525664ac8b3915762d4c582c0a10d2b1b5c06087c31e1e0b3a022c72f1e1a3a94a4e8777164a14d40098017008a1a524acc959160a1cbc7868ea5293a1ddc592912d002601160228ea300e94386190839107fd417e2d3956c8d3718fc353869a8a1b1454286871326f53c962d59454973f074410740e18e1203825cdd21321de01fa531d35125a9296e9278f24867f0cfc65946018e6a4ed22e7c01b255d132e3ac84ca867f03e419f8ca91eb6041c65685cf2aea32e400d8cbd0b5a55b49998caa8b9f173c01c8073173e2e6c3ac8425195e180425f8473192232a45cf8b9b0ac611942948175196e052452e8a5b0836556c5314601973e2e6c30044cba68a132c947460185b612dc12185dd03be189c30045cfa0aa32bc2e7905f0b9e1d6400d924b007a085c617926ca0bf2e7c5cd84492ae232c22e7cca9007232e403f85cf215a03ac658844725ce32ea19fc33f21c232d40868cad165317740a844b98b4e518a19fc0f921c232d40868cad197232f42d3873d19720cfc9f9822927f6186c16d8b2b165229cc0de81c1013a51843949280867f2e7c5cd8217043a32ac3b793f3068632bc82f84b9067d4d7e1a18f56a1c34d7c8708cbd195e006cabb8cab08e609d49d08cad196e0864abcc5a128c555de873935f81f232e49af8cab0ede55d682a8caea6bf32e45cf8b9b007209e410e9055195e006c03f8843291a32c460a956d088e166406787630e4212fc0e2935f0a1955ce5bc8b7b0f1a2d5aab8c41308fe558aab7c5a12adb48e49575125893e4492ab5c7b70c6e20440068ec2aad309247e4c2291f91459e3228231268940d681a9166aacf1c24383843caacb1dbc677556384621914766955b288d4cbe2db8529265d4fa6239875921ca236c2fd93e8aac3214c10b8c2eaabf0be417a817aaabb1d64947555b8a5611840ca5559a93e013aaabc3c5078e3ee2aaac321064e076aaa9c467078a55461e38214aa9f1d3c33c554d8712084aaa5c74f0486544a0a8c24302a155262f083430d99)) (q (ReplayFast.packedGroup 6 0x45bc4ec44ab882234042558ce315be3b840368ca7082634342558ce315be08fc571953123ae046468f8cbd290648da571c07119a12b7e2088d012a8e33cc2558ce308b245fc5718adf08262bdc68f8afd0232478457fcf89290632f257ec5a901f237046dc9025246e04644298da11fb2493257bc4ab19c61164099917e95eb2bd41a7835313252bd64c0835d13d12ba6233821292ff2ba44bf836d13a52ba61aa835913252b8e22c801508be01b4032804b00920a2c104823b11ee23d46798353121a04cc2034adf8956338c03880150826384c56f8da92702143c7134adf80e2104c709802315ce12ac6718467044a083c12491f88e1b008c98d91f8895701c466884111a022b7c13c8071082612ac357867f0e1a39f457a8cf308060f7c574821b11ee2b8c4c08043126d2bd62098279095601fc3868db908b22bd2386c27915be12ac357867f08922ba4679931715be12ac13c86af0cfe11245748cf3095a214442288590ffa01fc233845915ee1c34aac8afb08ca005c10b80430702011414280f504924c442f6860f0aca24e46de80ff1b412bee22c804b072e012257bcadf095609e4357867f08922ba4679845915ee012c02488f907460e74311890d11e6465c4854af7895609e403f807100f12ba613c807106960f7c201870d93ae1864313860f0c46277c4b389e113ce1c3445b44aba24612ac56f807104f241cc2018cf307be23dc0218ae911ee010c233811920a52ba622489d708ce116430c867a895701c413c8adf20e6100c67983df11ee036c232845908be104c63084ab0cc6448c233845900864f1a255c41318c201c413c840319e60f7c47b8adf01b6119c22c8e7b0b52042c49b8043203e3fac12484ab0e520d1c33d8de52a3e4bc4a9e8db88957119c22c84151eae12ac39a938295bf2b7c13c807108ce10442098af715d2384c707807f1926008ca554ae9aa8e2ba257bc41115ce2ba46808ae704f21164209844900fe36e457ad30f026e047c73d8de515df520c98a4ae984f201c4679840307be2792573c0710822104c70984491c1d2b8e679841302162b8c22493191cf52b8e20893191cd52b7e23384590bba3b2a56ed10b10a10cb67ab874d0cf101c61968adf00d6104c56e91e100e2329a56fcadf191d01c62098adf15c6360401180711b320cb468b846708ca117c00b848d23f2214412487b7108a3ee497491a3086e04ec2f693111e1a3a9495981b701e12b8e27980231a2e119ca554ae18bba53e2038c07119c62b742798ec50f6e21442568d1680e32b7c1968071191d2b7e56e841315be4784a244adf80722b7c68b8add00720cb4208841315c201bc8f08d3a95c32b742098ae124ee1eb442991e109192b866718add043a2b8403f8dc095c3085c5618467042617742338459295a077256fc32d00a201d256ec4111a011c462338459047a553a279c4131a190cb62088413065a4784680432d9a2e23e40bf8015002e221c06788e715ba23b418d80bf1a3e1f043e58ef911961c44485850309e613f49a188fd11f6166c1964add8c4e242256ccc7504f21054561935f2a952b5e00d8219215600f2569c017110d2b4649b89c106be27a22f2c46f0bc92b3e17c8f6c81ef005c078838d01ed2b360ac8ff4959344fc7ff4ac7a63a3b12162c2c501123d5a285c7030a152b0e679821919c52afe2db8072957b097c0304ab9a54e3a8424f85c127ca153a544c21d183609440008e4490bb113485147eb9eea3f642d3873d2612426a3eac7231ad51f0e2ac90b08e4b0c9c1528f1c8d730e541908297222917264d4878d134d12ae20a893713d23d5caa242ef863e3cfc1ab40ab81560f5c2c281771e1a3b442dc40bd86221b84167929510120bbc05e43578daa1c3a19cc0a1076a1e9a164c31b279d0626249948f10ba12aa063c32b067206240638b33078e0a2c20240c783120ce40638ac306562b24590831b16da185c306829f16d22dac2018405267e0e041c883c915de2d345a08b0d057653ac2c3880083132b240c4428f878e0a3c202418986560ce40c48357164e031c5618b2106362db430b951b0c1a2da45998b6b16fe0b242dd87eb16de21ec36c86570b910d6e36e835b05990b2618d839516820b241add1e316fd0d5e55c840283131c94544829d164e1ae41a58339018e2b0c19587132692100458683c5030206245a68aef16ce0d745b783570aae0d6a392c34b0672100a35cc34b0672031c561832b08064d242008279161a0f1c0508b3304062c8418d81e31e090d6e1a584030272101c3af84770e4a42e21abc11d02323b246314339818e2b0c19587130e0605fc54481b50352070455f87c306960ce45a682c3078a1ca41ff875d0ebe1914356822708e6439433b433986962c340508aef05760d5c1ad83bb01ae2d0459381cf053a2c8488a831b166603040f187c11032455c35c83388f872afc38980c715862a240d48b0d014207045b381b515de05fc55e8cf3158e2d045668b4d0776035c3e180c106362c840e7949904191f0e3e087c30fb21f54a8a810e959b1ca49008fbf1e3d2b1e0638ac302fe2a240d48b0d01420c4406087c31e1e0b2255ec0a1072a0e145a08b4d062203043e087c310323c3c55e4abf818e2b0c54481a9161a02840e08b67036a2bbc0bf832b16de15140798b41158e2afc1bf8b4d1597) (q (ReplayFast.packedGroup 6 0x242c9a183ff0f0a555448887231e593136621829f05ca01c43578c4d15b20f2c79e869721c2119c20b841503b608542f08f02989b104467e81c1121a312639f8ce498870e441cb8c1a98671a5c10a4c1b802e3d1a60bc017121624343bf891116eb02541948f1c96df16147864b6d802e025427d809a96d70a7c2338b69852e083a5a8d51d041d2d360388467041e084ca8e8697070a0cac56c4b3b852a41c256ccad9167628a43bf8a2696771e143c58a4695b3290c5228781144927361bf821292b3255449f89c912b2248a172c22d218e0b92349c41708261a4c74e49c781ae37424a6c43109de276a30ec9d7129a1874581496d929a2c0c30e89f6929b186430b866491af16b4a31488b8f5e291c3c48a268f5f1e3c3c18a288cc71e3c3c88a428bb32cec5218791144d13ce2ee81da85cb13cc328807108be41d44a682e50bb21c0c372896d111613e427484fd11aa1d3c7f88b6b0e461ebc29988d70cc625ba46bc41108be189430a869b11ae393467687671481222e445896d8bba24c45b681d89263073c498488b8e0625b43728411111618943148615138e27347f88723148227dc51a87890862288c2778a12939b30cc1f08c42938f2b043a7496d8822104c629874f12d9235e1a5834d12da270c4e68431138d222e00b866312de141c04c46638f1225dc901897c8bb30b944a6907500e2105c20985d90cc6480c74f83d50c5647dc2b38a3d06321e445118eb30b02256c50980a71dbe13dc50346638bb20b944a6907509e61944038846508b2105c208845f0826222c46f86a70cda3a7446b8979145e264451b8a450c4e16ec3c489f9144a2b64331874f12da10c450a84f109ca24a4504949113763c7c3948b5113a12b6620884130e1231542188a1491af0c643c38a3314761b4c2dd928c9117119c22c867716d228f22ecc2e5129a01c43348ad9129a19c42ec8467082e10542e3cf0304250b964a6907511ae01c42338459082a259c5a6893105ca1c1490187230cee29b47ab42e593ce19444f589e50f0a19a4313861113ba277c4eb89e10da616ec2e3888b10f6224c46086d30e1e0b9418f92cd123a10c427889da969b235caa1894c963f10c44ed4973948a1e0c521494da0ea25345a68209258925b620884131c5a0f84724494da0ea235c3288071082e104c4b3897b161e2c7c3c78e9f12ee25bc4b986a70c46185c93f935312d225c44a685670b021b642dd896d0b8e10c4053888b1df213525b6c66d12ed2dae381846708b2105c22f87291c9e440a5b4c78d0f0e291c3368a4096cf0f5c77b4b6380e22cec3c6878324fe29125b0c07113d2279c3bf878b13d649fc4ee4b5596a638a41f48e0296a70f841f18dfa96a30d3c6724b1780ea2c5a5a4c90d165f1e3448548d789e6119c46b8327165e235c5a48231169b119c22c86790c36544a5a4c8d7064e13cc233955307fe2d161c289658732084a498c46708b2189430f867691af235c4bb866d0cd2076246bc4f300e225ec4bb86a711ae25e43bf878b12fa25bc1e587770ef649fc38b872f0ace16044a6896512da029c498832112c60d648ce920e92630f2c78e83ff02fe06e41a58aa51261235e279897712f6194423384590c1a185c19589730cf625c42dd86d90b8e223c46b8b3306960e5c1c0893112ca1c743a585450a8e25bc27c896a968325dc19389e4967b06dc485469590f61a5259dc78d0f1e289259bc9290f1a2472599c467165f445459083fe964f005422f8065035201a2590c3c504292c7e4bd878312f92c7638287231fe12c6e18692048d4b119c22f8725064e546c35243ab9e7a1c940da83aa962f2434485878d11ed26664fc89fb0efe27f22e4c5c913312c3e587897a9627187c0eb47118e2228e2587c9670f1a25e2388ca370f1a2782332c9d713f21e344fd44f380e21ab4279866515821c42332c46708b208f433c87030e0a1994586ca41147a1e1c4f24665870a1992279c6ad00e2119c232841108be13cc17d83070e061c1492e8c5d148228f43b387850f0e316451189e51f6a06b42004b09853a2422583c46508b21404283855a960b119c232832b247a1002581ca3f147a1e344f24b01882233e257bcaf7144513ce356846708b213cca2e4afd921a06dc5134af7947e1e2c51e44f384f23f3c2794ad994821e1c51e47af93661e244df44f389e619962338227042513ce3568459082a1ca47ab8c0e895729043c18a3e80e310446808af71a522c0427987af095601c42098afd0d5a338c8f0807b11de23e456c86270cc92bf623387af08b242da57bc4111a022c0457b841323c242b257bc4ab191e338c3d784ab00e2087403d88ee95b331cc10e8ad91d192b9e193828e907b005400b934281ef119407b47af84521eba0f5c1eb0c091ebe3d78d17042e20f457e822119c520f62558071082235647078ae7182d1ebe0388d17042e10442098b010f5e384c4218e0e8f5f12ac0388d17160233cc0838af7042e10445828d01007e1ebc41e84130036478421090ad16052c1600a845f051a0a840324b038b8200fc3d688530f623b3c233845908262c0c2d48f7b0f36437473e4b0380e2036c5f48467082e117c69490eb1a3d2c062558c8e95fb33cc255807104f20f7c201807711ed2bde671840307be01ec47b44ab8956345a1c7c38f04252b8eaa681d695bf) (ReplayFast.packedGroup 6 0x14f41a6894d03121e3c1f643898dc207441a684a5071225340c4834b071a50343048b071066249c4dc8977146a0c5c36e83b68dc30d34419861f03a201c41a684a5071225340c4878f071a14f41f6c9b9144628b437083ec929b2c4c0ee4389869a119c1c448a380e2155c1d086f11e66201a447ca2310c71e4451e4807900e28a43c38a24900f1e443c48a448e770b9425287d5069a0e342ab81d100e2198e520878914451296381838d069a105c2088415025e315c3a843ed89de15545098a070926129443187a3240e141c493439d94361e44517438f8f0a27aa0e8c663069a07441c7834b0412277c172841119fa0e744d686e10e7620cc4f3439d87420e744f4865713010e3e10481d113be0e3429e834d05ca01c4208838f13d21b643318cfd0e7e195c4c083ed13ce1e2c4ee855513b21cec0e789670d7a546239dc9df135a076c9ab8611100e2784447893287db0e3c1c6846508b23c5c208841300e208241c789e905ca198c67e873f1c92183431189e1129a275a1c7c1d1071a14f41a682090aae15644ee89d913ca08244ef86df05ca01c41c789e70f0a27ac35e8723241e1d7437889ac871f277c36f860d13c216ec2e59155094d07461c6834d04120b9403881d1071e155c376875d13ba1c8c4f5878513ca185c4f3438f8412279410489e905ca01c420b8411082a104c67e873f0e76392462285e10c3a186c30b860712ce279c4f0877f0f160c740f2843113d627744ed8f03092e13c445189c083a30d34104834b071e0e8c1ce81d113d226b44b386dd061e0b3478788c10cc620cca8c89e6871f0d341048467071e0fb41c4c38929410fb64f4807108ce075c30f89e716061dfc4f58c75173d0e3e233838e871b0d341c6846704122b8c1f689e895c701c4172841119fa1cf458048a3929e4a8448e48338c2e1894a064663841227921c6c34d082201c4172838d1c9608a433146958822104c72c873d1cad198e208807105ca392c2338ae3082201c41728e4b08ce198c30f954d03b9198e038878d0e6a08242338b031ad625ca1c6c467071a0d341f6c2e5080e0e3e1d1838e871b0fb41a6820905ca01c420886631606290c67e87ed0d2a2bf43e3821708222d4c5aa839d071a0904a0689bd13a617049ab83b10cc2200445188a710323b3c3da88331c62356c2a68c3f22e520ce1f4803f1a9d1a565218b03039e074430889bd14621c4436b85bb0d2a172a3f6c07114861e1c52382091606119c6b5413d932601c45218787148e1c1418c86fb04122c0c46f8663144e105c20a897b03b2075c14086f51fe23c0c303871713a61c4415d83b115ea07940fa87e90fda20643d388331ee2545c1f585c9027a1a5c93f895e9ad7083c63ac467293a1cbc1094c73851a4c32031c01508be018c032869724fd2bf63318afc8f8f0a8448643ed869a0fb463a8189926a28c40c48c7303b506260e7808d12f6024c495831514161b7c0c48a27032628fc3068a39017e1f1c9114189925613bc0c48a1698eb0fb449a81d918e7189451f49358c2e28fa499c5bb0b950fb61a682e508ce101c372875b0e520e8c109434d84120b940388937069a0fb44a389330f1e1e244a4894b0dca4842499c3ed128e24fc497c507002e244e27c809687db0d34104893705ca01c418c878d0f221e1c4a4893f1296101c9088eb306961bbc378892f127624cc1f68913126a16e42b385811f8624f249ac93f037a23a21a6c209126e01c423284170822105400a845f002e31cc63a89470f221e1c49f894b128a154c38292031d661c8c46f893b00d203c449787511fe23a94378893512660d346e88daf07da04fc48988e9037a380a63ac209126e31cc1728071082e10543818c75127e1e244a2894b11be1d443ea4c75841224dc63980170aa6141c04b4c7380e2119422c85611292158c3c684f9128d2c2651e8a410efe28fa104cb0918e6082417280710822101c7258a3e96132c240948209121231cc584820905ca01c423384650822005c0d481bb2112025c04a832118ea25144e7895b01ae37846e8873f147e12fc2034d3b8f0a28f263ac3c516760ffa639cb09041231cc233949f18ea306c5844c7588ce2732639c391072e0e64590c071002e025404d81bf0a022bda584c4671612083c1048b21052a2422584cb2104122c22630c6ed299131662338b4498ab0e547694c53853a2d42626c119023604742009349078a318a60bc45900920a740274b21802e100c590933f07220e0460b90390809305e23395509643119c5908405078e083a590c40306420ca42338017204e084a104c46708b20824590804b0552100caac82091642012c154822f08052c86104801716d62c84a8d83290642305c99f8094982f08245b58c5308052c861048b6b002a117c590807b00c92c861048b2116d6100c0388c43267e0e441cc8077182d2da614f8b6896430824233832b2a362c8414f820e96430824195951b08ce2c84202404b88b22bec0258b33853e100a104cc4d04120cac14f8b330c2e18941c881da989b119c5b4820918a60cac2339115041d08261048c4d18a7119ca50837f26493136104846716d208246269499222a0c840eb4c4d8412310e233820e84130b9414f86af18862c9c10490169887310c115829f00e9310e14f82e50d5e310c62684070b6e01c400a80172aae)))) (q (q (ReplayFast.packedGroup 6 0xd341ec8b0306d61e340d3895d0306129c1da809109d626ec2088a1505720c349ac89d10e02029c4008f0f0e5e3c343d387d9106252742b3814f07d6092c2e444a783060dac07c8017013628241a8854713a20ec455740c1818214042838509071e27c2060c0f900e2105c20a8017222e025c27c84fd09d2222c1ce89231ee6283c781860d062e06344b787010146272450e81e501820aec1d88eb6894b1ea440e8f0088230dac07c8017137602541869359100220641f7895d034f0f5c0d391a887530f5c753438f827a01c41ce8a010c2e0e1e20d8a1a85cb04f430f8625041328b420d8a0683a7222c4f589e90f0227720c4c66313c904f625282e508ce08241b2813d03a6101a09ec189027a03e42328459002e12fc04b85070ab908261c38071071e08240c484ab0c1a188c2088413148e27ec51c8789144e13bc77e8a16870f01c41c78209070e1eba104c38f041201c44f589e90f020e1c4ee438f831204f407c820905ca01c42328459082e104420a801708260ea41c789e9094a1bac78180f513820e1c4ee85610a8a1a546ee89e501ae188c306894f13ae278424b8b1e894b062409e80f907db005c1dbc09b0a0202521d4c189027a03e417286e50e462c740bc875a871f062409e80f905ca01c423284590822005c20983870ac20e7430686230752025c274838f142e27ec77e8a38875304f407c846508b215840c482e500e21044209850109ea0e3c50b8a0b13f6289c51c84310a86395a1ceca3f0f1e288a1c7c78f0d2a283c4f8843114390e1e0c4813d01f224ba0e7c807205d062609e80f9041201c423381891606073c4f389e90efe1e2c4f589dd069a0e3c3978ea5293a083c1c38b6c871f04f407c8209039e01c40c489e913ce1e2c4ee877f13d60d341728411160633f439e87370e7e119c1c7894f18662d821c7c9c101f2119422c841101ae0cdc6ee88210ac61f5c0878181071b13ec48e41cf85ca01c41048189160604f407c846708b2176416e834d039e013c02482a10d5e1a5c10a822f1d49073e09e80f900e206242ec8b6d027a03e403881890bb20b741a6820916060b941a881cf075231cc16e835127f9073e09e80f900e206242ec82dd069a08245818411002a117c0e7927f0d561a5c5aa92d7162d073e208838d0f1a27440e7895c871b10444e981cf12bd0d4620b84151d4a0b7c781434d88ca005c07a8b6f01e10b764b9878d0f0e291a0c4c189069a0b941b2813d041201c416e81d183a2101a16ec2c10de22c7400b80f908ca03d423382dd13d627043c289dd0aa6025c0e989dd01f211647ed841106a206f46e28d4f01fa35020dec1bd11ed0d462088dd11ace035c07d894f034e380a16ec2c10de22c7400b80f908ca03d422c84110f0e201c4ea855306a2025c0e88dd1039e0b744b0434d827a03e400b809b097e0d321c4c7050e46237c7f8434d827a03e400b809b0dde082417280710eb62db43918807071e27720e7c351138d062609e80f9041201c400b89e7039e06242a9809b00e204f410489e7039e154c172836501f2005c1a6809686cb1bc4394838b0eb90d360e780f908ca1164208801701ea27441a881d11ba2035c4ae82dd834e2d54701917f01f6359a0e8c46703a50626038813d0412279c0e780f905ca119c203818925021ca40e98b6c83130b94203813d08ce062439481d103a70e7c10941d181f2005c04d418985ca04f407c801703121d6a0e7c0f9002e201c51287050e46218c46f8ff10dde0626378809a827b0824172807108ce116420b8411082a0d341c681d1031204f40e985570ab2201c382872305ba289443188df24061d447f88c610406073a16ec07105ca08241a6838d03a2062409e81d30aae201c39187050ab214f420b841506321e445118a0111be1b543a88f2d073a1af438741d388222c0c2ec8cfd0aaa074c58781db062a181c38881e505ba1e3450589bd0daa3cc41f082ca85bb26ec5048a430db61cfca3f41d39606186c308871103a6224443d87a311820b744dd8b1b14850b763c6920f1379074e0e9878d141628c42dd86d50b95074e5178a430db224ca0e7cb5523ba40c209ec1cf00e207440c482e5069a0e3445185d904122c0c208813d0dea0b740ec8389121a1044038834d03a2062410482e5071a228c58185d9039e04f416e86f503b20e2459741cf85ca10440388189069a0e340e888a319fa074c0e787ed0f1a28bc32b8990827b0b942088071031208241a6838d03a2228c5818cfd082e1054587831506ca0754303813d0e221e3439b81e512e62644781828113a207d43f488191d550d96581940d06ca07621c4c1b705422d521b2c5d9082216dc5aa82a1169106260e8834d05ca01c42088389076e0d9467e867d07da1f54624818887db0d941f681d100e20d341db867d07122aec0c482e50822312467e43ed876e0d9433e838903a20e3429e834d00e210443d781890ab218340948b5505420fb43c4891087db28044b78315143a129c0f2950710bd0d961c481d1071a0d34172807106ca155c3ea866286cb0edc0e8834d07da25340ed81890c1228d44dc897703ca0c341b286dd28fd0fb603881d109560e241c6834d08ce105c20884150dd63c0c094926716a90ede0e8807108ce105c20a86250e7612ac1db81cf0dd6171a1dbc0710c4a074439d861f071a) (ReplayFast.packedGroup 6 0x1bac7f88733078a482c04b427d8b761bf444d86bf0d0a0ae415d899b135e270c14b837f22290956188813d08361e8c3e5936115460b9c4c1834b02fe2cca0e9c765015604f403881d309f227944ec86170a06277c0fcc41b13ad02ae09e807107b202ac3b2878303a60b74255850309f2185c0a7c9fb0183282c20d8a30815702ac523807101820f645218319029e28c436981f92826064a0fcc0ab148e01c406085d907b2290c18c814f146207e433284ed142e1b4c37d927f07a2257c4e983b50576029c4068071160606843138b0e83f3290c09e80710836282c9e788bf1196224c77c819324fe257c1e889d303f2139450b41f98df6029c96881e180e2105c20981e10c0a1c440f384310b9213542b3935283272c0c33f86970d22172438881e71eb9053e0fc807107b203040558a471606181c38885d914860c640a78193161e068433283d50d2e52743bd927f0e5e159c2c0895f13a6285c1da82bb0862029c55841f980e20f6406080ab148e2c0c303871114860c640c98b0f0342172413f827d132607e4172867f04a90b963f888cb0fd2224c2f986b30e1d09f618c953306321fa43f8881911961c3c20b84150d621b3c7558f0313a5095633587c70d5d068658181e503c61c4434985c8832701c430d8b02829f030403883d90c322c0a060c0ab126a02ac09e8071146203040a7839c818302ac518813d0182289c0a7c50313f6106c27c8a0a818302ac523860d147228c409e8417082a1894311897b13f6106c50585010dd224ac781819313a6079437f83b105761404495831709d2285c0518eb726b902ae038841708261e3c06080ab029e068449f888b073a3a7ca4e8617143a1cbc50d8625139225bc1a9831503ca188c4f8838f1016024c4d941a1829e0304055813d09f209540d085030d260a3427783d50d2e527493f877b0e2e1cbc2b385070c4a09f40d983b5066a25ac502892113fe0b944e24335883625c451589251422272c172c31503ca028c21882bb156109f64b489ed13e6247c4f789c313ea0c540f286db01461c0424982bb07623ae20d0c255027a08240d0425580e20f6420b84150c3e1b9c30485070c2e12ac5038977124e28d42778f03062a1bfc0f28a13139e124c05182bb07620bc443684d3086225b20a7c0c1015601c409e814f04fa13e417282550956140c30b828c84ab04f4233845f09de2dbc93f83a90e2e141c28182550c12185c34f42558cfe09544fb896913da27cc4f789c30d221b6c24982bb061b50544fa425584121a44186841b134225c45158925142209544e5430d933a25ac502892113fe271412ac27f0dfe028c12a42e58a06189417289f6851b27f4519841b141909f6038878f0826222c1ce899f092e283c3128071073a25bc18a81e304fe183430b8623143a286c4f88431259a226c3f881f8829f030405580710f1e053c1ce899f12aa18944b7827f00e20e744458417082a18343118a1d13e21bfc1c785010dd2248c78180a11392095615d9148829f030405582550c4a030405584f904aa053c30b8503027a18341468a031342255c4f98971145613bc13e831503c6284405384930862134c43587ef03f10a3636c8657051a106c186428d92d2266c14689f4861b26744b58a05051b09f418a81e30b76476a12ac0ab00e2105c20a84ab134a256c27c84ef0766281c509870104aa28b430f86e712ee141c781831503c609fc49389cf030e0aec1a98339105d095609e841b0343140c4fb414f818202ac09e8015002e140c0a789390c2e543c20d84f91275053e06080ab0a06005422f8069029e09544c181a111f1095627c813d04aa23ec20d86171201095609e80790542185c27c898b083626120d9c957083625420a7c1b711e206dc47580c1015606cc0db817f11ce028431288ed03c609fc783414593ea18444b440ab80e21e341ec801508be251c58185d905ba02ac0a289d10e5e5274034814f13222cf448581a18542010c03b414f88ce4dba0a2c0ab00e20f643c6871d06a6068459b8145061a02344dd414580e212942ec82bb06660f6416e835112ba0ed4581814526a6160450a80a704aa26441468335103a1ea40a783e90d1e334a12ac467042e084a0a2c4a50bb206cc15d895d076a0f645818417082617244858411132209f4a8b881d103e206c3fb883107d605140f081e70c0a1c420a2c7a9028a0952252c5d9036625741da82dd07b22c0c33f86910d2e1c442e481e7121610444c8827d2a2e1fcc12b44118542010c03d41a186a61c7415d83d900e21e342ec82dd06a202ac4ae83b516060c5c0c380a103421ea413bc14f0d221a5c38881e70b91053e0f080711606105c20986050e22079c0f285c9161e0f549a982930ace09dc028814f0fbe0cd21a8c0711606105c20986ff0e021c4450a86910c0a1604181877a834301c43c680ab12ba0d4c1da881d1dfd02ae03882dd0bb20f6458183d716c616148ff86970e2217241eb858500e21e345b789d116c61a5c5988413092e47fc74d8a15034202ac038878d03ce0d4c15d8929062e028c25240c180e21e3c3c683d9002e03e41b580c11606176416e834d08220254494809706a20c5c0c689d105760ec4253895d07ae2d8c272858523fe1a5c50a87111d36172405181e71e15129e05083ef0f8a2072208c0f900e21e3c06085d905ba)) (q (ReplayFast.packedGroup 6 0x2f448e41bf93b2106c31189d6817b185c4ef8625017a259a0dec0ab02ba09dc0ae80ab01e613e40de835082bb03cc0ae81b9002e13e40df809682bb03cc0328465082a117c209815d060a0bf41e583c9078a0cd41f88a2913aa25842c986eb09c626fc50c8359297505760ae80f306560ffc00b8261072e43841db426181e605742338213034a25320aec26100ca2dac52083f301e60cac00a801705ea1ddc3bd815d1b6e1b120aec46508be05749b242f588ce410c145821504c301c40328b6b14820fe4079813d08be005c2098ea51e1a0f44130904d1daa43c40fa861313ed07d60fa87410e7e346a0faccef19d21cf42248d0481e701c417a835f06de03cc3c5806503ea20f21b7c2a903822bda1afc2f500e202ac581835f0d562d821afc0ab01e601c43c589dd06be0194055837f13d50bd603880f30f16019405582f513d627741b7837f8b6a3c321b7c07101e61e2c05582f513ba0dbc0d588f686df02ac17a807101e61e2c4ee835f82fe043c13bc1b711ed043e055894f13821c74038878b13ba24dc568833701ae207441087d7021e151c4ec838d07760aec03280ab13d601c458180a104ee49ea17ac07101e61e2c0bf806508ca005400b81d301f207d456c8af726860f2c02281a9014a26244aa80f112460dc40d889c905761c741dd83ef12b220742b3927b279247fc34b8a1d03ce267a0fac0710f16074c07c817f08ca005c0d681c1037e03c448488eb1222239c0fa81b111e907d605083cb12120aec38e835f07760cdc552881d0ace49ec9e491ff0d2e240c0f388f083a7074c0dc81c111d1074e00a8017127e06d49a141b183a63a920d2c3c506420dfc1ff40f380ca02ac23389e7148a0f2c0798321034a43844e683fe834b02ac4f3807106720bd457b40f38156279c07981b1067202ac59089e681e726ec05589e701e60dbc0fa40f38156279c4dd82f501e60694551892883eb251c0d8c1b5121506960388af7144a02ac4f38065148a0f2c0bf8329034a06c41ff895d128e15140e98acb13a1074e23381d281e701c405589e700ca291417a8af70796119c400881901e624a419481a503620ffc4ae894707de27440e9c72f070203d6a4e820e81e70194522841301e60284051895d092e2852079c0ab13ce26ec0bf890b036a03cc4a34065815601c43b281d315b22c24032877f13ce07d407a82f58382242a07ac0710efe0ce407a83c5002e100c2028383207103d6038877f13761c6437e846708ca005c4e883bd0672100c5748397128e03d417a8979064e546c10a42f5959e0d6436e830f073a269c0f182f5080a0f244ae8337100a207217ac2b905ea0ca449493591002455c1c787a6873b0c3c1ac82b9078e1a4ca8d8a37065207944949359100220643d38337071f028c4ae8a150b0605da0fac1d3015601c4032877f13ce1d945848ad908ce0c840fa951b04fa085219cc2a9121509f619083c522b507d619080710efe119c0bf81ad037e06e44ae8929128e02840fa89d1078a0dfc5b483fe83eb1c641af833701ae2a9441085750fae2854087854709ca2822032c07103a61d9456c80ab002e27a413e838f0a0a01940dc809680cb01c40e9876516122b6405589e903ea01941c983391ed501961ce807103a61d9458480ab13d207d4190951b15b20e3c13e846508b2005422f80170ac616e4276859707924d24202837f05520194981439d80e2074c3b28b09015627a419c8ace871f09f450580ab13d207d403881d30eca2c2446f8ad9027a266420d8a310dea0cd4905829b06a3005c04b427d83a602ac4f480710eca2c2413e83398552243213ec76500e2074c58488df015627a40fa86f7066a2b64190827d08090cd62338465060e0f14a90427d838224320fac1d3148602ac4f480710eca2c244de83130dae07d43088a390c3628c49e788bf1182224c7878685135252641a582cc83eb25ec0fa8a0b03a626f405589e900e21d945848ad904fa13dc4bd8a3114861b5c1898ad90c5e4f3c34988c7118226a43f78f0f2a160b344c9890d06962ada13ec1f51416074c52189bd0dae0c4c15c80710eca2c2456c86070c3228e44cc81e50dfa13ec272870f1256285c45f80a30862224c3d387690bed07d64de827d14720cd40fa897a866b01c40e98765161204f430d86271462106c4cc427d83a601c43b28b09027a181c13e43158382101213eca310836183c4fd41f583a6290c36b9519118e1fbc189922283a71d9403881d303ea09f418a827f89f20b0413f431580e207d413e84f9140e04f44dc84ef0a06141c50989f7124e08241888609146a0b962188f1284fb28fc3c08a2283eb188c30b81f514621d9409e846508be104c4fd841b141609f430684e9144e28e450b858d0ad610c468341f58c2e237c0e9876500e21e040fa8a1b09f209fc28384f905bb005c04c41f58c4601c43c087650dfa119422f841303ea095413e8a010a0213a44918625141e1634306896f0146287418d843103ca4b3c5df8d0711361dac40b427d91be074c3b284f904fe13e430b91350c4a25aa12ac9f109f227b20fac0710f02237c0e9832b0eca04f424f841b13e2183431289f512d209fc4d781f509de27ba0fac30f03ca01c43c0813d083627c436c8719092609f43d187f104aa0b340fa891f069609e4a82427f8e06119c23280170a0e) (q (ReplayFast.packedGroup 6 0x27c05e8065027a0cac0ae84f9018e185c281828d1e3a0aa40d040c782ba13e404f832b0e0602f4032813d018e2c1420082fd07963fc437385030519031e0ae850302ba13e404f8065027a06f413f80c7051a28344df861f0c1213bc283897d14762864496830f05c906f60ae809f065602f41e58f1d037a305c57d8043241625320dec0bd013e05741a5832b1e3a04f40f084f9037a07dc14581a102ba027c1e58b13241624ba0fbc235055d06f605e809f06563c740ae84f9027a119422c801508be5474039829d00d249fc2c293750b7218242b180b703ee07e420d8983133625a40de89ae83f326844b8898b037a26d20fbc96b133a26140de89b083c313e409e861f0546068648088f9083623ea0aec15d017a027c0328a4106560f2c20081a10a021ba40f08415082e3c0c2338017012a0e9410941e1882a105c3748f0308ce0e4410941a182ba06844fb80bd013e0cac0328a411e3a0f2c20081e1046a187c97541e1841204f20dfc38714010686284809f065613f405e806502ba29041e58401002e06844dc8393012d068616382dc82bb027c05e8065002e06840df82c703c2031c284815c83c30cac78e82a90c4623e20dfc09f065606fc31181e08343027c1958447034206fc0f0c61711be1c0c04f80bd00ca04f42338465051a26fc374827d2a4106fe04f80bd2a36119c1e58f1d1e1210020d0c447013e0cac05e951b0c2e019409e81a1093e106c14689a107963c743928401053e25c41a581bd13150686223809f065602f4a8d861700ca04f40d08501051a26741e58f1d0e4a100414f896b069626140dec30f06b5068604f832b017a546c46f870300ca06f43128ff103422c144968919122a0d2c78e830f06b60a7c48b41bd888e185c46f8703027a105c36086e9051a143477441a18622027c19580bd2a36185c46f870300ca18947f8860d160a0d2c0de81a11466268478e835b053e262a0dec97d1e3a069e15488ec83430c4440580f383c607944d1409f80ca02ac09e8417082a27ac04f89ad01e6279430b860d04c2277c4f0891d0622068420d89d90dd23c0c31289c112ce0d640f2880a834302ac07989e504c2027c00b89d702bb13f404c40f38156027c4d686dd057201944f58071082a104c58189e70f160c4c4ee80f31e1a27041ac815d13b6125c27184f1129e0c1448e877b23fe0b3434b87111002161c2e4415d80e202ac03289eb013e26b436e8b0313ce0c4c3c589dd01e63c344e083590e3a06840ae8b61034e1a5c06a85c90772230c7b8415d834202ac4f38071017a01944f5809f135a1b7458183130f1627740798f0d13820d640ae8665027a253c27d89d90836277c3038711086222ec432870e834301c405580bd00ca27ac04f89ad0dba279c189878b13ba03cc78689c106b2057488f89d9097e16e20c9c14b1951057627685b913b614f427b89d9059a043e2548861101103ce055807113ce1e2c4ee809f135a0c4c36e82b900ca27ac2b385810b0a276c4a780a7021e27041ac80f3123a057433281a11152064a0d0c0ab13ce0c4c3cf8866832713dc4ec415d8156279c15c8313021e27040ae886d1192483a0aec0ab13ce029c37d8071160601944f584d508622784950869103c1043e05380ab13ce1bec0388b0300ca27ac20b84150e5e3c0c1e8949d0cfe1a442e48711077e079c40782f1113221b47ae88a913be1bcc4ec40f3815601944f5807113ce1e2c4ee858113b616144a780a70ace027c4d6831309f63b7c4ec409f80ca02ac4f5870500e2105c20a82c101e6279c368878b13ba057449b81931fe23c0c38b89c115a206844ed809f0ace16144a7810f066e029c0c0881d123a21a427d88a913b1027e0558415082e01944f581931e06270415d80bd01e6279c36880710f1627740ae8ad10e0a0b047f88717069a1bec581813d037a253c5b083d7034e05d433f86970d2205dc48e80510b921c4404f831f0772079c40b85b904b2236429e82790e96194403f41bd882a105c03280ab13d6064c78180bd01e6279c36880710f1627740ae893708ca116409d810f0302247427d85630b71068620a841700ca02ac4f581931e0603cc4f386d100e21e2c4ee815d126e104c24b84f1129e043c0c0891c832702ac05e80f313ce1b44038878b13ba057449b806513d604f423284590d821bdc37a83a913b2158c4ef894f0a8e106c33284ed0b72276c2b3915082bb02ac038806513d6024c4ec815d0cca13b44ed81a10d821bd41d489df129e029c05589e700e22c0c03289eb0c4e2c3c18e870f1dbe22fc2b3889303261dd20d0c9e70cca13b44ed86fb16060b043828417082a3fc4781871713820aec30e86270c1e277c58787110b760c74a92932682bb02ac04989d90156279c0388b03027a106c4ef861b161e546446387ef00e22c0c30d8b0f034202ac4f3831d03ed03ce05580f313ca04f430b8623012607e44ef40f38156279431189d7015624dc05e813d08ca116430b826113be247420d89d909f227742b08545031e332205ec0650156119422c841301e605744f581bd13ba279430689e104c202f449b81c70ac2151424b89db0c462ad44eb40bd8156057407989e50c2e277c09e80bd012606fa0fcc1f913b102f605580f302ba2794130817f0179098630b89df027a14044ec841b0a12275a05ec9ad13ca) (ReplayFast.packedGroup 6 0xca614f804b18350a9662c809e853f027c0cf846703a72d14201419f84f2027c09e854b03a61bbc58e8911033e2424152829f00e21e1433e890a833f067c47f428b9a76288a13dc6e51639067e13488fb0096027c23384590aa62db41ca90b9080d012e04f819f009653a435689088097012c47f419f833e027c1cd8402809709ec025819f013e0e6c0e9855902720e6c2328071080631343c2832b067228f213dc09f073609a448887230f8623ea025c19f009624220e9c26911f5067e0cf890883731bbc58e419f833e06e404f839b01f209a4232845f11f6074c47587c301261564394872311e63ce447a89110b2623bc2b7835519d909a6194809f04d20964484867f013e1c8c3828417082a237c34886cd12061bb437286f11202242c59c88f284d32444484849f066a23fc194834d12160c741348607120609ec0f29507118d09a624f833511fe04f448081a104d223c414586850c1e240a145c26911e2127c1a6890b0652027c44d88930fe222fca85828b11de239c14f83992a0909a624f834d12161b5404f8297078e1ae413488f311ce51dc793837a869b04f430b850303410cd609e80710f0a242c48486170c460682194c49f11da242430d813d0c4e0682188c07f1ab50c2e2248cd885ef105c20a82c122bd0bd62ba902a83d7105c20981ea816b105420980b509c50bc618f831713cd02ae055806313d101960318065148d0b962b68a1882e714ac0b942dd8daa12a2166c3cb2a4509a61949510805309a401442b9863e4d7215bc01b08410a3e1d18aba85170c7c1ab40b7833e02da13fc22d056d09f61958f1c84f71b54a8c42738b62234a0f8c27303e109de23e860284b30f2c77b40638e6a018a069c84101a507e6a1c862c8363033484641a78a564f620c0c637256905ce36491e482bb2f443ab415788ba465207bd4390b7903ae0bf80ea81e72f440ab40c78816128a05ec10b1d21027e4868063813e01c4063806315ee02f415480f6817b03cc03880c700c62bdc56c809f017a119c201815d169a0f44109415d80e2031c03180f7802a005c485878b268503ce04f8071018e018c56c83cb15ee02f400b829f267e43845ba406381e614140ae809f017a019400b80630362100c07b827d204d03de03280bd013e05cc031892d02ba06c4574840302764cfc1c080f7129606044ea406382e604ec0ae80c7013e02f40d3840300c64cfc2c5838101ee239c47a818111d1018e05e809f02ba031c0d380631885069e392827905520a5c48588ed11e21b44a1f417382ba031c04f80bd02e6069c1e58725069a482c0fc829f0552242c47688ef11e60db479541f9869a100c031838327f9069e0ae80c7013e02f40328a4512c206c41e48403080a0d2c19082cb137d05ce0ae809f017a019409e8017034e25841e481b1159e10140b9807f2076027c05e840505f6100c0ae88df08ce119422c8415267e0e0c39990d683630aa448841a782ba027c05e81a70362018c9fe41a7855223ac355927e82bb03cc04f80bd00ca005452083cb09da07e437d8a13034e09e40ae89b904fa482c4e78945069a0aec2828927063e028c0c0895b24fe161433f80af00a23eac13382a3134a25dc0f191ae8303060406b8ca882bb03cc0ae8505124d05760fc80651482027c05e83cb04b210041a5815c84b307e40d3809f017a0ca419083f5124e26e490788c11e1e2a8c1b6898f251224220fbc07f00f1078623381f681e703cc0f081f9818e28f20fbc29d041d078604f8065018e03cc52083cb017a02ac20b84130da2069c13c81e108020d2c0fb8977063a1c3c45f881903f246644d241f992120a744c7835b1e0226e413e89ce83ef027c05e806514820f2c05586d1034e09e40f0840108ce0a3c78441e1882e104c5a08f3103c607944d28e9f1469069e04f806514820f2c05e8403080a0d2c1948321124e26e40aec277241d03ce063809f017a019409e88df01e60c9c15287250c220a3c2028a45147626ac1e483c5066a1bec36881e712c2275430d828d0dee26fc18992a103ed03ce063809f017a05740fc80f312f2069c3688f1d08060c2c19483210696245413d896281e7181c0f083292a363c7413c82a912161b440798f3083c3181c0f0892906360ce42338f1d0806018c190834b134e26ec1ad89b71321078600a845f0da20c7412c824903c6078478e8403064209fc38788c11e1e0a2c022807b00f249f403485850b710a2e1a58aa311e509fe1a5832112360d6c48b858b11cd0966368825904f20a5c4d181e51e61096618e86d11e3a100c190834b00c6265c13d891880c73c7417b8467293a1a5c39793b90426162c03141f982ba031c04f80bd00ca29144be86d1063a07e44df825913560a5ca8d840306520d2c496827b8e1e09de4608f0f15450966032815d018e291436880bd027a25f40f18f3104f209ec488899500f619aca8141f980ca031c52286d111be027c05e83210dea546c19a89ab080a078c0f0c2791e610576063809f017a019409e815d148a0a34519897d037a546c4d581e103ef13ec49641e19e5e2aaa0deca33148a25f4194892d1556231c31787ef0d2654344d5415d837a027c05e80c7027a0574022807b2a26540a0aec40306960574190890b059623ca0decb6b013d0576a8d8f1d053e0aa448588ed11de23c43689508818f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe444d940c5809201c414582a9125a275418f8aab057622fc46487a105e206f405f80c502fe3d22178c92d00920aa446f83270c2228ec172931113561abc2c3874f12c20f247f342e58092005ca8d86b9036a025216ec0e10a2603d402282c380e20b0c145c28b14810b0e0248465082e105422f841311be0aa43a884030352164c27182f9060a0ffa153c1cf00e1030e16182a7148a24a450a8a3705e2028c21885bb01861f044498ef90be21d9c26a42a78da60c643c3870f14320a9c49642c393ce276c48e80a3063e3cfc55541eb81ea011451781eb00e10a9e46480a30f42030a0f5ca330f0e1e144ef8a1b034228b20e9c1d314520b944b041d383a625542b5895283a715bc2ba8a0e818b28a449680c512c103d60228064813f01140328091040e0114146809f0092119c07a8adf055201c43c281bf0382074a07ac78700e1028631981eb0c55011616180a1008a03d4319804901560a9c1e582a306290b2e3e48bc88587011407a80d6818b0c7c06242a781560c9c319429f9a12112468940f581420114382846708b21c8c13d80f5053e1bbc2a9928106721d7a14fc0a1008a081e104809081eb03d41ec804505ea01c207ac7050e4609ec02280f5040e26e213dc417082a0ca2103c0a1008a024410381b90411081e18986d70a9609e417e82f3058601142338071040e25941ff40a1808a1c140508723054a0bdc17982fd0a9609e407a89b9062609ec4f283ff06963ca213dc0a1008a0f64152854b05fa1c8c038877905ea0fa42da8c22840f0bf439182f50ef23acc2c08567129e276c053870f1dbe23244ec87a109f6030c48e40f5808a28f206bcaf700e102860318a3f008b1c1402488df040e0f2c15480a500e2018c13d82a51256290c02289bd0642069417b8f1d07fe274c38b817f038206a40da834b144e257c4a480a101ae0cdc55288210b3a2ab2022c04911be0a940228467053e1cbc07a429f858e0124022806312fe0eac795897a84f7081c031804905520f2c052827b1256290c5188aab11823c3c14f92d313790a7e02480450552119c0d2821284f70124103804508ce480c107420791be024410380ab163a06e415286f1013e2b7c13d829f059626c214fc09104f60c64367841b15ca0b7213dc6f1053e106c4d8836106c609ec4c2429f85ba0d841b1898b04f70a3c49d841b1281081e46f8207054a02aa103c2070122237c4ef841b04f62762103c8df0122081c14f80710bb20a963768b1c853f237c50d841b140209ee0dc80aa840f237c03885d90f222c7437786ed013d051646f827a812327dc46f8207028a0a7c048827b84f602aa048c145040e275c4f8809113f10a7e4eb89f113fa1e240384207828a012410381e1053e0f2c05289f711be2c7437786e50a290a7e0f08207028a27c400b89fd13ee01c43c289f90c4a185c0ed839503b2100c4438f3884ab013c03d41e180920a540f08048828b05144fb420780c627ea0cfc54b04f210120a2c14512d2081c4fc831d009201c403189fb033e27cc369870f118e1fbc12a829f0cda1abc317869113fa1e1c4eb8399156d0a7e4fc89691306542c4cd86930c5d095602482990542266c5bf8982840f25a402488df0b32105c20a87030a0e185c277825500c6247c4f989ef0dbe27ec18d80a30e02124c3728b1d0d9a27f438b872913860aec1de81a113ae081c14c82a11336260c0f192991d55081e03189fb0e06237c20b84150dca1b3439489c3040e19b43a7898305020d3c669420780c627ec38188df082e105437286cd0e52270c15d87170c2e27cc357867f0c1a0c320d0c04908b20aa40e0840300f60e6c1cc804e828b051431289f8828b184402482a711be018c4fd819f13e605144eb81c1064e100c35284050d5e0c1c3a741458da6018c4fd807103e6051402482a711be0c643c3870f13fa22fc4609203163a224c787899b0de2079c4d78f5d040e19fc4c1866d0d5d067e02488df08b21bb43348071163a27f43c389d705520704a74807b261e100a04fc1a1141101264848049054a067c47d890911be027c3778b1d053e2f9c0384317998a112466342a589f20d320d0c9f9083628ba0cfc49f027a0a9402483170a0e067c0d04317854a012418b84ef06aa067c24f829f027a01c4480828d08361e1c4fc43558092027c20a84130e463d3a0cfc29f00e22f5c484809f0dda067a18bc2a5093e2424024834d0a210a9614f80490a0613b428282a5062e0c6449442a5813e0a941aa86ed12010d5614f890900e20d543c38619145d0d5648488df013e2c7430c8a3285bb1bb437889b4854b242446f809f05ba242c1aa82a516390d56038829f0f0e2442173c39f1e710b7648586df053e24240388049013e1c3c46088c91e1e3d043d082071a7e0d2c1f1836305ba24f4147898685bb242404f82dd05ce14f479c891686733d445b643358862340a194c2c10de21b32134c723220502463c88070809301c4024826911ee024447f42f5911e2792134c09f0dca09a2166c3a31e7109a613488fe854b1bc4479429f809223da134c04911ee027c3c48909033f0e2448840918f22242a025c9db0ad627aa024c19f054a0ca419083ff033e027c1948321059a2444152826911f6024414f804b11d211640248465082a117c209830507924634a3981c511d6138c2a982f511f9) (ReplayFast.packedGroup 6 0x5c04f828b09fa025a04fc045011e010c04f81c70092005c1548075164e1ae404a409f80e201240d480918312188c0e7408f808a140c04784f70a0a010c024801700e2025c0db828f011a2c32047c017011e011428284f7012d023e0218071008a155c02481b70a06023c232845f09da16e42cb80b7161a0e8420386272179023e0228505002e13dc04c408d87324a22021c0430e0a1c8c13d8045011a18840ee408d80861c14391827b03ad010e02280430c4e1864382872304f6076a021c08d0e46011402186e50faa1d6c1d184fd0a06515a021c08d011e01fc391804903ee01d402180910352096477492cb07323f1a048c0710e0a1c8c13d8b6d05e9023e03887050e4609ec0228049002e09e414e854b05ea06e42828098811b116404682790d5a152c1528c0e811b011404886270c52027c0468505011d027e32888d503710246382872304f613ca047c04900e20bd41e580a4811b005c382872304f60262025c84d0f29011604f8015008a141c00b808f12260052022c017002a1b9438180c11fe21ca42098091011e47840228049011a067c0258189037606a40e984e9012d012e0488413033e47840478045002a012431286170c1a012c0d481d309d206cc146856f037d012e02581c709ea074a025c17f0092068c05a804b1246283c4e48a1d12de28a418d870101464d7415d83bd03ca3ada025c4130b42012c3c48a19066a28ea046c01501220124232845f0a66164c27481a90312185c04640c18122104c165409f802a01a437280910826027a047c01500d21b9402280910092104c0da81b700e2023c30b8189013f0b2c58e408f80e2011402481b7033a06d400a80690dca0244232845f08260b2c58e8593033e074c274808d837e023c56f4069815611940228049036a06a40e081bb002a024422f841300c6289c4af835109d2285c2c7856d033d011600a804900c6011403280ab04fa0aa451f4045813e00540248467011a01141958b50808b027c04680150dca119c22c804500d21c8c0a2867703a215643ad4069802a01c402280c10c4a01a2060c0f7002901a6022809f011a0762022c09f011a01a403880150c2e0114061818909f20302061c6e5163a29b43ea40458e060e840228a6d0e9d030603881890aae005c20380c301310236038801500920e8c94480c1011a19c430b84070faa155c0c440c1874601c427c87c30ab21c8c79c8188811b01241d19289002a1b94038809115be023458e80f5051e081a046cbf10a9501a600a80910a02023403480c10ce219b410440c180920194055829d04f901a6046801508ce116403486e50dce19ea034c0c1011a0054197809f0122119c22c850709ea01a4062846508be104c1cd8b1d269216340e9819f9a22112468340c1811a00542808071013e02ac372850714da2c7407a86170311023600a8501013e06840de808d03a2067a046c0150a02018c3818091082e1054062808d0d9a2c4c37280c083a3005438180910156051413d8b13041106f63818049082e1054021807b04f20a742a580ab0dca1b320d0c0150a02018c04f809100921b2c360819f163a02ac060827d011a0a74589419f802a141c2808071013e012404680f50c2e2c4c0229289031103d603280710122012414681bf0f12082456f839b252d027e04f80f4808b2c4c11a804481ef062427c820681eb0fb400a409f802a01242338325013e01940558c5304f9027e00a80170186027c7de87030582105c20a86eb0d9a1ca40e8409f802a119422c85010a0e157404f40c38092119c22c893115c242e403d409f802a1c0c1608417082a1bac366872300e2024420383950312185c13081bf011f1e2414640698cf6185c33c404580fe01e40244015808a012400a845f00e2027c586828b0382023c1518ae7064e0c541e4806900f1023e022809f011e01c41458049161a0704032846708be104c0618403052a450c2af80f681870e6406140c585e60bf40cf409f811e0114032804908b219a430d809f080e031498780f505424baa07ad48d0091031616683a103ad027e04f85b7011e0114032846701ea031479687290092407c03d40f5808a019404f8557002e023c33480c51e5a1ca48e680710122012422c841305521aac8bf81a1053e03d42db8dc70892342c0758cc48343252c4a38787126d03d655f8048818b019446f8091082e105420990a10ea1027e047804500ca186c46f80710092119c22f81cf0552547c04f914305f61ae488a822903ad030e1ca81d6817f006c88e40a1843a444204fc04500e2073c0328049082e10541618751080606ec289408f808a023c1538045011e01c458688df013e03d43778415012213ec27281eb082e028431787070d261b3439493fc81432c3430880c2811f03d4022804908ce117c04781c1034218cc0508ae70d41023e04f8045009202fc04781bb009201c414582a900f601e48828402817f07ac04f80f50dde011420b841501c20b74038828b11be1b3439480bf1252031431789790d260c6c4d381e3252a26ec17381d8818b012415488df08b20c9c30882e526221abc3a7866d08063da40278b2700e902fe038828b018a1e144918aab117e224c05f83270c220b9450e8685133d02fe55588c90f42231c3f7831f00920aa4317896f0d26267c05f81e32a1605fc94a89890806)) (q (ReplayFast.packedGroup 6 0x14bc17143b78b5a168c6c943b58c8a0ece118944687630e7c6ca43ab8b6214a41d4cfb108e60b740b9c473073205ca1d2c64b05e50e8e0fb87f4874301e43fa439f8a1e01fa1aac35500fd0cd619a8ce307c6334a1cec5ad194d0e663a994dc82e705cc8874397a99e32221cad39f1b2d0e463a285a9262a214c7ec8f7517b90e3e01185a91cde11249c294d1292604ec74b91d31bf10cbe325848105e20cba1c6d23319d90e268e98df2823f54dc08f807921210e1e3a2840716550dfe6489233192d0dee3a28fc486df1bfc380843286db48cc672436b81fe147c6e78d0086c7427467e435f8902497c7d8435ba13a39a21abd23319d50d562878d2686a33a4c2878dba869b02ec1a6434fa73e34021a6c49f23590cee0858f24867311dc3228eca866f1d94547433587be529a197c48124ba3b1c16e432ba73e338a194c10b01fe32b2193c03723790c8624082f080cb0194662431f8b4e4f720ddc637004600d4205848d04fa47e45c3885310a2094c06387b7108a146c8d18435014e06ea00ac0152ac50c6e00a90348167005405941ed802a07b2058c01501610c6600a9252815300540544315802a45c2189c01527fd065600a8194861b0054603430b802a3f4a17cc01522590bde00a8f9885eb005439342f3802a47d2045c01501150bc600a918685cf00548a342e5802a3b02171c0151d990b7600a846a8033005400c4065a8fa0192167c85125a9084619d826d04210b36a15889f273d0b2e06d916b1f990b063ac82c08593302c71142c38a6a0b8a160c2c1042e210a160cc2f10a612b20c4c2432559019666180651fba006c2248189197d01960328c7a857b00545d1428f94fe404a032c28f0fea019215cc8b921c50a9e75286ab1fad09f67c3848c831f046484a4065851e063c6498cc519920a9c847909101f23b7410b806521b2333413e822f198109f665f8ccf174a036c15c844704fa146416142b98e8a333c164825910a6114c7ba8d52854f324c6618cc900ca095c6674065854e330c76e821700ca32fc1658ee1058101965d08ec50f6e214424684471d4217042ed806519990a9e0e88cbf05960ae47708ccc851f0a3ca37828f198a063c6498cc9054e0af4165c0350596509466142cba46632a428f844920e63334063926c854f0a3c6648cc5054e0b061608ccc85932e9406d91f10587469466542c1857247cc66142bfa73e334215cccc10e8a0ae415ed213199d0ae622482a98c6e123442982031eea49aa153c1a3051d0a9612891f885471cfc2d0883f0cc10a86256829da1f22142147c18f00f10a36199901c851721443db937c84fb086c3a28ab884f73d544284261a602122a12cc48d10a621447ec8f750a9e153478d866084af1124386425587c21e52104d0a904360022103cce303d74e7c3a085a72601078ea72821283c31f4484041d1aa4e3b120c7d1ab03a2078400a8ba508e2121406d818e83c30744a6f8cc283a714642cd854c83a307840e88cbf199e33140e9917d199107860e8865100fe330a0e8c1d11dc633320e8ccbf199e33140e88ccd2962330c0e98cc911c233140e98cc9262e330410d848d10a63dd48b185c120b5074e00a847108162e9406d81d3091a4b542238ccb1d424a9c24194d683a718dc42988511eea40dc6a98ca9246633020e8cba501b6017e00a9075258a46c402f805d24a60064398849b1ead073ea1494a2837f1914a9441bda9ee1a6a0ddc1bb0299053e0a78b8483771f7443484d0837308fc8eb41a3a24611dc11f90b904062e142ee8643034506ce03c8ee283474f5c0ef41a18bba46c20cec10d2081063e138864b031e11aa0c8c6c30a75063e23884510bae3a8439691428313193c60a418580e6292a0a7c4850d4e18fc60282670d421c8ca268f1e828b005483f413d82224daa07bc2bd057e1e6207ac14b020644c2078d1e10b3a067a06bc64f24ed03160c2818b030e060c55440c38de63f52060c1330a5e02de00a808301e24634059817a816b0c2c66b40ab8046452c0029132814b4724a7840a3a38a4f7a049c52f271902463fc8256811f00cc29f9256811b123485d8c1480e3041c10f803e80d348cc6ce40658c6e002432d4063a56649ca024c7090a15005600a813c8087008ca674015808600540554045a432211c21b401786d6064200ac063002e010c00a8a4309fa010c03440158086011451380170e160054024862709fe25ec495861914620b2446088c91e1e1e8403280931292139c0c782b9142d0196021897b14621b4c18e82cf13790126385808d008b005c27c84f70029005e1ec8043009201141e58065002e078403881c1062a100c031832116820d2c5218f2b1379023602180d680e3005c021806501ad005e022804908ce2cec1e580491ef2029400b4065808a010c02484650cde0aa403180650c2e188c0a7406580c6010c2338459002a290c31386190cf61abc34b897b141626a44c986d52a1101160218064802f005c7d44043808a010c047808d012201c2046c08d073601240da81e10805027e65c8d1b199a524c651408d811a023c0218045002e01c414584fd0a12025a046c0450c46027c04780430092116403881cf011a0aa412a409f813e11640278233013e1164027822f15a6101a04fc08f008601140248071013e06ec28481ce813f01c40478043008a) (ReplayFast.packedGroup 6 0x429c0d08039085e010c092909d0112011c011834d0892335406782b519f6166c96a885310a23f647ba87b721c60d540d88cae856b192c2da834f00462164428884d0f6e21148d18eb5027609240e3843907b21d9468085a705690d361b680468363454c1c44047a13a1944023814f992a01fc66a4047811200e42178043024a427460681a1069a111c224814f177a033c2428fe300d640f4657804703621c5428f8217027605846808c1f19f615e424784cd10a6144424f87ea869b022401c842f0086049484e8c0d0ca2068424688531fb23dd432583c7069a01fc5cb85f904563f6c7f6845b04d609bc06783cb073e0b6c9f98343013a17848da43cb82a641ba1a6c125177a326467d806b207a166c7c892ef019a004c672834d012d0f1e0928eef0c9617e4790822b172e12cc1cf83abaa924fca1cfcc91192e414c3a2838f8436041456d434d893e0e22044d09d03420d3404443898e8a4c246a941a18712068411b8d26871300e42178043024a4bfc84e81a1046e33f466f807f03a2328a0d0c1a1059b00e42179093008506861668651213a06841c4844919fd0e261668ca506db008c01c842f008604941b642cd807210bc021812525fe427401c842f008604941c4838f08920e7c0a7806b008e085c1668d00873f335431b840b1d8a1ee47ba832721520d521c7d09d0ca200e42178043081609f41cf838f1fc601fc657439f82fe06ea1c7cc95091a214c7ba840b04fa42a41bf4389a13a0abc328838907da327a1c4c48d10a21edc7628cda86db47e4124828b9f6e3f6a11bc039085e5214021414f8892326202dc4830755010e032828b029e010c02d947d004608dc32894f308f23bd463c94d105f2322211bc02319023bd4645949329a218fc3538c79191208dc172414f80ca010c02d828b029e51f463b92130ca201fc6ad8c4727f2359a0a7c04300b631dc021805b06da053c645436da8fa010c02d836d00fe35da1b6d0ef00850a2e021805b190d08de22e845708922b7491b405b846e019402d85a90516123a02dd21300b5019e32593cc80b708dc032805b1e42019a11bc237213a0d3638682af889233e211bd09d00b6484c044c0891e4236c2044c65100fe327a02dc06500b6022411b8fc1088e0aba11bd2c300ca016c11b8088855f0a2c7c44237846e112467e423780460144a68838f1a41022684e92c31d2a008c734844929a23a3c9c2813b027e0e2202dcf212586328a022c07f1cd1010e032805b00860224a3e8c77190e3234a628c7d040600d4a6286370b52123c42c88b11aa231f401194f318f221443db91a302764be442980c70a3a145c4228f751fb2533ca1d8237089201149208b8918fe17bc250942e846f359c8ba83ea83470fac9fb942e8113019484e81a3006a008c04485a929e608dca62848f10a621447ec8f75018e1edc28b91a302760abc8e88dcb040641f49fd85c107d63742157c5a9091e21443db91a302764be431b88591162354401a8853018e147428b88451076008ca6794c529e6112402292410bde0aba15ac73d0f290abe22491d1173232ac2508203283a41f211bc1a300460224a798cff0b52008c224938529a204ec65d91d31a4502260d180db1a3a33e401180350892074425691f919b62f4c4298851049208dc101883b018e1edc422907d041e145c83d92410b8217848058cb5099a1074044849c8347327c65280670b52123c42d87e710a63f6420593bf0b52324408c917f08b6474409d9333192e042ca17834d032d019e03c8067188e3252033d409192d010e02d804300ce01949b98d951b1e34dca6291f31ac5019e02d80431916016c021806500ce31dc2ee8c8d298a17ac63e40679b2234d46b981d11ac2080c6028b850d5a08e403982b5055e0f1c62a4043a13a0e7c0d1806500ce0db41e58e6d008636ca1e5c40b089248dc42887b7108a328c01a8023292648a4a688eb50aca37dc09d868122ee47421cfc1a300ca019c1c7c5a9194633f49c284490276474c04f436d871e36fa0d1cd1b00cf3b8c0d1807880b7019c02d839f06d90ec65c78c7918fe3d9c9e6439fa8fa1944646839f19010db6a3e806700b60d4606d80b90bba0c8e5c7802681730ec46bb4027a58a41d411681dd079a0764191903f004e0c4a02dc06500b60f2c84e86510b52102c1a8850f277e123c1cf88531fb202e495d835586da32ba1a8d1ab0ca2068603f8cfe817338cc6ef8c470719016e84e80b90ca2102c0328d1d0c6e0e7c73382e910a2441c6ee8119010642547ed801908b6016c77640b9a13a06841a88e6880cf019405c806707aa51f4328840b191a0e7c07593bf1ab6350462392e51acd02e603383d51b2219441cf947d1ae5019ea3e83d519020f5464383550bba323428780db00ca48dc1f8885b0fce16a42418b8f00f631f405c92ed02760fbc03343f1a7e631fa1f7c22d11050f5603283cb07aa117423883ef2356194403f83f1188e33521f8c65100fe102c67f93bf19ca4f3465743ef87aa11c41e583ef0a1e34721f7c65107db01fc67c43d587960f5403243eb8e8a54fc1bd43d5a13a460c32883d519f219441ea840b24ca4dfc1f593bf1ba2311c6e543eb9c6a311c72643d580fe52c476d43cb879642740d08cfc86a301441a8807e879706841aa43c5890a0c2a1dec2bd19150eee2e882e28773))) (q (q (ReplayFast.packedGroup 6 0x1920a7c0cd20ea092475a87b710a20d3a066c0291fba00a482580cd0f6e468c09d8eb504921124a7d833f085e3dec032810d003641d47fc8cd324de33ba066c449005220e442892b70a864862022c0cd008a09e47e780290066102c64c8cf9177a053c67e816904c6056c67d8cff0a32166c93841698a1e484c67f414f819a01148628c98819b0114224848d089200a442987ad107649dc15b820320c901160668cf9019a00a4022814f021a33920a7c0cd008a00a466a8cf919ca08640b440cd808e011421780292866019422480cd19b633ac10c8842819b006c0868103195a033c8149078808b00a4217814f19f2011408480f90206019460680cc808b01140a78cf90052335410e8169871200fa0a7c0450ca200a4224801b029b49bc0a74045829a01140b48b291cd105a646a8029085e04240818065019b32645de8caf02aa43a40418c3508c20cf406480cd03da250a022c14d0052112400d8169008a090c42a941e82d300a42178f7b0206019419f8165819e30d20a6c14d165233f20a6c029085e1124466922b093e1eb44299219029a3a64032414d9ef6512a04ac2db024e0252046c08d005102e62db85f91d521dc41f94063843a4d32023d04b0051010e08481071ca900a603180290086053402383b1091a21443db91a320f604ec7df8c78805300a4031d055008500a60238c770172011c16581bb1aea011c20580631af218dc0a682e910a2441c6a0817f0a1e2fdc02180db00f612fc7df808302d205947f2802906110b2e0318047029a05fc1a841f38002107a0edc473276d02e60238c770172011c64081bb8ca2018c0a6817f008e06ec03f40b980c6010c0a6817f01b6011c63b85b10a5202e424183a880c7010c82a806303b6011c0a68023072d076e90983ff064601fc22c4063808e0ec40ed848100c5076e02383b124260ecc1918043029a011c188848d10b21ff41d58459090205fc03f90330fb62fdc6b392bf03e2408c0f982490596192c7dc82d72986076a1d5c047008605340bf80db096e4fe45f685f907550ece02180470779018e02185290b62018a191c04308e6011c2ee86a9029a05fc31f83b308060cd487780770d4e29f20bdd18d02f5010e0a6817f085e010a14ec34327e652bc00c41bb8a1e32320a6c14d242606ea0a6c42f00ca05342db81bb06460a7425688510f6e468c09d8449108a4904266904f004647e41248051008e133409d807519122a2c7868fb8853b0a741ffc04719010c461888d2e853b41540a640ad8c9602b212cc59b273905360238c8728fa0c8c023829d18fa06ec32580230cfe011c2178ef5171a2e2464091f9091a0924125885310a24ba41078f750f6e211463f8217248215943a28d531f16114c0c08259099e04140a6429d8646011c6458047085e10e414e43f58b823e2a14ec29d09190c8e0238c77008e0fd4328947d06450fd60dd804707ea43bc19143f5a6e6322a1cac4c316c90c8e03f8c80815b121405641d18a3e20520ddc047191a0c8c2178065008e07441ca81bb07ea111c8228ef487eb0fd42db848d10a221143db80470816114463b8435006a47e48d184cd26ee092409d857120e23e1464441bb885e019419181d1072a0fd402391f30762011c64381bb18ed0fd60238c8a872b080c80641d1864610bc03283f5072a41540e843b1885e3bd21cac047085e10a477a83f5072a18dc023840b18ee321c63e8ec507620ffc3dc4395808e363c6b183951a6d10a61fa804718ee2b1c63e43f580fe011c640905500fe011c20584650c6e119c2238c8718fa32042ef85e309621304214845708b611741d88c8902c216d42c98765171e2e2c31b83f511561a2c34382490bda2ebc2df8f028763177c24f8b8b0b36146420a900f006e10dc1d84467808e119403f840b091a214c7ba947d1ae6356c13e90a91a824ca46b34465808e01fca3e8d7686470c8c0238c8c88bf17741169075278a4b12191c32326e617742f581d188b2011c64081d118f911660238c7688a3008c63b42558e6a0952191c5dd008e194446a83228873111c8668ef4886f03e40828fa318f110ce9138cee886342bc68d417b816605ea210d45b091d105e1dd917885831124160432b90a20caa20ad007059d104e1e38cfa88231eb4429939f1a55100608493dc802f18dc10e803300463b141288f770f721ef497b8c010f5a3dd406387fd091e00fc412871f050a4cdc3c086d9002d0ffe64483f59eea0c9c6a98c79229e31fa1cacec50f6e21441ca43898f5a0e221f9cf3b0a190fc608b914f20350fbe086945887db0c7c67143d588ea45fa1e3c5a11a0101160228dba873f11241c4c853069d0db628c859b26024b521b1c1f72509078e240830b0c96078a1adc33329d90d368d58c96859b0ccca73427b84f647c20a6d1a31d6a159492083bf03ce029c0a688970fb90ae601182b8808f4c6402342578e6a4faa11bc1eb1a0106c611981be8343448c09281b281133eb483b4047859a02240238449046e0d8a044c1b10112095c0d041b1807210bc0218125224606c4044909d008e06849be87b710a239c424541b1846e011c1ad4089808e00e42178043024a02240d8923b056b01fc65141b1807210bc021806b008e04948918ca28113011c01c842f008602241fe8c0319f9022602381a1213a4b0c6d940478342) (ReplayFast.packedGroup 6 0x12ac2ee8d0d02fa133c22c416983f612ac961921304d201d4353816884d306f40bec22d04d102ce059817c84d3177435392ad2192434423982690d3618540ec41bd8d4e090c2fc85dd0ca2235486884a509661a9c0fd84ab2586484c03a81bd02d334340b48464837b1a9c0c485dd048643440de861509c906f6353863f0379139635385dd048606240ef838b2589135628c801b0b36134608690be899f4b142f481dc89833c341e6869c896f058484344b180ca384224cc01b27b911461f084508163126405844ad8b720b2454240b18162138a255c49b27161a9c23e863f0bfa06f224dc6a7092f08b495642c98592125c24d94651c2d12a60c98d9f1b4d129e0c98da502863672252c63f24ba19d43aa8f58870b0e1496244a388fa09dcab3846685930b247458e1c893b29ec9ed94070f222a8224dc5a50b3a385224bc5ad1816168470f446b88d616742d38e3c88d7390c2d08e3a88cf44f48d0830888cb29f454d8787153d116654e8a9b0f1a29f2228cb4b167e0d645ae43f384ee0fca1e9c47d07a64fba0e6c1c5285a073221cc4c5013910de041936920dd10d61f08b5683bb08b40ee42a1854233a21e9c3d707a61a82150cde70542360a0f6cd8303da3612214cb7d16f21e1c5ab4201840244f400c43ff8b4633221f9c3ad227a3dba164c53905910efe2d48c1284b309648f843bd847e0ea21d9d00303a50ec60158ee709da11121d5cedd0b2a044c03c43a982323e321cfc149020e0ad21cbc01d23250e562c48444871313342bb435ba32600b41ad43758ba64dc21add13d03fe1c5431843518f5a214c9cf8d0c869f111c8f8433d8fce4fc2191c7e30fc21f3c3db914c86230404951922a861f002c89842f5aabe4d2216ecce31c76313c71e428d84924462071c28d01c50b3608192a324590b2e12482cc858304349ee42b782064f72064c2db024e032492c425990a63f6412c404d88ee08cc0d88113009906c623b81b083f7484c0fd42b58b4a38920c8c02303210abe15c8f55000a436a0fdd2c303f50a860828d4283f707ec0088c84850f11543f14257848e4d120c9c14903250956239875903b6449433941fb8022336487793730022095400d81fb193909560088cf682ab055409e4235821a4bd2106c163117907ee2ee907527e609246748219223907c61f485ab033107b62ce8d8a8377052c0f04191827e07820b4cf0d2589056e17a81910ebd053e8c582dc829b33a419a90151bf9026604c947b011103361ad80de802351f40084091819e0e52046cff9067d011e19f81032a01011610f821d19a500a6081833e802f17748bc4011808a00a4019840b085e00445dc8bbd008e005c0468cfd019a339410f814d012233fc31b848f0b3208848f7814f0f723ad41249071283211743268f3b23d2156c07c8735007e3ab4412414f843e1eb47ba8071104a095c03240cda666005a048d213002d023600b804508e64e1a00bc047002201140148cd5011a33fc00b8cfd0bba03341da8ce4811b004466a808d008e0114014842f012233940668cfd029e1ecc3d588a50ffa20a43db8eb50492092c7dc83331a020f8439f8375051219841879294829f496c0388caf23ce01920a6c04700220114014885310a21eb43db925b234620ac65740cd808e004485a8eb50f7a1ff4046828507c23402048c01119aa023402380230452192c1078249281e427a046c011008a00a410c821d19ca33f42ee83b4808f004464c808d19fe024428790590052004464c804719fa02440468cff0a1e522c0668bb9008a08d413185b719f60f1c53840cd977a2ee410f8ce501730fe412f9399201a07ec784820108c6432a048c011008e33f40468cff19320114014842f0122339405c87b3114a4fd468040918022023467f804719fa33540148c99008a10bc11483430122214c2478d0127be16840328cfb18561ddc1e8826d0419024610e8f751f5e458a046d213002232640238cfd008a00a4217808d088e4fe467280b90f5a214c24780911a0102e6038925b00ca2224657409183e22ef45dc93df0b42019467d8c2b02c21dcc7c980b8811b00440238cfd19aa00a410e8c99008a10bc031808d0bda02440328107015b4fe46724091911202b2023c0111932011402390c5002233fc0228473177233542ee805b19f634042d08767091e2164426822d0c8a0ed433d825519c9011e64c8bbd177243da008c011008e00a442182171fba412c01184490066102c256809110a20a943db8cdf1d6a468c10f93770492334c06c92c7067d0246014801b089212b481093d110a21b7c3db88451d6a468c2b283bf03ce43b47ae926f0121011e1508011805211240088fdd0036053415a4011889200a4a248029008a0b0421780cd002232546698047020e04040328889067d00460148843089200a400882c1003608645618c97176633c42469075062a40849e88859049233b436f88b10b42415c3b3828708a6133c8fd40cd808a03348778c94819b00a41608843043243bc64b4045808a00a40668cf9055e5124014801b19b649bc68d9075045a092488e8eb504321ee44508cea819b011401480cd02b633540a78cfd02d233fc31b8f9f266633920a7c14f008905a6066815b242633520adc029019a056c0a78cfd00c6087401f87ad073d056e217810d020604246728caf02ca)) (q (ReplayFast.packedGroup 6 0x16e4021876716fa13943bd877d0eea3d0c9a9830506060ebc1eb8b4f0d921b1c5bd8b3516220aec1a9804d0bfe0194271860507ce051c0a18b7316ee4d5438081e7253101362d0876716fa0f5c588870501b6009425381930036324c0c180a2804b1b1c36080830049010e2d0801702d2013467f801b0086391c2008e008087006c2d08ccf27ba010c08480fb0e8e37d2026c0170b72013202ec0771529013601c85a100e62a5200bc04d002e222402684730956459c026c08d002e01347f1805d1cbe39fc6c2801b25be33b408690c51c7a086402087b3105208d4199815480bb005c0268fe3011a194446a805d17f64b7c874846108b614da02ec08d19f6017467681ed1a31017696f804d811a005c0da8e5f1bd201740268d8480bb39fc02e8ced020a006c8628e3d043201043d98829294a08d202ece7f2a763614081944318d631a402e41b5811a005c0da81d5042201346c6421183aa0134676902b1a8e147c0f541d599da00e481581d5043200fc3d68853183e123a0eacced03aa07b48628e4283db006c16041d5807240ac18f8e66836b005c046865111aa00440698d06814f006c15b408d814e02344448016814f023423980a7095506267a1845103aa19ca053d167011b029c0468b2919d20f840da818904f21d9c00b816904223f8c6c181ed0a324cf43a088e31fb251642a480f9093e0554067809d07a206945af42118ece08440268d82842333a42ce933d11c63f64a2c8c03054106d60c480a7011a1d9c00b8169042206d4162877d02a90b166748219045a2cb20dac21119d20f843b38169036a090e3be92c4836b00e41508af916be06d454f4211a5be1d9c0b482430c8a08c4108877b18ca319c16242438ece05a42ce8645158208c4108877b16fa090c57c810318220b1602e8a9e848706dc54f40a7814e005c44480a722ce057e23984aa814f023400b838b014e02341c58e2f1c7611ac0c4876702d2057c67482dd0e8204341f78877109a4b143ca879307a20d845c18af9168e1ca49eb415f811a0e2c71d81890ece005c0b4864504624b7c1088dcd0ef61292053c04d1abd02360c48767002e05a42d082c5011a090c3bd877d0eea4d4c18283af02be1b2438b85ff09c616dc053424386e2023210ac47f005616843b3885910a24b6c45888490bda415c2228453071102360b4808d0efa4a7c9a98214814f13945a78b3516222dcc1f083e50576093438080a70f49023612182c50312005c3b385a116fa126c0468011153e339c0e083e116bd02363b385a116fa126ca9d8b7d00222a7c6418d050356006c9ee81030119126e24d848e84870b1400b8169099e11cc26a877b0efa4a7c9e48f4326a651e40af86730bfe004412181d508a2392226ac4cf06e30dc40c444cf858a16840c48767002e05a4267877b26a6057c2ff80111cae4e7c42c884d267a4e5c72444cf858a062400b85a10ece2df40088a9f00d607040d581b716be2be424783e1093635bc72b81031bb23fe472444a58206049c57c449ba5b617b41d842c5858a005c60190c518f90dc62d084ce858b2ca424d801706e22eb41168473258a45e425583850e520b14427449b894a2ca41b88cd30936085c6278cda8937062400b816909363d0c956449b8b421d9c5be8cdb07de04347678af910ae4b6405a91ec86e306243b3801702d208e424d436786e20d9c3ca44a5802e431466a449b80de2a7c9e493530561062626a84ef031233a40b48e63002e300c6c48219093611cc44484aa831313bc0b49167094a13bc0b480171cc63a0c28c816903123a0a02ed07506864fcc02e8019010a3d5a0c4c24302d254ec6c485dd0312477c39a801b217e040c8748dec89df135400b8169165233fc2d084ef18063232277c65111aa006c008848f27ba214c3d6927704323144728847f0a6e116c23990e9186105462e0815089ab005c0b484d5218a390226ac017165213541c5816908e63f3c62080111c7211fc29b404d80d6013226ac16909de43147238cd309aa300c6b244d58e821352277d0591c6913b6096912289cf086427344eb8ef64d4c9cb433988ee08cc32283390cf2539c3948f3689cf1fec93b44e596fa4f245ab44d7825e13462db93e8899f1d9c9984417844e105a025c48f27ba518c42c837106ce012a265c74109a10b062d382c08937126c7414497910a4912214d2df18f107a621481e90f221e245c041e988522d7c3c28b5a802f0e2c0b48497258a08b483a83cd03d2005c962872909964fec79b41cd825216dc62580cf05ae073208ac11524f1132e9f984ce87170e2c11c80168717080c24b82391f963014962872907161d7a18fc31f0036339461081ea894b3a0c2ce8e888937313c74443858c8a55020efc4d7094905a6877921302d2177424d8385258a08b483a81a52932077a1dfc53d077d12de23094a8846b086411a419181fe0642023c039008d12ae11681be83c70be40f1405fa36e017a1acc6bb06b109a622782688087010c61344a5890612da026cbeb0099030e38480c2876311fc1d8439988e60e62127c4bf049d12862398e4e88cb00d4ab540d38452034a22cc70109410d6609a84ca8523113c9974269a49e47aa0fcc44f03f1060637f818083f70d645594015958200520dec223052105f601a916882d305a415e86a7037a4b0c909807503f6) (q (ReplayFast.packedGroup 6 0x31473f8d8502123b5c57840c599f6322400d80a3021237c2053c2c91aaa385c70f8e0b014e32a2012c0c50b9a0092090c23302423e32046c759203204dc381808c81df2d7c3be929f0311023617d83070e0a10140fe4025804a005c04680c5028e03bc10a9167066a1d9c0b48210842b05a410a8d88846b1f94121421582d2390410a8ded07d231c463785a5046a085c93b87b10fca08e4674824390563d8a11cc1db23aa095211ac3e9034e33a420182191645069e239875903b6048c9a28675034e1bcc88742159c0a3c8c949421180f6500a0a3c0c503724314012808d018a03bc00b8227042208540b4916719d2051c3b383e308e651e411a8d33029201cc54182f514d108d60b48ce9028e1d9c083811d00e6294a10ac16922ce33a40a387671b8e12a40ba822708e651e456a855727690846113816922ce33a40a3876707c611cc2d2947916b2085411a82111a6508d62d28107023a2bca10ac4a902ea2c520a3c3e30b4a3624083922b0f621f947b1813b02863efc6f640c5811a009406280170b72051a108c14905ea2c520a3c16919d20f8c2d2821502d23452077c02519ed0316012808d002e16e41088169046a03143b385a509d62df2062c5a502d23a0c720851920e636240848147248e1cd43d887e51c0a07c42bf8ded027602ec08d8083287603140778381187108d62d28e2f1cc60fa410ac76709c9084600b85b9011a16940128169047a079c3b38d1483cf13945be83d91e864d4cab994450559051e00d92aa811b009400b81691c361d9c046814722ce100c0a6824316bd051e00b8025011a459c1138473184a308c0b491790a6e0e142f390c509561754243874d214a1b32046c5b9059205a470d876709ca2df43bd877d1e864d4c5a78b7b06a64e5c6744025811a4c64012405d80ba061a012c025028e023413c85a1002e07562dc81b5a0e6061a0a3c5a1002e01940a38215028e1d9c00b808d004a16840b481b50b72521c0ea83e11981075613c840308ee2d7c1199478836b11dc2728b7d299a0f84a3c8251048e368a0a3c017011a00940b48c2d08ee09e42d080db028e04dc2018e0707c22d5c0c1c6450466448c2ab8678828f05a413c85b920e6100c21a8e06811b009400b8169011a051c13c83e922ce0556201807b14f9051e2d08065028e055406b82151aad035e91c80d682ab01942d082151c19051e13c85a100ee051c24788530f5a035c6ab8d2d0ece094454f935314f1051e6a78da51c1a193c1288c01091d023601282790b42005c2dc804380f62a52012c0170086009404685cd02d235946a58767028e05542d08011091e07b46ae41559a9634bc03b81d4811b02348d58017008602340aa850f0b42123c0f68c82811b00940dc80250086005c0b4808d22ce079c1138182828f16840a3418388e61d9c2d0816928f2123c42c884d030634c41f186010f29060e3b38149036a060c1f18bf483cf089c0b4808d22ce353423994790ece16845be8b2d17e634b403280db091e2164428884d10920d9c9228af91952155c852867517ca0652046c5a11aae34e424794cf0292216c00e87e7011a35b415a80fd028a3522046cbff0119060e58c82f516bd04de23982570eb204dc1238463034e065433a415582d2323202ec4732695009602185a1002e05a42dc802502aa060c0c3834b03ce1d9c5be84e50ef61df49e487751e8601720f3d0731ac9061e201833516ad060e0b482111c0105562d08187030605520c3c5a100ca0854a3441838ece051e5be84e50ef61df49e487751e860f8c02ec3db07ae2d3c38b9573028e2c42012c5a100ba1d9c5be84e50e0a1dec3be93c90eea3d0c1d783d7169e1c5c5bd957316220d4c01281478286061c7b88011158a207427a850110d22dcc45d8b70804b2c4406d8c93004a064a02ec5a100ba391c6b28dad1c020524247885b20e61f9c05e8cd280bb333c2d08a2100ba051a0aad1ab1919051e2d08cf1191a347465283e3021611dc11f8519006a0524143819880bb41cc64640438b42005c0b4804300ba055400d818303ce08440518011091e041c42981ed19a61eb461b814683cf006c6208e01091e4f7442981070f5a334c0a3c14724ed060e00d85a102d2079c28782110146123c0c1810703da339a10ac48f03db11fc01587670b4207b20f3c01b199e060c9ee810719e1055602e85a102d2055471a87670022123c7168851005611fc0f341558b42005c0b48cff0ece143c2478851109233d4015847f042a055496d42118ece1684032802b08fe123c0f6c85103cf085496d884902ab09242f685ff24aa1112046c23d06b1017602184730072168400b8169011a1d9c02e848f10a61eb493b821702a906d62d0848f10a221243db80110ece533c0a492f900422c6402b857b0afa557c9a482530a421c042698b5f10de0f9c40b4183847a006c24793dd10a603e441d818280bb005c021808d0ece00e42d08169036a36ac6fd807700ba07560a48a64836b1d9c2398017007205a411c8155a8f201cc54f408d8b4205a40aa801b011a310470093dd28c6041c10b835919a5023600d85a102d2333c24793dd10a603e43d6883b24ee085c046818398324d3caae41559c1a36d462e848f299e052491a8001020e518c7268147842e0d62046cca519e201361cf8107298d010e2d0801702d2) (ReplayFast.packedGroup 6 0x14bc7fc8341022a4f340ae864d035a055a143d569017d0a0600e8ec284af040c9718005061d0266205809884ab18dca40425385be10e2123d1b9007d090e94e94ca847b0da40cc4239a466334a11ac59f0a324aec11a88710c6e486a11ac1490a324aec085887110f21edc424921b0fce44dc97c80570af618e40cc8021243a0f041ee405d80ba338a10ac8e519c1084642987ad19aa48ac9498123067d081608485a327264f741b68655000507f6383844283f7192493b41d58a32166c0c1405d80ba51f468041b78ffa22c43db811a8247048c29781b68383148c0a580a682ab05547df40c3a53a1eac92d405d9a5201740618475212e0d8a0dccc9302863242061cd251a2e030c647801b2ada168c66840c3a91a06e40618c8e837352340e6805c836f3efc8c693c118690556297811d02f5029618082ff00620bda034c0a5091d0176694947d037239ac0dc8d1728fa0174692806925aa214c3e78f7510a2075403c8f21036e00ac00c807d0382055472692331c1a2ed46f141c184360e448548e0c836f00440328e5b188e18dc72492331bb206d60a184c880d3349468b81b928fa01742cd819d03fa0674115859b247e01a44838a21131a07040db89e31fb60a0422e8975036a44aa034d2d510a206744298f7503f606d46da90a9206e01a46d741fd80d623749c78a9483f708ac96a88510f6e14643a48635041e09245318055003a00640418cae83ab241c0fd41558a32166c0ea844f0762055494841b99a3e345c692840900ba06e40fb81fb920a1054115909514e603e432a836c8373345c69281b900b907e623e8bd88373004403f81f9247e08ac0dc812b261e4c8c145845708ba407c1e68c9b089e06d4ab381ef227a11020dcc1b919e507e628c840925aa21443a484650c6a4b5442887b7002208ac7f5824900aa298c00e81f9246632c48c98cba83f306e4673919319e106e610d8386836b113c0fc82051fda09bc25141478f72015a078c37b1f363e2a02ed47d028e0174078819d802233d2078c05d1a4a051c0dc801b002206d4ab6409981323b1202ecd8b1d0a07ec6928519043a49dc3d88ecf028e5234078819d00ba33a2078c21d01e2111c93085430a82293c54e933b14e503c60788a8683f751f473241479a2e51f423c8d25028e52340f48c87120a102420a86350b3614649388d990bfa12dc83441e98036307cab641479a2e51f469281471af601d410e8a731cd64b5442987ad266a08a46724147a8fa35ec6928d1728fa11e473580330b361464ab6800724e2051c67f41db83b611920aac5ed099a05520f3c5e32655000e00180070829076e77285732335075650f8a2124ad06e60088d80836b166c73d41b18b360ffa0d3d29121aa17fa0c6d18d079506260938fa4830f0ecc8f84183821a4b840ce415f829243fa0aac8491096420a0a3c47f0c9620dc18583d31b9104de2dc8a94824309449d9411b843a18dc128952f15123b0c7728ec523364cdc34481e5259e007c1e190ce8187087402e40bd8276466a053d19b01331efc0be408d803608749f092ae80bb08a45394025a6e6005e00b80250132010c02e808d1c2e0b240ea405d814e026400b8043018616b405e805c8187029c0218099002e16e42d681b4811b023409081b0817b11dc0c140438132009400b8043017a459c70b8e3d07d2055205ec0250086361400b8e17013238f41f481691d12397c16485b91cfe061c2728b570212491c3b48af10f620e6c1c983830fca2dec5a18b4f03f6066a021c099004a005c05e80110086046c29780c319da100c19a813701de29f46be915900ed046e0218473018612aa077c1070145030e8b38043802e02642dc80bd0b5a010a05ec01701b6026401281691aaa37fc7058c2900ca193c06b8599059211cc8b38ced08060f8453e8b2301de01dc3b2878108fe0e9c0f48b5d0bf6182433390ea813302640dc809908e6009400b80c31c2e361405e8ced07c6046c0a385990ec1051e0a38e5e823702f40af809881870264012811b014e030c6768189020e32220c4c025014e026408d80c319da04dc0518bfb08e609e47e780111afa42943228227065a45e20a3c01b020e00ec11a87b0826f0f8c2d68d7527be216c3f38242818709e47e78759047a302460c81db026e2f94321864101861c1c69e843d0022317a09bc2791f9e08f40d3411b804a005c66580bd19da33ec08d810701fa351a08dc0a3191103162d6813f233e4f7a051c01b014502f68b38099804a005c16485b90132029c8398ced1dc20f8c5ab82950671029e00b80251995026600b82c9004a029c062811b18d6397c73f8d850036042492387b30f6220a43f28ecf026e33b41f18741017a0cec0cd90bf0276127c05d85171dda318c199837720ea0b1c1a2825b013104de11e92dc8237031400b85b90592009408d8ced07c62d5c54a829520e9046e0b48025002e0b242dc80a7018a08f40f3813702362bc43b285b90592004454a81471af904de0128017059216e405380c502d204dc11e81e70eca006c0518011152a042473c8147828e0a54963414796ae07a40c68ac509ea14249488072826f35d4733810902362bc2062c0a7002e16e416480251aaa385c70f8e0b00362a541608ced0e8e01ca053c0170b720b2401280a7205604e457840a7802e009405385b90592))))) (q (q (q (ReplayFast.packedGroup 6 0xa421a0d44119a50b3e239821504e612fc16743358146338a189cebf24d902de08c932108b602da182cfcf060d077683a81dd05ae0c4a181c13b02790a6683a829909550b3e5b3917a82e711cc23d8529089e05cc9c88a5a851f4e2c032408789b6165a00bc017010e336c66a80111eca335a02fc05f1dc506960d28ce2847b338cabc820b008903060f69048805b04bc9d14017847a46ac0168341005a021c67c823d19fe0a3c0608cfd0d5a005c68040c199323bac6618cfb0b4618dc24794cf10a2003488380c1195d0a3e016808719f208f4775801104d233d211ec02d033a00b40438cf91e9633fc640823d0d5a4ef40218d00847b2ef467e8203266641b467285c1043e3e740838101198603cc657402d810e00b482a8184817301bc05c905884030044684418580223412016d10d0059030e31b848f2736214c42d8f750fce08f432c402d9f9e021c7b2802c811731dc1e18c8c805b0c0c2188d1d005a327c07588af199100b65e98c8700a200b40398cc9044208046759433043e3e740c2828f0b82022c95e8304805b2f4c1108201005a321c6758cb50186058c68c427f8c6e1ef43db88b110a21a1c344848f0eca09242cc8ed9041d03b623f9431104e03b417142398d5a105a0b9c5b11f6205ca0dad18f036a296a10ac5b12609082e2278343284604bc2db84af1e764bea103c377052107f62db8129097e476482993ea83a7461434341b5802648920d1c70903f903a61db8d550b423562043c08719aa03a4008910d19ad03a604380e919aa068c33f8011042a335a0d1cc7d034632ac0818c95036a004466b8cab1f9e0cd20daccdd1eaa0b3a0d1cc7d02d2337c08f81a3197e16a41b8944f19a5068e0b48c7d1dde047e66f8cdd0b360dc41808cd281d3021c66a81d3023e33845d58ba70022335c0748cab006e09fc66f8637034633749548cbf077e0e020d1c3fd036a32fa074cfe3197e0efc0748cdf091e214c7ec8f75034608e2074c01119ae11fc074411f99c2081c66e8c951f9e004466b83f10022335c670820719ba0eac10b83ff19be082c65f811f0722334a1ffc01119ae11ec074420784fe337c28c859b192a00d4938848f001a21443db90e3195608ac1d541d3810e338466a8c7d040e100466f84051956147c081801103a6335c2cd83fe880b081c0088cd707fe081c6708c7d29fa334c1029329197d1006043827f19a90ffe9bc8cdc84ff004490f8cd6840f31f46708fcf192a004466b820719be53f4669827f289e0fc6655833595de058c65f427f99be53f46698c9519ba14641808388840f32541038cdd066a32fc13f8aef195509fe237827e866b004466b820719ba3f3c0b1427f80220cd466b420784fe081c1c9d2df19a5081e28c810d040d0e061c980ff0701070e23f816b0a6a17fc34c8596834b07b49ef413d8222033c09e81c3034a514a1f6c10b020a32a2074d123046603a418c420b822611c49c8820b15990f962cd851907ca0b3a1f5c10307d90f9e26683e58f6e212402a857707bb0924a0843db821608d61b1823487171edc1c543d78022342a1e9c7ad0f9e50148e743cb995203ac65c43c3991603ac63d43c1999e2bbc65d43b3821a0ec6690803b19710e566458c89072a31e21d7cc8d1a4e348c0eac21f03a90e4e24788531fb23dd41c9439b869a33045778cac8727068c1c943958e8a04141b6439383a232a21c5c1490d060cea0dcc19303710e26019859b25aa0e14428800728be495c65c43878b3634821c2c48f10a61eb4945833f27b90d766518ccd15de32e20e9c03324e2001c9ee403ba53a052c3d5887104ae00ec0e9800106ba06ea1c1cf5f06b50e06264814106b10dde383909884034e64111829d25d6004c10043398f6e44e41874163889a11ec35a84db0b6a559c017833902c653d42334371843e0bd21b1c73d06d90d3e2cd87ab0f5a2124429834f034d0d6e2cd9164810f47cc0434025804a33ca19cc47b0b6a136c8318f8529b1060e10f8182860711f422595670d5617f42138f4506b508de9c58338810f0c0c7e790932356330c64c8aef195e0d54085808719f6146411b4087844a004467a85a9177a14d423d831919fa123c4298fd91eea0fac2e092bd010e41f21b0c6ad08a90d6631b851f091e49c44298851081e10347ec8ffb0a9a3bfc3a18358847f08fc23b86ad037d0d6639c882286a704ec187c47b061d02a62e092bd20da021e0ff8167010e02a4860434180223d2c67a433b8a32486a19cc47d04ca113cab343358c8a4e42196cf4b00c9099635585fd08fa464c1ad801304ca13047a2869d08d24a9218fd2bd23810c3e8a2918e84cf099c2ff802b090a1aac2fe83950d390c1e23d844f2ace1c82181d33306063202182ce2122790c0e672921319fe53f48738cfc805b051495e802d086d0c069a093cc85ff42a412888a70ffe408a17bc10b0b3e0bda17dc53529110bde0a48ac929e10bc623d82f085eb3e7c229818285a71d143d987b1114a3b3c1698d5285bf086410e8cee812711cc2db8117012642949dd90e5097a43f216ed2d50a321194428403d843a06dc01e42c79d62466a162c21918290ade6bf8cef043a35a2156c497223106de3d981b70f550a861f084e6852b214c9cf428b8432316a0d6c5b302b2182c1a283f082bb49d47e441578036417a08ac229025e) (ReplayFast.packedGroup 6 0x33240bb8cb4830b0ccc0c2887d0022097c0d28c0b088e097c0bb8cb7034e32c20bbc44702ee067ca718c8282ef50c494883cf09be05da0d2cc7b00ca332c1a7922a83370614429819b19924db468c419b9816122a0c2c7ad0f9e48ac63c8c8911a231ea021c03b023e005c02181a5030a066c8d580c4833708940cd40c5847e063c06281fd197632945778cce83fb0efc0fe863710a60e6c7ec8f750e8a0ddc2a840c599de32e46668ca3018a34a213fc01d0bda09fc0294185a356061404f419b89020a9ca764185847e063c1df81850e7a47b41cd885310b2214442d8fd9109a1edc3f3855103a232a464883e325f2066c1778796847f08fc6758cc901fa32d211fc3ed065233020fac01d231d069608f823f0085063e6758cc9196a327c68f80c587c603120c2ccd115fe329a021c03b023e005c09c8a7f008606940c2807303ea09f46438c7f18f2322c6468c8f0e82063a0fac40714a23d2c0fa91e084fb48ac3d6885303fa33240518d1e83fb0efc2474185802e111c08f841900a2061477a92e70115061600b8449088e047c91581fd0f623b3c182924f030a0c5c8f0946b196107f6224844708120f2c92783171a0a4efc14f41a58c8a089c8298b848127108464f40438086024c13e8c868127006c8568d1b19de32e4666851f0b520ce2021d0c5034a51246438c77292631ea01dc03b023e3bac00b811f007607f47e782cd00863b449f583651895010e20c8169157a14bc171848701261ab40218be8866b040419f41fd8076047c11081fc859b3bbc166432b888e081a166c03b023e3bac00b811f059a00ec7e7876f062606543b78b8f05210c4e20c8447040e3bd2166c03b023e3bac08f80171f9e0c4c6458fdd059a5122189c03b023e089c32284730252414c7c0403b823e424c01d427ba71632c20c7c6370812147c81b889d10e24fb432c403b8076047c00b8fcf065609ec0c78313066a0d0463b8c89006a166c28c837086ef106c32c4371991610240089271190608dc646434180361dbc690859b0a320ce62658d28866b231408f431386260a56008829486271dbca2493af053d09eeab28c7e831f005c08f803b065610642048fcf06260cd413d8339191631e477a8c89006e063c95c8f4b19190ce63b78dd50762328a19ac017023e00ec7e7832b06260cd420c847908120ce46458c79191200dc0c792b9039e323219cc03b002e047c3b78bdf1f9e02e219ac32b072a01bc3b783b3194509eea248c7918ee32240c7827a8657321c3b78d1a862709f422482cc84fb512463c827d2426323213ed4491916102413e43059a4e4e2c14f42cd83d61dbc1838c8283d70c1c14f403b823e4d9c08f8017083200ec1828017023e00ec20c832b002e00ec18981ea842304447c141eb983e126201dceef002e047c20c8211060a106419590c5007633b465682cd192d00ee02390c5184207ac6928ca7007632f2195c6ad0086347a189c11f021a0096356802486234ebc68243058d5a010c6474295a75e320a11ecd191eaa327a108c017042231e465a833f24561eb414a8cbc8423063c008830519ce341428f81d383d634320cac01103290696a248c78832b5124641418faa02040c0828c7e823f047c98c8cdb002e10240088cd7032a01fc66f8c95006a063c66e859b0a324b5420a927110a218d4670847d034a111c86f90a30bfa06be00e83e6834b00d400b84090b3614649388ce1023e3fb412491f914c600740a28caa831f32540088cd7031e111c45a938b003a338431b81a5197e53cc98a8cab067221420d2c01119ae22d400e84db08f6005c20485b524a20caa0c7c01119ae047c0d28cab275e01e40c741a58022335c00b840904fa4e2c6704195832a33740d281a1023d06960b48ce1023e004466b8c03034a32fa0cac01119ae047c0ca8447249e06bc0d9419599b6047c0ca8c95035e32fca499539195506be008830519ad0656008919119ad047e00b841918fa006c08f8cbf032a336c0d7807f19be074c66e85a305d2518c108804483a706bc66f801700fe32540ca8cdb0022335c11e8447116a426410a8273271600742f6876502763384029863703a508f60088cd708f606bc66f801700fe32540ca8cdb081216c426d938b231e338400e8637091a494442841af823e32fc00b8c7d003606bc66e9467195608f464a8ce3009a0e4a11ec19519b6005c63e801b023e32fc0d78cdd28ce32ac297801122b2335a0d7c19519b600449de8cd6832b005c63e811f197e042419a411f802e31f400d8bad1f9e065466f801119ae047c66d81af047a33720d7c01119ae2eb41b8411f99be005c0088cd7023e4e2c9d78ce104aa32aa08fc0170036337408f859b070906561bb8c7d175a005c7e7801119ae065464a81af088e081c26b8cdd19a6024c1888caa835f05a46708017003606bc66e8ce3091a16843b393dd10b23df48dd902101f2213410b85c1093e0d9c1a041af88e614a42d98312832b004466b837708e605a45d68fcf08fe0c5466e8381088e3b9c94885b70bf6137c26c830d032a1b043a984bd0e261be43ba88db08760a6c67181af09390e060088cd702d2338467181ed09190dde66d801718fa006c019840906ee33742cd851919c6132c20a838528c6334c31a821724610dde00b8cdb18fa006c0088cd7275e0fac65543719f9e)) (q (ReplayFast.packedGroup 6 0x11ec26d85b508b2163c2c88a8d29a629da0ccc48d10a21edc42987ad245605ec0238c97032f020c761801d003106562469191191206160f68c8e82f7006c16241778ca223541dd815482b711fc962907505c60f3487a415588fe21042398645046619ec32384a081db177407640fd8056210432888d50bba0772077c47708fe19148c8831901de19ea074c07b232203a2077c47f02b503b6015884103b903a622784ac81a7194446a80d281cb1bf437f868c815f07b467940a982d62372045c2c318f1012e9198cb080870e1c68d403b823e4ccc012c11f008651bc008803b004a05a402580651906339c684912f00e1012e01280a9023e3f3c11b4025802200ec00b80e5008602a401d811f002e05dc025808b19e2009467780eb02a9022e00b811f0076010c0548177009602bc0aa80512862022c09d810724561ec43f280e91a460ad469540e981de03ac69440af8a5e03b4113807302f606146468c89191e03a40a4876727be03f442c80f9109a3bb4057836714e906160bd810724561ec43f287ab0f6e03bc69285a3029206520bdcc7701de329a025cc7b1996006c6678cc119a216843b3804a82ef02a4021811d010652d488087770429040623993910c8211ec10a90a507321c1418640a9823e010ca3780a881fb4f7c80282b4815302a4909811e8153004401d8017015203960328c8319ce030e0778d0c815300ec0548043023e005c20480e501fa050c0bd8101018632b20a1cc7918f632346448c8b006e148c2d19270820310240bd833524561eb4429817705d232da07ec017023e00ec02180a901ca03f40398c7918f6022c09f80a3091a21443db82210406015c12494191ec2483415540fd81465122072d3bd01fa039466040fd844e05d4039810118f231ec6448c7701fa148c0a185a3030a0c8c5308a550332155c1b48a6682030cd491587ab0f621edc3f2810102ee32dc64881930b460656356819482ef538c0778d248203324c6548f55199502a6008803b023e005c05481771e9601946588c831a0e339c080801b05b105de008817704ce32c4641818fa25e4a4a054c0430076047c00b80a90022063c0328cb11906538c683418f80a21024076808b02f6066c65d8d271a464a4c85685a30f56111c4248d45252105ee0198ccf198232a46668ccb0c6e148c884925a81cb32b463f80c3a9c633b2054c011008600ec08f83152322069403240a3888e296a021c03b023e3f3c02180a3015246ac05d8119010600446828bd30a6a474c8c6816726d207fc18482d71fa102a608f80a3214e028c021803b023e46ac05480bb823245fc22d817b23a102a60728fcf002e047c01d8043014602a48d580c319e2042c5f180111a16020c8e98119296a04ec88080bb088e063a061c0e51f9e005c08f803b0086028c05485a92356474c09d81970216030a0cbc011069a339c24788510f6e07d402940c38106046488091d302ce04eca5a80bb044a013c22b813b0b5200440cb8d09178a030c0ff941a832f111cab3818f831e426425984c520d5063e068908a817716a47c4885310b63f6441d87e7032e02ec8d6849f285e107c65180012451039608f8043077a028a054d1ab192600d40328cc1199e10241129497199a1d1431b8415199611ec1548447061e22d426d9099027609fa051c03b002e028c6438cc919d603bc68f40a3808600ec08f80171f9e02a46608c7f2866028c67940a9831e106405481690c9611e4172832d01ca2e345c48c8919160f6c63b40e582d200447a5820103aa341a054c0e5037207f405493b1171a2e240458c8907b6322a0fec10b0b5232346939247043e1d143d887ad0cbe3b3c429879a81530044054820129fa320a054c1b90b52106423c93910c6a07f45c78c8b0e8a123c42983911eea085c054865883fb042c13e41b998f6333ca7e8ccc81cb063c07281b903fa4ec464641fd83724ec46448c77071651c20cac057033209241ec82b081cb06e4085801101ca065464180a323c103963228227031e01cc18786ad0426039452741b998f6043491587ad10a60afa0c7c0110832063c2d481b902d2121423c830b03fa3d2c67341fd8a2e3d2c64181831a1106e60c790c504be0144008808b248e0694a18834f02d6348c0758d20834b0f5c0758d08831f097c63d8cc100ca0434a18816b034905de0b48c7b199a019485680c580564f8a04fc447249e320a021c03b023e005c02184090022063c04f8cb51a36341468c80370a4606c47a592711a39027e0bb91ab002208fc04f832d22762bbc6568b9d173232dc11a8cb8813f031404f41a79922328c9df8ca4813f08fc04f81a7181630840dc874504c106e66608cad29260d320c7c177044a46ac11f84090c8a063c23b8c0b184206e40fe8c91006a0d849d541fd88ee302c0dc8c210d5a00dc22a93aa837330846498ca919961ab47aa867910e24d1a0d3ccc9196a346411e885126d905de11f813902ee06160398175149206e46658cb7027e32820bbc419047e05dc23c825f0022061422381a7078a145c0fe82a725ce3412153c4470022302c9738ce70306320a0fec44725ce0a7a0d3c051047e022c0d38cc9033634720d3c051011606940cd83af19e1066e1e580eb29c634820c2c051030a484c0454185802242b49158d1b1a420d3c6844177904e0ccc008819b030a) (q (ReplayFast.packedGroup 6 0x523400f807f081200bc5c58c8b171a2e2463c8c7700d20c4c0e08c8880d3094401b801108120a949bb91c30002008429285271efe4b342e29400805f14f40bf801b005e01a4045c21d0c6e4abcab68fa70f661eac45887b71dca16bc8cd4069802a2f7c0088d0917b609e410581cc805f006c008801504f201fc2048b931946326c648863724de4abc22387ab220e081c650401f802a00ec13c807f005e007c6458c8718ee0a5416e8c88803f00bc0b2802f0036005401d8279291a01fc00f82df04a249dca3187b30b3208443fe8fe0805f0054008802f040234146418255196100be01d801504f201fc0348251005e022c5c58c8718f2298c1838c8881170944204801b0116027c957956d0f661eac45287fd11621edc04780e5179e046a04fc01517b6346c65c851f071207ac690408b803605c47bf406998ee328c64f8255192100be00a803b04f2523403f801f005e016e6458b89190e082463f402f84a2005400d804705be48ac9ee87b30f5616643fe87b7050a466c1ec813b1fbd007e63b8ca3193e53f464b401582d200541eb802f25be00bc8398011002a32c4641801f031e019200fc01f04ea00be0179497005e009400a801119ce007c641821924ee1eb4429848f00b6030c032405b804a09e432888d502d230f402d8075035900be00a8011003e00bc2e68c82805f004400a802519ce007c00d833527ba343461e83e1062a0a2c1288c9a803f007c8398011002a007c01792df196100be00a8011190634141a8922c803f007ca4b8025002a00446738d051906006c0bd82c123c1007e00a801119ce3414658851f020a074a00ac01520e6009413c801f0342005200fc01520e60054a4b801f02d2005423f831917c6194446a802f0ba20552017c015003e05a46788c03199e32ec0128d1d0b5246440698d23067a21e200fc015003e521c00f8015005e009413c83a108fe210400f8177002900be00a84ed003f027c0458d1917a6007c00a802f199206c4034805f193d022e0459073002903161c191f08117007c00a80c5005e022a062c09f018a302c24788531fb20054069c47f08ee191411983192246525c077851701f215341d38735236503166018014813f007c0179191002a022e13c81b2805f521400a401f802a41cc012401582d2007c00a8c8d199e00bc04f8cf10116348c0c28ca529c24b7c65d409f82d2005400f8ccf191a00ec10c92770f5a214c04582e91a45022e00f8169005e194446a8172805f05a400a8c8d003e333c01d8d1d248e04243d887e5005e07c4695402f807609e400f8169002a32346678d1d248e1eac3e687b700f604ec46e8ca51e9a052465d830f1a45005601d801f005e027c5c78c7b01a6031463f808b1912168c034801518ed034e00f809f18f600bc32888d5091a0ba422380d31911031601d885b0fce4ef464485a300d24fc463b8c7908fe0ee204fc02f0076007c32888d5013e1d640a8844701a6006c96f80c501ae4f7407d833e81af168c95840c5818a035a069c10114b5027e01d801f0116027c057821924ee1eb4429848f018a041c17483df0516094465040c59996168466840af998233b4a5e8c96813f056c017408ba77a00be045801f005e31ec01d8279190e4c5442888490b5201ec644851900d2502c63b408b803e00bc63d803b190e4c5442887b7085e022c223809f116a0a0463b408b803e00bc63d803b190e4c5442887b7018a02bc63b94830116466a057c01f007609e4074402f818a007c00d80af005e06c49ee92df1eb502be01d8279018a02bc2238169249e03f2062c03b04f2007c03d8169018a321c63d8c7f262a042c2d4885110b61edc3f38fff0276237463b82f729063b0c6448c79003a11ec17d9075068a07bc1be40c58076007c0628c13077e512a062c01b01ae50cc9ee402f9a322fe4665401f8ca223540b4801f17c600bc26b802f02d2007c646803b04f233c410c80d302d2007c64692770f5a214c01783151a464124695402f82d2007c646801b1a3a00bc69585a702ca0e12017c169003e3474646803b19e2104499a401f803e194446a80c5025e00bc5c784d0805f007c062875902a20614223801f025e00ec13c865111aa05a4118802f034613420c2c841002b11fc00a415180361234ab08c1481a701d40e640c5803e00ec13c80c500ea09e40e640c582b6007e00f803b018a321c0a88c89032a31dc0c280d2832b0944531842882a30314643803b02a2111c0c288b518ee0074647929b1d850546062801f007609e424688510f6e049c069807518ee466c09d85b51ff9034e0ca80c5803e00ec069815100364b7c0628d19193e32d41288c1f055a347a0a8c0af088e09e40b480fd846222d4017c645005e084c8948ef281a7034c00f40c5983e0e12057c01b02a23dfa00fc03b04f2007c0578c87030a01d463b8251018a322496a8a6310a203f463c4185885e027c644818525a902be00d803b04f2194446a80af00ea06646758c97060e33b496a859b10a20e1407ec7b701f9066610c92770f5a214c24780c5183d03f6181919a818b194446a8306815f007c0628ceb232233b405792d4818b00ec10c92770f5a214c24780c5183d007e01d848d10a621443db8279081203f403a81991712321c63b82511d86466c000801f0276408409e8c7902960c9c644863b0c7a) (ReplayFast.packedGroup 6 0x348c20a92d50c6a214c7ba809f00b609e40458051001208ac89593fb03b20fd467840b3816602f4008809f011604947778cb10a3e47842d3873d273e214c7ec81d10a92339c24f88ce817b4e2c05740b3815e016c008808b091a214c41d938b178a3fb409280cf049209bc135808923f2127c0f940af802200245f08be30e42342a04fc0151a36024c021805b002a024c69092d510a200d420484150c6a14640088d090012028c6934093802a004468480092716349a045c0930076027c04581e9190d022e04f805b00760044049808b183e123c42988510f5a173c644864b0a32320c051c47d0bfa464c22781af2145027e008808b013e4e2c682409f811600ec00880932716320c0ab8d0c8127022c00a8c8b0402346c00d803b01262fe46664093802a006c68d938b0086518c1c2816505bd022e00480151a4e323468e803b0036087425c8d2a80b7005401d827900fe022c02d8c9f0746005401d827900fe016c64f808b025a022c00a803b04f201fc02d9313193d016e00a803b04f201fc02d8ca10116328c653873d0126324c1b68c4701fe0dfa049c015007609e403f8ca30012329402d8093194e1cf42248c9b1942464c00992d506da214c07c8fd91006449a049c015007609e403f805b1942328c0458b97172600246528fed04de09ac8a0808f01f204c40c38745192d023e8f888531076166c044849f04b24f9c20e86530005022e00a803b04f201fc6518c770036016c650956f194d016e00a803b04f201fc0088c9b00124e2c65240218b6e04a43b184bf019e07147d083c90165007e39f83e10cba0a143ca863507b9002600a801f007609e400481f70fea016c01a803b04f2005403f80090042028c00f840900d2123c938885910a222c43db8ee5233615cc68c8ccb05fe308491980ae80b700ec13c8015001207dc00f87f50115002600f909700b600ec051801f011e024c1ab8bcf043600241fd8d1e812700ec01080a3003e0b745ea82090719023e01d805b0042028c20480bd011e34640e08cb4811f111c01d805b0022094401a80210146007c20482dd1842341c0be941710261efc67685ed00aa0904095801d1532013a02dc015007609e403f80211942028c00f840900b6425c64f405b8c6e105496a803710a60dfc7ba90a88043005401d8279003e023c0fb802108ea4bcc01d805b04a2008404780110146007c1348065196204fc8cd93170f7a2ff4673405b803e00ec13c8015011e008403f8011013d008601d808f0022028c00f808b00b6008422380c3177e3414104923319cd008602d808f0116028c01d8251002219fc24691c310a21bfc3db802123360d4c5df405b811e022c01d80110146102405e84470186019402d8d04811700ec13c801500fe028c00f808b1926327c06a8c4706fd023e00f9097014600ec00f809304a2004406881590226034c2238311011e2efc1048ff919cd034e068803b0126004412880a323861bfc01093af177d034601d8093002200d40518637003e102405e84470b6a030c6828cb10a3e0c9c0539417115604ec6738ee502560cdc98740c3916a426400e85ed1d86461409040bd8076094401a80a30812123415293772386214c428800b0dfe1f3c3db802123360aec5e78b9901b2430a049c015007609e403f809319224ebc0088c9a8127005401d827900fe327c0518409206e214404940a3802a00ec13c807f194602f469080a3297a3332051c015017a3484051803b04f201fc65182510b6e34a433f85a10ece1abca6640bd814600540088d09003e09a400f80a3002a00ec13c807f002234246518bdb242a127c19582a500024082051c03b002a09e403f8ca304a2346c05180431a42123c531885119721edc0cb40a3802a00ec13c807f0022342465180a3017a111c45a93af003a3334a3a8ec2817b028c00a803b04f201fc651801f091a21443db94bf2335028e01d801504f201fc1ae80111a122f7c5ed8720813f09a464d408fa13222d42f6808f230a4eca047c013003a44e4592408b8cfe00542048c93034e327a034c1b11816346202dd3bf1961007e00f8015002200ec13c807f0116320c6458c7718f6016c034919b0f7a1edc45888511dca0ba43b28215191101a609d814904e63222017c4bf005d008612880350022102424682a526ee470c42c8001004222c47bf90211dca17142e192cd092a40b202dc0690116005401d827900fe31dc180805a80d3007c0458c7b002a00ec13c807f18ee2e245c68c8b0022320c33f840918f2050c9df80690146321a045c015007609e403f801f0036022c10e8637255e55b43d987ab0ffa22c43db8d51011e09440db919b050a062c5d0408f873a324a045c01b002a00ec13c807f003e33346518bf904a2346c0458cb90a5e10cc1ef84e681174a4c09f82c6805f14bc08e8083231a4da40688fa127860c2200fc015007609e4a46801f005e2f440458b8f022a005401d8279291a007c017808b00fe31dc6458b8918fe086c00483fb191d022e29e817f0036023c045808f022e2f4400a8bdf0b6e045412882df19de49dc27387ab07b21edc05e81c8811f006c01981170022005413c807f0812328c64d8b91172a087431b92af2ada3e9c3d987ab0b3222c492b81fb275e1c6c2e285c3194214841fb8569111a414444a824d0be900be00a803b04f2)))) (q (q (ReplayFast.packedGroup 6 0x2467c8011002e000c64c848f10b221443fe88b1004a33fc0318cfb003e320410e82f528be33940338cae803f0024a3e8cfb0022005c247885110b21ff4458802519fe1edc42987cf00ca086c0088009002e123c42987cf10a21edca3e88590ffa22c40128cff19f6019423e884d1eea17f400f8d0080cb1464a3e800919ca0d5411790e314c6052c005824901c5018e004947d19f2000c64c800928fa123c42888590ffa22c40128047a71633fa012c7b7001251f45db8bbb0022005c08d820908ca320428f8354800751f40048cf9008e004400b80250006018c640821d05ea02b2031c06b1069000e004947d19f6011c008801719fe18dc031806b000655b4640406380220024a3e8cff0c6e33ec28c847f0056005c13c865111ba4824456813b04921d9c02e8bb1099a0d6c0628881088e22c4a138ee6804b00aca3e800919f2011c008801704f20094a4d8c81043a0bd4672806304e233fa031c02b004a002400b827929360924a3e8c8100b6453c0144047a8fa004400480171986011c64c8aef188e0d540324047a8fa002400b8cc30022018c67d820525aa311c640885310a2011c7ec87cf10920d5407f946b260e1a8c4684063a8fa002400b8cc30022018c032d3951901018e23f947d0012330c008804719fe493c26d84471e2212440e18853195e3f641b54047a8fa002400b8cc3177600442478c4710a621443e7804706a9016e004801700220874031803f088e1ecc77388b1245d011e07f804680ab216442888b100971edc0ed40478c6e00dc9d2835902823fca021c2490bda470a01dc12b261d0066357805c802300641008011003200249b98cf4804b01ac8e54019803200240128f6519f90066004802519fa346c00c8ca317be23540238d2700763484021851925aa214421380a2808f009468d80191946002400b8bdf19fa2354128803b1a424b54a5e8a6310a2333465c87b7233604ec22692c8807700940048cfd007611c41788009004a33f401d847117be23542eb403b804a346c01d8d2708fa002400c802519462f7c67e88d5105a21742fe8427003a13349c583e51a4100ee0128c8b1a36002400b8cfd00764cd40f3403b8f5a214c3d587b7004a002400b8019194633f4761848f003a1ad40214025803205a4004801704f2117a00cc019001233f4886802480330064012c00911aa03b467e8f6511aa03b40048017191633f401588411a360094429829d028a1eb416f8047007d009600488d501da33f49bc92d51a410066420805e802b111c939400980b600440048015009600646838c3d091e21443db864b004a339c91993d3051a32c2012c03b004a00440258019187a123c42c87fd1a1a341c00a821b07c20a8c86982888033002423e8019002a11d4325830b262e42cc296822b05d5012e00c801508ea0e9400440158076009400880150096320c61e801b2ad9012e01280150012019402a4015802a0024012803b00224e2c1478c830036087446b8d0c802b005401d8279291a016c00c805100960082032c03b0f721edc3d688510b9e123c64785a11911012e00a803b04f2523400480250022006424085290b663ec4032812f00962f04641801b043a49bc0fd841b0bf20d0c1148f3b14dd01960048019002a00ec13c948d004a00440258ce719060adc00d85cf182a1ecc41491e1035a1cfc1f082a1066a0de41248fba80974e2c004c03b04f2006400a80090746006484b80098012012c691803b004a323400d956f1a55012e00480111a160064057804b04d23232025c0af0012016c01d80111a16009400c801b24de111c139918f036a04ec00e8ad719e1009602d8011001200546938d090096333404980251a41012e00480151a4e016c0088d090096348469485a101a1012e00a80111a122f7c5ed8291003100961cb94ce8033006402d808f1992009468c80111a0a002468e804b088e437c00e94ce8097002400c8d1d00b6023c66480251a320044682839729a1009600c80111a0a00248044019813e023c069806900b6009424788510f6e02cc00c8449011601946238aef01aa012c67340d58f6e015602a805a80cb016c02a8064804b016c08f80d501ae009400c8449274e3d2c5778cb081af1aac04780d300d2036c02d805100ca332c11b85b902ea064c58840d5804a022c919805b0012023c1e040d381a602cc04f805b00321124047808b051e311c577827b246653ba069c0d3004a047c00c8449011e016c9d3832d15de09ea069c025011600642248447011e016c0048ccf1a1622d400e94f3246632ea00cc08f0012005401d827903ee006403485b9095a2a5405ec60f0c32188c3138a9315222a5c53588b7063a079477d4019811602f402d803b091a214c3e78011011e005413c81f715d63fb484a8333049203e48fc801d0016006486180e704f502f601d80b3813e023c00a827903ee022c0048ccf188e5024678408f80b60024008808f1a3a34149c580d2811f027c059808f183e123c4298fd91eea02f401d80111a0e47841b1912701f2127c20d8f8b119e339a05ec03b016602f402d80d3983e034624788510f6e015623e864b232617f400e80d100a9023e04f803b00b602cc05e80110116034c5e28d071fda0494067826f04d6023a069c47d0c96464c2fe801d23f20346124931e817b016c01a80090812) (ReplayFast.packedGroup 6 0x22400f80a19f42032ca9540638046067c05a80a1008d01760b480090072484c031805100ea01742da835f287a11e403e80510bf2101c5e180a5065d01f60048039024e17e4606807c80bb03140048039242601440318075004201740518113080e02c407680d701ca0b7c62740b18226035454e40a3a426018c02e8095824e002401c805100ea00840678c3501923a64606849f012a03b414f80d70126167443a4095812a085c10e932301b2057204ac1710845018e06280b12426002401c809508f2018a032c04700b638ac02a40638072014401d80770007100c00181388077006c2598063022a2354073803b02a9018e032821d050e018c258406589662ea405180d901b6019401d815e812b02c49098009090216c42948fb1096617e406080948187006c01c80e701ca03bc0aa40c1826a093c0bc87508163484c004803900a201dc04a8089059204da044c4bf0111025601c805100ee100c0018a7c811314f4028834b05b6048c09a817501a6026c52e8a5701621b8c52f810f05a100ee06682e6803f00e406981212261002600f803b01fa025406781cb024a16d477784810c96002484a8fed203e116c7d9826f04d63a942c68593011213741d684e9035240fc1984095819e04940e585b5261e032499c845b1f66083481f407d896605a4067812704a64a0c3668479064100ee00f921301fa00ec03e809502d203cc089812500b6192c11590530e8a010c1c7807a812b033c0e58125189616dc25f84751fee0b8483092690bf20c6a03ec64b00764c5c0678fc9012a407c124807d0666016c61080af81a201ec0a58eae8077033c09281cb00a23fb47ed909504d6051422d81112112054c3848703035600c42278512803f05a4909803b018602b400f80e301fe2bb4060810b01fe2bb406080e3015a030c919809f027e05cc05740ff81c602b406180b3029203fc08990ff2632030207fc05122d900ee0b4803b242603f407f815882bf01c4671907b231251aa0acc047271601440fb815900d201ec0c8833315d503fe08c81f72129033626282b3080e2f0a05bc409210900ee0b4803b00a203f4066804701e603440ac8079008605240af80b7022605d403d813101fe2922066c051008e03cc068805b0292167c0bd817500f6033408981310b7252ca066c0ff0a324aec43887cd044a03320bdc051017504ce2dc82c914c104a62d283e9161500ee07e87f502660f540fb400980760022085c113021604a2033c00314b1018e0338e2b00c504a610d83df0226101c20180d51501034e09480d281ab1cfc3a280d482ef109408941398c960be4179813914fe2932080cc1d020105ce07f946b10e607c2080c33f20ce32da077cfbf0276040406180ef00462b5c1768112804b03f400d802482cb041c123415b8f723b0a0acc0790fea016a0abd425022504a609f812882ab03bc899809281bb08840eb831f028901663e680dd00b1054619387b9238d053e0868113060200a20a6c12b01f9050e9c58264828350dc11c412f845a536a05ccaa7017104b629881de823f11bc0a741118222063206fd373007b010c07986372a5e17047cf93f3022500960218025023e00f407940598f6e1f3402c82cb01bd034e0c980d2825703cc3b780c482530524047400380060532090c0031b8d047e0018bc68237000c5e4411780062f3208ac00318d9044e0018ce88203000c6c340fd8006321207cc003184903ce0018d1281df000c73a40ed80063a1a074c0031d19039e0018e1881cb000c71f40e3800638ba06dc0031c7503660018c3a81af000c74040d580063a12069c0031c2d03460018d10818b000c67b40c380063982060c0031cb902ce0018e5e815f000c73240ad80063822054c0031a29028e0018dfc813f000c6ed4093800637aa047c0031bd1022e0018dee80f7000c659407180063732034c0031a05019e0018e7280cb000c71b4063800639da02dc0031a1d01560018d16808f000c663404380063362012c0031795007e0018d70803b000c64e4017844e43c414981be802b04fc8984011a016083a004c22b03c5000e004947d033a0024a3e801108260024a3e80431986000c5dc8bbd05210046004947d0086330c00a8011002e009464c801d1902192c10e8003177a123c4298c010f5a0924079803f25d2007a021d47d001251b400a947d0012004400b802519320074640864b043a123c4298c010f5a092403892e919c90076004947d008633ec1e3800928fa010c67d800308ea009464c801508fa123c428864b06161edc8598d010a2e32bc871814b003a15e426681f88087000c23a8fef002900969c48014803f0cd46724015801251f4008801719fe005467d801f193201541e3848e803f0024a3e801519f633fc0608d00802b002400b947d19fe005464c82510006004413980c30276111c9854015800614a423d800928fa33fc5dc8bbd0022005c13c80151902526c10e824900b609b400f8c2b1f1e05843b284e10d16370c8288f751166458c3ff85c1121e0a0a00fcc81198601ec07d80a9195d005600192a904d1000e004947d19f2000c2cd8cfb008e0024a3e801f1932005c67c80030b52330c2cd8cfb275e32bc28f801108ca0054061401f801251f467c80030b3633ec26d847b0b52330c008802b249e3aec8b08445088e010c67f4003a8fa)) (q (ReplayFast.packedGroup 6 0x944007800308120c9c05388ab1dca1d94005800901a1002e09d80d3003612c2002d425281241cc047809f001207da001c04300fa00d400f87b90f7e3dd40058003012618dc85480b70226509404f40038006002c2b3807d0086007c3dd887f0296001400c401f84a2446403d400ba94a010c03e907302260bdc28c82510016007ca428ca88017159c00580ae801b003428f863702a205f400587d328a1009695d833b10e1008e00a80ec804301f4854889d0f6e212c232804b1d8a466c772851701a201a409d87650035003e010800d801a003c8a5401184564af48e981450022059c12d81ff01ba00c2008c2250a6a12cc0418119231a45fc008845d222e446c8a0401581e6005c8398017048a3b8c23b801500a20ea414c8078804304fc1938146802f000407e4015800203f4004c0092126010a004c00902360c1a004c00300d2008c05480351dde049403d851f02b6031c89180f28003005403e867f0002005c259805b022e046c29482cf08e616c425f8e5322f601a4a4a80470e9a008c03d80250012031200bc07d0002046c010807b0072044c00b804304a200bc10c87ab04ae1edc09f8eb5008e0c1c0344017804201ec28f8029002a089c01e8333002e01640f087ab2a59005e010803900f600f475280150c8a089c88d8001027604fc02385b5019e164454784dd20ea04bc255825d0d8a005c33e8297066100f6962801480730054118802100f6147c0148039008e04fc055805900d21eac90f9247018900e600a8231004201ec28f8029000200e402885b5019e049c01e87ab00b204ec0e281c707f201d201ec0210052046c08b807d005e48ac02180770189008600a92c5004204ec0008eef008e046c08b84b3002a01f41a38025018a491c3d587b72336015c879804280430004777853500fa19fc3b6834700420f4400d4021802a000425981170236009401080c4804b130c1ba4021802a011c92387ab0f6e01b200dc47b010d005600a80f2801303ec00440158042415401280431f9e00840008039018a053400d9449008e111c00a8069226601ec9d68fbf022604ec10f8164802b16c425f80490a520c1c8318a5b02da0052012c0f300fa54bc2e08279004200e482e802501890086010807d007a016a010c05b00fa000407986370042513c026cf9f0225008613c8fcf00fa03cc31b8001006a01ec28f94b7008e04ac0b180692972227487d806700a9005626d9121211645048df400980360052002c519275100060688021008e00040898009018a013402a400181a20084023814900720144039800500864eb403d8175020203ec7aa81350f56016c8e783d300021ee489b40098986008402380d101020d2400440818042011c089810701a2052403d852306460e7c02a4021800a010c01091f3018901de26180cf0312088c0938253010a020404e900b27320b5403b4021800a010c06880390832006c0a68645044e0084918827500f6535402d402181a2044c010807b066a090a010c1130042479c02d402181a2043491587b11d9e0fbc02a4005800a00e4028827900ea034403e802100b600bc3d587b728be466c181807a805f09e406f80c5029e48aa002c27901a201f401c804729e21ee43d68005004a03cc0629249001201ea002c07d01a253c43dc87ad029219fc028811b022e00bc03484870046022403d800529c203ec157805b018a08640bb40898c8a046c08b8089018a130c08f937081132b5c96f8112805f046c08b921f018a5384923807b005e016a03ec003015101de88d830880e30e64887406da0ea092475a806880cf17049ea4065a1523e6c1bd405d81e603ac05440538152143c034404581fa0ff4062403b80da490a00fc1050375000ea3e80028013130c02880a10986016c28c859f01e6060c159811280070314001938b02d2007c0018009007201440a6804301a2523407980210b9e016c3d587b728be01ec09e813b072e014a00fc0c50006113c001938b0076007c0288009007201cc0ba80d3026500ee00f803b008e000c52d80d300a205d425f8009007201cc8c990a30026011409a840300cd011660e80970136023c045807109e20a6c094403b9e96000a00fc003089e01440048003003e00ec0b48062807711f4ab382790a96050a00fc44f023a14bc8c686b71f7e12fc23e956704ee10fc1f99141042a05bc19291128007000c06240058206008c07a80050571000e034800900ba05a433f86ab0006010c02280f28007000c02e86ab02d2002401c948d287a007c2da8eef019e006c223829f016a4784070805b00524abc39e807d011a044c20d82d2803f002401c805100ba1aac0018169291a006c33f8021003e00ec02280d701d203b42ce85190996025408940458046006c2048035043a4abc930879d017e1eac36f85c30496211407b836f248215942498f5d030222547d388110e36223201dc05d0d56010a00fc01b033e0a7c05a91e100b64abc39e859d0a321ec40468ecf08361522001c05d02d2002433f86ab003e120433f800900ba05a4355801f0072014403b804508f200ec00140638086019407940458036030c29485b100c64acc3d5883924ee085ca0f804480c7006c05a8047255e44cc3d5943500f5007e01c805100ee007c16485b900c602f4542406380c60a7a00fc03900a201dc011801b097e) (q (ReplayFast.packedGroup 5 0x4fd49968112801f00242db8046801b12ec062400b80160042003c00d000e010a006c001001a09e4035800e80230024023400f801e011a006c7f50005002e000800d0e0a120c00880030a52485c395846d0a52120c90b800b025a12ec8bd8071085a00b482340118022002c1318042802309e400180c5062a01fa005c00b05fa1b2c3bb800d9856000a005c0031de20af403f80c517de05842da8f95025a120c29484bb200212d437692868013003400780010016044c001803b0011003e006800100fe51f4062400d82d2000c0058113001a459ca8f83b4801b0034001400b8002000c0058043001e11d48c1400f801e002c021947d018a00045cd805c801f002c8738042801751f40628117000209e41ef807f00be41d407e8249001500360b48117000205fc029847f02810006000801c8017041c14540038002007400180c5000a01fc8d5814d008e0026909805c800b000408b801d0236177401340038006016c0008117003a001400480b90002007490980528013000400e8005000e00ac23f844b115e487c22080470bfa0172003c00123560072002c0010986034428c8419003a010c002816901e6001c07e80452796011c2e0859f01e2055a003d0fb000e010c002816901e6087406885c11fd20152003c1090052530402340058086130c06880a90012112c8c0921f254e10ac22d80f301fa170431b821d000a196c00388a71f2e1ed40898041244e00a2004c0d1015201a4205937301e61224002c0430a320014019821d234d001600080430a32106400e80fd008a509402381130b3e0192001c001003a045c08d805b0906000c0549379000a130c259800901e617949b840098002010c00e937900d2102c31b800900f600dc28f94172972044c3d5942501fa492404880468013000400e937f02d614d4a1d804d01f9001613180528007000400e827100b6000c909800501fa00a40b480f300860874031805522c2405c0098333007e1ecc414818925ea044a002c00101fa05a400e853521d2018a001c11b022e4692000c01700024c6402d4001800203f40019093000a044c09880030476013c22e81bd06e50016002800300fa00d400480e70c6e1d140058ca90a3e4274056840910222274101906d0b825082005c0f904f23f3c028801101750026004807d0c6e009400180510016034408b82791f9e0042005c07d001a01ea004c0f3000b47f4001c0050006010c919802102250016001949701e5000e02180050226008400a800300a206840764005800641cc0118131045e013c22d9425000601f402182510c6e0014007800b01660024056400b808601f428f80990c6e) (ReplayFast.packedGroup 2 0x680050006001c000807f018a11b400480470236045c00584c6801b003c001400b800e0014000800300fe0032003c00501e6000c000825f002200040378061241200040378005000e03f4095807b00d211b400581cf0151002e00580d10a46001c07e803300aa000403794b9113a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34630 : (runProg 6 (evenMask 217) (s34630,get4 s34630 0) p34630).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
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
  have Z4045 := (m.poolC true [7, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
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
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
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
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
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
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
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
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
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
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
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
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h4 h8 h18 h38 h39 h56 h68 h74 h82 h85 h104 h108 h116 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s34630 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3563,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u82 Z1026 82),Z4596,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R Z1655 u128 128),(R Z6098 u128 128),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u116 Z2630 116),Z7432,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3755,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1212,(R Z4857 u8 8),Z1212,Z1212⟩,⟨(R u101 Z1998 101),(R (R Z6721 u4 4) u68 68),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2819,(R Z7805 u104 104),Z2819,Z2819⟩⟩,⟨⟨Z679,(R Z4028 u8 8),Z679,Z679⟩,⟨(R u91 Z1385 91),Z5244,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2265 108),(R (R (R Z6847 u4 4) u68 68) u128 128),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z778,Z4328,Z778,Z778⟩,⟨Z1528,(R Z5870 u56 56),Z1528,Z1528⟩,⟨Z2414,(R Z7008 u128 128),Z2414,Z2414⟩,Z3267⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3595,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 (R u82 Z1122 82) 85),(R Z4659 u56 56),(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,⟨(R Z1735 u38 38),(R Z6317 u104 104),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2689 116),Z7477,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R u27 Z518 27),Z3813,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1243,(R Z4902 u8 8),Z1243,Z1243⟩,⟨Z2122,(R (R Z6743 u4 4) u68 68),Z2122,Z2122⟩,Z2856⟩,⟨⟨Z706,Z4088,Z706,Z706⟩,⟨(R u91 Z1421 91),Z5381,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2287 37),(R (R Z6875 u4 4) u68 68),(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u57 Z3118 57)⟩,⟨⟨Z807,Z4400,Z807,Z807⟩,⟨Z1545,(R (R Z5969 u4 4) u68 68),Z1545,Z1545⟩,⟨Z2443,(R Z7067 u128 128),Z2443,Z2443⟩,Z3337⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3639,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u82 Z1138 82),(R Z4720 u56 56),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1814,Z6488,Z1814,Z1814⟩,⟨(R u101 Z2732 101),(R Z7665 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z3859,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5005,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2157 108),(R (R Z6782 u4 4) u68 68),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z2931 121)⟩,⟨⟨Z727,Z4168,Z727,Z727⟩,⟨(R u85 Z1481 85),Z5616,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2341,Z6922,Z2341,Z2341⟩,Z3174⟩,⟨⟨Z823,Z4472,Z823,Z823⟩,⟨(R u27 Z1571 27),(R (R Z5994 u4 4) u68 68),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2541,(R Z7171 u128 128),Z2541,Z2541⟩,Z3432⟩⟩,⟨⟨⟨(R Z347 u69 69),Z3713,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 Z1178 85),(R Z4777 u8 8),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1895 101),(R Z6600 u128 128),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z7745 u104 104),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z643,Z3886,Z643,Z643⟩,⟨(R u82 (R u74 Z1353 74) 82),Z5120,(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨Z2214,(R (R Z6827 u4 4) u68 68),Z2214,Z2214⟩,(R u57 Z2955 57)⟩,⟨⟨Z759,Z4252,Z759,Z759⟩,⟨Z1511,Z5760,Z1511,Z1511⟩,⟨Z2379,Z6976,Z2379,Z2379⟩,(R Z3208 u128 128)⟩,⟨⟨Z936,Z4536,Z936,Z936⟩,⟨Z1621,(R (R Z6022 u4 4) u68 68),Z1621,Z1621⟩,⟨(R u116 (R u82 Z2582 82) 116),Z7359,(R u116 (R u82 Z2582 82) 116),(R u116 (R u82 Z2582 82) 116)⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3569,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u85 Z1070 85),Z4612,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6245,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2675 116),(R Z7445 u104 104),(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3763,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4867 u8 8),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R (R (R Z2032 u38 38) u39 39) u56 56),(R (R Z6726 u4 4) u68 68),(R (R (R Z2032 u38 38) u39 39) u56 56),(R (R (R Z2032 u38 38) u39 39) u56 56)⟩,⟨(R (R Z2829 u39 39) u56 56),(R Z7810 u104 104),(R (R Z2829 u39 39) u56 56),(R (R Z2829 u39 39) u56 56)⟩⟩,⟨⟨Z686,(R (R Z4036 u8 8) u56 56),Z686,Z686⟩,⟨(R u91 Z1393 91),Z5256,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2269 108),(R (R Z6853 u4 4) u68 68),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z784,Z4344,Z784,Z784⟩,⟨Z1532,(R (R Z5953 u4 4) u68 68),Z1532,Z1532⟩,⟨Z2427,(R Z7014 u104 104),Z2427,Z2427⟩,Z3274⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3603,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 (R u82 Z1126 82) 85),Z4672,(R u85 (R u82 Z1126 82) 85),(R u85 (R u82 Z1126 82) 85)⟩,⟨(R Z1761 u66 66),Z6332,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u116 Z2693 116),Z7633,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u91 Z541 91),Z3818,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1247,Z4914,Z1247,Z1247⟩,⟨(R (R Z2140 u10 10) u44 44),(R (R Z6764 u4 4) u68 68),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,Z2889⟩,⟨⟨(R u74 Z710 74),Z4112,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u91 Z1426 91),(R Z5490 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2304 101),(R (R (R Z6882 u4 4) u68 68) u128 128),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3138 121)⟩,⟨⟨Z811,Z4416,Z811,Z811⟩,⟨Z1550,(R (R Z5982 u4 4) u68 68),Z1550,Z1550⟩,⟨Z2450,(R Z7081 u128 128),Z2450,Z2450⟩,Z3343⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3661,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1148,(R Z4751 u8 8),Z1148,Z1148⟩,⟨Z1819,Z6509,Z1819,Z1819⟩,⟨(R u101 Z2740 101),Z7688,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u74 Z592 74),Z3863,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R (R Z1328 u10 10) u18 18),Z5048,(R (R Z1328 u10 10) u18 18),(R (R Z1328 u10 10) u18 18)⟩,⟨(R u74 Z2161 74),(R (R Z6787 u4 4) u68 68),(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R u121 Z2940 121)⟩,⟨⟨Z733,Z4184,Z733,Z733⟩,⟨Z1496,Z5650,Z1496,Z1496⟩,⟨(R Z2350 u38 38),Z6930,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3181⟩,⟨⟨Z827,Z4488,Z827,Z827⟩,⟨(R u91 Z1585 91),(R (R (R Z5998 u4 4) u68 68) u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2563 u18 18) u52 52),Z7301,(R (R Z2563 u18 18) u52 52),(R (R Z2563 u18 18) u52 52)⟩,Z3437⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3719,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1186 85),(R Z4783 u8 8),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1901 101),(R Z6610 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2790,Z7756,Z2790,Z2790⟩⟩,⟨⟨Z654,(R Z3980 u8 8),Z654,Z654⟩,⟨(R u27 Z1367 27),Z5135,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2252 108),(R (R (R Z6831 u4 4) u68 68) u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u121 Z2975 121)⟩,⟨⟨Z764,Z4276,Z764,Z764⟩,⟨Z1515,Z5778,Z1515,Z1515⟩,⟨Z2385,Z6983,Z2385,Z2385⟩,Z3220⟩,⟨⟨(R u91 Z967 91),Z4548,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1626,(R (R (R Z6028 u4 4) u68 68) u128 128),Z1626,Z1626⟩,⟨(R u82 Z2586 82),(R Z7372 u104 104),(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4628,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6264 u104 104),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2680 116),(R Z7453 u104 104),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u74 Z501 74),Z3783,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1233,(R Z4883 u8 8),Z1233,Z1233⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R Z6732 u4 4) u68 68),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨Z2837,(R Z7836 u128 128),Z2837,Z2837⟩⟩,⟨⟨(R u74 Z698 74),(R Z4048 u8 8),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u27 Z1397 27),(R Z5294 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2273 108),(R (R (R Z6858 u4 4) u68 68) u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨Z793,Z4360,Z793,Z793⟩,⟨Z1537,(R (R Z5957 u4 4) u68 68),Z1537,Z1537⟩,⟨Z2431,Z7025,Z2431,Z2431⟩,Z3283⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3615,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u85 Z1130 85),Z4688,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1773,Z6449,Z1773,Z1773⟩,⟨(R u116 Z2698 116),Z7646,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u91 Z554 91),Z3824,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1251,Z4935,Z1251,Z1251⟩,⟨(R u108 Z2145 108),(R (R Z6770 u4 4) u68 68),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u57 Z2915 57)⟩,⟨⟨(R u74 Z714 74),Z4128,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1446,Z5529,Z1446,Z1446⟩,⟨(R u101 Z2313 101),Z6890,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z3150 121)⟩,⟨⟨Z815,Z4436,Z815,Z815⟩,⟨(R u27 Z1554 27),(R (R Z5986 u4 4) u68 68),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u108 Z2462 108),Z7131,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3376⟩⟩,⟨⟨⟨Z300,Z3689,Z300,Z300⟩,⟨Z1158,(R Z4766 u8 8),Z1158,Z1158⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6528,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2753,Z7703,Z2753,Z2753⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z3874,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R (R Z1332 u10 10) u18 18),Z5070,(R (R Z1332 u10 10) u18 18),(R (R Z1332 u10 10) u18 18)⟩,⟨(R Z2193 u44 44),(R (R (R Z6792 u4 4) u68 68) u128 128),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u57 Z2947 57)⟩,⟨⟨Z750,Z4220,Z750,Z750⟩,⟨Z1503,Z5690,Z1503,Z1503⟩,⟨(R Z2355 u38 38),(R Z6938 u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3194⟩,⟨⟨(R u82 Z922 82),Z4504,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u91 Z1592 91),(R (R Z6006 u4 4) u68 68),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 (R u82 Z2571 82) 116),Z7343,(R u116 (R u82 Z2571 82) 116),(R u116 (R u82 Z2571 82) 116)⟩,Z3446⟩⟩,⟨⟨⟨Z393,Z3742,Z393,Z393⟩,⟨(R u85 Z1190 85),(R Z4806 u8 8),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1938 101),(R Z6624 u104 104),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2797,(R Z7767 u128 128),Z2797,Z2797⟩⟩,⟨⟨(R Z666 u69 69),(R Z3996 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1377 27),(R Z5174 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2256 108),(R (R Z6837 u4 4) u68 68),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u121 Z2979 121)⟩,⟨⟨Z770,Z4292,Z770,Z770⟩,⟨Z1520,(R Z5798 u56 56),Z1520,Z1520⟩,⟨Z2395,(R Z6993 u104 104),Z2395,Z2395⟩,Z3251⟩,⟨⟨(R Z985 u81 81),Z4564,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1635,Z6042,Z1635,Z1635⟩,⟨(R Z2615 u52 52),Z7383,(R Z2615 u52 52),(R Z2615 u52 52)⟩,Z3515⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z3589,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨Z1109,Z4648,Z1109,Z1109⟩,⟨Z1712,Z6305,Z1712,Z1712⟩,⟨(R u116 Z2685 116),(R Z7465 u104 104),(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z3789,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨Z1237,(R Z4888 u8 8),Z1237,Z1237⟩,⟨(R u121 Z2106 121),(R (R Z6738 u4 4) u68 68),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z2850⟩,⟨⟨(R u74 Z702 74),Z4068,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u27 Z1401 27),(R Z5309 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2278 37),(R (R Z6869 u4 4) u68 68),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u57 Z3106 57)⟩,⟨⟨(R Z801 u8 8),Z4380,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1541,(R (R Z5965 u4 4) u68 68),Z1541,Z1541⟩,⟨Z2435,(R Z7036 u128 128),Z2435,Z2435⟩,Z3317⟩⟩,⟨⟨⟨Z247,Z3632,Z247,Z247⟩,⟨(R u82 Z1134 82),Z4704,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R Z1791 u39 39),(R Z6461 u104 104),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u37 Z2708 37),Z7658,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z560,Z3839,Z560,Z560⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4995,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u74 Z2152 74),(R (R Z6776 u4 4) u68 68),(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R u57 Z2919 57)⟩,⟨⟨Z721,Z4152,Z721,Z721⟩,⟨(R Z1473 u21 21),Z5593,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u101 Z2322 101),Z6899,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3166⟩,⟨⟨Z819,(R Z4456 u56 56),Z819,Z819⟩,⟨(R u27 Z1564 27),(R (R Z5990 u4 4) u68 68),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2485 u104 104) u128 128),(R Z7144 u128 128),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,Z3384⟩⟩,⟨⟨⟨(R Z326 u39 39),Z3694,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1173,(R Z4773 u8 8),Z1173,Z1173⟩,⟨(R u101 Z1890 101),Z6552,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7738,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z622,Z3879,Z622,Z622⟩,⟨(R u82 Z1348 82),Z5085,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u108 Z2198 108),(R (R (R Z6821 u4 4) u68 68) u104 104),(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u57 Z2951 57)⟩,⟨⟨Z754,Z4236,Z754,Z754⟩,⟨Z1507,Z5737,Z1507,Z1507⟩,⟨Z2374,(R Z6945 u128 128),Z2374,Z2374⟩,Z3204⟩,⟨⟨(R u82 (R (R Z932 u66 66) u81 81) 82),Z4520,(R u82 (R (R Z932 u66 66) u81 81) 82),(R u82 (R (R Z932 u66 66) u81 81) 82)⟩,⟨Z1606,(R (R Z6017 u4 4) u68 68),Z1606,Z1606⟩,⟨(R u116 Z2578 116),Z7353,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3460⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u104 104),Z3749,(R (R Z404 u68 68) u104 104),(R (R Z404 u68 68) u104 104)⟩,⟨Z1201,(R (R Z4822 u8 8) u56 56),Z1201,Z1201⟩,⟨(R Z1957 u104 104),(R (R Z6715 u4 4) u68 68),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2803,Z7782,Z2803,Z2803⟩⟩,⟨⟨Z671,(R Z4012 u8 8),Z671,Z671⟩,⟨(R u91 Z1381 91),(R Z5189 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2261 108),(R (R Z6842 u4 4) u68 68),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z2998⟩,⟨⟨Z774,Z4304,Z774,Z774⟩,⟨Z1524,(R Z5847 u56 56),Z1524,Z1524⟩,⟨(R Z2404 u39 39),Z6999,(R Z2404 u39 39),(R Z2404 u39 39)⟩,(R Z3260 u128 128)⟩,⟨⟨(R (R Z1014 u4 4) u52 52),Z4580,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨Z1646,Z6082,Z1646,Z1646⟩,⟨(R u116 Z2621 116),Z7395,(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3564,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u116 (R u82 Z1028 82) 116),Z4600,(R u116 (R u82 Z1028 82) 116),(R u116 (R u82 Z1028 82) 116)⟩,⟨(R Z1656 u128 128),Z6158,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2639,Z7434,Z2639,Z2639⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3756,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4858 u8 8),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u101 Z1999 101),(R (R Z6722 u4 4) u68 68),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2821,(R Z7806 u104 104),Z2821,Z2821⟩⟩,⟨⟨Z680,(R Z4032 u8 8),Z680,Z680⟩,⟨(R u91 Z1387 91),Z5245,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2266 108),(R (R (R Z6848 u4 4) u68 68) u104 104),(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z780,Z4332,Z780,Z780⟩,⟨Z1529,(R Z5871 u56 56),Z1529,Z1529⟩,⟨Z2415,(R Z7010 u104 104),Z2415,Z2415⟩,Z3268⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3596,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 Z1123 85),(R Z4660 u56 56),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R Z1737 u38 38),(R Z6318 u104 104),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2690 116),(R Z7478 u128 128),(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨(R u27 Z522 27),Z3814,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1244,Z4908,Z1244,Z1244⟩,⟨Z2134,(R (R Z6745 u4 4) u68 68),Z2134,Z2134⟩,Z2857⟩,⟨⟨Z707,Z4096,Z707,Z707⟩,⟨(R u91 Z1422 91),(R Z5460 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2291 37),(R (R Z6876 u4 4) u68 68),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z3132 121)⟩,⟨⟨Z808,Z4404,Z808,Z808⟩,⟨Z1546,(R (R Z5970 u4 4) u68 68),Z1546,Z1546⟩,⟨Z2444,Z7071,Z2444,Z2444⟩,Z3339⟩⟩,⟨⟨⟨Z287,Z3641,Z287,Z287⟩,⟨(R u82 Z1139 82),Z4724,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z1815,Z6494,Z1815,Z1815⟩,⟨(R u101 Z2734 101),Z7673,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R (R Z589 u4 4) u10 10) u44 44),Z3860,(R (R (R Z589 u4 4) u10 10) u44 44),(R (R (R Z589 u4 4) u10 10) u44 44)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5020,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 (R u74 Z2158 74) 108),(R (R Z6783 u4 4) u68 68),(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,(R u121 Z2933 121)⟩,⟨⟨Z728,Z4172,Z728,Z728⟩,⟨(R u85 Z1482 85),(R Z5634 u56 56),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2342,(R Z6924 u104 104),Z2342,Z2342⟩,Z3175⟩,⟨⟨Z824,Z4476,Z824,Z824⟩,⟨(R u27 Z1572 27),(R (R Z5995 u4 4) u68 68),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2547,Z7296,Z2547,Z2547⟩,Z3433⟩⟩,⟨⟨⟨(R Z348 u69 69),Z3715,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1182,(R Z4778 u8 8),Z1182,Z1182⟩,⟨(R u101 Z1896 101),(R Z6605 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2781,(R Z7746 u104 104),Z2781,Z2781⟩⟩,⟨⟨Z644,Z3888,Z644,Z644⟩,⟨(R u27 Z1362 27),Z5121,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2222,(R (R (R Z6828 u4 4) u68 68) u128 128),Z2222,Z2222⟩,(R u57 Z2956 57)⟩,⟨⟨Z760,Z4264,Z760,Z760⟩,⟨Z1512,Z5767,Z1512,Z1512⟩,⟨Z2380,Z6979,Z2380,Z2380⟩,(R Z3210 u128 128)⟩,⟨⟨(R u27 Z941 27),(R Z4539 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1622,(R (R Z6024 u4 4) u68 68),Z1622,Z1622⟩,⟨(R u116 (R u82 Z2583 82) 116),Z7360,(R u116 (R u82 Z2583 82) 116),(R u116 (R u82 Z2583 82) 116)⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3570,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 Z1077 85),Z4616,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6249,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2677 116),Z7448,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R u74 Z491 74),Z3775,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1229,(R Z4876 u8 8),Z1229,Z1229⟩,⟨(R (R (R Z2033 u8 8) u38 38) u39 39),(R (R Z6728 u4 4) u68 68),(R (R (R Z2033 u8 8) u38 38) u39 39),(R (R (R Z2033 u8 8) u38 38) u39 39)⟩,⟨(R (R Z2830 u39 39) u56 56),(R (R Z7811 u104 104) u128 128),(R (R Z2830 u39 39) u56 56),(R (R Z2830 u39 39) u56 56)⟩⟩,⟨⟨Z687,(R Z4040 u8 8),Z687,Z687⟩,⟨Z1394,Z5261,Z1394,Z1394⟩,⟨(R u108 Z2270 108),(R (R Z6854 u4 4) u68 68),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3052⟩,⟨⟨Z787,Z4348,Z787,Z787⟩,⟨Z1533,(R (R Z5954 u4 4) u68 68),Z1533,Z1533⟩,⟨Z2428,(R (R Z7015 u104 104) u128 128),Z2428,Z2428⟩,Z3276⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3604,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 (R u82 Z1127 82) 85),Z4676,(R u85 (R u82 Z1127 82) 85),(R u85 (R u82 Z1127 82) 85)⟩,⟨(R Z1762 u66 66),Z6338,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u116 Z2694 116),Z7640,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u91 Z544 91),Z3820,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1248,Z4918,Z1248,Z1248⟩,⟨(R (R Z2141 u10 10) u44 44),(R (R Z6767 u4 4) u68 68),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,(R u116 Z2892 116)⟩,⟨⟨Z711,Z4116,Z711,Z711⟩,⟨(R u91 Z1427 91),(R Z5504 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2307 101),(R (R (R Z6883 u4 4) u68 68) u128 128),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3142 121)⟩,⟨⟨Z812,Z4420,Z812,Z812⟩,⟨Z1551,(R (R Z5983 u4 4) u68 68),Z1551,Z1551⟩,⟨Z2451,Z7108,Z2451,Z2451⟩,Z3372⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3663,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1154,(R Z4753 u8 8),Z1154,Z1154⟩,⟨(R u108 Z1846 108),Z6510,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7691,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z3864,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R Z1329 u18 18),Z5060,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u74 Z2162 74),(R (R Z6788 u4 4) u68 68),(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u121 Z2941 121)⟩,⟨⟨Z739,Z4188,Z739,Z739⟩,⟨Z1500,(R Z5659 u56 56),Z1500,Z1500⟩,⟨(R Z2351 u38 38),Z6934,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3183⟩,⟨⟨Z828,Z4492,Z828,Z828⟩,⟨(R u91 Z1586 91),(R (R (R Z5999 u4 4) u68 68) u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2565 u18 18) u52 52),Z7333,(R (R Z2565 u18 18) u52 52),(R (R Z2565 u18 18) u52 52)⟩,Z3439⟩⟩,⟨⟨⟨Z381,Z3721,Z381,Z381⟩,⟨(R u85 Z1187 85),(R Z4792 u8 8),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z6612 u104 104),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2792,(R Z7758 u128 128),Z2792,Z2792⟩⟩,⟨⟨Z656,(R Z3984 u8 8),Z656,Z656⟩,⟨(R u27 Z1368 27),Z5141,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2253 108),(R (R Z6833 u4 4) u68 68),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u121 Z2976 121)⟩,⟨⟨Z765,Z4280,Z765,Z765⟩,⟨Z1516,Z5782,Z1516,Z1516⟩,⟨Z2388,Z6986,Z2388,Z2388⟩,Z3221⟩,⟨⟨(R u91 Z971 91),Z4552,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1627,Z6030,Z1627,Z1627⟩,⟨(R u82 Z2587 82),(R Z7374 u104 104),(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3577,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),(R Z4636 u56 56),(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6269,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2681 116),(R Z7460 u128 128),(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨(R u74 Z504 74),Z3784,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1234,(R Z4884 u8 8),Z1234,Z1234⟩,⟨(R u57 Z2067 57),(R (R Z6733 u4 4) u68 68),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2839,Z7840,Z2839,Z2839⟩⟩,⟨⟨Z699,Z4052,Z699,Z699⟩,⟨(R u27 Z1398 27),Z5295,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2274 108),(R (R (R Z6860 u4 4) u68 68) u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u116 (R u108 Z3092 108) 116)⟩,⟨⟨Z796,Z4364,Z796,Z796⟩,⟨Z1538,(R (R Z5958 u4 4) u68 68),Z1538,Z1538⟩,⟨Z2432,(R Z7030 u128 128),Z2432,Z2432⟩,(R Z3285 u56 56)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3616,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1131 85),Z4692,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R Z1786 u39 39),Z6454,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u116 Z2699 116),Z7647,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u91 Z555 91),Z3825,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1252,Z4979,Z1252,Z1252⟩,⟨(R u108 (R u74 Z2147 74) 108),(R (R (R Z6771 u4 4) u68 68) u104 104),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,(R u57 Z2916 57)⟩,⟨⟨(R u74 Z715 74),Z4140,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1447,Z5550,Z1447,Z1447⟩,⟨(R u101 Z2316 101),(R Z6893 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3155⟩,⟨⟨Z816,Z4444,Z816,Z816⟩,⟨(R u27 Z1558 27),(R (R Z5987 u4 4) u68 68),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2465,Z7134,Z2465,Z2465⟩,Z3378⟩⟩,⟨⟨⟨(R (R Z322 u8 8) u39 39),Z3690,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1168,(R Z4767 u8 8),Z1168,Z1168⟩,⟨(R u37 Z1885 37),Z6534,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2758,Z7720,Z2758,Z2758⟩⟩,⟨⟨(R u108 Z610 108),Z3875,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u82 Z1344 82),Z5071,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R Z2194 u44 44),(R (R Z6818 u4 4) u68 68),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u57 Z2948 57)⟩,⟨⟨Z751,Z4224,Z751,Z751⟩,⟨Z1504,Z5699,Z1504,Z1504⟩,⟨Z2367,Z6940,Z2367,Z2367⟩,Z3201⟩,⟨⟨(R u82 Z924 82),Z4508,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u91 Z1596 91),(R (R Z6008 u4 4) u68 68),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2573,Z7347,Z2573,Z2573⟩,Z3449⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u104 104),Z3743,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1193,(R (R Z4809 u8 8) u56 56),Z1193,Z1193⟩,⟨(R u101 Z1939 101),(R (R Z6626 u104 104) u128 128),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2800,(R Z7770 u104 104),Z2800,Z2800⟩⟩,⟨⟨(R Z668 u69 69),(R Z4000 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1378 91),Z5177,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2257 108),(R (R (R Z6838 u4 4) u68 68) u128 128),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u121 Z2980 121)⟩,⟨⟨Z771,Z4296,Z771,Z771⟩,⟨Z1521,(R Z5819 u56 56),Z1521,Z1521⟩,⟨Z2398,Z6995,Z2398,Z2398⟩,Z3257⟩,⟨⟨Z989,Z4568,Z989,Z989⟩,⟨Z1640,Z6044,Z1640,Z1640⟩,⟨(R Z2616 u52 52),Z7385,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3591,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1110,Z4652,Z1110,Z1110⟩,⟨Z1726,Z6306,Z1726,Z1726⟩,⟨(R u116 Z2686 116),(R Z7466 u104 104),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z3792,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨Z1238,(R (R Z4898 u8 8) u56 56),Z1238,Z1238⟩,⟨(R u121 Z2109 121),(R (R Z6739 u4 4) u68 68),(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z2853⟩,⟨⟨(R u74 Z703 74),Z4072,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u27 Z1402 27),Z5310,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u37 Z2281 37),(R (R Z6871 u4 4) u68 68),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u57 Z3111 57)⟩,⟨⟨(R Z803 u8 8),Z4384,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1542,(R (R Z5966 u4 4) u68 68),Z1542,Z1542⟩,⟨Z2437,Z7057,Z2437,Z2437⟩,Z3321⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3633,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1135,Z4708,Z1135,Z1135⟩,⟨Z1799,(R Z6464 u104 104),Z1799,Z1799⟩,⟨(R u37 Z2712 37),(R Z7661 u104 104),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z565,Z3841,Z565,Z565⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4997,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2154 108),(R (R Z6777 u4 4) u68 68),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u57 Z2925 57)⟩,⟨⟨Z724,Z4156,Z724,Z724⟩,⟨(R u85 Z1475 85),Z5595,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2325,(R Z6900 u128 128),Z2325,Z2325⟩,Z3169⟩,⟨⟨Z820,Z4460,Z820,Z820⟩,⟨(R u27 Z1565 27),(R (R Z5991 u4 4) u68 68),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u57 Z2490 57),Z7160,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3386⟩⟩,⟨⟨⟨Z331,Z3696,Z331,Z331⟩,⟨(R u85 Z1175 85),(R Z4774 u8 8),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1891 101),Z6558,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7739,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z639,Z3880,Z639,Z639⟩,⟨(R u82 (R u74 Z1350 74) 82),Z5100,(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,⟨(R u108 Z2201 108),(R (R Z6823 u4 4) u68 68),(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u57 Z2952 57)⟩,⟨⟨Z755,(R Z4240 u56 56),Z755,Z755⟩,⟨Z1508,(R Z5747 u56 56),Z1508,Z1508⟩,⟨Z2376,Z6972,Z2376,Z2376⟩,(R Z3205 u128 128)⟩,⟨⟨(R u82 (R (R Z933 u66 66) u81 81) 82),Z4524,(R u82 (R (R Z933 u66 66) u81 81) 82),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,⟨Z1616,(R (R Z6018 u4 4) u68 68),Z1616,Z1616⟩,⟨(R u116 Z2579 116),(R Z7354 u104 104),(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3462⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u104 104),Z3750,(R (R Z405 u68 68) u104 104),(R (R Z405 u68 68) u104 104)⟩,⟨Z1202,(R Z4852 u8 8),Z1202,Z1202⟩,⟨(R u101 Z1995 101),(R (R Z6716 u4 4) u68 68),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2804,(R Z7786 u128 128),Z2804,Z2804⟩⟩,⟨⟨Z673,(R Z4016 u8 8),Z673,Z673⟩,⟨(R u91 Z1382 91),Z5235,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2262 108),(R (R Z6843 u4 4) u68 68),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z775,Z4308,Z775,Z775⟩,⟨Z1525,(R Z5848 u56 56),Z1525,Z1525⟩,⟨(R Z2406 u39 39),(R Z7000 u128 128),(R Z2406 u39 39),(R Z2406 u39 39)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u82 Z1016 82),Z4584,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1649,Z6084,Z1649,Z1649⟩,⟨(R u116 Z2623 116),Z7424,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3566,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u116 (R u82 Z1030 82) 116),Z4604,(R u116 (R u82 Z1030 82) 116),(R u116 (R u82 Z1030 82) 116)⟩,⟨(R Z1657 u128 128),(R Z6166 u128 128),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2646,Z7438,Z2646,Z2646⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3757,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4861 u8 8),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u101 Z2000 101),(R (R (R Z6723 u4 4) u68 68) u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2824,(R (R Z7807 u104 104) u128 128),Z2824,Z2824⟩⟩,⟨⟨Z681,(R (R Z4033 u8 8) u56 56),Z681,Z681⟩,⟨(R u91 Z1388 91),Z5253,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2267 108),(R (R Z6850 u4 4) u68 68),(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z781,Z4336,Z781,Z781⟩,⟨Z1530,Z5894,Z1530,Z1530⟩,⟨Z2418,(R Z7011 u104 104),Z2418,Z2418⟩,Z3270⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3599,(R Z113 u4 4),(R Z113 u4 4)⟩,⟨(R u85 Z1124 85),Z4664,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1752,(R Z6320 u104 104),Z1752,Z1752⟩,⟨(R u116 Z2691 116),(R Z7482 u128 128),(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨(R u27 Z529 27),Z3816,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨Z1245,Z4909,Z1245,Z1245⟩,⟨(R Z2138 u44 44),(R (R Z6746 u4 4) u68 68),(R Z2138 u44 44),(R Z2138 u44 44)⟩,Z2858⟩,⟨⟨(R u74 Z708 74),Z4100,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u91 Z1424 91),Z5462,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u37 Z2294 37),(R (R (R Z6877 u4 4) u68 68) u128 128),(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u121 Z3136 121)⟩,⟨⟨Z809,(R Z4408 u56 56),Z809,Z809⟩,⟨Z1547,(R (R Z5972 u4 4) u68 68),Z1547,Z1547⟩,⟨Z2445,Z7072,Z2445,Z2445⟩,Z3340⟩⟩,⟨⟨⟨Z289,Z3642,Z289,Z289⟩,⟨(R u82 Z1140 82),Z4728,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z1817,Z6495,Z1817,Z1817⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7675,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z3861,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5038 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 (R u74 Z2159 74) 108),(R (R Z6784 u4 4) u68 68),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,(R u121 Z2935 121)⟩,⟨⟨Z729,(R Z4176 u56 56),Z729,Z729⟩,⟨(R u85 Z1487 85),Z5644,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2345,Z6926,Z2345,Z2345⟩,Z3178⟩,⟨⟨Z825,Z4480,Z825,Z825⟩,⟨(R u91 Z1580 91),(R (R Z5996 u4 4) u68 68),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2558,Z7297,Z2558,Z2558⟩,Z3434⟩⟩,⟨⟨⟨(R Z349 u69 69),Z3716,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1183,(R (R Z4780 u8 8) u56 56),Z1183,Z1183⟩,⟨(R u101 Z1898 101),(R Z6606 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2784,(R (R Z7747 u104 104) u128 128),Z2784,Z2784⟩⟩,⟨⟨Z647,Z3891,Z647,Z647⟩,⟨(R u27 Z1364 27),Z5122,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2250 108),(R (R Z6829 u4 4) u68 68),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u121 Z2973 121)⟩,⟨⟨Z761,Z4268,Z761,Z761⟩,⟨Z1513,Z5772,Z1513,Z1513⟩,⟨Z2381,Z6980,Z2381,Z2381⟩,Z3211⟩,⟨⟨(R u27 Z945 27),(R Z4540 u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1624,(R (R (R Z6025 u4 4) u68 68) u128 128),Z1624,Z1624⟩,⟨Z2584,(R Z7369 u128 128),Z2584,Z2584⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3572,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4620,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6250,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u116 Z2678 116),Z7451,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R u74 Z497 74),Z3776,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1231,(R (R Z4879 u8 8) u56 56),Z1231,Z1231⟩,⟨(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56),(R (R Z6729 u4 4) u68 68),(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56)⟩,⟨(R (R Z2831 u39 39) u56 56),(R (R Z7816 u104 104) u128 128),(R (R Z2831 u39 39) u56 56),(R (R Z2831 u39 39) u56 56)⟩⟩,⟨⟨Z691,(R Z4044 u8 8),Z691,Z691⟩,⟨(R u27 Z1395 27),Z5276,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2271 108),(R (R (R Z6855 u4 4) u68 68) u128 128),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R Z3074 u52 52)⟩,⟨⟨Z789,(R Z4355 u56 56),Z789,Z789⟩,⟨Z1534,(R (R Z5955 u4 4) u68 68),Z1534,Z1534⟩,⟨Z2429,Z7022,Z2429,Z2429⟩,Z3277⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3613,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 (R u82 Z1128 82) 85),(R Z4680 u56 56),(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,⟨(R Z1763 u66 66),Z6344,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u116 Z2696 116),Z7643,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u91 Z546 91),Z3822,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1249,Z4919,Z1249,Z1249⟩,⟨(R (R Z2143 u10 10) u44 44),(R (R Z6768 u4 4) u68 68),(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,(R u116 Z2898 116)⟩,⟨⟨Z712,Z4120,Z712,Z712⟩,⟨(R u91 Z1428 91),(R Z5505 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2310 101),Z6886,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3143 121)⟩,⟨⟨Z813,Z4428,Z813,Z813⟩,⟨Z1552,(R (R Z5984 u4 4) u68 68),Z1552,Z1552⟩,⟨Z2455,Z7116,Z2455,Z2455⟩,Z3373⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3668,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1155,(R Z4757 u8 8),Z1155,Z1155⟩,⟨(R u116 Z1847 116),Z6511,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7695,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u74 Z603 74),Z3866,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R Z1330 u10 10),Z5061,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2170,(R (R Z6790 u4 4) u68 68),Z2170,Z2170⟩,(R u121 Z2945 121)⟩,⟨⟨Z747,Z4192,Z747,Z747⟩,⟨Z1501,Z5671,Z1501,Z1501⟩,⟨(R Z2353 u38 38),Z6935,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3192⟩,⟨⟨Z829,Z4496,Z829,Z829⟩,⟨(R u91 Z1590 91),(R (R (R Z6000 u4 4) u68 68) u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2568 116),(R Z7335 u104 104),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3441⟩⟩,⟨⟨⟨Z382,Z3722,Z382,Z382⟩,⟨(R u85 Z1188 85),(R Z4802 u8 8),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1936 101),(R Z6620 u104 104),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2794,Z7760,Z2794,Z2794⟩⟩,⟨⟨Z660,(R Z3988 u8 8),Z660,Z660⟩,⟨(R u27 Z1369 27),Z5146,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2254 108),(R (R Z6834 u4 4) u68 68),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u121 Z2977 121)⟩,⟨⟨Z766,Z4284,Z766,Z766⟩,⟨Z1518,(R Z5785 u56 56),Z1518,Z1518⟩,⟨Z2389,Z6990,Z2389,Z2389⟩,Z3233⟩,⟨⟨(R u91 Z979 91),Z4556,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1629,Z6032,Z1629,Z1629⟩,⟨Z2594,(R Z7375 u104 104),Z2594,Z2594⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3578,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z4640,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6289 u128 128),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2682 116),(R Z7462 u104 104),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z3786,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨Z1235,(R (R Z4885 u8 8) u56 56),Z1235,Z1235⟩,⟨(R u57 Z2070 57),(R (R Z6736 u4 4) u68 68),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2840,(R Z7841 u128 128),Z2840,Z2840⟩⟩,⟨⟨Z700,Z4060,Z700,Z700⟩,⟨(R u27 Z1399 27),Z5297,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2275 108),(R (R (R Z6861 u4 4) u68 68) u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u116 (R u108 Z3098 108) 116)⟩,⟨⟨(R Z798 u8 8),Z4368,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1539,(R (R Z5959 u4 4) u68 68),Z1539,Z1539⟩,⟨Z2433,Z7034,Z2433,Z2433⟩,(R Z3288 u56 56)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3619,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u82 Z1132 82),(R Z4696 u56 56),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R Z1787 u39 39),Z6457,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2700,Z7650,Z2700,Z2700⟩⟩,⟨⟨(R u91 Z557 91),Z3830,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1253,Z4986,Z1253,Z1253⟩,⟨Z2148,(R (R Z6773 u4 4) u68 68),Z2148,Z2148⟩,(R u57 Z2917 57)⟩,⟨⟨(R u74 Z716 74),Z4144,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R Z1469 u21 21),(R Z5568 u56 56),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u101 Z2317 101),Z6895,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3158⟩,⟨⟨Z817,Z4448,Z817,Z817⟩,⟨(R u27 Z1559 27),(R (R Z5988 u4 4) u68 68),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u108 Z2468 108),Z7135,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3380⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u39 39),Z3691,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R Z1169 u21 21),(R Z4769 u8 8),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R (R (R u37 Z1888 37) u38 38) u39 39),Z6536,(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R (R u37 Z1888 37) u38 38) u39 39)⟩,⟨Z2762,Z7721,Z2762,Z2762⟩⟩,⟨⟨Z618,Z3876,Z618,Z618⟩,⟨(R u74 Z1345 74),Z5072,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R Z2195 u44 44),(R (R Z6819 u4 4) u68 68),(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u57 Z2949 57)⟩,⟨⟨Z752,Z4228,Z752,Z752⟩,⟨Z1505,Z5705,Z1505,Z1505⟩,⟨Z2368,Z6941,Z2368,Z2368⟩,Z3202⟩,⟨⟨(R u82 Z927 82),Z4512,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u91 Z1597 91),(R (R Z6009 u4 4) u68 68),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u82 Z2574 82),Z7350,(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3452⟩⟩,⟨⟨⟨(R (R Z402 u68 68) u104 104),Z3746,(R (R Z402 u68 68) u104 104),(R (R Z402 u68 68) u104 104)⟩,⟨Z1194,(R Z4812 u8 8),Z1194,Z1194⟩,⟨(R u101 Z1940 101),(R (R Z6628 u104 104) u128 128),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2801,(R Z7773 u104 104),Z2801,Z2801⟩⟩,⟨⟨(R Z669 u69 69),(R Z4004 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1379 91),Z5180,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2259 108),(R (R Z6839 u4 4) u68 68),(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u121 Z2981 121)⟩,⟨⟨Z772,(R Z4299 u56 56),Z772,Z772⟩,⟨Z1522,Z5829,Z1522,Z1522⟩,⟨Z2401,Z6996,Z2401,Z2401⟩,(R Z3258 u128 128)⟩,⟨⟨(R (R Z1011 u18 18) u52 52),Z4572,(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,⟨Z1643,Z6057,Z1643,Z1643⟩,⟨(R Z2618 u52 52),Z7386,(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨Z88,Z3593,Z88,Z88⟩,⟨Z1111,Z4656,Z1111,Z1111⟩,⟨(R Z1733 u38 38),Z6310,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u116 Z2687 116),(R (R Z7467 u104 104) u128 128),(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3810,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1241,(R (R Z4899 u8 8) u56 56),Z1241,Z1241⟩,⟨Z2112,(R (R (R Z6740 u4 4) u68 68) u104 104),Z2112,Z2112⟩,Z2854⟩,⟨⟨(R u74 Z704 74),Z4080,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u27 Z1403 27),Z5327,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2284 37),(R (R Z6872 u4 4) u68 68),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u57 Z3112 57)⟩,⟨⟨Z805,Z4388,Z805,Z805⟩,⟨Z1543,(R (R Z5967 u4 4) u68 68),Z1543,Z1543⟩,⟨Z2438,Z7058,Z2438,Z2438⟩,Z3322⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3635,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1136,(R Z4712 u56 56),Z1136,Z1136⟩,⟨Z1812,Z6469,Z1812,Z1812⟩,⟨(R u37 Z2714 37),(R Z7662 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R (R Z586 u4 4) u10 10),Z3854,(R (R Z586 u4 4) u10 10),(R (R Z586 u4 4) u10 10)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4999,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2155 108),(R (R (R Z6778 u4 4) u68 68) u128 128),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u57 Z2926 57)⟩,⟨⟨Z725,Z4160,Z725,Z725⟩,⟨Z1476,Z5596,Z1476,Z1476⟩,⟨Z2329,Z6917,Z2329,Z2329⟩,Z3172⟩,⟨⟨Z821,Z4464,Z821,Z821⟩,⟨(R u27 Z1566 27),(R (R Z5992 u4 4) u68 68),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2516 121),(R Z7162 u128 128),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3388⟩⟩,⟨⟨⟨Z332,Z3708,Z332,Z332⟩,⟨(R u85 Z1176 85),(R Z4775 u8 8),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1892 101),Z6564,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z7742 u104 104),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z640,Z3881,Z640,Z640⟩,⟨(R u82 Z1351 82),Z5108,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u108 Z2203 108),(R (R Z6824 u4 4) u68 68),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u57 Z2953 57)⟩,⟨⟨Z757,Z4244,Z757,Z757⟩,⟨Z1509,(R Z5748 u56 56),Z1509,Z1509⟩,⟨Z2377,Z6973,Z2377,Z2377⟩,(R Z3206 u128 128)⟩,⟨⟨(R u82 (R (R Z934 u66 66) u81 81) 82),Z4528,(R u82 (R (R Z934 u66 66) u81 81) 82),(R u82 (R (R Z934 u66 66) u81 81) 82)⟩,⟨Z1618,(R (R Z6019 u4 4) u68 68),Z1618,Z1618⟩,⟨(R u116 (R u82 Z2580 82) 116),Z7356,(R u116 (R u82 Z2580 82) 116),(R u116 (R u82 Z2580 82) 116)⟩,Z3463⟩⟩,⟨⟨⟨Z406,Z3752,Z406,Z406⟩,⟨Z1203,(R (R Z4855 u8 8) u56 56),Z1203,Z1203⟩,⟨(R u101 Z1996 101),(R (R Z6719 u4 4) u68 68),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2805,(R Z7795 u128 128),Z2805,Z2805⟩⟩,⟨⟨Z674,(R Z4020 u8 8),Z674,Z674⟩,⟨(R u91 Z1383 91),Z5240,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2263 108),(R (R Z6845 u4 4) u68 68),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z776,Z4312,Z776,Z776⟩,⟨Z1526,(R Z5849 u56 56),Z1526,Z1526⟩,⟨(R Z2407 u39 39),Z7004,(R Z2407 u39 39),(R Z2407 u39 39)⟩,Z3263⟩,⟨⟨(R u116 (R u82 Z1019 82) 116),Z4588,(R u116 (R u82 Z1019 82) 116),(R u116 (R u82 Z1019 82) 116)⟩,⟨Z1653,Z6090,Z1653,Z1653⟩,⟨(R u116 Z2626 116),(R Z7426 u104 104),(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3568,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u116 Z1033 116),(R Z4608 u56 56),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R Z1658 u128 128),Z6233,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u116 Z2674 116),Z7442,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3758,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z4864 u8 8) u56 56),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R Z2009 u104 104),(R (R Z6725 u4 4) u68 68),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R (R Z2827 u39 39) u56 56),(R Z7809 u104 104),(R (R Z2827 u39 39) u56 56),(R (R Z2827 u39 39) u56 56)⟩⟩,⟨⟨Z685,(R (R Z4035 u8 8) u56 56),Z685,Z685⟩,⟨(R u91 Z1389 91),Z5255,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2268 108),(R (R Z6851 u4 4) u68 68),(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z783,Z4340,Z783,Z783⟩,⟨Z1531,Z5910,Z1531,Z1531⟩,⟨Z2425,(R Z7013 u104 104),Z2425,Z2425⟩,Z3271⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3602,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1125 85),Z4668,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R Z1760 u66 66),Z6325,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u116 Z2692 116),(R Z7488 u128 128),(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨(R u27 Z531 27),Z3817,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1246,Z4910,Z1246,Z1246⟩,⟨(R (R Z2139 u10 10) u44 44),(R (R (R Z6747 u4 4) u68 68) u128 128),(R (R Z2139 u10 10) u44 44),(R (R Z2139 u10 10) u44 44)⟩,(R u116 Z2886 116)⟩,⟨⟨(R u74 Z709 74),(R Z4108 u56 56),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u91 Z1425 91),Z5472,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z2296 37),(R (R Z6881 u4 4) u68 68),(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u121 Z3137 121)⟩,⟨⟨Z810,Z4412,Z810,Z810⟩,⟨Z1548,(R (R Z5981 u4 4) u68 68),Z1548,Z1548⟩,⟨Z2449,(R Z7074 u104 104),Z2449,Z2449⟩,Z3341⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3645,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1141,Z4732,Z1141,Z1141⟩,⟨Z1818,Z6497,Z1818,Z1818⟩,⟨(R u101 Z2738 101),Z7676,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R (R Z591 u4 4) u10 10) u44 44),Z3862,(R (R (R Z591 u4 4) u10 10) u44 44),(R (R (R Z591 u4 4) u10 10) u44 44)⟩,⟨Z1307,Z5039,Z1307,Z1307⟩,⟨Z2160,(R (R (R Z6785 u4 4) u68 68) u104 104),Z2160,Z2160⟩,(R u121 Z2939 121)⟩,⟨⟨Z731,Z4180,Z731,Z731⟩,⟨(R u85 Z1493 85),(R Z5649 u56 56),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2348,Z6927,Z2348,Z2348⟩,Z3179⟩,⟨⟨Z826,Z4484,Z826,Z826⟩,⟨(R u91 Z1584 91),(R (R (R Z5997 u4 4) u68 68) u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2562 u52 52),(R Z7299 u104 104),(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3436⟩⟩,⟨⟨⟨(R Z350 u69 69),Z3718,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1184,(R Z4782 u8 8),Z1184,Z1184⟩,⟨(R u101 Z1899 101),(R Z6608 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2788,Z7754,Z2788,Z2788⟩⟩,⟨⟨Z650,(R Z3976 u8 8),Z650,Z650⟩,⟨(R u27 Z1365 27),Z5124,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2251 108),(R (R Z6830 u4 4) u68 68),(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u121 Z2974 121)⟩,⟨⟨Z763,Z4272,Z763,Z763⟩,⟨Z1514,Z5773,Z1514,Z1514⟩,⟨Z2382,Z6982,Z2382,Z2382⟩,Z3219⟩,⟨⟨(R u27 Z954 27),Z4544,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1625,(R (R (R Z6026 u4 4) u68 68) u128 128),Z1625,Z1625⟩,⟨(R u82 Z2585 82),(R Z7371 u104 104),(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3574,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z4624,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6261 u104 104),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u116 Z2679 116),(R Z7452 u128 128),(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R u74 Z498 74),Z3780,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1232,(R Z4882 u8 8),Z1232,Z1232⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R (R (R Z6730 u4 4) u68 68) u128 128),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56)⟩,⟨Z2834,Z7834,Z2834,Z2834⟩⟩,⟨⟨(R Z694 u10 10),(R Z4045 u8 8),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u27 Z1396 27),Z5285,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2272 108),(R (R (R Z6857 u4 4) u68 68) u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z790,(R Z4356 u56 56),Z790,Z790⟩,⟨Z1536,(R (R Z5956 u4 4) u68 68),Z1536,Z1536⟩,⟨Z2430,Z7024,Z2430,Z2430⟩,Z3280⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3614,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1129 85),Z4684,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1765,(R Z6345 u128 128),Z1765,Z1765⟩,⟨(R u116 Z2697 116),(R Z7644 u104 104),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u91 Z550 91),Z3823,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1250,Z4930,Z1250,Z1250⟩,⟨(R u108 Z2144 108),(R (R Z6769 u4 4) u68 68),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R (R Z2909 u104 104) u128 128)⟩,⟨⟨Z713,Z4124,Z713,Z713⟩,⟨(R u91 Z1430 91),Z5516,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2311 101),Z6889,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z3144 121)⟩,⟨⟨Z814,Z4432,Z814,Z814⟩,⟨Z1553,(R (R Z5985 u4 4) u68 68),Z1553,Z1553⟩,⟨(R Z2458 u44 44),Z7118,(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3375⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3670,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1157,(R (R Z4764 u8 8) u56 56),Z1157,Z1157⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6513,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7696 u128 128),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z3868,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R (R Z1331 u10 10) u18 18),Z5066,(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨Z2181,(R (R Z6791 u4 4) u68 68),Z2181,Z2181⟩,Z2946⟩,⟨⟨Z749,Z4212,Z749,Z749⟩,⟨Z1502,(R Z5689 u56 56),Z1502,Z1502⟩,⟨(R Z2354 u38 38),Z6936,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3193⟩,⟨⟨(R u82 Z920 82),(R Z4500 u56 56),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u91 Z1591 91),(R (R Z6005 u4 4) u68 68),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2570 116),Z7340,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3443⟩⟩,⟨⟨⟨Z387,Z3724,Z387,Z387⟩,⟨(R u85 Z1189 85),(R Z4804 u8 8),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1937 101),(R Z6622 u104 104),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2795,Z7766,Z2795,Z2795⟩⟩,⟨⟨(R Z665 u69 69),(R Z3992 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1374 27),Z5156,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2255 108),(R (R Z6836 u4 4) u68 68),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u121 Z2978 121)⟩,⟨⟨Z768,Z4288,Z768,Z768⟩,⟨Z1519,Z5788,Z1519,Z1519⟩,⟨Z2392,Z6992,Z2392,Z2392⟩,Z3234⟩,⟨⟨(R u91 Z980 91),Z4560,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1634,Z6038,Z1634,Z1634⟩,⟨Z2606,(R (R Z7376 u104 104) u128 128),Z2606,Z2606⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3579,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1095,Z4644,Z1095,Z1095⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6301,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2684 116),(R Z7463 u104 104),(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z3787,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨Z1236,(R Z4886 u8 8),Z1236,Z1236⟩,⟨(R u121 Z2093 121),(R (R Z6737 u4 4) u68 68),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2841,Z7846,Z2841,Z2841⟩⟩,⟨⟨Z701,Z4064,Z701,Z701⟩,⟨(R u27 Z1400 27),Z5300,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2276,(R (R (R (R Z6862 u4 4) u68 68) u104 104) u128 128),Z2276,Z2276⟩,Z3105⟩,⟨⟨(R Z799 u8 8),Z4372,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1540,(R (R Z5960 u4 4) u68 68),Z1540,Z1540⟩,⟨Z2434,(R Z7035 u128 128),Z2434,Z2434⟩,(R Z3290 u56 56)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3620,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u82 Z1133 82),Z4700,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R Z1788 u39 39),Z6460,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u37 Z2703 37),(R Z7652 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u91 Z558 91),Z3835,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1254,Z4989,Z1254,Z1254⟩,⟨(R u74 Z2150 74),(R (R Z6774 u4 4) u68 68),(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u57 Z2918 57)⟩,⟨⟨Z717,Z4148,Z717,Z717⟩,⟨Z1470,Z5591,Z1470,Z1470⟩,⟨(R u101 Z2320 101),Z6898,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3160⟩,⟨⟨Z818,Z4452,Z818,Z818⟩,⟨(R u27 Z1560 27),(R (R Z5989 u4 4) u68 68),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u108 Z2474 108),(R Z7136 u128 128),(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3382⟩⟩,⟨⟨⟨(R (R Z324 u8 8) u39 39),Z3692,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R Z1170 u21 21),(R Z4771 u8 8),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1889 101),(R Z6538 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2771,Z7735,Z2771,Z2771⟩⟩,⟨⟨Z621,Z3877,Z621,Z621⟩,⟨(R u82 (R u74 Z1347 74) 82),Z5074,(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨(R u108 Z2197 108),(R (R Z6820 u4 4) u68 68),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u57 Z2950 57)⟩,⟨⟨Z753,Z4232,Z753,Z753⟩,⟨Z1506,(R Z5734 u56 56),Z1506,Z1506⟩,⟨Z2371,Z6944,Z2371,Z2371⟩,Z3203⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z4516,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨(R u91 Z1598 91),(R (R Z6010 u4 4) u68 68),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u82 Z2577 82),Z7351,(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3456⟩⟩,⟨⟨⟨(R Z403 u104 104),Z3747,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1199,(R Z4818 u8 8),Z1199,Z1199⟩,⟨(R u101 Z1941 101),(R (R Z6713 u4 4) u68 68),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2802,(R (R Z7775 u104 104) u128 128),Z2802,Z2802⟩⟩,⟨⟨(R Z670 u69 69),(R Z4008 u8 8),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1380 91),Z5185,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2260 108),(R (R (R Z6840 u4 4) u68 68) u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u121 Z2982 121)⟩,⟨⟨Z773,(R Z4300 u56 56),Z773,Z773⟩,⟨Z1523,(R Z5843 u56 56),Z1523,Z1523⟩,⟨(R Z2403 u39 39),Z6998,(R Z2403 u39 39),(R Z2403 u39 39)⟩,(R Z3259 u128 128)⟩,⟨⟨(R (R (R Z1013 u4 4) u18 18) u52 52),(R Z4576 u56 56),(R (R (R Z1013 u4 4) u18 18) u52 52),(R (R (R Z1013 u4 4) u18 18) u52 52)⟩,⟨Z1644,Z6064,Z1644,Z1644⟩,⟨(R Z2619 u52 52),Z7389,(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3594,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1115,(R Z4657 u56 56),Z1115,Z1115⟩,⟨(R Z1734 u38 38),Z6313,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2688 116),Z7474,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z512,Z3811,Z512,Z512⟩,⟨Z1242,(R (R Z4900 u8 8) u56 56),Z1242,Z1242⟩,⟨Z2117,(R (R Z6742 u4 4) u68 68),Z2117,Z2117⟩,Z2855⟩,⟨⟨Z705,Z4084,Z705,Z705⟩,⟨(R u27 Z1404 27),Z5347,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2285 37),(R (R (R Z6873 u4 4) u68 68) u128 128),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u57 Z3117 57)⟩,⟨⟨Z806,Z4396,Z806,Z806⟩,⟨Z1544,(R (R Z5968 u4 4) u68 68),Z1544,Z1544⟩,⟨Z2439,(R Z7060 u104 104),Z2439,Z2439⟩,Z3331⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3637,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1137,(R Z4716 u56 56),Z1137,Z1137⟩,⟨Z1813,Z6473,Z1813,Z1813⟩,⟨(R u101 Z2729 101),(R Z7664 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R (R (R Z587 u4 4) u10 10) u44 44),Z3858,(R (R (R Z587 u4 4) u10 10) u44 44),(R (R (R Z587 u4 4) u10 10) u44 44)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5000,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 (R u74 Z2156 74) 108),(R (R Z6781 u4 4) u68 68),(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,(R u57 Z2929 57)⟩,⟨⟨Z726,Z4164,Z726,Z726⟩,⟨Z1477,(R Z5604 u56 56),Z1477,Z1477⟩,⟨Z2332,Z6921,Z2332,Z2332⟩,Z3173⟩,⟨⟨Z822,Z4468,Z822,Z822⟩,⟨(R u27 Z1570 27),(R (R Z5993 u4 4) u68 68),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2537 u81 81),Z7170,(R Z2537 u81 81),(R Z2537 u81 81)⟩,Z3390⟩⟩,⟨⟨⟨Z336,Z3712,Z336,Z336⟩,⟨(R u85 Z1177 85),(R Z4776 u8 8),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1894 101),Z6584,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2778 u38 38),(R Z7743 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z642,Z3883,Z642,Z642⟩,⟨(R u74 Z1352 74),Z5115,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u108 Z2205 108),(R (R Z6826 u4 4) u68 68),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u57 Z2954 57)⟩,⟨⟨Z758,Z4248,Z758,Z758⟩,⟨Z1510,(R Z5749 u56 56),Z1510,Z1510⟩,⟨Z2378,(R Z6974 u104 104),Z2378,Z2378⟩,(R Z3207 u128 128)⟩,⟨⟨(R u82 (R Z935 u66 66) 82),Z4532,(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨Z1620,(R (R Z6020 u4 4) u68 68),Z1620,Z1620⟩,⟨(R u116 Z2581 116),Z7357,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z417 1),Z3754,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1206,(R Z4856 u8 8),Z1206,Z1206⟩,⟨(R u101 Z1997 101),(R (R Z6720 u4 4) u68 68),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2806,(R Z7803 u104 104),Z2806,Z2806⟩⟩,⟨⟨Z675,(R Z4024 u8 8),Z675,Z675⟩,⟨(R u91 Z1384 91),Z5242,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2264 108),(R (R Z6846 u4 4) u68 68),(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z777,Z4324,Z777,Z777⟩,⟨Z1527,(R Z5869 u56 56),Z1527,Z1527⟩,⟨(R Z2408 u39 39),Z7006,(R Z2408 u39 39),(R Z2408 u39 39)⟩,Z3265⟩,⟨⟨(R u116 Z1022 116),Z4592,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z1654 u128 128),Z6096,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u116 Z2627 116),Z7429,(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3551⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34630 ok34630)
