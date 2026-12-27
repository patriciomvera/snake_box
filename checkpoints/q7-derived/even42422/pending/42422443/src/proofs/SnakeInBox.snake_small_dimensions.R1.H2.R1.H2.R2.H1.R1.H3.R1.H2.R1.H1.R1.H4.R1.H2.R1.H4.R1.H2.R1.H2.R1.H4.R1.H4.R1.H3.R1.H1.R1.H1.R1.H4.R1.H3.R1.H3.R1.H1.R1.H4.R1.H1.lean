import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s23865 : Store4 := (node (node (node (node (node (node (lf 1161964990027153414) (lf 1080987068354265146) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 1080969475564880040) (lf 990866690986868744) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 8389369941) (lf 3408153)) (node (node (lf 96767761850510) (lf 103363622887438) (lf 96767761850510) (lf 96767761850510)) (node (lf 106115557187765) (lf 7231844337501482516506) (lf 106115557187765) (lf 106115557187765)) (lf 13208400242012121219110) (lf 3277151)) (node (node (lf 156136825421850) (lf 120958292983900) (lf 156136825421850) (lf 156136825421850)) (node (lf 8486466157489772093634) (lf 8191237162221244547104) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 140203773452463) (lf 1116999920575774750)) (node (node (lf 827433) (lf 12013535312) (lf 827433) (lf 827433)) (node (lf 1810645) (lf 108864268664902) (lf 1810645) (lf 1810645)) (lf 16980598971) (lf 1135024766928781398))) (node (node (node (lf 1006706695) (lf 9150621006130030886998) (lf 1006706695) (lf 1006706695)) (node (lf 12685090997) (lf 693632413309550606) (lf 12685090997) (lf 12685090997)) (lf 12913153249393756520478) (lf 3506479)) (node (node (lf 954862087250788484) (lf 103364428193818) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 12953575599) (lf 103364428431386) (lf 12953575599) (lf 12953575599)) (lf 16175128777) (lf 3391859)) (node (node (lf 88521357582479) (lf 12617932880) (lf 88521357582479) (lf 88521357582479)) (node (lf 1646789) (lf 999887086797176864) (lf 1646789) (lf 1646789)) (lf 2007267) (lf 878307492130979886)) (node (node (lf 8486285992611741450374) (lf 8117206978352254140424) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 122609976631495) (lf 990899676335702084) (lf 122609976631495) (lf 122609976631495)) (lf 1139548161054572732) (lf 136355549569144))) (node (node (node (lf 1188972293469052934) (lf 1112467182413004808) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 2023615) (lf 990888684574965774) (lf 2023615) (lf 2023615)) (lf 70925010329681) (lf 3375425)) (node (node (lf 1261038683667218440) (lf 135802303807520) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 106115691323553) (lf 990876586591518746) (lf 106115691323553) (lf 106115691323553)) (lf 1117024664419893416) (lf 107212988088350)) (node (node (lf 8191210140077751713934) (lf 107764152664132) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1053962173398220994) (lf 1071964475265761348) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 7852564565) (lf 1008913531397734458)) (node (node (lf 1433647) (lf 7305631303900850290696) (lf 1433647) (lf 1433647)) (node (lf 16711852185) (lf 8781641079862801956934) (lf 16711852185) (lf 16711852185)) (lf 70927023841377) (lf 131952670801960))) (node (node (node (lf 148437156880390) (lf 98415418146824) (lf 148437156880390) (lf 148437156880390)) (node (lf 12953526441) (lf 1062957273728974862) (lf 12953526441) (lf 12953526441)) (lf 15504007331) (lf 3178833)) (node (node (lf 12416458905) (lf 1071944679626792992) (lf 12416458905) (lf 12416458905)) (node (lf 1613893) (lf 990888685782925344) (lf 1613893) (lf 1613893)) (lf 9298240007368016167116) (lf 878294296514854936)) (node (node (lf 106113677861009) (lf 135802974240838) (lf 106113677861009) (lf 106113677861009)) (node (lf 5839167571) (lf 120958091264092) (lf 5839167571) (lf 5839167571)) (lf 2089207) (lf 954873085252239432)) (node (node (lf 16040583343) (lf 891816089439748104) (lf 16040583343) (lf 16040583343)) (node (lf 8255168603) (lf 1071977666184069212) (lf 8255168603) (lf 8255168603)) (lf 3547567) (lf 1117015862554853472)))) (node (node (node (node (lf 1597573) (lf 1080987068756918336) (lf 1597573) (lf 1597573)) (node (lf 1080969475564830864) (lf 8191345235418162102280) (lf 1080969475564830864) (lf 1080969475564830864)) (lf 9298167940976811344076) (lf 3244315)) (node (node (lf 10109185075051814371347) (lf 98415820800014) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 105565801365684) (lf 8191075029336124031002) (lf 105565801365684) (lf 105565801365684)) (lf 15504007367) (lf 3375461)) (node (node (lf 18144022421519) (lf 135804585640030) (lf 18144022421519) (lf 18144022421519)) (node (lf 8486466157489704943750) (lf 8117459193125526880288) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 9372026984762365821102) (lf 878304193193394216)) (node (node (lf 1368103) (lf 129757137002588) (lf 1368103) (lf 1368103)) (node (lf 134705007206597) (lf 12617515088) (lf 134705007206597) (lf 134705007206597)) (lf 16846119099) (lf 131956429316192))) (node (node (node (lf 4764852231) (lf 1117024664016584800) (lf 4764852231) (lf 4764852231)) (node (lf 516153) (lf 792721504877150222) (lf 516153) (lf 516153)) (lf 140202833862815) (lf 3359031)) (node (node (lf 2080579607) (lf 990876586591281178) (lf 2080579607) (lf 2080579607)) (node (lf 12819325087) (lf 1071960075742855194) (lf 12819325087) (lf 12819325087)) (lf 16175112393) (lf 3408249)) (node (node (lf 122608365609119) (lf 122058407919667) (lf 122608365609119) (lf 122608365609119)) (node (lf 876635) (lf 108864269058118) (lf 876635) (lf 876635)) (lf 2056419) (lf 1116999921649516590)) (node (node (lf 1333096278779019272) (lf 846761401468010504) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 16711868629) (lf 8781641078763290329156) (lf 16711868629) (lf 16711868629)) (lf 70927023726687) (lf 1144050657881211000))) (node (node (node (lf 84122371432583) (lf 720650710592782344) (lf 84122371432583) (lf 84122371432583)) (node (lf 4362543157) (lf 96766553751566) (lf 4362543157) (lf 4362543157)) (lf 53332555735073) (lf 3547567)) (node (node (lf 10268893321) (lf 891811143248035872) (lf 10268893321) (lf 10268893321)) (node (lf 106115288670369) (lf 84670985928730) (lf 106115288670369) (lf 106115288670369)) (lf 16040960235) (lf 107214867136570)) (node (node (lf 6509830175) (lf 1112510067393658948) (lf 6509830175) (lf 6509830175)) (node (lf 14966972615) (lf 999907980739330118) (lf 14966972615) (lf 14966972615)) (lf 16712114357) (lf 1144021520219095098)) (node (node (lf 11142328850567594819598) (lf 8781370829800298774536) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16711753881) (lf 999920069864292432) (lf 16711753881) (lf 16711753881)) (lf 70927023611969) (lf 1116994971833925690))) (node (node (node (lf 113810124972175) (lf 1112510063367127048) (lf 113810124972175) (lf 113810124972175)) (node (lf 9150449853405299277976) (lf 1062958373240619022) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 7852564549) (lf 3293521)) (node (node (lf 3959676955) (lf 16577429680) (lf 3959676955) (lf 3959676955)) (node (lf 1459221260487139394) (lf 96767761711136) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 1135037413930598604) (lf 1008913529116033048)) (node (node (lf 864779649745617040) (lf 1071965570347876403) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 8043744303020015894674) (lf 15839133824) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1693419988264583224) (lf 1117002671837872200)) (node (node (lf 8781505959783715618958) (lf 129754989658120) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 16846135515) (lf 3227913) (lf 1135032460087623780)))) (node (node (node (node (lf 1335443) (lf 9150593976835685220424) (lf 1335443) (lf 1335443)) (node (lf 417827) (lf 1062971566977695752) (lf 417827) (lf 417827)) (lf 1135028616763703500) (lf 3408159)) (node (node (lf 10403111059) (lf 1112510063769780238) (lf 10403111059) (lf 10403111059)) (node (lf 1564735) (lf 891809493577941018) (lf 1564735) (lf 1564735)) (lf 15503777959) (lf 3424615)) (node (node (lf 52228882882575) (lf 130853695840366) (lf 52228882882575) (lf 52228882882575)) (node (lf 44535120453641) (lf 129753110151200) (lf 44535120453641) (lf 44535120453641)) (lf 132507192107185) (lf 1008913530189774888)) (node (node (lf 11745435815) (lf 1071978764487606323) (lf 11745435815) (lf 11745435815)) (node (lf 12618104422856248672278) (lf 120958896570460) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 139105067180221) (lf 131956697751652))) (node (node (node (lf 13355786375) (lf 1144050660901109880) (lf 13355786375) (lf 13355786375)) (node (lf 1564857) (lf 8117288046444081840142) (lf 1564857) (lf 1564857)) (lf 9371954918371161194654) (lf 3506487)) (node (node (lf 5838725143) (lf 135805524983834) (lf 5838725143) (lf 5838725143)) (node (lf 17114325151) (lf 8117450182627737239578) (lf 17114325151) (lf 17114325151)) (lf 16712081609) (lf 3506553)) (node (node (lf 122608365592731) (lf 15839232179) (lf 122608365592731) (lf 122608365592731)) (node (lf 1794253) (lf 15839232176) (lf 1794253) (lf 1794253)) (lf 9224480056518695862450) (lf 900827139937992756)) (node (node (lf 11879653513) (lf 8117261021547782684680) (lf 11879653513) (lf 11879653513)) (node (lf 15101255833) (lf 1071986466840494148) (lf 15101255833) (lf 15101255833)) (lf 140204578693311) (lf 954849992085504030))) (node (node (node (lf 6198790635083801870468) (lf 135801498304520) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8120705081) (lf 990895281644732430) (lf 8120705081) (lf 8120705081)) (lf 123710025212065) (lf 3293509)) (node (node (lf 10805780617) (lf 135800424103968) (lf 10805780617) (lf 10805780617)) (node (lf 869299194036617376) (lf 990876589007536154) (lf 869299194036617376) (lf 869299194036617376)) (lf 16846282987) (lf 117660831580246)) (node (node (lf 6510092321) (lf 129755526389828) (lf 6510092321) (lf 6510092321)) (node (lf 14966972559) (lf 120958090969168) (lf 14966972559) (lf 14966972559)) (lf 16443547861) (lf 963877535526600768)) (node (node (lf 16040468655) (lf 891809492369981448) (lf 16040468655) (lf 16040468655)) (node (lf 1117010369560772760) (lf 129757271015504) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 70926620958785) (lf 1135017066924834888))) (node (node (node (lf 927837191354318991) (lf 1112519958971924488) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 105016045559963) (lf 129751902191630) (lf 105016045559963) (lf 105016045559963)) (lf 130307497681093) (lf 3359063)) (node (node (lf 102265185853586) (lf 135802840809540) (lf 102265185853586) (lf 102265185853586)) (node (lf 7822338331541218279556) (lf 990895282852692000) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 69826438291503) (lf 1144021517937393688)) (node (node (lf 8265006124671624741008) (lf 120958292295760) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1531287651155091538) (lf 999906882033008708) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 8523849851) (lf 1026937276360065108)) (node (node (lf 106114751783057) (lf 8117450172732132589576) (lf 106114751783057) (lf 106114751783057)) (lf 14967070875) (lf 3244303) (lf 1080987066475216926)))) (node (node (node (node (lf 1122437) (lf 9372062992111659581512) (lf 1122437) (lf 1122437)) (node (lf 1466531) (lf 5903651735997144842254) (lf 1466531) (lf 1466531)) (lf 53332690001951) (lf 3375401)) (node (node (lf 14295670937) (lf 806232304564568090) (lf 14295670937) (lf 14295670937)) (node (lf 4228341791) (lf 129754184499226) (lf 4228341791) (lf 4228341791)) (lf 16711999717) (lf 3260783)) (node (node (lf 88521357615255) (lf 16577331328) (lf 88521357615255) (lf 88521357615255)) (node (lf 110514274869385) (lf 1062970469076664352) (lf 110514274869385) (lf 110514274869385)) (lf 1007733) (lf 1116999921246863400)) (node (node (lf 15503515811) (lf 5682236760618164142088) (lf 15503515811) (lf 15503515811)) (node (lf 14430134471) (lf 891820483728162884) (lf 14430134471) (lf 14430134471)) (lf 139104664395965) (lf 131956831969382))) (node (node (node (lf 13355901063) (lf 16577331251) (lf 13355901063) (lf 13355901063)) (node (lf 1564851) (lf 103365905334286) (lf 1564851) (lf 1564851)) (lf 1843297) (lf 3440955)) (node (node (lf 7895918115861830975622) (lf 96767761637408) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1441222253865320480) (lf 882790197950447642) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 1117024664420122824) (lf 3416479)) (node (node (lf 8191075032088930599054) (lf 12617932928) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1925327) (lf 107763951337540) (lf 1925327) (lf 1925327)) (lf 8121131093) (lf 1116999922052169780)) (node (node (lf 15704899746) (lf 693629117995892744) (lf 15704899746) (lf 15704899746)) (node (lf 16711950549) (lf 129755660288070) (lf 16711950549) (lf 16711950549)) (lf 1148555360443547838) (lf 1116979578671136798))) (node (node (node (lf 7379454317793767399558) (lf 1112496869227397128) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12953526453) (lf 103363623518222) (lf 12953526453) (lf 12953526453)) (lf 6913040483) (lf 3162443)) (node (node (lf 1253513) (lf 129753109913632) (lf 1253513) (lf 1253513)) (node (lf 1614019) (lf 103365905481760) (lf 1614019) (lf 1614019)) (lf 139104396091627) (lf 16107724944)) (node (node (lf 123705863954585) (lf 107764153057348) (lf 123705863954585) (lf 123705863954585)) (node (lf 184724396580936) (lf 11812208720) (lf 184724396580936) (lf 184724396580936)) (lf 1040503) (lf 131954483134528)) (node (node (lf 131403519221903) (lf 129754184351752) (lf 131403519221903) (lf 131403519221903)) (node (lf 6241869907) (lf 1062971572614840412) (lf 6241869907) (lf 6241869907)) (lf 3227907) (lf 1008923973939626070))) (node (node (node (lf 97317584773263) (lf 806232303759261710) (lf 97317584773263) (lf 97317584773263)) (node (lf 138001394393243) (lf 990869991937769486) (lf 138001394393243) (lf 138001394393243)) (lf 134706081079493) (lf 3490135)) (node (node (lf 981886983952621714) (lf 11811815475) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1630279) (lf 103364831477792) (lf 1630279) (lf 1630279)) (lf 140203907735783) (lf 963877533244899358)) (node (node (lf 335907) (lf 15839158352) (lf 335907) (lf 335907)) (node (lf 14832804051) (lf 108864268271686) (lf 14832804051) (lf 14832804051)) (lf 8523833403) (lf 1144030866671910996)) (node (node (lf 132504104607913) (lf 8117459179931387346952) (lf 132504104607913) (lf 132504104607913)) (lf 1810525) (lf 3358995) (lf 9298167911833444024360))))) (node (node (node (node (node (lf 1106053) (lf 8265042170506912530496) (lf 1106053) (lf 1106053)) (node (lf 1080961229026295952) (lf 999873890375827464) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 12839492374438441861204) (lf 3424537)) (node (node (lf 792721505079378056) (lf 103366106660878) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 139101174472891) (lf 7305631313796454940698) (lf 139101174472891) (lf 139101174472891)) (lf 13208400238163494748198) (lf 3318163)) (node (node (lf 1302559) (lf 120958091190364) (lf 1302559) (lf 1302559)) (node (lf 7896134315035445444742) (lf 1062957274936934432) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 9372026984762366017742) (lf 1135014319085289502)) (node (node (lf 6778429481) (lf 16576938064) (lf 6778429481) (lf 6778429481)) (node (lf 16443416773) (lf 120958896275536) (lf 16443416773) (lf 16443416773)) (lf 17114816747) (lf 1144031966183538774))) (node (node (node (lf 4764803079) (lf 1144046261109768278) (lf 4764803079) (lf 4764803079)) (node (lf 16443187381) (lf 8117261024846317568014) (lf 16443187381) (lf 16443187381)) (lf 12913288357932669026334) (lf 3375413)) (node (node (lf 116560313335940) (lf 1112496870435356698) (lf 116560313335940) (lf 116560313335940)) (node (lf 12953575583) (lf 990895282450038810) (lf 12953575583) (lf 12953575583)) (lf 16175128745) (lf 3539315)) (node (node (lf 122606352326807) (lf 16577429584) (lf 122606352326807) (lf 122606352326807)) (node (lf 13490495625) (lf 1071986464424575008) (lf 13490495625) (lf 13490495625)) (lf 2007251) (lf 1008913530592428078)) (node (node (lf 1384489) (lf 1062927586511929352) (lf 1384489) (lf 1384489)) (node (lf 9076798001593970114710) (lf 129755526070340) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1139548160517701820) (lf 138554572824700))) (node (node (node (lf 1188989885655097350) (lf 693629112828510216) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 2023575) (lf 999895883829723150) (lf 2023575) (lf 2023575)) (lf 53332689952801) (lf 3408193)) (node (node (lf 10330428900450345598984) (lf 882803943993278496) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 106115557171377) (lf 999883785980477466) (lf 106115557171377) (lf 106115557171377)) (lf 1117024664285675688) (lf 107213659177000)) (node (node (lf 1318945) (lf 135802840023108) (lf 1318945) (lf 1318945)) (node (lf 14832738501) (lf 107763951730756) (lf 14832738501) (lf 14832738501)) (lf 16980582645) (lf 131954483085370)) (node (node (lf 61026049777679) (lf 720650712538939400) (lf 61026049777679) (lf 61026049777679)) (node (lf 16711950537) (lf 990900778263347270) (lf 16711950537) (lf 16711950537)) (lf 70927023841345) (lf 900818891184865332))) (node (node (node (lf 148437157003279) (lf 135798813491208) (lf 148437157003279) (lf 148437157003279)) (node (lf 12953526425) (lf 882783600880680974) (lf 12953526425) (lf 12953526425)) (lf 8634112179769926238370) (lf 3211601)) (node (node (lf 12416393353) (lf 135800424497184) (lf 12416393353) (lf 12416393353)) (node (lf 55531042054213) (lf 999895885037682720) (lf 55531042054213) (lf 55531042054213)) (lf 1135039063399416036) (lf 878297595049787416)) (node (node (lf 123705863905425) (lf 990900775847247923) (lf 123705863905425) (lf 123705863905425)) (node (lf 5704933395) (lf 129757271687262) (lf 5704933395) (lf 5704933395)) (lf 2023655) (lf 1008916280780783688)) (node (node (lf 16040452239) (lf 103363220471816) (lf 16040452239) (lf 16040452239)) (lf 6376087579) (lf 3383707) (lf 1135030261064368224)))) (node (node (node (node (lf 1204359) (lf 1117024661869101120) (lf 1204359) (lf 1204359)) (node (lf 1466419) (lf 1062970467466051592) (lf 1466419) (lf 1466419)) (lf 1008927827197329612) (lf 3277083)) (node (node (lf 1237139) (lf 135799216144398) (lf 1237139) (lf 1237139)) (node (lf 138551351550138) (lf 1062937483324686362) (lf 138551351550138) (lf 138551351550138)) (lf 15504007335) (lf 3391845)) (node (node (lf 52229017165847) (lf 15839158448) (lf 52229017165847) (lf 52229017165847)) (node (lf 1646665) (lf 1062958374448578592) (lf 1646665) (lf 1646665)) (lf 9372026984762097385646) (lf 878307491728326696)) (node (node (lf 3154452519) (lf 135805525524572) (lf 3154452519) (lf 3154452519)) (node (lf 14832804037) (lf 999920076172542044) (lf 14832804037) (lf 14832804037)) (lf 9372081034554964132026) (lf 1117015865977405536))) (node (node (node (lf 9597689991) (lf 1135039062526099552) (lf 9597689991) (lf 9597689991)) (node (lf 466983) (lf 846764700405596174) (lf 466983) (lf 466983)) (lf 140202699579551) (lf 3408183)) (node (node (lf 5838675991) (lf 1112510064575086618) (lf 5838675991) (lf 5838675991)) (node (lf 17114325179) (lf 103364428824602) (lf 17114325179) (lf 17114325179)) (lf 16175112361) (lf 3424633)) (node (node (lf 87421577519247) (lf 122058408616030) (lf 87421577519247) (lf 87421577519247)) (node (lf 181426532859970) (lf 12617908304) (lf 181426532859970) (lf 181426532859970)) (lf 2056403) (lf 1135014320159031342)) (node (node (lf 11879653543) (lf 7231817306008113594376) (lf 11879653543) (lf 11879653543)) (node (lf 14430150809) (lf 990899678751719492) (lf 14430150809) (lf 14430150809)) (lf 70927023726655) (lf 1144052856904466556))) (node (node (node (lf 92919001391241) (lf 806232303356608520) (lf 92919001391241) (lf 92919001391241)) (node (lf 3825639449) (lf 882808890587643918) (lf 3825639449) (lf 3825639449)) (lf 70925010313249) (lf 3178821)) (node (node (lf 1253527) (lf 1112497970349654048) (lf 1253527) (lf 1253527)) (node (lf 869299194305118384) (lf 8191345245313766752282) (lf 869299194305118384) (lf 869299194305118384)) (lf 15906726115) (lf 107215269789760)) (node (node (lf 53328528793625) (lf 1112511166905303108) (lf 53328528793625) (lf 53328528793625)) (node (lf 16040714439) (lf 129755661074502) (lf 16040714439) (lf 16040714439)) (lf 16980549861) (lf 900825483422752832)) (node (node (lf 11879702695) (lf 720650715760164872) (lf 11879702695) (lf 11879702695)) (node (lf 1117015867253227720) (lf 129757136781392) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 70926889590881) (lf 1135009370343440442))) (node (node (node (lf 783713206245908614) (lf 129754385678344) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1414197357364863026) (lf 891790800135438350) (lf 1414197357364863026) (lf 1414197357364863026)) (lf 1603345245797105732) (lf 3342673)) (node (node (lf 10404369013426501148690) (lf 107763951239219) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 125908377215173) (lf 882808891795603488) (lf 125908377215173) (lf 125908377215173)) (lf 1135039063399366860) (lf 131954482806808)) (node (node (lf 1008894837821472912) (lf 108863664685126) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1744981) (lf 891820490975920196) (lf 1744981) (lf 1744981)) (lf 1693423836756623416) (lf 1135017070347386952)) (node (node (lf 106114751783081) (lf 1071960074534895624) (lf 106114751783081) (lf 106114751783081)) (lf 14832853147) (lf 3326217) (lf 139654084034686)))) (node (node (node (node (lf 1597587) (lf 9298167929425630068808) (lf 1597587) (lf 1597587)) (node (lf 417811) (lf 999873892657643528) (lf 417811) (lf 417811)) (lf 1135030266232471756) (lf 3440927)) (node (node (lf 14161240211) (lf 135805524885518) (lf 14161240211) (lf 14161240211)) (node (lf 4362592315) (lf 96767358664730) (lf 4362592315) (lf 4362592315)) (lf 131407143297191) (lf 3457383)) (node (node (lf 52231030431759) (lf 135805659381870) (lf 52231030431759) (lf 52231030431759)) (node (lf 44535120437257) (lf 1071944679627030560) (lf 44535120437257) (lf 44535120437257)) (lf 16175194289) (lf 1026927928699289640)) (node (node (lf 11342766215) (lf 135804585246814) (lf 11342766215) (lf 11342766215)) (node (lf 12618104419007622332438) (lf 129757271785566) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 139105067049149) (lf 1117018065000661092))) (node (node (node (lf 10134610055) (lf 1144052859924365436) (lf 10134610055) (lf 10134610055)) (node (lf 1515687) (lf 8191075022739054264334) (lf 1515687) (lf 1515687)) (lf 9371954918371161129118) (lf 3522871)) (node (node (lf 10671562903) (lf 1071941381091909658) (lf 10671562903) (lf 10671562903)) (node (lf 1581121) (lf 8191237158922709663770) (lf 1581121) (lf 1581121)) (lf 16712081577) (lf 3539321)) (node (node (lf 122606218043535) (lf 16577822908) (lf 122606218043535) (lf 122606218043535)) (node (lf 1925325) (lf 130854501613678) (lf 1925325) (lf 1925325)) (lf 2007157) (lf 954870335466537012)) (node (node (lf 12416524425) (lf 8191047997842755108872) (lf 12416524425) (lf 12416524425)) (node (lf 14430052505) (lf 129755526463556) (lf 14430052505) (lf 14430052505)) (lf 140203773386943) (lf 963857191340261406))) (node (node (node (lf 7379382255801213173892) (lf 103363220234248) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3825541145) (lf 999902480899489806) (lf 3825541145) (lf 3825541145)) (lf 15101321377) (lf 3342661)) (node (node (lf 12416458905) (lf 990879885126164512) (lf 12416458905) (lf 12416458905)) (node (lf 869298094524989600) (lf 1062971568185655322) (lf 869298094524989600) (lf 869298094524989600)) (lf 1958123) (lf 123158389719136)) (node (node (lf 53330676293657) (lf 135805525327940) (lf 53330676293657) (lf 53330676293657)) (node (lf 16040714383) (lf 122057602613328) (lf 16040714383) (lf 16040714383)) (lf 16443547829) (lf 1008913531800387648)) (node (node (lf 97318524477583) (lf 96766150705160) (lf 97318524477583) (lf 97318524477583)) (node (lf 1117015867253129368) (lf 122054381387856) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 14167680482238421467232) (lf 1144024266179592264))) (node (node (node (lf 927837191354310790) (lf 135798813884424) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 138001528627387) (lf 78073916162062) (lf 138001528627387) (lf 138001528627387)) (lf 16443613413) (lf 3408215)) (node (node (lf 119857371898002) (lf 108863462883379) (lf 119857371898002) (lf 119857371898002)) (node (lf 8412634141899923931268) (lf 999902482107449376) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1648386740300103782) (lf 878294296917508126)) (node (node (lf 1008911880453030032) (lf 135804450734160) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 14832804051) (lf 129755526955076) (lf 14832804051) (lf 14832804051)) (lf 8389615723) (lf 131955624009812)) (node (node (lf 132504104607919) (lf 1062957273326321672) (lf 132504104607919) (lf 132504104607919)) (lf 14698569883) (lf 3260687) (lf 1144046257351671838)))) (node (node (node (node (lf 13221568645) (lf 8412724220483030745172) (lf 13221568645) (lf 13221568645)) (node (lf 1466515) (lf 792718206342217742) (lf 1466515) (lf 1466515)) (lf 69825498701855) (lf 3457321)) (node (node (lf 98966248243332) (lf 1112477079225761818) (lf 98966248243332) (lf 98966248243332)) (node (lf 8523341883) (lf 1071953478673088538) (lf 8523341883) (lf 8523341883)) (lf 15504023753) (lf 3285391)) (node (node (lf 88521357615247) (lf 135802840907844) (lf 88521357615247) (lf 88521357615247)) (node (lf 1646791) (lf 8781641058972081029152) (lf 1646791) (lf 1646791)) (lf 111830139851395718072385586) (lf 1135014319756378152)) (node (node (lf 11745419399) (lf 5903597689503081414664) (lf 11745419399) (lf 11745419399)) (node (lf 14967038151) (lf 8117459212916736180292) (lf 14967038151) (lf 14967038151)) (lf 139104127525053) (lf 1117019164512288870))) (node (node (node (lf 13356032135) (lf 16577429555) (lf 13356032135) (lf 13356032135)) (node (lf 1466519) (lf 882802293517877262) (lf 1466519) (lf 1466519)) (lf 53332690051153) (lf 3506491)) (node (node (lf 1253401) (lf 135801498501152) (lf 1253401) (lf 1253401)) (node (lf 1441222253865271328) (lf 891797393983979546) (lf 1441222253865271328) (lf 1441222253865271328)) (lf 1117024664420122792) (lf 3383707)) (node (node (lf 8191210140627843104918) (lf 12617515127) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1794243) (lf 990899681972944964) (lf 1794243) (lf 1794243)) (lf 8121131061) (lf 1135014320561684532)) (node (node (lf 15704998062) (lf 792721504474497032) (lf 15704998062) (lf 15704998062)) (node (lf 15101239449) (lf 108860241739846) (lf 15101239449) (lf 15101239449)) (lf 1148553160883421374) (lf 1134993977180651550))) (node (node (node (lf 7379454317793767399556) (lf 891787497708085256) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12416622761) (lf 882783597659455502) (lf 12416622761) (lf 12416622761)) (lf 7181475939) (lf 3195211)) (node (node (lf 1515673) (lf 129754385874976) (lf 1515673) (lf 1515673)) (node (lf 1630403) (lf 882802294725836832) (lf 1630403) (lf 1630403)) (lf 139104127639781) (lf 136352529252472)) (node (node (lf 106113677910161) (lf 135802840416324) (lf 106113677910161) (lf 106113677910161)) (node (lf 22549241928) (lf 999920075367235676) (lf 22549241928) (lf 22549241928)) (lf 974951) (lf 1116999922857476160)) (node (node (lf 11745419407) (lf 1071953477465128968) (lf 11745419407) (lf 11745419407)) (node (lf 8255152219) (lf 999920072146010204) (lf 8255152219) (lf 8255152219)) (lf 3326211) (lf 1144031962760986710))) (node (node (node (lf 97317584773257) (lf 1112477078420455438) (lf 97317584773257) (lf 97317584773257)) (node (lf 12819325083) (lf 999877191192526862) (lf 12819325083) (lf 12819325083)) (lf 1099008066820260036) (lf 3539287)) (node (node (lf 270363) (lf 11812134992) (lf 270363) (lf 270363)) (node (lf 56630687899719) (lf 7305793446681575456800) (lf 56630687899719) (lf 56630687899719)) (lf 132507192058031) (lf 1008913529518686238)) (node (node (lf 6778331171) (lf 16577822800) (lf 6778331171) (lf 6778331171)) (node (lf 14295916741) (lf 990900782289879110) (lf 14295916741) (lf 14295916741)) (lf 17114833147) (lf 1008923977362178134)) (node (node (lf 132503030800529) (lf 8191246156226359771144) (lf 132503030800529) (lf 132503030800529)) (lf 6241869909) (lf 3391763) (lf 1144046258022760488))))) (node (node (node (node (node (lf 1204357) (lf 8412616123096857378880) (lf 1204357) (lf 1204357)) (node (lf 1080969475564880016) (lf 129751499538440) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 139103322218709) (lf 3490073)) (node (node (lf 96767761850504) (lf 135802303660046) (lf 96767761850504) (lf 96767761850504)) (node (lf 139100906021045) (lf 720660608143589402) (lf 139100906021045) (lf 139100906021045)) (lf 13208400242012120989734) (lf 3342687)) (node (node (lf 18144022454287) (lf 135804451422300) (lf 18144022454287) (lf 18144022454287)) (node (lf 8486430125394151096454) (lf 8781532972581023940640) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 9372026984762366017710) (lf 1144021518340046878)) (node (node (lf 827445) (lf 129757136781363) (lf 827445) (lf 827445)) (node (lf 1745093) (lf 122058407919696) (lf 1745093) (lf 1745093)) (lf 17114816731) (lf 1026943873429831776))) (node (node (node (lf 1543626759) (lf 9298185957018279116896) (lf 1543626759) (lf 1543626759)) (node (lf 16443220149) (lf 1062934183984447502) (lf 16443220149) (lf 16443220149)) (lf 12913288357932668993566) (lf 3391797)) (node (node (lf 116560313385092) (lf 84667764465690) (lf 116560313385092) (lf 116560313385092)) (node (lf 17114341567) (lf 999902481704796186) (lf 17114341567) (lf 17114341567)) (lf 16711999657) (lf 3252619)) (node (node (lf 105014166282383) (lf 120958896275507) (lf 105014166282383) (lf 105014166282383)) (node (lf 13490495625) (lf 129753110544416) (lf 13490495625) (lf 13490495625)) (lf 2056439) (lf 1035935128356700206)) (node (node (lf 2751782921) (lf 5903651732698609958920) (lf 2751782921) (lf 2751782921)) (node (lf 15101255893) (lf 8191345268403510935620) (lf 15101255893) (lf 15101255893)) (lf 1139544861982818492) (lf 139654084452478))) (node (node (node (lf 1188989886728839174) (lf 806229004821676040) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 9076653869361316282518) (lf 129754184400910) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 70925010329633) (lf 3440961)) (node (node (lf 1261038684137005064) (lf 1112496870838009888) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 106115557171361) (lf 129752707498010) (lf 106115557171361) (lf 106115557171361)) (lf 1925227) (lf 107214061830190)) (node (node (lf 2214846489) (lf 990899676335603763) (lf 2214846489) (lf 2214846489)) (node (lf 15906480325) (lf 108863462965318) (lf 15906480325) (lf 15906480325)) (lf 16712114405) (lf 1116999922454822970)) (node (node (lf 61027123585039) (lf 8117288043145546956808) (lf 61027123585039) (lf 61027123585039)) (node (lf 15101141145) (lf 999907977518104646) (lf 15101141145) (lf 15101141145)) (lf 70927023808609) (lf 900822189719748666))) (node (node (node (lf 1215997190170861574) (lf 990866690986631176) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 16711688377) (lf 891790796914212878) (lf 16711688377) (lf 16711688377)) (lf 1876069) (lf 3244369)) (node (node (lf 1269787) (lf 12617908275) (lf 1269787) (lf 1269787)) (node (lf 1459212463588810818) (lf 129754184548384) (lf 1459212463588810818) (lf 1459212463588810818)) (lf 1080994218402152652) (lf 878300893584719896)) (node (node (lf 123708011454617) (lf 1112510067527876678) (lf 123708011454617) (lf 123708011454617)) (node (lf 14430150867) (lf 122057602891870) (lf 14430150867) (lf 14430150867)) (lf 2023639) (lf 1026930679290298440)) (node (node (lf 131403384938639) (lf 990895281242079240) (lf 131403384938639) (lf 131403384938639)) (lf 14967087323) (lf 3178761) (lf 1144037460319125600)))) (node (node (node (node (lf 1335431) (lf 1135039060378615872) (lf 1335431) (lf 1335431)) (node (lf 434227) (lf 8781641045777941495816) (lf 434227) (lf 434227)) (lf 1135030266232520916) (lf 3375389)) (node (node (lf 1269907) (lf 990869989521514510) (lf 1269907) (lf 1269907)) (node (lf 138551150198964) (lf 103365905432602) (lf 138551150198964) (lf 138551150198964)) (lf 16040911047) (lf 3359079)) (node (node (lf 52229017165839) (lf 16577822896) (lf 52229017165839) (lf 52229017165839)) (node (lf 44535120453701) (lf 990879885126402080) (lf 44535120453701) (lf 44535120453701)) (lf 9372022478413690945710) (lf 900827139132686376)) (node (node (lf 6912548903) (lf 1071977664975962163) (lf 6912548903) (lf 6912548903)) (node (lf 16443482325) (lf 129757137567836) (lf 16443482325) (lf 16443482325)) (lf 2072701) (lf 1135030264486920288))) (node (node (node (lf 10134560903) (lf 1144046261780856928) (lf 10134560903) (lf 10134560903)) (node (lf 466967) (lf 7231844330904412749838) (lf 466967) (lf 466967)) (lf 9371954918371161194702) (lf 3424567)) (node (node (lf 2080563219) (lf 1112511164086730778) (lf 2080563219) (lf 2080563219)) (node (lf 12819226783) (lf 7305793443383040573466) (lf 12819226783) (lf 12819226783)) (lf 16711983273) (lf 3449251)) (node (node (lf 105014032031887) (lf 122058408124510) (lf 105014032031887) (lf 105014032031887)) (node (lf 1695949) (lf 120958896963676) (lf 1695949) (lf 1695949)) (lf 2056371) (lf 1144021519413788718)) (node (node (lf 11342766217) (lf 7305604282303086018568) (lf 11342766217) (lf 11342766217)) (node (lf 15101255881) (lf 1062971571004227652) (lf 15101255881) (lf 15101255881)) (lf 70927023595583) (lf 131951597060120))) (node (node (node (lf 110511187435657) (lf 1112477078017802248) (lf 110511187435657) (lf 110511187435657)) (node (lf 8120639541) (lf 891816089842401294) (lf 8120639541) (lf 8120639541)) (lf 70925010214945) (lf 3195205)) (node (node (lf 88520954929289) (lf 87966299349024) (lf 88520954929289) (lf 88520954929289)) (node (lf 869299194305118368) (lf 1062970468674011162) (lf 869299194305118368) (lf 869299194305118368)) (lf 16846266603) (lf 109964250185800)) (node (node (lf 4362346521) (lf 129755525972019) (lf 4362346521) (lf 4362346521)) (node (lf 13893165199) (lf 1071965574777389126) (lf 13893165199) (lf 13893165199)) (lf 16980549845) (lf 900827140743299136)) (node (node (lf 12819243183) (lf 103365905285128) (lf 12819243183) (lf 12819243183)) (node (lf 1008923978503880856) (lf 1071977664975962192) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 70926889590849) (lf 1008916277358231624))) (node (node (node (lf 927828394321764486) (lf 135805524836360) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11585104751532957909018) (lf 990869989521752078) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 15906676963) (lf 3391829)) (node (node (lf 102815008776339) (lf 107764153450564) (lf 102815008776339) (lf 102815008776339)) (node (lf 125908377247941) (lf 891816091050360864) (lf 125908377247941) (lf 125908377247941)) (lf 1957999) (lf 1116999920173121560)) (node (node (lf 1008911880453079192) (lf 135802974634054) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 51132995625029) (lf 107764756643908) (lf 51132995625029) (lf 51132995625029)) (lf 2039993) (lf 1144024269602144328)) (node (node (lf 97318524493969) (lf 103363220865032) (lf 97318524493969) (lf 97318524493969)) (lf 14967070931) (lf 3162383) (lf 1080987066072563736)))) (node (node (node (node (lf 1597603) (lf 9371954905720602493000) (lf 1597603) (lf 1597603)) (node (lf 1482931) (lf 1071986462813962248) (lf 1482931) (lf 1482931)) (lf 1826911) (lf 3490079)) (node (node (lf 12147957907) (lf 1071934784022142990) (lf 12147957907) (lf 12147957907)) (node (lf 4362592287) (lf 990888685380272154) (lf 4362592287) (lf 4362592287)) (lf 9076870067985174806694) (lf 3506535)) (node (node (lf 86441664369572614550798358) (lf 11812208691) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 13490512069) (lf 87969520812064) (lf 13490512069) (lf 13490512069)) (lf 16175177905) (lf 1035935127954047016)) (node (node (lf 15503532199) (lf 130857722298419) (lf 15503532199) (lf 15503532199)) (node (lf 12618104422856248573974) (lf 122058408198238) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 139104664527069) (lf 1135032463510175844))) (node (node (node (lf 11208351879) (lf 135798813253640) (lf 11208351879) (lf 11208351879)) (node (lf 1515671) (lf 1062937482519379982) (lf 1515671) (lf 1515671)) (lf 9371954918370892693662) (lf 3359035)) (node (node (lf 10671546515) (lf 96767761080352) (lf 10671546515) (lf 10671546515)) (node (lf 70922862534689) (lf 1062957274534281242) (lf 70922862534689) (lf 70922862534689)) (lf 16174882985) (lf 3187075)) (node (node (lf 122608365592719) (lf 130854501072947) (lf 122608365592719) (lf 122608365592719)) (node (lf 1695939) (lf 12617908352) (lf 1695939) (lf 1695939)) (lf 8389599349) (lf 1026927929504596020)) (node (node (lf 828759099802173576) (lf 1062934183581794312) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 16711868569) (lf 990900775847329862) (lf 16711868569) (lf 16711868569)) (lf 1148555360443678942) (lf 1008893187614048286))) (node (node (node (lf 7379454313395251101828) (lf 103366106611720) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8120639529) (lf 129754989707278) (lf 8120639529) (lf 8120639529)) (lf 15101304993) (lf 3162439)) (node (node (lf 1319065) (lf 990890335050367008) (lf 1319065) (lf 1319065)) (node (lf 565315) (lf 1071986464021921818) (lf 565315) (lf 565315)) (lf 1925347) (lf 125357412974692)) (node (node (lf 88521357598865) (lf 1071964470836232243) (lf 88521357598865) (lf 88521357598865)) (node (lf 1071978770998018190) (lf 15839133776) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16443416757) (lf 1026927930309902400)) (node (node (lf 105015240155279) (lf 990888684172312584) (lf 105015240155279) (lf 105015240155279)) (node (lf 1117015867118911640) (lf 130857722298448) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3162371) (lf 1008922874427998292))) (node (node (node (lf 88520417992841) (lf 693632411363393550) (lf 88520417992841) (lf 88520417992841)) (node (lf 12685107355) (lf 8191345238716696985614) (lf 12685107355) (lf 12685107355)) (lf 15906676933) (lf 3424599)) (node (node (lf 119859250970779) (lf 108863463284806) (lf 119859250970779) (lf 119859250970779)) (node (lf 8412670170696942895236) (lf 129754989854752) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1648386740300103726) (lf 878307491057238046)) (node (node (lf 1368227) (lf 122057803939920) (lf 1368227) (lf 1368227)) (node (lf 14295916741) (lf 1071964476071067716) (lf 14295916741) (lf 14295916741)) (lf 8389615675) (lf 1117009268907638868)) (node (node (lf 132503030849681) (lf 882780302345797640) (lf 132503030849681) (lf 132503030849681)) (lf 16846119067) (lf 3293455) (lf 8265096200508301541416)))) (node (node (node (node (lf 1613957) (lf 9298185950421209350228) (lf 1613957) (lf 1613957)) (node (lf 1482805) (lf 846761401870663694) (lf 1482805) (lf 1482805)) (lf 69825364418591) (lf 3522857)) (node (node (lf 116558434287748) (lf 96767358427162) (lf 116558434287748) (lf 116558434287748)) (node (lf 4228243487) (lf 96767359057946) (lf 4228243487) (lf 4228243487)) (lf 15504023721) (lf 3309935)) (node (node (lf 105014166282395) (lf 108864268189747) (lf 105014166282395) (lf 105014166282395)) (node (lf 13490512009) (lf 990879887542419488) (lf 13490512009) (lf 13490512009)) (lf 2023669) (lf 1144021519011135528)) (node (node (lf 15503581351) (lf 792711608869699592) (lf 15503581351) (lf 15503581351)) (node (lf 14967038103) (lf 1062958376864497732) (lf 14967038103) (lf 14967038103)) (lf 1139548161054703836) (lf 1135033563021803622))) (node (node (node (lf 1122313) (lf 135804450734131) (lf 1122313) (lf 1122313)) (node (lf 1564839) (lf 891809492772634638) (lf 1564839) (lf 1564839)) (lf 70925010329693) (lf 3522875)) (node (node (lf 1261025489527685128) (lf 103364830847008) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 106115691421873) (lf 8117459189826991996954) (lf 106115691421873) (lf 106115691421873)) (lf 1080990369708572840) (lf 3309953)) (node (node (lf 8191210140627843104910) (lf 16577429632) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1925315) (lf 999906881227702340) (lf 1925315) (lf 1925315)) (lf 8389566565) (lf 1144021519816441908)) (node (node (lf 15704998050) (lf 846764700002942984) (lf 15704998050) (lf 15704998050)) (node (lf 16711852233) (lf 8191345269503022563398) (lf 16711852233) (lf 16711852233)) (lf 9408965512754617893054) (lf 1144001176435408926))) (node (node (node (lf 1171471) (lf 1112497968739041288) (lf 1171471) (lf 1171471)) (node (lf 12416622745) (lf 8117450176030667472910) (lf 12416622745) (lf 12416622745)) (lf 7181492323) (lf 3260747)) (node (node (lf 101715631349897) (lf 129753110470688) (lf 101715631349897) (lf 101715631349897)) (node (lf 1728707) (lf 891809493980594208) (lf 1728707) (lf 1728707)) (lf 139104396091621) (lf 138551552508028)) (node (node (lf 123705863954577) (lf 108857020432435) (lf 123705863954577) (lf 123705863954577)) (node (lf 22549364817) (lf 129757137469532) (lf 22549364817) (lf 22549364817)) (lf 974935) (lf 1135014321366990912)) (node (node (lf 16040452263) (lf 96766151098376) (lf 16040452263) (lf 16040452263)) (node (lf 6241869851) (lf 1071986468451106908) (lf 6241869851) (lf 6241869851)) (lf 3416479) (lf 1026943870007279712))) (node (node (node (lf 87970662170760) (lf 96766553120782) (lf 87970662170760) (lf 87970662170760)) (node (lf 16845856923) (lf 792721505682456602) (lf 16845856923) (lf 16845856923)) (lf 1892455) (lf 3195229)) (node (node (lf 761883) (lf 16577331280) (lf 761883) (lf 761883)) (node (lf 12027664485213765386246) (lf 882793493264105504) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 140203907735727) (lf 1026927928028200990)) (node (node (lf 827427) (lf 130849266335795) (lf 827427) (lf 827427)) (node (lf 14832804037) (lf 999907981544636486) (lf 14832804037) (lf 14832804037)) (lf 16980599019) (lf 131955758227542)) (node (node (lf 132504104607889) (lf 1062958372837965832) (lf 132504104607889) (lf 132504104607889)) (lf 6510321749) (lf 3522835) (lf 1080987067548958766))))) (node (node (node (node (node (lf 1335429) (lf 9371846814931498893376) (lf 1335429) (lf 1335429)) (node (lf 8855301943827497287824) (lf 74775381278728) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 139103322218701) (lf 3162395)) (node (node (lf 1204243) (lf 1112496869630050318) (lf 1204243) (lf 1204243)) (node (lf 139101174472885) (lf 8117288053041151606810) (lf 139101174472885) (lf 139101174472885)) (lf 16040911075) (lf 3514795)) (node (node (lf 52229017165851) (lf 122057602613299) (lf 52229017165851) (lf 52229017165851)) (node (lf 8486466154191170060422) (lf 891800692518862880) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8855513644349823500462) (lf 878300894658461736)) (node (node (lf 1315106070263562274) (lf 129757137494108) (lf 1315106070263562274) (lf 1315106070263562274)) (node (lf 2007253) (lf 15839232080) (lf 2007253) (lf 2007253)) (lf 17114816699) (lf 1035951072684589152))) (node (node (node (lf 2617368583) (lf 1080990369439334496) (lf 2617368583) (lf 2617368583)) (node (lf 1098981675520925874) (lf 693632416530776078) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 140202833862871) (lf 3506485)) (node (node (lf 1237015) (lf 135800021450778) (lf 1237015) (lf 1237015)) (node (lf 12819325103) (lf 129754989805594) (lf 12819325103) (lf 12819325103)) (lf 16712081637) (lf 3375481)) (node (node (lf 122606352326799) (lf 120958896988252) (lf 122606352326799) (lf 122606352326799)) (node (lf 1646729) (lf 107764757430340) (lf 1646729) (lf 1646729)) (lf 2023651) (lf 131954482987054)) (node (node (lf 3825541129) (lf 792718205939564552) (lf 3825541129) (lf 3825541129)) (node (lf 14430150857) (lf 1062970471492583492) (lf 14430150857) (lf 14430150857)) (lf 2089087) (lf 1135043458626453624))) (node (node (node (lf 1188989886728962057) (lf 1112473779482869768) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1515577) (lf 1071953477867782158) (lf 1515577) (lf 1515577)) (lf 70925010313297) (lf 3522881)) (node (node (lf 10805780631) (lf 891800691847618592) (lf 10805780631) (lf 10805780631)) (node (lf 106115557105825) (lf 1071941381092147226) (lf 106115557105825) (lf 106115557105825)) (lf 8255299691) (lf 107214464483380)) (node (node (lf 4362346527) (lf 990899678147739716) (lf 4362346527) (lf 4362346527)) (node (lf 15906611405) (lf 990900781484572742) (lf 15906611405) (lf 15906611405)) (lf 16712114389) (lf 1135014320964337722)) (node (node (lf 1360147564766552102) (lf 1062937482116726792) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 16711950489) (lf 129755660681286) (lf 16711950489) (lf 16711950489)) (lf 70927023808577) (lf 1008908580776837178))) (node (node (node (lf 96217938927759) (lf 990890333439754248) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416524441) (lf 8117459183229922230286) (lf 12416524441) (lf 12416524441)) (lf 6778806341) (lf 3260753)) (node (node (lf 2080595987) (lf 12617932976) (lf 2080595987) (lf 2080595987)) (node (lf 1459221259681833026) (lf 1071953479075741728) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 1135039063399416012) (lf 878307490654584856)) (node (node (lf 123708011454609) (lf 135805525344326) (lf 123708011454609) (lf 123708011454609)) (node (lf 14698602707) (lf 130857722839150) (lf 14698602707) (lf 14698602707)) (lf 2039929) (lf 131954818703432)) (node (node (lf 131404458745999) (lf 999902480496836616) (lf 131404458745999) (lf 131404458745999)) (lf 14832853203) (lf 3211529) (lf 131956697333860)))) (node (node (node (node (lf 1597575) (lf 1144046259633373248) (lf 1597575) (lf 1597575)) (node (lf 483379) (lf 990866693402886152) (lf 483379) (lf 483379)) (lf 1135030266232520908) (lf 3490077)) (node (node (lf 1728659) (lf 990890333842407438) (lf 1728659) (lf 1728659)) (node (lf 138551351550132) (lf 882802294323183642) (lf 138551351550132) (lf 138551351550132)) (lf 16040911015) (lf 3408231)) (node (node (lf 52228882915343) (lf 130853695766579) (lf 52228882915343) (lf 52228882915343)) (node (lf 40136939708425) (lf 999887084515360800) (lf 40136939708425) (lf 40136939708425)) (lf 16175194349) (lf 963877533915988008)) (node (node (lf 6912598055) (lf 135804451029084) (lf 6912598055) (lf 6912598055)) (node (lf 1761367) (lf 1071977670210601052) (lf 1761367) (lf 1761367)) (lf 139105067180253) (lf 1144037463741677664))) (node (node (node (lf 11208302727) (lf 1135043461646352504) (lf 11208302727) (lf 11208302727)) (node (lf 93696104730989123072213014) (lf 720654011073822734) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 8265145767599913156766) (lf 3473719)) (node (node (lf 5838659603) (lf 129754385825818) (lf 5838659603) (lf 5838659603)) (node (lf 17114325167) (lf 882790194729222170) (lf 17114325167) (lf 17114325167)) (lf 15369576617) (lf 3473785)) (node (node (lf 122606218076303) (lf 135804585738334) (lf 122606218076303) (lf 122606218076303)) (node (lf 1679555) (lf 122058408591454) (lf 1679555) (lf 1679555)) (lf 1859795) (lf 878307492533633076)) (node (node (lf 12416589993) (lf 693629114774667272) (lf 12416589993) (lf 12416589993)) (node (lf 16711950551) (lf 999906878006476868) (lf 16711950551) (lf 16711950551)) (lf 140204578824415) (lf 900806796556959774))) (node (node (node (lf 110512261177481) (lf 96766150467592) (lf 110512261177481) (lf 110512261177481)) (node (lf 4362543129) (lf 103363623125006) (lf 4362543129) (lf 4362543129)) (lf 15101321437) (lf 3227973)) (node (node (lf 10805780631) (lf 98417028759584) (lf 10805780631) (lf 10805780631)) (node (lf 869299194305052832) (lf 8781641055673546145818) (lf 869299194305052832) (lf 869299194305052832)) (lf 1941739) (lf 116561319952468)) (node (node (lf 6509830169) (lf 129755526881348) (lf 6509830169) (lf 6509830169)) (node (lf 16040845519) (lf 108863463358534) (lf 16040845519) (lf 16040845519)) (lf 16980549813) (lf 954870336271843392)) (node (node (lf 11879702671) (lf 882802293115224072) (lf 11879702671) (lf 11879702671)) (node (lf 1117015867253227672) (lf 120954869743696) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 70926889394241) (lf 131954818285640))) (node (node (node (lf 927837190414786694) (lf 1071931485487259656) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12819341499) (lf 999877188910710798) (lf 12819341499) (lf 12819341499)) (lf 15369789637) (lf 3490133)) (node (node (lf 120409073901723) (lf 107763951657028) (lf 120409073901723) (lf 120409073901723)) (node (lf 8412670172896167502018) (lf 103364831084576) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 61030076833839) (lf 1135014318682636312)) (node (node (lf 1008911880453079184) (lf 120952453726259) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 64327672045637) (lf 990899682778251332) (lf 64327672045637) (lf 64327672045637)) (lf 2056315) (lf 1008922877850550356)) (node (node (lf 132503030849705) (lf 7305793433487435923464) (lf 132503030849705) (lf 132503030849705)) (lf 16846151899) (lf 3211535) (lf 1144046256949018648)))) (node (node (node (node (lf 873787397950718084) (lf 1144046260170244168) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1532083) (lf 129751499931656) (lf 1532083) (lf 1532083)) (lf 69825498701911) (lf 3309861)) (node (node (lf 12147957893) (lf 720660606197432346) (lf 12147957893) (lf 12147957893)) (node (lf 4228341807) (lf 999895884635029530) (lf 4228341807) (lf 4228341807)) (lf 16175128805) (lf 3539303)) (node (node (lf 86441664369572614550765582) (lf 12013928576) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 13490512069) (lf 8191345248612301635616) (lf 13490512069) (lf 13490512069)) (lf 132507124990128) (lf 131954482937896)) (node (node (lf 11745419427) (lf 130850474541107) (lf 11745419427) (lf 11745419427)) (node (lf 14967038163) (lf 15839232128) (lf 14967038163) (lf 14967038163)) (lf 139104664527037) (lf 1144039662764933220))) (node (node (node (lf 13355835527) (lf 135799215906830) (lf 13355835527) (lf 13355835527)) (node (lf 2023609) (lf 720654014295048206) (lf 2023609) (lf 2023609)) (lf 9371950412022486253726) (lf 3391803)) (node (node (lf 14429708439) (lf 98418103156768) (lf 14429708439) (lf 14429708439)) (node (lf 1441187619047669792) (lf 8781532969282489057306) (lf 1441187619047669792) (lf 1441187619047669792)) (lf 16711753897) (lf 3219847)) (node (node (lf 7010483411371519295630) (lf 12617515059) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1794255) (lf 891820490170613828) (lf 1794255) (lf 1794255)) (lf 8121131109) (lf 131954483036212)) (node (node (lf 12483674274) (lf 8781343808202534502408) (lf 12483674274) (lf 12483674274)) (node (lf 15101239497) (lf 999907975236288582) (lf 15101239497) (lf 15101239497)) (lf 1148555360443678910) (lf 1026907586123563038))) (node (node (node (lf 7379454317793297612932) (lf 135802303610888) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8120639513) (lf 1071960074937548814) (lf 8120639513) (lf 8120639513)) (lf 123709958095008) (lf 3227975)) (node (node (lf 12416393353) (lf 1112510064977739808) (lf 12416393353) (lf 12416393353)) (node (lf 581699) (lf 129752707891226) (lf 581699) (lf 581699)) (lf 2056427) (lf 126456924602470)) (node (node (lf 106113677910169) (lf 1112519962998456388) (lf 106113677910169) (lf 106113677910169)) (node (lf 184724396580936) (lf 130853695766608) (lf 184724396580936) (lf 184724396580936)) (lf 991351) (lf 1035935129564659776)) (node (node (lf 131404458762415) (lf 999895883427069960) (lf 131404458762415) (lf 131404458762415)) (node (lf 6376104027) (lf 130850474541136) (lf 6376104027) (lf 6376104027)) (lf 3195139) (lf 1135023663994601556))) (node (node (node (lf 97316511015049) (lf 720654009127665678) (lf 97316511015049) (lf 97316511015049)) (node (lf 16845873339) (lf 1062970467868704782) (lf 16845873339) (lf 16845873339)) (lf 16443547845) (lf 3473751)) (node (node (lf 119859250946194) (lf 135802975027270) (lf 119859250946194) (lf 119859250946194)) (node (lf 8412670172895966150788) (lf 1071960076145508384) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1648386740300070958) (lf 954870333990141982)) (node (node (lf 1859747) (lf 135804584968272) (lf 1859747) (lf 1859747)) (node (lf 1745107) (lf 107764757037124) (lf 1745107) (lf 1745107)) (lf 8523833451) (lf 1135023667417153620)) (node (node (lf 106114751733905) (lf 891787498379329544) (lf 106114751733905) (lf 106114751733905)) (lf 9224371956933029675162) (lf 3326223) (lf 9298113868637915480104)))) (node (node (node (node (lf 1105927) (lf 1080987070233313366) (lf 1105927) (lf 1105927)) (node (lf 1387172460663054386) (lf 7231817309306648477710) (lf 1387172460663054386) (lf 1387172460663054386)) (lf 12913288357932669026390) (lf 3440943)) (node (node (lf 116560313385106) (lf 98418103107610) (lf 116560313385106) (lf 116560313385106)) (node (lf 12953575611) (lf 882808891392950298) (lf 12953575611) (lf 12953575611)) (lf 16712081639) (lf 3482023)) (node (node (lf 122606352326811) (lf 12617121843) (lf 122606352326811) (lf 122606352326811)) (node (lf 13490512009) (lf 1062971568588308512) (lf 13490512009) (lf 13490512009)) (lf 2056437) (lf 878300895061114926)) (node (node (lf 15503515783) (lf 639585919246123016) (lf 15503515783) (lf 15503515783)) (node (lf 14430036119) (lf 891820486949388356) (lf 14430036119) (lf 14430036119)) (lf 1139548161054703804) (lf 1144040762276560998))) (node (node (node (lf 40134926082057) (lf 135805658841139) (lf 40134926082057) (lf 40134926082057)) (node (lf 1564823) (lf 96766553358350) (lf 1564823) (lf 1564823)) (lf 53332690051105) (lf 3350935)) (node (node (lf 1261038684137005078) (lf 103366106808352) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 106115691421857) (lf 1062958374045925402) (lf 106115691421857) (lf 106115691421857)) (lf 1117019166727536808) (lf 107212585435160)) (node (node (lf 8191210140627843072142) (lf 1112497972765573188) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1925339) (lf 129755526856772) (lf 1925339) (lf 1925339)) (lf 8389566517) (lf 878307492936286266)) (node (node (lf 128655344124066) (lf 7231844327605877866504) (lf 128655344124066) (lf 128655344124066)) (node (lf 14295834777) (lf 1062970471626801222) (lf 14295834777) (lf 14295834777)) (lf 70927023841401) (lf 810740301567524904))) (node (node (node (lf 148436083138566) (lf 74772159815688) (lf 148436083138566) (lf 148436083138566)) (node (lf 16711622837) (lf 8191237152325639897102) (lf 16711622837) (lf 16711622837)) (lf 15504023779) (lf 3342667)) (node (node (lf 10805780617) (lf 135805525032992) (lf 10805780617) (lf 10805780617)) (node (lf 1859779) (lf 96767761317920) (lf 1859779) (lf 1859779)) (lf 139104127590605) (lf 139651064135806)) (node (node (lf 123708011454623) (lf 108863664291910) (lf 123708011454623) (lf 123708011454623)) (node (lf 184724396580936) (lf 1071977669405294684) (lf 184724396580936) (lf 184724396580936)) (lf 2040055) (lf 1144021520621748288)) (node (node (lf 12819226767) (lf 882808890184990728) (lf 12819226767) (lf 12819226767)) (node (lf 6376087635) (lf 129757137076316) (lf 6376087635) (lf 6376087635)) (lf 3514795) (lf 131956428898400))) (node (node (node (lf 96766755192968) (lf 135801498353678) (lf 96766755192968) (lf 96766755192968)) (node (lf 9224227824150620029082) (lf 846764701210902554) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 13208400242012121219142) (lf 3162463)) (node (node (lf 761889) (lf 120958090969139) (lf 761889) (lf 761889)) (node (lf 12027736542807803314182) (lf 8117450185926272122912) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 140203773485287) (lf 131954482855966)) (node (node (lf 434217) (lf 135805658841168) (lf 434217) (lf 434217)) (node (lf 16443482325) (lf 129755661172806) (lf 16443482325) (lf 16443482325)) (lf 16980599003) (lf 1117010368419266646)) (node (node (lf 864788446912512144) (lf 891787501600555016) (lf 864788446912512144) (lf 864788446912512144)) (lf 8389402717) (lf 3375385) (lf 7379562419573154644020))))))
set_option maxRecDepth 524288 in
private def p23865 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32a2324c351198118fe1a58c708bf719242fd463d8c9218f230ec6490c3917f635685fc8bb718fc2ed45f78c7e17da317c6b70c5d000635b80008cf31a1c33c466f8d0e19ba307c6870c1d197635c86a08baf1ae42eb465b8d721a2a31bc6b90c6d022635d80888cb31a0c35e45d98d4a176232bc6a50cad18b635a862c8bab1ad42ea46318d6a19fa28dc6a30a350cae32e832a8c5f196c195462d8cb20caa117c631045d18ae317822e8bfb18b411745f98c5608ba044c5f9011117ee2fe80888baf17ec04440018bae00022edc5db000117662ec80008bab17540004d0980360bca60fc561183d0c2616d830886030b6c18045b58ac216d22dec5610b7916de2b085b686d30b741b442f185b20bc22ddc5610b752f9e2b18be6892b158c24a430785b60c1a181c2db0605118e16f846285df0b6417742f785b20bda17ac2d905e90bce16c82f2874715941d141e586a60792410c5571041341e03c869b806e0d3460246998d321a0634d86809a0b19342f34d0388aa306a680c34b0681333e1f48cce98af0b6c18a8c5699b301ec18e8cd899ff0d246244cfd80f2115460e80d507020b240b58c67006a074c0378cfb865a0cdc2054cf983a6091234ec6830d3933de23784770a6133d616c837d05ed13d62d484f498db0d441f2845118d933ce16c832118ad337e0688cde99e30b246714cef80f633b61938cd899d716040de4ce98176040c0b54ce3805a338a673c2c103ae081a672c07b19b1338e017824499bf337c04e4ce1845e18b4356861f038d337e00580508bd718fc2f54cdd85b2315a66dc31106b5336606f805b8362016602c800300b5335e26981d10371079601a81e500dd335612c8cd384c6026a668c12b0489333e1f38530999b0c9c0294ccb83660912319c22f0c9218ca651c4d519453326122803503b601ca663c4c30982117c24a4cc187e204bc6604aa3998e03ec07f8aa2998f2bc407e8a7e998b0b741a04beb842e2faa661c7530ebe17143ad4cc181e6002c0364cbf823632322c2c5850b7132f60ef8244997700ac00c805084ff085c154827e9973078c5f44cb7842e09fa65ac4d70a61325622883e519291a4635686909967134c0dd46a18d42146a658c08d0145329e0f184d3194d18563438614995f0b641928c56995b04bc64446758d5a19d2655c4d709aa14c2654c1e3192d317e1f28c5e994f06fc0068072994b0fc407a4ca382ee06fa650c5b30865306e1a18c1a993f0d0464ec2df0a6132461f28c90993709841654c99801a01ba33ec6b70cf9325e2698508992b0e042054c93802a0d02648c4d30681323e1f28432991b02342d14c8b805601d40364c89811a321e1f880f2990b15942b08436990715942b0842c990304d4157807285db0c842b683d505da12e263fc27501e9182e34d860a98fb00c418c830498f7035463cc385013931de06a8c75870a023400e809c98e7086c10c801698e3123418b830498df023408d80f298db049c2174c6b98d206b41224c698366035c02b4c57803a0d0c62b4c11868e3042633c121024a09125f1c18d17c510d6224835e886310d419b843098cb0ce419f842e986315841558c308b7315842dc45ed808617b435a85e498c703f45704c61846a08c40a04c5f88a2103a32fc65f0655317632686628bd31a942f44c5b89660f4a54ac0ff152909b610780e904d93166107826c8c9b1adc3264c5786fa0bc262ac67f0d6a1982629c55b17c5314606c80528c6b1aec31a49a581fa2692312c43708ad17762ee8625043d313e2368530989b02c41b08392986f30dc10f46018c02087a625c0df00a531261cd842e988f0dcc2984c4585460b42621c0d5013531061578506987f098415281f9059530e62ab853917e215a4338cc390ce1087e106821e987b15842bd85b48cdb1ae43364c3b8d3e0302314c22f0ad218a461cc6bb0d4d186e12a85570c351aae35686aa8d5f152c2d0469f8bbe1ac230dc1a90ad2186c34f86ae986f30cc3544647856204da09ec381014504e609c823f027917862f08646986b0a941684645856e191406146038d5a180a349c69f0d25180605f860118671ae43124c318b0e16e22f1c5e30c5208ba346c6bb0d1930be05f8bfb845e2fec2ff4c2d817e0adc322c6030d5a1912296c52d048930ae4d780fd1401181619380df00ad177e2ef86049853085c2b085870a61089e10a8226984f036402b4c25852e15d41354c2385f627ba610c6bb0ce1307e2bd85b6983b11542d2c0d502e5168e1f580f285a7169428f85a2859f0b4c11882ce905f202c41785c31061306e1c5840a9833047c60bc08d01e530561cd83028c9f1a9432743958aba0e520e4c1c9045e187c356862c860b0b6c182426780da01bc02a8053016e0ab41338bec982707442834c11899e0d02607c4c9068119460bb85308c2f19443418616981b0fb42984c0b84e204740784c0987e20d02603c023008930160e7806e980700340038c01836201525ffc26305a12ff61c8851b0ce61ae435046558d6a19525fdc6bb0c512fe6014806097ef0ac42bd8bee97eb1ad42f640cd819a0912303c6b50c0d2fce149826b841e09aa5f8c36107212fbe2b084290b712fb62b1819504892fae155858704fd2fa61a980728a0315842808be7833a12525f2c1af03560912410c55b0aba20825f1c4590901) (q (ReplayFast.packedGroup 6 0x68c1014dbf87de0d026dec02900bd36e61cf830287b30f6c1ec830f05fa010c0558db89b7718d41354db985ca0b9c17e82ff06de11645fe4d1f8642347a6d2c3851b49099e1a68031060a099c1814db780620b6c18e86869b6b0c6c35e44ff87ca0e6c227830909fe10b26d9c0371b630b6c18d86869b5f0dac17242ab8b0e0aac2db4dad826a307a6c7c0f91b1e10da6d5c2a901ed11e61fa83f308e311c423c85309b5304140694da786fa369618a82f09b470c6466e4da180320e2c653809d0146154c06b82269b3f113c2044d9d868e1392490c02b1241332e0d68cca9b03038c6c04cf988fa13ca65ec0771979327e1f28347089e102c207837f06e6163c6a78c9e997b073c6a24c9387ca3042491c06d124601ba5c1c2e30ea92cae1bc8d4e95df0f94227840a9543076c65e4a4f826604d41224923855a33e2490c07718090d9e04680f682570d34608409f86ce2bbc07f8b8306ce2bbc04f8a4f1242248c5958b870a2a0d1c07d8aa107d6305c096812b17ca133c0e78203037201a46494d9b806600d41224cd1825a3342336c3c501390e461b0839106e219b43394d99868a347204fc09f17060d9c07f8aee9b2f014c6c980569b2b0d1468f4d93836202026c8c0d719c5363e13d827d0b6d363628484970a19362e06d8d898196091204fc36700ba2e1c1a38aef01f62a841f5808d0b460e3407b82a90702102c227813f046a032c113809e9a030b6c6804d8788ea0bba6c2c0d91829309e00c8c269b0702346ba4d81819209126bfc03b048935f6081805e9af7043402f4d79811a35de00c8d758702036404e4d73872e0da26b8c37906d10e361a38595071a1042604c4c91811359e0108042832306e40de8191054e07a21b3c36701be359a6b7c491060d35b62c785311a9e12246b5c17708c5359e1b38d6700b62caa6b4c38f06d60f4202dc07b00b5359e19383669acb072c0dc4d63821e018a6afc09b0aaa027213fc58104fd322e15082ca83cb01d41a981e518ce322a6aec381014935461c7847d0611353e2668cf5899614c25b6c09b19ea02724f1c3eb18210d9e4f1836716da2caa68ac4cd099603725bccccf0a6213341a04b6d96da341c5bc4b6d9aa22e0c16b8d4f16da0c3c68a4d4f970e0d1423a8d4e9a9b11941734c6b85b20d141a0436798d6293c6af8b2b1a9a2de45c189e3170e248449185151a862db41b385ef0c9a03f4550808d099e2e146ae8331182e046408e8be51ac6138c26185430b41358e232847308da0ba4298836b07320da26aecb8709ca358c2734b8587ea09f407b4367970e145416d80211aba017c008800d02061a1c2678177170a043c55080f3066e0cc41b3847309c9354e0c0804498f3007463c436785b62484491868706062e141b3853100be0fd46a94d4d96562e0c5c38d3f16da133c4f18d4b17f207040dd802100be040c6b28331182e35326b2c51509ce13942c08d6388e6168269fc3451a7d357e6af8b2a9ac30704650c4c90696143c6504d5f970e0d1c49089230a2a11546238d469a0313246804c6b863631aa052c0a5000a027a6aecc691ab707046acc4cf0371355e01b834d00f21ae403781d318ce0b24070817289b7046c03942eb868a11c423c82eb199e104426d83409aa7043c5504cc187e614c2635ccc1149e0c846a98b6c840f01e463581d903ca04940908c6717ca0b241034d55868e1384662c5950b1e333c66285309aa72de416b830b1aa62e0c5958d1580f2345432582e708ca353c1968333039e32640dc4d5396563546491892119f9311e1a3847308da333c207840b0b1e311a6a7cb870a2a351a68ac0791a2a18b426281cf03720034035811b1a9b03f45504cc196f2278c1908b6d1a96008c02f810317f207045c38b2b099e06e4008800701aa027404d8387076e33041134d4b8bde17c43268d498bd234ca63dc01d18f5351e26784e48d7b0d2c35e4d45836214541014d43899e34aa694c01b1a5116f615585870b79313e2398c4e9a830cb419c84e49a7f11d41c282ee9a7b333c1a04d3b80da00cc1224d398992143c2724d379a0a0b9206ec375070614c2066c0dd019934d61cf80b89a670c3c6038d3183020b9a697c2a7196d34b61a2847909d2153417b4d1d80360e1468e4d2b868a145423a84e49a530c6401880528b13162413f4d2797ea017a692c455081d348e24683009a430bcc17883750aa211bc2984c09869e302268fc38505e1347619182f09a370e6c1804d1984ba089a68bc0df00b134561ee83d7154219245c24d1399c60142624c453189134460e682449a1f0064068836b0139343619082ee9a170f5c3174cf58aaa089a678c3d70c593306164816c99530b046784ca78686007467a4ca1891a141a069c02100bd031e06380d3048931c61a5830298d701e40ec835300e131a60108060989b0d3401b8072982b023404e4bf1891e06825f1c31b06091af624683048d7700dc31f46b9869a00dc03646b586921ad235bc353194d1ad61f28c488d5b006463542678056099a352c01918d11a8e1a78ca08d431574626468b8ab62f8a343c3491829120e2ad8482890b156c242447f8ab611fa240c55b09010b9616a82e485d30b5417442e785aa0b9a1c8c55d07211a0e2ae8bf08ad7155c2b545698aae15a21c9c55d07250bfe16b82fe85fb0b5c17e467f86a6) (ReplayFast.packedGroup 6 0xd743e68b031a2f01ec68b47cd8f9a2e8a674c333037919065d18951129a1904530835b0cc219945fa85e91d4233a44f98ea718d2062c010805f008602a414e8e5a99d33a845818ea9129e254c644c07b00320344028801f00c2070465481fe8fff0cf400b46418c8201e474c46419d321ffc21c864117463aa41af86610c623224081815f0236049c0ff8ab5175a07641f18bb1084616a45d94c89878a3acc0b447ff9746253c4a98c890ffe0d7c33285e919d202ec0218023173a38640ea81d3018d33a675981728fff2e8c3ff8c8993e6037c7548cba900b377c1ab46418c823a62084c2db1c810096012810900bd1f362268bb28e97036402c46499bda010a320c64117463aa432487cd0e96298468b89f30fff201464487ff17593226093817106a207cc03848058c922e8c05d8805175a379400f80431bba0d6a402cba30fff11045d9474b86b619843328bf50bd21d2c68b89f28e97008402f8ce9008519265d181fd00f201ec53089f300420d6c330866517ea17a402f8043020602ec0b6464197463aa44a8894d0872144c5d8835f0cc619843328bf50bd219245308c8903ea07f47508b0300f627cc0108c691be23a9402f81c3038a02a41298e870bc605e40bf8b730c820adc3a588050ffe00042a980e708f62ad413a8ca2991310e41af866117ea3ac44f9802100be040c75a8b031af604145d68c8915693ad60108061038207fc759c2c716e53ac602c8ea101be2c0a324c6491d333a8458146499766144c5d8807908aa2e9c07e8ab51d32192408d808d01e216a461887d29d5f00c41824ea99d522e8a756c6850bee017a754cea9036227ca755c1b7002203da754cea1160607e40f781fb0346253c4a98ea914c238645ce831106b619942f48eab02d204840928be49d5738645ce83110176011a754cea1160607e40fd81a303562ecc4a789531d520d7421c844102e605bc5d68129018d3aa601086610cca2fd42f4805f0082040c05d81689d4f0084752c35b1bba0112751c31119b637746034ea181fe03ec5b98ba7156a3a7e13a8def811a37ba74ec2c702e53a6e048811901e53a6655a8cad17593a5e1a686690cc21a743188423083e040c1c780730612070423e84f69d2b01cc0ae806e9d27049c1cd8073061210c40e0847d0b4e13da748c43b06b937e61988df89d1f006c17a4e8d841e0a643194e8b831a120e22c84829c1309d40dd4d7d81260fcc6be80f28b0b13241a38e090b0a0d02744c31305c93a1e0108d5289b30d1c19f84d908213a1601182fe9d07046c35c4e8181260da2116c2db062a1a1a062c2c3040102f6062822d017935be01d8d6e9aff00e46bf4e7f814a39f62a4825f044d39ee15880f89cf30f946814e778d6615a2737c3e5069210b264dc1f7193539b60c58e5b84a630ba033c0670a9e153406a80a49be30084203cdf10085019e20385950a9a1664033840b07d62e1e57a837181f62a9a1b0c36106e1019e2cc854d0b2a153c05283330662036403e8af501f639b45538007182e019c0dc44078a9e153405284070b2a15342a585991cde2dcc1e285990b2a036421c83b11cb62e1a73ac0371ce9396e05d89e906260d6433285e91cb6007c010802314aa2dfc73ac34d060539ce05883909a470d2c6914e7184c60b32737c3c505dd39b607d8cb1154d39ae2b4865b0d5139a618a82ee9ccf0c4c1ac4e65821e034a3eec7cd0faa0b8c3ee4e63880a15342ce4e6188520ac42dd4e5f8aae095c05485fc9cbb00846f68044827b085410d813c9cb70c4c02145ed804217b403046678c16199a72cc66306b536ee2ba82991b761a9a72bc46d199d39562b2855f079d394e10c8177199d019601080649ca30dfc6674e4f98ba0d6a726c5630ac2140a725c0210089392600381bc9c8f00e41824e4599c6015a721c103071e1092720c0370d0d104e01482fe881b103419884129c7f0ccc0df4e3d8b52108a71dc2c704090bf601482fc84cf006c18c82669c73133c0de4435861a10d271bc0d71c6b088404d4e3386660cc4718c27501ee38be00881bc9c5b008c17e4e2b98ba0b92714c08d09d709d407b44e389c60ccc2754e27807e186a712c01718e6065c122414b8152052c061457d8afa15fc1a04e23803a365618a8d949c430c7c01886bc9c3f0c341ac4e1d85b20d0c1a04e1b8a7615a22bcc57918b132de14f8cb69c3300dc1a6806e9c2f0abc27e8c1e9c2b153c2c08cb70462089a709c4f90b7538461ab8c55083d383e1ad8de100c1383626484e69c1715ec2dc4dc7821e0f8c6e3805e9c130f941a783409c0f14441a985069c0b10ec1ab4e03888e0d5a700c36919e937fe1b48d4e9bfb319421682b10b6d0f6601183d707b136ae6d58c169bf7008c2f386630086053c1ac417180f2049c0b842078a26081a6fcc33f09c937de1f5840a9beb0cfc2054df386e60dfc6a74df19bba0d626f7c3eb01ed37b669385e49bd7157c25d4cf589d613942be8cf49bd311d46534de788ea34e26f2c351024e01b26f1cd270cc137862fb866a9bbf18b43304ddd8bd619aa6edc0010bae17e26ecc6570cc9375e33283569bab357c2984dd38922091230bc61705cd37465fa8dbc9b9f002c02b4dcd87e204fa6e5c3770a61372626485089b8f17dc32f4069866e01a460b4dc5878a306a6e1c0db0139333606c8ccc9b83))) (q (ReplayFast.packedGroup 6 0x17642f9832b0042131442980191ac607040dc80111ae933363568925068e3254620c0fb117926461a482db192525f61f5840e92bb0a840f44955899e166c274491f868e166c463c4cf09cd217e13a8e2f01e120d662a84228d5b1ab441a82d500ba084c10880d910be257401485d90be203fc02f891f119a23e408182c700f605a242fc0d901fa229400c820b00620c7408c8d968d5b20d407f80d9132203f435688c7064e016c47946ad80620c7461380d90032014c02e820b1b2601ec44e811980620c7461380d9003202346af809b0d4a089c60586ad073e046405c46ad80621a943568bed0aca0c1a41ac85f01fe20d242fc0fd05aa084c108802112fa176445285f1011a017c4aa891e906b310407e885f108621244c8885b10a60b6c41a8c4b811a302c1638e2904ea0cfc75e81bd051206ec08c800d000e08847124c4191f225f44274c19887a38f24cbc10310dd265600c8ccc81b7036c71a468785b61a1a4c8c2d504260844014830d0baa192c4c6c66105ca0ff41ac497d85aa084c10880210baa192c3308e8912d30ff473349558206377a49ac0191b09243e0e88e0891c300640688c149167310428146078c0e25f2437c08d1bbd20fe0d882008c0f34244c6890f0c0e198449a88b3107e03ec470483f907e082c22a886f12aa0b64653838b19ba33ec175899490df0d6c1898cef10dd24d604683eb126a238460c899108aa306c4aa8c4b1cce35dc4374935926a11344cb493586b20c2c66e89551cce35e443746079a1226345fa860712aa337449a88b307d6305c0818dbd062a25a249acd09131a181c4aa838b06862fd449a886f004236a469388e1021e26446d1c3e508a2102a49ac60712aa34244c682130422368c4b482d700521752303c6071a1226344878213041e084416a85d5004221bc6bc88b301f6238449a807b01a20b1c74e816908a2040c4c883e301d534264ca84cf126a20fc10580fd1a1222cc6cfce33011a360e714827509ce13945c283f3037a152c3284d57863a309a6a9c44706b9342628a890e989711044cb4c0185aa084c108802106260d6c2ed866a972f0c646844b9587d211c25c8c3111d092e261f28d9e97030fac2084b7784de07340db4b35899e2be613781ba955700646254a599b02015a4f6c0d91cb524f600d8325180115fe59a893d15f215fc67789ec927b24f407f8b90927b15fc4f680190afe27b407d8d8315551aae3558638927300540dc493786920d022bfcec516ee15fc1898b888aff2e242bf8b9690270d1c205457f9daa2e047628b7706b6198c32682e708ca3a243308bf51aa62be416a857f102611542298b91172a03f449b8d0b155629642628c6f066213a2409c36b081a2e441fe84010636204a2bfcec516ee0d6c331864d1d120dac6a98af901aa02942a7857f08aa24e22bfcb910b4203f42bf858106ce2aaa49ccec516ee0d6c331864d1d120dac6a98af91daa2e043308bf5127a24e467d8c9f172a24dc52c8d5716693b5e04a80169dab3b145bb8ed386b63526331864d1a921992766cbe5041136762678d9c9aa73b145bb809f0626354c173864b0c9e03fc07d8bf50cca2e445558ec307d6305c5ca8103025e034c52c4d539d8a2ddc04f831306b63b145bb809f06263b3433285e91aa53b461cd831b1a453b3e01b8db49d9b00840118a5917020b6c1a680ff01f62e4455583eb18222e5a765c0211af5327616e8c9c9b5b153c68c44ff85b60d341f2844f07360d04632842d081213fc6d64dd78c9e375a764c35b013d3b1e01b822c9b8307046e04c1389a6144c6094ec5972e343623a83851a1939b61f88c189a1b0d146864da787d6340a49dc01b06320bc22c4c3431b4d03be0dd807301de162249bc02100be0444030829d126e24ec33285e9008a39b40214ec388860d62760c30f05f939ae086843f07ae39aa75fc39b0799142e0ab8e708a0b142c19c85049d7b02340784ebb873a10ba75cc5bb18620a941454141816e050275bc0ab017d3ad629f821e9d670964758c54f044d3ab62ba8c589d530abc2dd4a79944e03f453c4ea588223a86232836b05d13a6615182cc9d2f166c2734c518da6005a34cc01918a113de27b8699083d39ae75684208d0b17dc3424e5b8032373c6ba4e4181be014c25a805081c7038c59f44eb87d613aa6f6c5990a6131fe1f58c7e9bbf09d40784d8f9cd611aa648c037002d322616d8c90976311241ae47cd867a1432320c4d30a19038e3e686411746038c5ce831113e601dc6768e9881c71f34320830b1d52253c4a9834d006e0c0c1cf8bb100ee0164071892297632e8c16d864106161f3401b8687175a0d34182847d1912144c5d88bb30b520d74624c0370cd23a5c34e832909e51f363208ba314c21f344f985131912312268dc3491a3533e61cd8e6e98930c445ce8c4906b932263208ba313e62ecc1888b9d05b60c2c4a789530872111c2268441174e2c0c5d683e50d0e0d241cd803b060210bc24f8129018e0f4a624cbb31762008418586690cc21a745fa805f00c207046448b03189236c45d6810f0b522ad467c8e0916e533e619c84c519f20c12624c103001a06e419c833f182e2ad40878c491759322608182db1af604145d68ab50d0e0d241cd83f10016363a3e6ca611d52253c4a987cd0cc22fd46448e988f9b19041858ba31d52) (q (ReplayFast.packedGroup 6 0x7fa324c0210c91312e714833b18953bde06383d30ada35fa77ac00701453bce22a840c9de310e41ac4eef858e3072776c215042e0a22775c35b1bc2018a71ac0d5070238d476a4ee987ae279a773ce6d14a53b961b58c149dc7047c13a8ca4911b35fc34340f9911a03e2715ce2b06b505be081816e9dc3130c260845f08f53b7e08181c100c9304e1a5848d18253b666ab8964996b06fc6518cb4907320e45aa4ed588aa0e042064cd181aa1154206816d121b199c052462d99a231321f0c4c707c218b241cc90d06262764486830b005620e476a4aa18a9611ea486ced91dbe2764485890d06b6198c332864d0bd20b94173836b1a662d2c01b834d166206040238be3063602ec2488303073e02941108aa09dbf2b9407f8b5d01f62cc476ece9f15312a866338aa09db709641224ed99c6e3b5657280fb01fe2a646bc8b5c9d8b15b41e94eb986a2049c0394eb38aca15842184269844209a274ecccb019a01625f1c34d17c53a5e2b682449cb7046c2d14e518abe0f4a71bc0751ae938d675880a49c3709dc2984bfd86de0db45fe4e15854a16ea1f6c37707d9381e303853086bf0d7c2238b2487db023c1f6468f806e0e6c184465d8cba1a3c3454deb8d1a1a9c2b4464186a615842b181e30c81377e10d82150141374e2248b5a9b530064064808b013936966658d9281af035c6cbc221014929661938a589b270c9c6134d858cca03ba05cc0c9011602e2076c0b501d9360e18f86a51ba60c12550caa11899355e1a68d5683cf079c09a8be897e305d45f84d758056265231bc3811ae917e631b85f89afb09d414540ed855203b409d4d759ae6102c2cc8cce9ae7103c728840c830f13240c3428f858e0a3a6b5c331067e139a491c079006e1ae409089229aaf158c2b28037061134ee08d80f489b30d1c27184d909d134be03c81d5024a01aa509c43b088e284a693c2c9035e082265dc0d1197534862cd84e29a3f272c22389c4873b10a421583ce826700cc099839d0116032c05c4d09868e22d62cd88b510792c8621d8447164132062b1830896f30d1c5bc432b865a0caa5edc83b1d85249626781cf0375234e26781cf1c11227610a8217051921f610d821701ed082e221844d17b503be186835a81d703bc075887d0416234a446c3f5198121be015883980ea2aaa105c88d10de03bc1058839113a115462348b5867e103a44ec0ef111a2554492488d91a622342cd834701de22d464080fb113932061c08b80988306f469781b8965704bc64648e588860d72437c86f11a703bc472486f91a621ba483cdd705c921be437890692ab046c42fc4cf10bd21be077886f124b227407e88fe90df046c4374907911a234e1a38954919b0cc4454c33f09d12236454888c917b0c2c34348a981de20da446c0ef11fd2206226835c906f03fc45a40ef81d603bc41b888090eb2cac20848378a2a03bc07588370416133c41e888d01fa21d4452ce331a3d22861a8812700e1225e196833909d121de6338d3a9093159405b82449087158c6f54187891a241a077c4cf039e06e400681bb0a2a03bc035806f04060814151832d035e32042738581196e046c16640ef899e073c0dc800d0a2a01e40c380ef002a22f407f89251882304403488a0830f133c0dd88771c1222a423288430402068c0c388cd01f62292421c283112e139a0c3c1870626212407d88429153139444bc3471152225c07e88d2915303fc07d88a8830f08441068186999b17542f24cbd893a080230bc3470b36317a0c3c617030d21de0758cbd1102145443b4921861a247243bc91f10ee03ac65e888090ef2484666851501d6342443b4c5d85ce317470248778362214c07f88769a3f02342678d829a1301dc6404ccd8a2a03ac44680771242320626781cf09ce06ec1418204924303ac1968c8112422202640c0eb06620cb4490888d01fa38a443a40ef866e03ba600c3211a4125be61e8eb892c714dc2b44915803238da483c1d91c0d022610980888bf7084c2fd45d78426175a285c2a30a1523ce00e8d1e912b0a1470a4865849a386a2bcc29b0af10fb61f68d72909f00746d246ad86a23202333c2871d65181e26a8d6a8bb3181c44a432b8672139a075c0eb0656213c60088f886570cac2678515107a03ac35682d50426084443280210baa179432585d905ce060402285d9862625ba075c5d90656133c4b183470b36139c27484a908ca125c6668d0911e600c418283490426083c47c8915120e043c1f1844101d6199c1ae4d098bb20cac2678963068e166c274847308da0cac1058839113a333c7144ccd85aa084c10880290baa192c47c830d05cd258e2ec86ad11fd247641d835a8bb30cac26785150bb220f61a38e968bb30cac28a81b110a61ab42ec88d312c603ec41e485380f60b1c104483d863e00c416d86ad107a06c419584cf115209d470480190d4a023475e81cd00ae02cc71245d98656133c35682d5005217640e08e091a8a22a403d80fb11a520ee62e82e68bb3084c10885d90c1317c4030432b91ca133c3568925065622841a3883b05aa084c10582110a2a139427384650a9611b42c785310c12214c01085d90be235f2304c1b10c122474305c0311aad182616a8213042200a42ea864b05ce0c3404f432b8d5a0b54109820f042224946668929021e0f8c07586090c16) (ReplayFast.packedGroup 6 0x21e22f5ccef14690196032860d013e223c2f5897090ab0d64226857e8bd714542f5885510ae219c78645eb977617ac7334971813e37944f4488f94aa1454441888501fe2944433c347143235346a3460d823a183432485150ca703ec07f8893158225cc4b888a48c9303ec07f8ac51d3e2f2a306c60d1bca145407d80ff112626c44338869114918366f285ed81f603fc4da8e9f141517ae0a4816f829e192208ec11d0a2a133c41e80fb01fe288c448888f1149047607d80ff144a3a7c53b408985820822032c065011228ac03e8af5137a145408e85ed05cd0476325865317ea17ac0b7408980ca027c3068089132e215442b811d05ce193c3328a1913ca03f470289a91cda279a50cc515068e351c23684731431047628a8465030a06046fc84e31a8e0d1c08e89e48f7f111c2bf411d90ae215428a8a79182e3a6c518811d1a4e2f9475887be94f303f44d44a3190ae21547368c171d36279c081811d02b638145f2866104022fd47874997923a14542f6c46509c637e40be81811cba040c60b85ec811327a448e82d502fa06047258ccd011217a455386651cda38145c9460d94aa145444188850c1a1194236847305ce193c3328a1914a203f44cb4a19899e0d1c66784e70b1e14c41bc8ef10815183652a85151a8e0d1c528860d05ca193c07e8665132f28747028ee68c1b14546a3834709c60dac06a80a514d2153c0468b850b410a3e2cd834709d10196147860d132e2864032851505ce193c33286530bd6192c5fa8a3102de270a518c51506b210e4684816f1a3d21d625684e282df392c6e08c6880cb183428a82c7040a070417386530bd6192c5fa8edf0c9e19940b7886310ea01920b7c35900c610e40b74a1985ce193c3328a1906b62c4250cc2e70ca617ac3258bf5058e3b7c7278a04932f0b9c32786651e3e14544cb887990f621e4267883d1a6e28c46fc8d6b01fa11b4239859119822862306c2e700fa183453c889300cb0b9c53c8515058e194c2f5864b17ea24740328dd10346392c6154dd1840207046e880fd1d0d019616386530bd6192c5fa8c4b10be218c08180649d0f31a44d74dd198d2280253cc64f0cca194c2f5864b14f2393c4bd8bcb189603f45624a7997ea0b541ad8a050042392c74f805f02f22b1407385d48c1b01f4173864f0cca18344cbc89306b6222c5368c4b01fa2882449c515123d21d628a82c71dda3c7441e859b068e11cc19f88748c1b3c84173428f851e224c23289971e3a14546fc84e31c5205f40c0860d0bda26964d289c48c1b14541638eed041208140d581c1039a183453c8ef5135d29e653c80fd1372211c22380c70fbe1f3c1db8a6894f321a40638eeb02d1265e16a817d030229e44e38ccd1cba265c5454a79830205f416382d51dde3cac53c886d1a83312c4da4a799cba040c06a81689127119444985151bf23c7453c8d37946203f47148a1894f314542718f1d14f1224e51a82c7183a224a044c2d50042022402285e70c9a00041b182e492d314546a040658042019402281c103460802306c021008a179c3268f2305c9022601080450bce000472e8ccd015a0404044860c851f01f4232828f1e4e3ca44b485151ba117b601085ed008a0dac69b4dd192d21194271817d030237441b582e50ca6193c2f5866506b63bd474389ae9deb0b5407e8ccd140117b653480bb099e0b540108d670bda179c0e08001037606e404388951de925a616a817d03023cac56689b5158a008402285eb0ca619ac4b482e49e5703f46668a0a9e53312c78485630abe07b40fa84ba9e4f01f423288930a2a138c53ccdf91c523c8c172864f0cca29e4793835b14d93c9e07e8e0314413c8e1b58dd181aa29a626780a5112a06f40088f229127224c53b8c4b01fa2892147c07d08ca0b5474f8f1d14d205f40c0828f0c9e19947938ccd06b62812147cf1d1d3e0b1c77682e105aa0b941b58f27199a21b4502835b051e334433089fd02063742793c9b51d4e2b1271ec3e3021e38f2666c0211cba01140738ccc9e4b02941128eed199e3c9c145841104ee0ccc2988f2503713c9e05282250b260a1429881b71e4b023c791c007013929a62328f1d00fa0b8453482e51e43193c3328f1f86b629c278ec5151a4129a61638eed08ca0dac78d89a3112629c40c08ea314d20a3e18d828e9e37166c26c4d9180aa364402c474b864e1d2a78cc2a9027d35d61a48d8280ef01dc6ba4f178ac6157c2604f15801a364a789c1b10c153c460e682bd03fd3c3e0e080629dd7040c7754f0d81fe2792785c28105993b6e10a8eda992f074464b4d4d9a9a198a5f4ccd7001a2fa2784ce29067e3822783c1cf189935363268d4c9bcb0d6c5ddc6610cca2fd42f480d3028a359a4ffc9ff17760c3c50349ff861a0c4c4ff48a1842e08640df41d5839e08120b8c0791142075422981271d66379401a8351018e21dc16481709e0b312c5634f0380f23c060e788a086af11041ab4ee1823e33fa67dc47b097d0a3e22a828f19f61484244817709aa391c1828b7703722f946bf81f50ada3b8277fc00d000e014a77ec3d5001612641824e1b80620c1a1b9c129085d0a3e22a82c70b320a3c779828b0aaa0dcc70d45998b261664667853106e60e6467d83691df7002c1814ef9850a06f2303c4890c0d3b7e0108d67008a02ec0d181691dbe)))) (q (q (ReplayFast.packedGroup 6 0x3ec44f4cf5868e33d42ca84e297a711cc5bc4abd81f62af2578ce3311e5284e119823d059922fe77489e4909b03ec54f4279811a09e407b46498aa614c22f6cbd3087e2f3a257c1cf1319024e1cc809280d3019c03484af00ee212c42689c71ac6234c4d244af80ee019c4de806980d2019c25785ed039e350c784811c8bdb350c57a44af994e11d40e78af511b6237c257406980d2019c2f68649039e3c2445f8aff01fa2a0245fc1cf1e120c4408e8515124a36b468f46498bda01a40338aeb06222bc46a48e030afd17b6034831100ce17b43248ed31605192628a859b142622744628d628bdb019c57588c115ea22fc6ba406980ce2344324406780d2019c03b8cf31a86288a034c06700d201dc07f89e5039e3c244d2406980ee019c03485ed0a2a224c4ef83471a8e11944904d7188e6395a2f6c0770bda27a2034cd7100cf019c6a1806700d228c44798e3319f537b61a88dec8407073c78440af803a0e1419082f480d333cc033c0af1d5603fc03388931d0d019e0578eab01fe2dbc28a80af068e249468f84cf0406085c00a817709ce019c07d891b153e333c0348c109d5703fc5b985931d0f073c7848e5d81f62ac22c9ce9f01f62ad2257c01d19ba0e2c6538343095211bc23b84af199e080420882870b26023c0514e018b362274175c34505b2166c66e838b194e0bac654c337082102be0578ca89b5b00440038e4f1b5936260dc81bb0022001c0ba826f014602741108d88995339747008ca91126380272ec0af013d38064bd86489bdb0f942278c83193d375e2ad8e849ae301dc43186488127024c6b84dd588660e9421b43918672113c1cb8dfc815f03fc18682d7004637ec3268d331d120b9c2f285e908d205f432a86650baa38b476180af0721284e5098a190872198c7334dd19b0e34546954b9587ce2e526e0c1cf04ea06da64cc3511925223e13a8e09036e0ce464c4375868a11d428a8d8706ea223a6c3c3450642361a6c1c91f15d519263248d829b5b0b9c172846506d6138c44a80a29b07360c04f8ca9161a234c07e8a849953234c6544d83962203fc5e54649813e19242cd889d1ac519263248b109aeb14541a3830f1a3e133c6a3801102ee139c23284730b1e0b9c72985310c960de41b48655071e38b26b1c59b068e145478e883d1ad60cac2368473067a10441bc8b789a130d1c1c0809f107a166c42a42038a2a073c49284cf040a0a7c10181af1a1126361f5898c906b16a441a4d4d85b2006c6394d37858e07fa68fc1cf1ab1344e19484229a1320f41664cfb81fe0dc20ffc1cf03fd339608d8168879f0f3c1f383a299bf11544164ccd91b6237c1224a198c9a0b9c50c82e4995303ec07f8ac095df0d1c5774c41912a026a2c9c5931bd914762af85630a3a149c67d420b8892082a296c44b17911496292852c98570de4047809c934b269407f80fb13612a9e2cd8ed494f32a9c07e8b8c94ab1a1c0988d7e94a3373407b4a3195ea03fc5c64a23938e03fc5054a1988ca0dac26c406589ca353c18d83991df60192509c3471ad6103a4cbcd491ccd263613a8eaa930f33ac62045eb84a60084634805f031617aa4b8c31b110523565098a090882283a467c1b10a2a214a447c4e30b2e33d2442c4651b39220e2298ebe90f339f41ea4855867e1042329c48916f11926324809e8bd702a414e8c2e86e303ec5664149811a026a08ecb1901fa2a2a064c17701663752032cdf91c010146032811d00a2032404f83710a2a17ac07f81431546194c325864f17ea19947618359171605246de8db716f5194e046801905ce0b94232836b09c6028c6d6809c8bd70d1c28a8d4708ca0b9c327866510a90dc607f8b8d1af20dc2064c0c90a2a194c07d80ff0bd5219e14280a28bd717ac28a88670c96193c5fa866506b211340a4806303823c24568486785ce0b94232836b1bf2138c71480d914d1032626a801901f603fc5668987131602347148f0904ea2e1448a833f07e607340e581bd048a05dc0648dd489ab06c419389ec80a3047402880648587073459a426987e238a2028c269013e0b0c0d8851500a222fc460801909aa2bc4551874b011a364c06c800d003e02746af806106ee07046a781b889ab22fc460851510cd014600c807b01a2080c02881c1003e01842f7864d05ca0dac66f42c399de2bd2134c1b1058609a428a8853099e20f458688d1119e03f44528a8484d30064588897912f601ec13442c3858613522f5c5151e3a342423284390c190b0e0d882c3099e1d2c2f581c11e2a06e23a5c5ef17ea19344c645eb80c2007c6c942c38a2a133c41e81b110a6235c46a82c30a2a133c41e81b110a608040e081cd06b6235446b86630cc219345fa82e705ca2fe4030846506d62c2400f89691b52360a26ac1b10e9606c403d84d5163203f45458d931c5209d4006833f0379135603d88df11b606c426a85eb05870af41618ce31b2517ae74f8a8b036208040e081cd06b6237c46d86630cc219345fa82e517f2358c030836b16162c7c00f8da91ae9135603d88df003207d40fe835b0cc61934172836b01b20274792801109aa06e208ec5eb023a223c04f45eb8bd60192306cdd705cd17ae00c81b10bd628ac4428a55110601ec068851500a232a410442699e22339406882c710a6344c25882688bd706c42f5851510a6) (q (ReplayFast.packedGroup 6 0x20e2191cb5905f21054203832301aa2dfc5a1830d1716277400c8b8d16c20e0422a8da918560e8c4354b8d9c0a198c32680fd05ca3b9454e4b8b96fe2d0c1868407064600f403f8b8716c235247024b8781aa249c76a8455183a05ac143825905460b2a5bfc40714920c8c06a801d070a305454e810f1b7a2fd43308b7f19b627725bfcd1d068a2da2191ca4900522ba40408b21061a0c445a189dd195e03641918b61071e39aa203cb7f13ba0c440118b8715d2110c07d8ec3080e2a7433186650176023432685e918f234cc5a14b87970e2d0c06a801d070a305454e80fd19e62d825c3cb7f13ba0c4441c8b871a920d625c3c43b16c22a9c2bf4b7f9c6e2ba407f8b6101f635e454e4b7d88a60fc47704b7385b634041cd8341099a37f215cc31313ba0c3415c486786fe2e2215dc331057520be6c08cc70ada391215dc2d91b7e300215ccdb7169d096e12d8eb084530aec11482b8901b20344178867101d2cbe0188319003634a402a83ab093a386a590cec31bc235ea472cd7b1bc22392201c36b080520362d3880c80cf050c0334af583c62fa2552c38119a127a60ee8bf09247112459048c99aae248a08cc8c9023125e60468daa81270fcc04942679a9a099a05cc02d017124f601b8be2926701d465d490f89a6243a498c21712f124be1a48e9289ff00dc27f4047808e027a441c11b00f21ae234dc31501aa0e14441443780f624f2111c3b1086d011e1118af5008e2dcc63b8cf314f1088e0238b7302862cbc5c38a3118f233741f58dc4808f2a944f483131662014434d8af5008e2dfc07f8b8d125e01945958b86808f1a6c5c38aa513d20c4c34d8af501fe2e341f58b3100a200dc4998931165e32b460b8dab00ca3b0c5ed86630cca119432685e91d120dac0c08b85008e181c05d80a51cfe024c18d8be307a214c4248822310911a6e55289e916620c4c02880790d363c04032469b954a27a4598831300a201e45be8b8d1c0a352434d8b7e96fb2a944f48b3106260144499893119f92dc6220857e965f02345c34aa596622a94461805095e70c7434c4aa5861a2dfc7898b3094a700846f18e6693cf1064032492f813e2bd42218cf3132e2dca496c5f317ea1a04330842106b20e3c1858302925704c413d8ca4871739b454f4065965e01941c5892b036224b2495c92f12562dc2497c0651cee2cba1c5c065165e01dc5798b9313ce03fc07d8b8b154a0d1c1c5892e93cf027c0328b2f12562dc41868f1316f924ae4958b92925f01445b8492d80ca0c2c68b492b9b320192494c46d17a501965c989e7013e019418583131a7e2dc2032c92914a601944958b8b01fe2bcc03c8b2e9257365476486650bd2198c3268b93068e279c4948a53125e24ac4968b2f180e133c68f8b7d09d200540bb834d0b2a34f26cacec90cc619345c9846505ce11d45b8492d965e2e4c0c082e71b2924a602e806500fa050c4f38ddd17260084494892d1dd23bac33186610cca2fd42f48c6900be0114021829d031602a412985fd0c26045407380fd17163bbc16a82d716e2315c5be4eef82f20002776c61302293bae4f38ddd17263ba47644ddd80ba01fc032474b86b637746b3406593ce01947758a531726008404f8331068e0d145c58b71062603f45528c1702061d2c02f4eeb97260cc41a38b8b01fe2bcc63780fd154901964f38b2f172624ac4978dd116e214547748ec90cc6199432685e905ca0b9c1b5846512d21194271892f125606040c2804500462df418d80650a9e1f0a698c5e90c9e34c47254ee9813e24bc49583131ba22dc26cacd4316e1168e31f80031b29101e1888406812300e40488303016e168a3dfce6d12563ba463b8b7102323bac3df8e1e9dd323841b58e6d1256198c3268c7716e23ba408c8b7c9dd72df47368aec9dd30c341724ee7854e0a2a76fca8f167a043c51d4da189fa0abc2db4b81800a002c02a480d905e2034433c5c710cd20362df880c90cf17344194173858a05ca13cc3f504f10e2e00d808d071636844338b809da7307449386671da93afe342841e9d5720e403f493787e20b6c49b4e8f80620c1424e80548b1308b400185889d0f04bc2194867811a219c6f74e7780ee0142191c38506460f4474784ad00b1395e0548e8d1ced19762ad84590cb938e619585088997132c2314ddf83c632826e6c06f055a01b2491c34d124505be5dd816f06b1324614f858a929f00dc1a68304924f03546ae48c98032232210dc31b0435236e2cd840c8437123426042198432086c16d8c90842f227c10b48c981a2086c10a809a90d70c9c1e64217842e21ac11d8cef1215230e03b8838842f242c461894f0626085c02848c3803a08ec06a8926842f086410b81cf036d22de28084c090970d1423a84e0847722dc425889f047522be0d88d92847703ec11d487d8622379211dc8af047308e411d8217043603c46e6887c913f086410b8e38909722dc44f884b1186350c46d484b9192212c6e0c31300a12326028830d1e26232245bc89f116e086468f88da9aeb007400b4d63803a085410d83850145249e1c28dde913b166c44e48b7913e22dc07d82191a3e22ba45bcd6301fe22da480c1d906a613242888506916f227c10c8dc1124d227e45b82171aea24046f7889e9a9b00ac6a64dad80621a626bac0ff116d358e1f5887c913f) (ReplayFast.packedGroup 6 0xb42206c50b050e026420640f581b203d2024c081009201ca07ac7c711ce142c14388cd05021f240b2816102ae0afc07a88a91db6157c2b287b3115a264c3da87b88f93142c14384e301323c6c3e48a4907422a360fe808494931f1c473850b050e233444b8a490546088a524c25d0a160a1c271851510491f262858281050e23341b380991e361f1c3e48edb11ae03ec45547cb8f920b42111c22308ad1f261508b348f8f142c1438a4909c60a040f984068f77397457f47b58f6a03a43e585cb0f8d1ed63da85cb0f751ee63e480e90f71298e58b80fb15952946197833d09d10bde1a282f69493097411e80d505a122a644b87bd115210ca412c16505a109b614c826c8f9b0cd43e6481d82c2021240dc02b00d51fd604f89df06222daa21fc43f08762b7a3edc32d19511efe3df83fd07fe20723dfc81b08022092285c50b01aa0b3a1d0c7bf07411f663fa84010ff11ef6196833108651ece3ec87db0f7a105c3d947db8832106c3ed446188c20c6c24a4a3982ae0a8c09d49e38542066c76d49dd839605d43ff81be939b01445314971866606ea329c0691381142e12e822712e2194c2858ebd01aa2a8a4b8c0990a9e25c40f9865303762156199885492e334642a7855309c6011a3ecc7e50fb210743da48e989ce35ac6ff462585e2337419683310c490da61b4858b0a61239e2b082a51db51f561508563033a3b6a078ca5101e105be0cc816e833f0cf400a81be82df067c0b747bf88020ffc3ea4653853e03547384035806a074c035464b8b0232da1d0c7d707fa1f8a0b7c0971dad034657480d113c62ca4329806507422cb404f843b139a0c4c0b78ad90c96399c33280fd151a34c47418a38874303444e6816f15b2027c4f1831316521efc51c83a110711efe06889cd013e0c4c32980650afe110475381810c19194e0688653164e05bc56c88e911ce278c15c8b288ca705bc56c8e6d151a39e452440d182de2b643298e6d01a229245464653864e192c329816f15562b62329c065001a00c40158a391652027c2bf844106ba19845fa8bf91ab62cc20b7c653164e05bc59489e301fe25c45964653864203fc66e8b2c82df03fc596816f18ae2c9a0b7c16f139a0c74329416f82de027a329c64b1b5905be189816e8c97194c5968b430102192c59489dd01fa0464546464b93ba194c596864b166628e2325c09f169e2c9c3298b2d061a017404080ff13ba03f454687bf11c2192c6d74b4f9686194c59689dd01020e1447080fd15192d0e4ee8653165a2cce03a80ff15b127760428653165a03f45468e6d13ba0192329c653139a027c042807f19e62c9c4f18eab06260e8459446538ca6027a4eec57f13ba2ba65938d0d1661277604f89cd00fe021418989e31d562ca41a6803707422cb407e83d7151a277426d81e316650e8647488e7197e0d1c54683a100ca0f8c2bf844113ba0d6459986630c9a0b9c2328d3893bb00dc1a684410b520d6c7088d5118910e861a3834d05b60f94636838d06820e846a7465399e62c9c4ee8075147203440328653008d0346736845101a2011a4eecad9010a25c607d8d79151921e61cd868712e233fa329c879064e2ca418680291642194c56c487980ba21e44e6803113ba2a76040899490f30d1c54e887900c92a76010831316422b6422a8a9d06d63a24327866516e20d6254ec3471bee2a340878b7114a5277618d865388aa194a068ca8d01a203f454e40d181a22a344ee8a4981fa2cb24eeca69081925c6094897082df2ba4594809f01fe2cb44ee8a3902de040c0828a4893bb0b6c41c834d01f62772574c03d13c52a761c08b2c9493323454649e3939a352404f830f06b527764f18a8c92e335bc77b492d818e3b12325c64b0c9e2fd432a86651b7a0bf420c83589233074465949178b0616d243cc349089e0f945b9486b86a6303a323c44f07ca0e6c3438cff1cde00e4323465381be0e0443c892689ff0ccc6fa4407899e06ea1b9c0b3085204ea191c23d046206d215cc39b0692035422983ed063636c44b88d1b07a60e1c244856d0a6235fc1f783728257194c095834716d104ae0958b6516b20c8c5a182b909fe101c5a744ff96b204ac5b283811b462ba41918b4309fe292407d8a9d191a37dc08184391b7a378470f44ff86462d0c0958b65122e246441c8351193d101e0958b650702101c27f8a48880f0b6c0958b6506920e046d18ae900ba02044358c9316b2145c1ad87cf1776101a435c12b16ca0d24644465396c203fc0958b6515d239b407e8a9c86470e146c38b68825704ac5b080fd153a0c8c5a7857f0ca629245ac843b07ae2da4267885f1c5209d47048103066e06f40e0800d125a018a329c12b16c2194c07f8ae88ca7194c4ee801916b204ac5b08323169e034403a886f1a520c2c5c68b428ca72da43298b430646388c5a7465396b204ac5b0843b05aa0c4c41c8e6701fe198c574864d1a16035407e8e8905ce131454e836b08ca31bc08d857f014a0cc475e828509d104ae5b48323169e04ac5748917123221ac1a682db06360e0449380d508aa0f341ea893d0a920e64329486b96d20c8c5a7812b15d22e1c03f8031063e1a945538e34812332346f780911e31101e18f89dc825703ec54e8b5908860c8c5a7812b1af22772095cc8d18ae2d0c08183eb16b20b6c5298a490256))) (q (ReplayFast.packedGroup 6 0xbdc13780c685ef347c4928011000e3102174c9b51352211c42289a705ee26ac06a82e908ca014428a830d09c626b42cb859114d2181c6e542e9915a26c44d489b51372111c1ae86630c9a269c17b89ab01aa211c422892105d226b41b584010572304c5348515136625bc4db85a910650bde423884505ed22b64d389b5068e211c42289271daa33f45538c950a9e089c6308aa4915720a441585cd101122a61be8ef291330b6c1a6828e82e721dc06381728c6f0d1c2cd8637081e0b7c19b828e860315942b1830087d32e54466428f899e304440e828e87130d0c1f383e919ee0bbc1c4889890f311541f2887891330cdc19f8ccf09122264231489b868e166c6238d73081e122419b84cb11330034182487b8a22383242ac235046204fa421c59b0f6520761f3833712511ffe19e80150ff30a7c15081be8fef139c3f4c5910b2e32720edc17503b635623f1c18f09e2314a3f0c29918b204543eec6150c751f6603c8e5b0236002c03547d78a2606c403d8ce700a51f2e1f58c8d12f204fa133c07504cd1f262ba826c8f7f21ec6ab88ca8f6b09d40de81770f8d182618980211a6218221bdc37b14f9065e0cb81e88d57373409d44938076124c182464f9d4e383c1ad874b034a069c3308bf500be0a740548ce08c7f02a40c5825319c11896264851110790dee5428a7f1516133c6a18515150220f4543862514fa0dec32786651c0a2a2453e862500a236cc0348a828c4b29f4189830d134a3c4c541437b9546226c44c82e501ea0dac2678d89039e014217bc01d099e34b41a2847505e60bdc27284e906f612842c88e0680930124042450b87de10b2061c0ab0185134648b8c3d09cd014e029802f005a3a72029c05300aa06b406644c1861e0142228c217128110ae44f890a8843227c498440d86a211440938c8e86cf0d3401b8e7509420c221b2c3131d4d0af636f85c70db50976220835d18aa1082111c42b056202dc2dc852b0745066e31f8003062e348c19984d105e20bcc1b28cf6823b0c4c0c08ea6812f0a7405485e2812b0c4c3a5404d84ba142c026811d012e0254111819b02c209041684223823a07c428582bd02c2025404b840d009a0a040cd822311ae03ec45580f11aae0d9a111c0ff080e237a08ec40d023a088c285828701aa02641d084c10ac2235c4c78973089a1f843f185bf0fc913062858097012a01340cdc553050208540cd8edb05422cd465181bb08f6117e19984d7180110fe3558568881b0474206432395c610fc570416f8b16327208ec0d902de09740b28323035609740b7850b009a059419182bd03d6025c14083c5023a0eec2a98edb0a4e1ed208ec50b050e05941dd825d009a05bc25587b31ad60cac140811d05a207ac203436791ae019c4b2416f84ba142c0b2816f09160d9c140840686cf025c285825d02ca0eec0b7848b009a154c14083c519461ed20dbc3f106cd05be1e2809702ca0eec026855304ba3c5c0b782d105460a94260845f036e11ec1d88624836f09740b2850b1e2e1f2c0b7c50b012a0854143804d0aa60eec15e83b11db606dc0b784c08f73145423d47b5837611ec19982f08983088c26047b390aa20f2218c6a70861147615081f105a1122e15081f305a110c612a856886d32af458442238446142c0268099012a0ed404b83c9050225c41438553094e157c140821511d20bc4651847a844708542858287009a154c2af84a7013202541da81b7012e097415089e31c4906de16c82df065e23a423d4193899238e2026c0990099047615182a5044503d667d811c810702144618080809b020c0db804d01ea142c140825d012e02541b4804b03ee064a1b4c28106d212fc26187d51966145a1b4c215057a07f428e408386d203d4285828104ba10c40b28083012e025407f848b1d7a0a8c0cd8ccc891703fc08e4083886205941b480f50a160a0458c808301f60a8c75e8acc8863142c14383a1009a0da407a850b050210c45d382f505de001c6744431836e01341b480f50a160a1c3ee848b08620a8c041c36901ea142c140898b1db6025c041443185023af41408acd01f61ee458c85cb058e2da20dbc50b050e0f1c0db83a1076a157c2858095012e0da4140819b11ce3b6c15182bd08621ecc5ad41b78abe142c1408097012a1ed415e81b68f6b036440e404d8a160a1c1e287b50742013404b850b012a0af41b480f50502066c4c58eda8f6b013404b850b012a0a0415e81f703fa210c0dbc19b1db5020e04a819a809b035404b850b050e0f141b480f505020974026803d012a2d743df818103261f22026c04d078a20e419389d501060e82026c3c50642273c59d804d074106d641c8b3e83371ed40ba819b036d064e0da81930f691f263e483ff0fb11f263fb83fd0ff11f1e1b3827919811ed60ba87ff037914763da84c289171f5c3f482e30fa10da6285840d02ca0f141e38281050e0eec42a83690916147425f448b84ba06c4245451d8faa06ea245c2d1054206ea1b4c50b050e10340b283bb10aa03d4140825d042a0f1404a8225078e0ec43e3848b05a209041528369098612fc243851686d3333c1b4448b842a0974285840d02ca0a1c1dd83c5012a329c1e383b1089e0a043e3822510aa03d415e84c3097e14747098edb02de122c19d83688f8f0c8c15e81f90f6b2fb425c43238646) (q (ReplayFast.packedGroup 6 0xb7462782770515112e225876a8a7b12dc3d585c90f1912de2e785c30f1d120e49c87a70ba21e3212dc5e704b60b6447688f10fd1096e2f3825a88a30024007860484b70b64593422b8bce09cc16c833511f214f4115825b0abe150c25b83b9075211443f48c9d0af6142c30f84830e21187e16c8335096612943238b7500ca16a43d244b7896e157c10a87e91cf912de2af87130a860b6430f84b3096e12944768c9d0af61e943b387990b920bec3c483af0ef9187e004801309061c441e380a08907172438b8e170e39096e115853d11f209cc16f82db0906096c70b8501055e12e470584150f4209442e8878917ee109c37f877d016230e41db877284b7120c115853d11f209cc16f82db0c3e10842878be70cb61c643c9879b096a1da434487e9030a096c39c468985b20b6c2b2893f05f61dfa32dc2510b8e1e5c3cf853708b2363a30fc33d065e1392241c22b0a7a09cc26e861f08e60cf416f801505ba11ae61481bc845714f447c870904e60cf419782dd0e16252c11585611c2e15ec272889f189d08ae3ad875f0eb2171426e84b509461d4c3aa874d0eae14dc22c846b0d12196c34686a90a6e15a4115825709061b9c17d83b10ea1256617d87508a7b256429e47158f52170c3d3471385b20b6c59b453d91f21c2413982df05b61c2c38d869111ce173c28087170e221c5428784b1094e3984754870d0e261bcc20a84270a7a1164387846b05f602c43448c21072925b61588c1e92d709cc49c85cd0b8639843d447ff84e61d743ad85bf0b961d7c73087528e131c243ff8959867a0cbc27384ab14a11ffe38482610bce0cf400a87ff0596255e14181bc92970cf419784b3095a1392384c7090e2e13743898667030a1c1a384c5e704e61c6c38b850f12961c642df85cb0e3a1c4415285b70b7639842b78587082a109c37987090e1e02c44ab82590e0e36ec4324957986a050c3f0494b8e2e0cf419784a709d1250638b82610eb124e62e685cf0f1523ee007833500de056c03948f9867a24e2473c71b0b861c72471c79503061c6a40ac5610af632723fbc33d066a201c130848b0a190a361468c3e8e431da43b585bf0ed9180630087208d231a4438d468b8d161e7234ac1f503711a4638585cd0e311a2e3cd85cd0ead19763a687690b9a1daa2f3c2730a2a179c32e889f07b1197619e832f09ce157c2b0865d0cbf1e943d085c70eb1197614185d28bcf1454139833d06760b6419a85e7046e09042af85611c9a255c3d287a10b5217142e3894b0f121d64642815f0599195e3d187a10b9a1d6231fc63f0f11179e28a833d065e179c273463f8f46172c3d045e78842179a30fc7a50b8e1e822f3c5d30a2a0cbc16e8581189e351a2a0c7a50b861e8a225c03f0ddd09ce2a082db0c3e18fc2f3844b04e6195c095463f8256112c139863f061a195e03480508c7f112c00a8657061e18fa32bc61f140d18fe68f805088970b6c5e3812b05b625b44b5844a8c3f15fc13980130cae187c6bb8b1c8c3f18fc139865711c608ec30f865981fa0dea32bc0131aee18fc07f82730476263c30f80fb15a118fe1398b1501f62b244c089830afe187e004801301b209e46af8c9c8bef09840f545f5802a0024007801318a106560ca84948bcf2f1c1878a168bcb2e0c3a745d3867a20522b9c6c70daa060c36142738a8209cc16d857300ba04ac03d89ff00a115ce095854104e60b6416d807b00f227fc4e6454182560b645d982d912b62564225427385b209cc4ad842102562ecc225c5150afe0f6619e832f0fed09ce095800f066a0b6c1398c0500a109ce67789fe808713b4011830f05aa23ec47c82730bde17d42f885f70c9a19642f4865705ce0b9402280431d82104c1ec854106da094c055868b0cba197c34a868d0ae615dc2ef86a7025602fc29c844b0ba509ce011830f17f236f414e82730bca011431f804284e72fe46de829d061e195476084130162063c0e3861f0d2217f41398e4b0bce193462982e684e71a2c129827290330d0c1be8e68902b00540de43cb8abe0f2a3ecc1cf0fb1201e13081f918691ca6143825903e6322a300c72b0b9a1ca22f0c3f106a23a1a29cc5390ad10a86129896283d70a840f582d08ad70a64125c0e911cd08a6125853f0c01054640c856b0d66178440388150ba20544114456b900e20542e882510ad5239e4738eac92170bec4fc48e99afe0c22473c63b11af183c080489984ae258a3f0c0e90fc1211e6cd8072817302e46d246038c0602fa422c24b1d691ece07487b2812f156c0c780968f6f05845ff47b381521f823d8c0130012026a3d7cc3710c9191e264850f0a0514be0598a3888db27a452c42f78aca3942175c81d10d50ba6084864684e70b9c6828d6683ab07544d742098b3609ca0eac1d5134a26a44da820900fa211c422859b05d626ac1748381068e26641bd8847108a104419d83e5027226cc08687b10f5e0b8c40e87b685d30c2c02889a684e720f46f987b2841333cc4d589b5041226d42cd8a191cb108264238845061a22644d641d585d226d44d488d711ce0824291852f134e0b1c03c87b903a908264d489b505d20bdc46b8847108a11b42398531134e0b1c03c85150516349c195820904e606ac43b48e788ea235e17b8833134d22b6093816c9067145427142f7908e21140ed89a7124a) (ReplayFast.packedGroup 6 0x15c2258781085a105c17d89fa82a7129c13985c102a61c4c3c24153896209cc2e085a70ab20cec004800f066a0b6c0a981ef0e261dbc1e083a90dd212cc3bd842d093e1c4402b80ab0f0e00fc12982fb031a3a2c42d89fb0d2e16b431941ef8ec60ee43b0415384e6170402a836b05c6054c3b141a983061cc20a9c00900260f1c04e409980aa09cc15980990b4e170c11387150a820f0c1dc84a70ed61ddc1718794813302643d5827302a60acc3d3825103521e5429b82491bd607ba124c0990f5609cc0a9848305661e9c12881a90f2a092432e83ad0f0214dc2ab8e6105561c0c3a38295041e02c431482730cae092c25a869084931e9c02a827305c61ddc4b186a70d661a3461081ef1cc21c0c155874704920e943c042498aae02c4746818984e60b7c16d8189092a1a2c0c782fb0c020e5420a8ea883df195c27684fd09f21804345818f18a506a613982b302a602643d586570f4e07bc12486910496197402a825105b609ac0d48313061e252c28a8b4484d7094430c861d0c6a1acc2b482df05ba14642998bf318521d1a125c657031a062c345822b0c01092613984ab0cad07be0a98273056612a432b4153813224e404c805504e61e540a981ef1491054e04c879500aa054c3c681ef87861dac17183b90eed054e04c87ab093e1e743ca805505be0b7425984b10e361dac17187770782151c3778c2902a61d1c0c6855b0526083c1e086ef049e00fc1d4878101562fec06141e98eda1e5c1718778822f1bf417186f6817f185431040a3814613e427e868b031e1802051c18904e6195c16f82db092a1a2c0c7818d0c021a441578ea903de10540f4805d022e1f74135409984e6173c2e682b30012004c05f865709061c54079809901361bb404e861f049e05343a2820f0526028c38082b112d60e942148e1309fa1dfc34588210c0202ac0c78c2e814702a43e486030c71026613985cf017e120c38a80f30b9a0564380814701460a5404c873904923ad46198643056d028e0a380090026028c3ba861f08021d14149824a817f02fc1e083c707921dcc3b140bf84e60b7c00482dd0026357c04e83b9077a0ea429e8a490dd2316c3bd8c29093e093c0a687110aba02ac3a08787031a02fc107829317f50566158815906e5239e1588bee8ee701541398a490ede129c25bc2e30f090ebe3c882e30ee5089e29e875f0eba17043a9413d93261d6202aca5100aa0cf400a813d0b3e06f209ec4b704e604f4113898f0a8212cc473849f09620b64004800f05b61eac3b5879d0b921e341e383af00ae112c6118780896f09cc09e8227140e12da113c13d044e09cc3af875d0b82281c3a9413d931e089c02a833b065e0b7c16c82dd00260b6c09e89710eba29442a48c2901ee1cfc5038753081e0ffc4c08ab10eb203a4258849f0dea1d343ab822312b129464c78a398012004c05183c1013504f64c780550012150c2bd8815027a16724b8c98f00aa09cc16c8009001e004c16d8a07149212cc24f84b114a2015c04e83a914721bbc3c0876b0e3625c43ce4a5186760cbc207898f00aa09cc16c82db07820ed451c87810eee1dac3c6879d05f60ff45cd4a498f46173c3c44a398b9e26043bd876305f61e1a503c713131d26664cc8cc293c7161c6d081b8931f089c139898f00aa0b64071865693670eec373461f85be0b745f58225185103ce19d801301ee187c07947158e2a17342e387aa931f26cc4f1898e93d3058c365498f8012004c0518381131d27362b0857b084232724c7c0090026028c2a6822700aa09cc2ce86050af626644c787529367089c139800900261d6c4e689b3080a028c4f1c0550ba6167e2a78581050a167a4d9c273044e1d6c4e68055067a00544d98ceb1cc526ce19e801519d601540048013136616724e6c009002626642b0857b084232742a689b38a9e028a4d8c7890ba21e824ccc9990f1e171c3c549998ba217243d449938f4a17243c4498f8b8a1d7a4c0c2d905b62e724b8c03f1845252e16f82d902fe060439d87950aa611ea2a2c2df05b2151249cc4a70f4515162a2847a91db061439d4713878e004c00486ff8772027232dc7a10f4a16fc3d142278dfe1b6432d87130012004c0b0809b1abe096411347f98b8a1e8232dc7f90cb61c4a3fcc33d002a09da3d9c2730012004c04d80a302ca0f0431f4713867a00540dc86ff0e2607c436c477d802a335a389c33d002a1c4c3fc82d08e27096413187b08e13004c04d46ff80aa0b6407146898cce026a32dc0090026310a30fc42918611816004801301360eec05145e7867a005427dc1f30371139e28e81b8850709cc19e8015037206f428e84fd05060994235c46b09ce1e3c2df878c89cf17142e587aa88d71e9c3d485c10f1509de14081bc84b71bec3a087b30dd108ae16f82db09f62f9a02ac05504b6294202ac2d90bce23c4476833d002a0b746278ceb05b2179c47688f105ba313c16d8b3704ee08ac139846b00aa1d743ac84a7092e2ce43ad868b062214d4145c18d0c3501562f3822b03460b64145830b05b62cdc19e833b0012003c59c8311139e015402b82630f6e30d4648446b88e609cc19e82df002a0b742738605094e11ac39046058ece139e19e832f0952139a145c2d916720b6416d8b37062211444e7427784b6294416c85e7164e23c4476825b0566))))) (q (q (q (ReplayFast.packedGroup 6 0x172c3a980a718621cfc2ba813901e61ffc0ac84fd01ca180414b843f18b103ce09c80990eb609cc08080a30e5e14fc32b824d0b961d4c05380f30cba015437a83bb0e9e0b8c3aa84970d160bec35086710ad104e613980990202028c397853f0eb609342e58753014e03cc6b4874f0702115a091c10f06f503ce1d684570ea20fe41db874f043e0d843378626814f0264139875b0b961d4c051872f0a7e054c3af8415084e10a43a886f50162029c37380f30cba04e43418122827302643ad824d0bba19ca091c3b70e9d03ce04c875b041a0934079873f024619e43588864824702643ad80b10aae09cc32b81530ebe0e5417d87571cae13e40c440f3816202643ad855704e6195c0a9875f05be0b742c38c290556368427684f90c021a2c14e818f0c5608bc349867918a61a0c3aa85510e9d029e04c81530ebe09cc3ad85cb0ea6109c3a884290dea02c420a80a30e5e09341dd8c390e9d028e0a980990ebe158413982df05ba0854091875b0b961d4c0af8c9d185215bc39f81ef0ea2029c20a84290dea028c13680b1028a18e4373867507761a0c3a740a781320b7416f81530ebe057c614873f041e0404091875b04e6172c3a980f30aae195c11386f50ffe0ac40ac813909da13f427c813b0dce0174300868b014e095c14b818f0391089e16e82df02a602643af815f18520404091875b04e6172c3a9833b065e040c05181450dce0eec208845683df0b7416f815301321d7c0af8c2902461d6c13985cb0ea60b6c11183b10dea028c0a286e682bf026408081230eb614d413985cb0ea6054c3af805506760cbc28f85550aa6239c3a784110eaa1bd420082e30cba0eb422b8751082a39ca091c0990eb212c43a6830b0132040402a833b065e002400784a703de12cc3aa86e70e16015c171803f0e9e0ee43a9840f07fe053c4e2410182a6026419d832f05b60404091875f02be1d4c3ac849f0eae07bc373816d081e0ffc1118751096612c4228870b0e9a00fc48541ef894e1d5402a83c10e9e0b8c1e4874c82cb1d6425387550966060c385415f8246026408083b913d209aa091c1010246004c1dc800902ca0272091c15306760b7419a82db024608fc15282a3057e1e3c38284330746279c3c1412382be040409184a702a60cf400a81bd037e07bc39e81850f2d057e091810104ca0b2c19e801504ee1eca091c15f02a6179c3d282c102020994004800f00261df42db85bb02462774292412386760cd40918eba82bf054c2f387a5002a335c1554157862627e2080c273044e040411481570b96054c0af85f4845307f40b3863e8203089c13980990cae040428987fe820302640ab82730b961d4c08081530132096c3af422784e6055c2e581530132089c3af87530452096e2298c30845309cc0ab85cb0132089c3a9822902ba1b2a114c22702ae04060a180a381321bd439f857504e6172c3a9826d01d218e431d860f020210043a789b30532083c0a980990ebe09cc32b80a90146397a113c27302ae172c0a18153002a0024007801302be11ac31f8c51054a056c3db86fb0dd207bc3a0820f0aea0a643e4825b0c72105472f8e151c2613f43c3818f0e45057e0a1815f02ce059436c86c10dbe1afc11381ef0d91089e05482a50db2083c2ba829904da1f8431c84151cbe385470984fd0dae063c36241bf853e096414082ca82af054c04c833d002a1d6c3d482a502ae09640df8277059506fe04c875b04e60a4c14a863e82af02643ad8739052a06fc0ab88450dd9055e139863f0f1602643ad81530f52050c0ab870107fe07bc2b5874483df0cf400a89e2837f09cc04c875b02a61ea414a863f067a00543118635037e1bb40ab87010f92278c3a241bf82a61ea416d81bf015202ac38082230efd06fe39c81430451054e04c82730b4e054c235865b03de16fc3ad81bf044e0a560b386da844f09cc2df82930ba60a7c004801319a60b420dfc153013209cc0f785bf0eb6169c32d846b067a005412c822709160a2c0df429383fa1b6a145c259053e3c2a113c25904e616fc19e80150286057c0b287010dda02a41138745053e0a0427d82ca844f15c413680e90fc218ec20e860f0efe040420083a50ee907be13981530b4e11ac0048013044e19b4113877701321d740f7825904e6054c2d3865b084211ac02a82df05b21c8417187950aa605bc13587b9104909ae00480130139089e0a980990eba09cc2d3865b044e07f436e42278b4e09cc0a9842101321d740f7855502de11ac12c822705a105be19e833b04820a7c0b7424b85463752113c1670db907be0a987a704e6169c32d873b049a14ec0f784ab0f2a30dc4b141ef8e361cec47181ef0eee054c3d3873b0a76093410682730b4e196c235849709521e74390818d0ab20eec1d285690dde1e0435380ab05f61a342f185ab090907be0a987a70e7614ec12680990eba09cc2d3865b08d60154113879d0ad21a9c346824b0e36063447184a90e4207bc187844b0dba121413181650a3a13c4395424b84e6054c2d3865b00aa12ac25a879505c61c82113c15304e6169c32d8055092e089a124c16705a1089e3ca82e309421daa0f7c1530f4e14ec145415384e6054c38987a30b821e220a9c4b1094e054c3ca85a700aa0cec004800f066a0b6c3b582e30eee1c4c24f84b307820ea43c6879d0e36) (q (ReplayFast.packedGroup 6 0x5fc28482930cbe09ca149c1670a3909660a2819501d21e4c12c827284cb1ac405585df018109663cb80a30676003c19a85c70b8a1d543c2879104b610140b3845703fa1a946228dd4841b09643c7820d0e09096612c86fb082e1be212cc41b083a1dea0a5c78f0de2052c382419581d2054a0a2c0e902a606a413b80e903d20514051833d002a06542f281fd04e617140ac816704c906562e3827282ff130c0ca84b881d30a540bf80e904b2130c051809905260a940fb8248852b03a412c821c8297095c0a5429381320984261428d851a0c3c1868a04851b27f41898bb88517332c2614277875e06a2136c2df05ba0a4a12cc17f01d206a42108255075d05fe0bf8421048d089e28081b883db07b40dc421d8c7e09ca0bfc04d0f4603a62b080a3084209dc15281fd0f6e09cc026828b048e1bbc0bf873b04b206fc1138c350e8e15bc0a1816702b61e3438180a901d209b43f0863b087a235a0bfc421048e0cf400a89e3043a0134146817f0e350a2e13b804d050e1e5447680a303fa0cf400a81bf03790a1e19e80151c2e06e213bc4210352026440a8255048e153c0a285e504ee1ccc0c2877084ef06a4128853305c61ebc15b42478a9620520d4c4210352091c143828b04ee0262145c24703521d343b1828b0ed10a1e3a687630eda172413941a9848e028c14a82bd03520a943db8421102a15342a183d483530a5412387630eda1d9c13985c50ed212cc25381a9050e39f20d4c76503521c3215ec2bd01450b2e0f881b8857b07c447c4247848e1d9a14ac04d0ed5091e123804d0ed6059438681810ec9096e05181fd02ce0212123c24709661da2123c4a3014607ec210804d0ed605943b282470e9a059c13082cf0fee0b4428b82410fd1091e026876b04e610842e3876d102a153c0c2873082cb152c123414585961dd2051c6d904b605140b286cf0842028c2a68815052a0af4139414587720512165c76905c61e4a15bc54b0a9e1cd214cc2fb13ed0a4e10a854f0a610a2e2e8827284b7096c139424785be0b64123425b84b60a4c365828b0da50a5e4d887588527028c2a182930da50a5612d86ca8527096c36580a30b92273436f428b8ba21b6a141c751082e1d7a117c22f0e3909964ab82ce84b7028c210825b0a9a205436f82650146096c13980090026171436d83c10d11099613286d285031fe43c442778a862052132c0a30cce181212dc1650d9d09562a68814849b0c3c50141658db2028c16f82d902ca152c123c4dd08f505960b28246828b015425383c30289091e1b586c30db212ac02a84b5028908be117841b0de508be20a841704461c3a114c30f061a274a113c2df05ba0854324419585be0b6c0ca422385ba0b6c05b83a2843f095c127875a81330264026875c82a701340a987aa841b10643c140f387ce03ca0fcc30f1bf507ce2678e3083df095c75b41eb84ae14e20c5c19908c1062622786b482df0d146f3415f8696124a026c58d009904e64508d88820300dc49740f38a560e42053cf17198d028e36e804d814609cc09c804d0c7e03cc0fe80a681e709cc09c804d0c7e11ac0518101067a005416780f305060aac0de40f384e604e402680a7802a002400780130db6172c628404d809a0f1405181010012004c2e9828b0135013602680a702721e82053c0a302a604e402687a502020b7c16d8535014e1c5c12a85690d4e18d407988b70e4d03ce0bf8c250e6e0a2c3a140a7814604040a987a5013214d43b380a7067a00540f581b8814f0b7c16d826312821bac713818b031a1c9c2808798809b04e4051810102a60154210804d04c207e440384a303d60b443d4879f0e5a0a8c14f816f0aae14d40c787050e9212ac0f485550e7a093472b81ee809b04e4051810103120134053871901e614d461a824704c60964370820d0e0d029e05386cd03fa30d412c815e814f125c15285610842015400a800f03e6098c1d8848b186a06840fe824501661b6c29a83bb014e087c6108430843f186c18786d10d821a8436741f3892e07cc1498c3504b205fc39c41f38012003c02b853504aa07cc0c5821f186a096411185690d5230cc04288450d8d088e12c817f0dc9087e0fe8e270d7d07ce29a821f03e61b8c392818d1c4d087e12a8535186a096410f871f041a1b8a10fc33d002a36842c381bc841b15a43548c33108901360a9818904e604e4390871d009a05fc39e404d82a604e43d485350842028c080833d0676096414585530916162c3968c9d0316090c026820c831304e4051810102a6015413981890f5207a4390871d0a6a0724245872d03160eec106ce270de107be1dd86f083931e5c38e825903061cf20c4c1c90012003c05181010312098c02b8085031209642b941c98bce028a0c4cc3503fa1b0c0b2c1810da9057e0bf8730828b1b5436682e30d9d04e609c81530f4a051416e82df0a8e30a42e94145827205143b38101014609940a987a50abe0a94166842107b215141d7805482b312dc3b7414587920ef41354139814609940518101091623e2079c1fd0d85029e0c5818d0e49028e04c80a30e5e059404c80a30e5e14fc10681530ebe09cc16e82db0cae1d6c2e5824d0ea6029c079875104460e8c1d886f5047e1b9c2dd8e13043e13f43458623012e1802079c2730132054c3af80a30e5e14fc32b875b049a) (ReplayFast.packedGroup 6 0x19542ad8b90814703dc06080a3022e01a451a804700460b5c66d8ea30cc219ac0bc8bf50bb636f404380e709d60dea08bc0f70182028c08b831100a200f403e8515027a11d46c140f78182028c18880f711ba236458c81451646052c51a804506bd052e0ec84d3008e382432c41459632236446e831100d228d40588e05163e28c413480f481ef03dc06080a3007a045c03e8515062208ec727813d08ca11cc17388c515fe03f4267837b0f6a2baa09ecea303021f9a08bc0a1018102c618882d70cc619845fa865517f236f45c88e2d1d46070c27781c50162069c3178cf1022d0116011831105ae198c330866517ea19542f48bf91b7a2e447168045031e0a7405881a70bfa18cc3098697090211743178d0b07ba045208bc5fd07ba3bb207bcd43018103a6527884681832b9405180c111760c44751818101a224747008ada81832b9468680a315c22b6c060899681870d64060c447025502f600484c906a60d1c1758d548173008432740ab86262472051cadd014202ac18980a281570144051cb0b1a862bea050c0691616145457684cf11a620f41bd80fd161102660c58d1e812f01dc329405784ea34ea02ac009011a35d2027c21104261752026c229168a0c4c4e8404b87d6204a024c01501f62a5200acc6306f5003e2b283ca80130154004800f0131004e70f8dd905fd003e026800f0012004c3d383bd001202e2009c009002a1e3400785670092004c25a83bf0e361bbc254879505421ac42ef83a7029e07bc3c040138ace004c00ac00f07720edc024401380120872007c00f01460cf400a82cb054a028c3db826a801f054c004c013001e002404b804f04e6266419380bc8027003c2588013084203a2009c097009e012c1394009812e013c00780a304e600240b083c9133100261398097009e003c004801300ae012c1de809c80af003c02b8097009e02840b680a30012004c0fe807f018223ea050c2730146056c09e84b11331025e009800f078a00241db809c809f003c05080a3009e025c75580a3067a00540f640a182ca025c0508287067a0b7c00a82db044e12ea050c2df05b22a8204bc32f012e145421082471a8d025e04b842104a9025e007833b066a025c1e483b3078a02842878c3d12da10ba050c0a304e60a5c15287b6812f004c2b0857b04da00240504057864e003e0bf8049001e0f1c00980090dfe0122007c0130092150c2af8421193a160416d81a9001e27fc07b80a30012015c0a28097027a05840ad820d0752027204bc1a905b605144ff80f70092028c25984a7093e025c0ad820d0752045c0f4841b02b1025e04b816d076a083204bc1430146055411180970dd21dec3a087870e221e3c01f82530aba02ac061820f053606345fd409785b6110411782830b921bc43c1879f007e0a6202bc0490352028c19d83350a1610cc1d4815b027a129c04b400f80920024007818300ae12cc2568195029601220cac0490012003c0c1805709660cf419a84a50a06028c07b807b00ea150c2af8421193a160400a82dd035a09cc09e895d1969060e06f80f682ff012405c81658a86273204bc159012e179205cc099067603dc051815b02ce0584024855f0352003c19a82db009a054c3c68703054a1ec410a826b075202e43c0842f083205160a2830d062627ea0a2c24d176d03de07b814482970ee413b414594720122074c55f0a860b7c16e80e881ef0124051833d002a097c07b84e7013103de024855f042a0b7c16e854901d314c42c085d2812f17240f44049809203a405182df05b209cc0a9854b012e197c0258167084205140fb826104920b3c12080f6828b03a404b8421009209cc02580a30cbe059c0a9833d066a0b6c78b8145059e07c46c68a13014d05162a582df05b203de3f4847a812f0124074816502a50126074809701ee0654051833d06760054024815d0c0a305c44a81bc809303a404b82730cbe10840a281950a9a0b7402482df029612fc2b1822b0a6216040cf414b8cbe028c0fd8084812f012407480a3067a0cd404b816704b6130c0bf85f70a11025e02480e90146025c0b080bd814609cc546804a812f06a40248259028a06542a680e905be0b7417b8273009610842988581012e02f438c81830cce1ce205ec0a303fa1084251821f0f9a145c3f482cf11f601fa04bc2730096025c2e286e911321a9c34680bd0946087c3c387e30e4502f60c08710812f028c139804b03fa1bc43a482571132083c35386b10bbe025c38e81c9007e02f40a581431889025e37880a303fa1084251879f043e1f343968517012e1fa438282a31935087e004801301831ca404d404b85021e92024c25901d206a405180490aca158c11b8241097212fc02581b10182092462d40c18146158c25f804b0aca00f40608272809303a410f804901ef26641394049843e06540a2854d05be0b7421085310b0203a4051833b066a004c12583ab00960584131842d01ee130c29781fd09160122125c1950012199c384421f807a09640a28195035203a4051833b001e0cd420283a507761a9461381b10526128c13980c102ce0924125845681830a5412887a90dda1dfc3cd821f01560bec22c80c10bfe1a34610847f0b520e52128c53704a2171c2b4878304ca1bc214ac75b0ea21b9c055825718762262149c00f0d4a03a4051833d066a))) (q (ReplayFast.packedGroup 6 0x32bc1be8321008e26d4178800509d503de07d887d00ba0be407b8515068e02b40d883271e2e06a422780f3188e13920d4c355030307f46ce40f792a6011c4f98ab503620c9c275898d000a06a45c040e799e6039c28a806901ed05f6267883d16e903de48f8a4a81cf01a453040878002021c6a1808700021454210834708aa22d422a891b188e3672056c91f13bd021e043832101cd021e0008087015a03dc4f9894d12a2050c0aac35b1d461d2c330814f97ea17aa07bc0010362038c4298046815b0c2c07380ac81df144c21081b100363c5c3eb40e788421154653837d08ee11bc0078ccf1a0502b61888cef13e5021e00080870092108422a8de9110e292c6238f1c810f021c05640b99d46068c69b8046815b33cc53040878002012603c8ed2802733bc4d140018172004c024800101d602b2009c013000202e418682f9014603fc0a789d503f2193417381811d45012605c800100260c344908e2b08ca06041b580d11d463c6c4ce89d501fa25544d34013800202e418682f9010e00a4068815501ce01240518013164209a45ad40e7817200040758087015b050c014830d05ae24840778e2b01ee119c234866106c62fd432a8bf91b7a104c0c780ad053a039c2ad85fb0bae1a5c28d861118a60f8408a4155861a0552043c00101720be404380a301fe053c52082f9014603fc0a7890508560c34715804906d6070c068414f861a053c2cd80d0810f000405c81f5061a38ac1b58e37148203f44708a1a800302e418682e105f208745988087014600044ec8d311b09021e170821d002603ec76e8b5c80030b84186821d00520b5c4908e5902fa193400082e5010e343a0fac32703e9030e07e8a9a8173030c05c82f9045e028c68680ff16b908be686824716b905163308144827b33c409e40c399e602e605c8b4105f208bc4e780c3167603fc051824b05f20c4407f80a3167e23bc4758e0501622c9c51d80fd12aa2a3a061cb3f11e210ac0618b26845f0be41178b3b046e094659d8b3f01be23c421580fd01a22a3c00c8229811a133c114424d964e2cfc0fd80fb151d08be17c822f11e210ac22a8b270c6e2cfa067c0e1019e33220facd79068e2a9c43782108187166c00483810fb502e60fa80b9018610ac51d80bd167d030e0fa8b3b05f210ac05c8a3b018623c40d9823681870be459d89cf147603fc05180c304972cf45938ee3049303f454741f599e602e410b81f505f2092411b41f58642241452081f516b909260b78247803a0e1406a8c15045507d6264850f1b0e0d1423a884b06a607d211bc0ff014507d60b282f303ea0372061c31107ae10ec70286610caa18c4742847d018507d6003819e83bb049c2698cb9001a056a061c4d303c60d4c20a850d0b4e30c40fa8422817302e40618217195e0be459f84c90a1e0774117c0a301f635e454741dd995e23c4593834708aa166c62384e08173030c67989cf062223bc47584ed0171030e0ee80c3167636645ae422b81fa2a620eec42b0186077447880fd151e2cfc26480d10032036404682299abe1ed20eecd9901fa077454c40c38186273c68689d8818713b40618b5d02de2cea061c311018603fc011422781ba0bba111c59b10f5087e2208b3c82e711540b9421d836a2912109ce6d0145084664a820d954a318471a41e583a224645f58504836707940d9893283ef0d440fb40bd86a613242878e4d017907f66b8816083f70fac0f941f7889e0f94641834703c30564079c34703c203ca09bc243048204dc75941e18b2a219a079c0f31a9d077606c8c74839332cc0de81e103ba07220f4c2751c1206f40d48c028393360477f4013976219845fa802517f2195401488e508920b5c18681c90026241c17e8467009e156c0c7868317fa19dc1ed869303d220120fac1030d6d07b60348a7683d3131c24041df800a373a0e4c30d107610d20a5c34f02ca052a0e1c0190056023400b817501af133c04b80d6833f121c26540d79b52035c122415b83c606e20a5c34f1c9a30340ac41459aa604aa051c015161600540a280a31382232c0a54145802a2b7208bc91919ae011c137800d02b5005600a819f1b32051446f83250362006c11d8047022e3c446c84117802a067c6cc814511be08ec08b41a9836207d40e581cd105d045e0d88d1d1b260ccc0068695022d067e05189c7028a350c00a419782ca0fda004c009051d06560048c08831b002464c418b801224a20c1c00916f105fe004858482f300246394165801215f20b0c009182105660048340802f002400b4145802a028c0a28d9915c9051668689c6827b1984748409784de077c0dd40158146005404b813d1605025e04b801502b205120adc1b119ae001c23641598476145446284cf107a2bfc07e8d9f06f505562cd814e812f025c00a415392462c7200acae5014605144dd8015061a2b6a00ac0150b362b6c0a7ca190cc603ba00acadb1c560dac49a8014812f0c34051809700a102f6004850f09920d1c43580bd103a14842438e5308c5051606881451606028c4df88c5029708ec28a84cf022d05160a280d0827b04f44e34145861a39dc05189bc827b0c3473b411783620c9c613800d005e06e466b81cd014e15b467140f7861a0b5c077891d0cc605f400040c1837a0ab40cb4045801a335a011c02305ae19840278661008a) (q (ReplayFast.packedGroup 6 0x2a62d180bf015101860bd811f00ce0d2c10b84c9034a143c2d18e4d00c2079615c8b3c80c3050c276806103c73b445214061862601820d2c17b00ce168c05f80ff015102fe65081c101fe3b443048a3281533b445804061804237c41ac86610cca2fd42f480fd00be018472580a9053a069405f41d9868a07b41fa822683930e3c20f417b9bbe019a0bcc061071e3afa08fcc1300cd03366da8039019903a624686bd03ae391c066cd7f17ca15b410d40678086019c0668b471db20d4c10b84c90a220764480850902f22ef42d9848f044603a406281e7023d03360218067019a132406881e31c12081a066c4c90a22085c066823682f310540f24067800a010c03389f9168e350c6e08b9a80cf0014021817900ce081c0288313034d019e002804302f205ec10b81c9166e2d242878066839303f46a18aac82f7010c0bd81c913f237045a341c98876069c1898e6700a219946988a3c82f7010c264817b168e34ac5cd417b808605ea0d3c0fd135905ee07e816f155905e6021817b02f2069c5a38b4901fe084a0bcc0eb01ca010c0d389d1147a2d1c47a8178834f010c0288313121e27820bdc04302f605bc59b417b808605bc4878b6a82f30c4c16a80210876381452986630cca0444089864d0bd23a241738e4b06da069c0d2817b1bb5001671081c9000a010c4af817880db1aac03641c9800a085c0bcc0bd02f100167108004832b00c457940178032005a002c005032a010c58381c901f62aec0fd809e8393010c58380ff176906560028217064e065404081c903e908c607f8b468393028c10b804311ee072407d8a9083eb085c0ca80d080a711342218bc4800b38840fa8043000a2d140218005168e081c47b821700a5001603d8004840f03f454841f98b3622a20c9ce33048d056e13e8c4e8087010c0c9890f02b6010c2648511032620f41178001161a03ec560415b808613242888193107a05bc2108001119e03340fc80fd02b507e65d084c11401079e0978af483cb144448c8c310cfd065628881b1064e3c5c0fc41938002027a066c3531c9a081a02dc0cd00b5047e28881d103ca24645f58c970326047c4b4415b955e01441878cef135d047e3258cbc80a70364193808d0032143c08f8c15070e0ddc0298279122a302c29885b91c8a121c6658647066e3a6a029c08d01b2006404d8c1506ee0c9c5b68e7d046a08c414583a300a6313c1e983f502ba305a091c58d080629a204bc10d0245010e0008043032a132404b40438002132402180978a1e025a021c00100862b7c07f824a80870004264850f0086025e41e809e808700044e98d0d1672092c28784c9013e010c51f81e30cfe056c04b81bb0b0e003475c85b88367046c75e41ad9cda2a4a0cac00111fa10ac00c824b099203f404f8211152505e600c802b02f2143c26483531c9a06cc06c83271b26065435281ad03c6141c6e48073094a0ac4424845707a5065600c802b02f2079c0ca424b80022d420cac02b1b2604cc665411f832a114c08f834f0a1e0cc43de86a3085e3aec2d783971996313c25e84c3091e3a5a123c1f31a720fcc1fa8c4e8393132413a81c8845f03f407f837a842338a43da827907e20e1c108422981fa26ba108c523044a32c41fb4017811a005a0f6c47902b107a60ea81c781fa27920e1c0fd03a9067e6bc8a9e82ab03fc5c7414b81fa0e2c0324117899e382208ac47105dd02fe0e380bf022902e64f5807714ad02c61a383811bee0842033c475068a0c8417980071b0e0e0c264819f0296212a027c3471929008e3288986800b07446a2400180020014186805100ce008a014ce29008d008e17c80a300460004002830d00a2004c05c40238002001418680511cee1084011804f01fa00a40ea404f8026282a014c079023600d406a8c6f02d20cdc16382c10592215c43b402380020014186804900a1004e28a80f6800b00040148013000a013c188887d0046350c43e8311130a26240aa404f8052000400282f9009e028c07d80ff0642358c0438d990036262c0238acd08be045c0f4404f99de021c6a18cef008e21b407e8d408053004c00281c3062221f40f6802386b60c4401482d70cc2008c32a804f1bae02c20f6c947128a21f418881548387000400281c305f207b44ef8237040b216407e8c4b135507b617c8cef046d070e21082f9129227c467780a301f62ac45d38b6f0032036411440879a86282a009c001010e001400981c303da350c17c80ff014602e603c80b883db350c75181a303da011c03c8d368387070c6a182f901fe028c07e8c771449070e4488d631ba229da009c087000a070c6868001002603fc102422386a206ac0d780e8840b000403b8a0a8387021c6868001000a021c00980ff14ed004e17c80a31a8633bc0098a0b19de070a0fec641040d070e03c81cf01fa011c44781d4810f001400081c3010d07e60d8851503a2356448c8201001a001c14f846c8387050c03480ff14b906a607f8ba6810f001400082f90146021c28a80e701ef01e44928d1f039e0034102806f00d60b1c195811b04fd039e52e8887149603f4056cc4b143d021e53080e3008e073c03c8e3a800b021c000823b05f2028c073887d01f6001407b851303520d1c11180ad12362a7c0d881d119ae32cc006800704f611b20d4c953022e27ca002c3431bd2) (ReplayFast.packedGroup 6 0x11040028051061a02fc3ef807d01fe3c4c5e040bf9b82028c78989c8809b2c1407f8ba880870134032891f009a019402189550086013407b8b5b01fa2a5a026c04d1a12013404f804d02ae054c5a84057869a00dc22085a90cd21984624869d0c6211f427a830906520722026c057008600140b1815d068e055c07385bb122e30f47548123024a13846268465009a02fa0aec1e9008600140ab815d0b763aa40918125189a00044e8415d82ae07a402b85a9008605744ea80d110a2085c45281eb81fa269a0f4c057088216a4002816306260d5c331864d1d120b9c23281e9187a138a0f4c143105a205c1e283c3075a1fbc418882303d61a7c0f741638086015c2d4844102ae00140b185bb1d520494626816780022cda0b1c82d00020d7459b80bd989211f405e412380ea048a0aec0750fd5039e22080e6824716ec75481251035015e021800500ae03dc5ab40578086015c091415781ee010a091c0f701a1015e48f8043088200140ab80f700ae38dc4ed405796be0f5c1898e6718ba198c232867d01aa138c6fc80570245055e07b8b4080cf16ec7548b348087010c033891f01a1019e021806716a2027c0a9c8fd084222940a0c0fd152504660028b5680cf02740334113905a3854404411188aa07d2033c04300ce085c4848b5b01a203f44528a9680cf010c0338a4101a221fc10b80fd114a286a033c1410086019c2d48441000a030e0a180d112de20b43f5815d02ce01fc0b187f3101e00f43f781130222093c3224067800a291c002806700022d7c5a681190185019e2ec891116be019c4ed414180862cf40028043168216a4128800500fe1fac2dd8ea9166a0342021c043013b027405840e78b52337a04ec3470b3635ac692404399de010c04e82c7013d0276021809f0842010c04e8a0110c62294114409d813a0014210804301ce05044bb8bc9114a03f4561414180a20c3c1858421000a16a40f4815714da25cc16188a50b762b0408781530fe610e406a8c610282053c3f78d7f060e00fc25287fa83d316a4002843d03d225bc3f5882d01fa057442f8a2083d316a40a18005058616ec3f5882d101e058c0ae87ef0fe6093c0898111185900e601c8be482a739943428e3c81cf2f344bf80fd1e090276021824b013d010e002809d058e010c10d80e6813b001404e81530087091c6e088d506ba19840f48631011a019445f84cf170a16a42118103182e0cc402142479b8227aa0a9c09d02a6370446a835d0cc22fd4318824703aa03f45048e3d1341091e2108e3310be07cc7848d4702060fd41f981c1189e018c4204153800a37044388a0d189603f44db409d84360274073c35d0cc22fd45b789df149603f40698a9f0206305c19b8d6b02a637e204ec21b06ba19845fa86650bd2039c04e824710b2312a04ec4cf000a25bc0108c6900be070408181b91e12101c1008011000e068c02080bb02da027462083b91019092e5d0894301fa312c557424793e203f44d5414f829e091c2e885c91061091e0a7880f0b8a202a113c31b02de05fa10fc581050a168210dc44708822e92109cd570c59082e1898bda84132274104415582aa2bda01cc0391a6903be19280ee817b0d3405e401585f200520fac31b113507b61a38cc48203114c08041e7863621e2004c89f0011078e18b838882af2ed40ab8b9a82a3204440185c702a1074661882a70a0903a607481d103c614b4587410583ca297c58081051565079604b8a2d020e287a074c0e90bda2c520f1c445087a2c320e8c44d1246110458b41a5876e0c0a0c9c193087a111c5a9419396b611045a841878646110c6e9417f9afe36e4122411f82be047a0bdc309075a0c120bcc387014905be2b28c8082cb087c095415389be0594357414f905a20a42e38808823f21246bf8c7081d3082c0a940bf8882183205ec037129e0eb4184404389ca1abc6b540058992143c002883d017900160028043017e2d140218005017e2ed4264809f03a2382407e8aba817f143c26480bd107a02f4264800518262d4407e8a9304ea06f40068db4817b001404f401f806e386426d8084800b007c0028043017a02fc4e88043000a18944f040b188aa02c205ec01f042e02fc05e80430992143c074811f1bd22cda08fc62502de2daa074cdc1107a034205fc01f06961324287848d0c8e22cc0bf40a9871e0972033c0ff08760c4c73380619be219840a78ea6803f0014033801f00c221a41a582170992143c24688b301520c2c0af8e47048a15b410d81af13a902a62d189f113aa061c0284061817e007c033821700c203a408f80a90b462cea054c34b06160c0428880a8823f03a40bc84410b462eaa074cca103821822030c01f00ce01846ef80e880c3007c033806102f6290205fc01f00ce02fc02e8ed1023d05e61ac866117ea3584634411f8b462e946e08b5a81d3168c52e40bf80ce007c7688ecf14e901860c38dc0803f01840bd8067000a047c4ce834b017e10ec1eb8ca1091a070432385a71b6a0c6c00f81791a4502fe76889d6815303a4650406182f6019c1a582170992018420a843b07ae328428785a3091a070472686470b4e304c0548c690be62fd434086610846399c06881931dbd02a610b80d101fa064c50d406182f6019c1a582170992047c03084491942143c2d181c11c9a02a40f2860903c5)))) (q (q (ReplayFast.packedGroup 6 0x76205dce23008d025e19b830080ab00e404b80bb084204b41c280e11c4601541fc80f480ab213c1988055182d038646480e11b2d04b668383151cea0e641cf8ec71aae0fe400e884f070a388c1988f0700aa04ec15482b10271015600e8315070a253c1a6803700aa023409681991b86089a09cc2f105ea0ccc67b82d30b150376046801d170a03746e141299c4628c208dc1770371025e04b8d43008d037e2b18d1a812f025c578822e812f02ec21080c7012e037c63b80fd15a5037e04b8e910cc203f45fa8c77144a22c400e838518d2117c0e08138818f0c5c1a4822d0736114c180803b01be04a4496817e806b0b1c03c811b19ca00d40638d2f0016302a05dc0ff0176028a04bc515012d02ee000801d1a1a03541c28c15017505060e78d1f001a01aa08cc04d0afd037e1a48453045a0e6c67f800318ca0aea05dc0fd157d01b61a583150602144c246819b11660332020ced10081017e1a68037073e0e6c03640418696010418d83008083144c246834b1b6a033400581d703a222cc282833f1cf500e601c804100be011a056c34906360c0415c405f8a2a15fc02184150295010607f8aea807300e410280ff137d00e621080df01fe046428a8039118a229411740398a2a000416380ad004203f40a086610cca2fd42f48c6900be070408182010346010405d82c3022e356455688a3002200e20a0cd5312b6229455c40ad81fa221c05641199606254c07e8c4b1569037e07f8119000203f446980de823300045818d071739037e5568d0706f5030e0008b4680eb030c03a80d102aa050406f832702320d1c2cd8455081e0bdc19b80088233030c0a7832701be10840a9860b094612ac70d8eaf0aca0e6444b85910231053e2108001168e23dc07e84cf029e2a420a0c15501a2001447e8421028204440ae4141899e2d4447e8421003208440a0415596aa00045a581550185024e7178b8480970d1c22a804b012625f4623837f1ad9057630b835500110556710851680eb00ac03a80191c81053e00c82108187053c6cc80c2829f030c0a7812b1b6e010a0a7c0c31b32030c0958043029e013c00088f708562d1c07e80d1114a2a420a7c0c30256010c0aa8b51009e030e0ae8caf02ba053c0958b5516ba111c1338a451b6e030c5b1415d96aa2cfc10e80011696230c0958db716c61104061ce2116ce16a40614157858a0afc122415581fa06b20a9c22502f1016602c8eff0321053e5aa8001169504362218a4113aa0434529414d862a213c00e80d5070a31ec1968efd05e9006e69480310632006a0a3c563060d048e6ab893e8233181c298411380422392085c4c51b8d041e0008bbe81f3213c19680af0c16127463e401b80362cbc1d58b97065a0c0a00dc93b065a006c18c8e8f05e903a618a8e74812f358c23a83750642158c2af84b8809b3434012c02500ca247c0268097004a02fe07f8b5a812f010c026802515c5018e0498c4e809b0094032891f004a025c05f802500ca009402180e908ae013404b800500c6169c00087df01fe2ef407c81f11e1103e6404814f029a1fb406c83b5079239d403e4097809a010c22b80e9004a2c3c3ef80e7012e0192073cf130145025e469807c809b010c0128097009902fe07f8bc8812f03fc531404d8cb22c5a012c0251a120132033c38f08fa0c1a026c025013e0094026804308ae025c00281190b521114033882c812f010c22b804d088a009400280630b5203fc5e64063822620b41598c3d1d5222ac43a820080af0c6c73a404d80860094684845701d2001458985a9105a16ec7548b35013d009e1a384e31ad63a92012c441008600140268025004e015c073800106ba02e406888f70411015e02e8441000a01dc02b806901f20d7404b80b900c6278205ec35d01730d3401b85a9088202fa02bc057012e02e4031c8850415015e4e48313110a2472013c025009a11040028027168216a4000835d166e198401b834d00c5009e2208043000a05f42d4806906ba198431880bd16d600dc1a68057004e312205ec069068e0014268882d017a24fc10440f98b5211040518037069a0d7405fc66100c7015c6248631004f070423e8c4d1c860c22012c04d068e11040218005017e16a407c80eb020e03ec26887eb00fa025c0128d7914390096220835d0cc218c45fa80010b5223940868025004e1fcc0318423084a215474c81c507be15741c9880f0cf60ad431941078882025c051844104760d7433086311456041c71e809306f5041e4608cf50316313c2c7832a812f0d74331864d012d03e6021804d017e1104021891f15d60d743308bf50c62292c7658e3d033e277a05fc00502fa02fc073c9130412034205fc441000a02fc1ae86630cc203ec3268bf5012e295c5548ecb1af227aa04bcd211d42210a026c4410086001422b804d0b5220b408985bb0b7a38542da8c3d1d5208fc11e829105622004295852910561ff43f8820f012e313405183a3092a0ad40858107103e209c756855d031e17e204bc4410b5220b415887f10ac208ec09180e703ca025c6e08147107e266a073c5290a3e023407c404d80860014073804d02a62d7c07f8ae682a701dc0a9815501fe03ec0ab415382a605520abc8d3159d054e58d89c9062631742328df91c5208ba073c04308ae1104002804d01ce048e04087de81cf) (q (ReplayFast.packedGroup 6 0x27418d8a3d11ea019204ec45b0fa61f442ac85770b2e146c31e85790f8a061410f87c2812b02544aa8a90812b064c210831b069a355c01b8367127a0e7c1cc84910912127c0ab80d502a2054c0528e950a6208842c88ee70a4901be41c811d1481015601a8039000201545a3806f1da22d7a037c001168e240c47f814306260d6c33486610d3a2fd40808a4100cb02542f5836480ab00d409580551cda08aa02ac44700720c4c2298035000a015403f8e670cc61934172836b0742035448685a480ab00d401c8453024e0344759835100020c4c2108e6d01aa04cc4568157057e0b14423819d00aa1a3c5a6405580020d6c33480fd0d3a040454840539b662d1a01ac055006a00e418982e1084201940c6806f0002031c0298e670cc6027432682e505ce0dac2328f1b0afd01be06380a305c203dc03c81cf099e1f640dc8925028200340bb806f066e1154070859b04fd03861a384e908120dfc3dc40c7869a355c0a2406580aa00d401c80e101e6000403280fb01ea2afa032c039006a015407080f300ca011c07d8c13025e031c2578ad4825f12bc56b406580ca12bc07d8ad281e703cc02480a2822b0d346ab817281e70c4c6838ecf16462c7c1ad80b9164903860708055006a03cc0008b2b01f62afa079cdb300a9038602a842102e20316051803700d902f64b68b88810f0d1c1a483e5063603cc49b82e880e71454766406d9b62028a01ac0550072108403680350002017407f801301461efc043822f0a2a073c78389251a3e076c10980ed000e06bc66a8200806b01b401a8115045d00d6000807312ce03f455f8035008d01ce189888306b6198c32682e506d6038453c406d80da004c05e851500020b840398025178501ce1a88001039e347c0068073025e0da205ec013017a14541a680011db23c1c49281db05520c6c0bf856d1cea08d40d784c30732056c09d40bd80023b64043c515039e3c1c0ed812f026a293c11180c5154501b6043811500d9021e0008d07177d01566e0803980aa021c01c8005167d00e602a808702ce00e45a08db3167a04ac0b280bc8073015403f808700722cec769824d15b5038e063812a810f021c02a800118ae37a45a5408780aa00e40008b471c462d7202ac055010e038c00089ee81c7021c02a803913e227cc28a8991004a27d2043c03900aa021c67980e2824700044fe40e3800227e2043c0550072315c043409d8a2a0092036c3711631015602a806d182600140008b9c80db015401c842119e60004002806d177d015601c842100aa038c04e40f5895e011a071c0e30002048c5ce851503ee03d2091c0e30092048c58280fb156e12bc5ba412381c604fc0008123069a051628a8180827f038c0248db316062eb40638bb281eb00945cf40e3974e145407a80011b662e6a04ec0550072108404e813f01c6297451680fb1d3e287a071c13f00fa00040718515123e0512079c44f190603ca0a2c515173603d418d89491b62002c00187bb190e036c52a40e381c62c0c5d3802111ca0c2c5d68001173a04e66d8813905d104a62278cf881c7038c094413f949601f40238021027e2dbc57587f512360d1c472806507ca0d240f0413f8a2a04a66f287cf0636028a04ec42100720154094813f0a2a027209fc13f0251037e06f81e6827f0e0422a80d51caa13fc4938ed500022e740238ef9063604b60bb8598825300045cd8ba70a2a252415c80f5804a2eaa02ac039025a015401c80f508420d346ab81e31c3a0c5c73a8819073211dc65540f5884203d208ac203146103d607a8d071d8e2f7458c8bd9018e2f7a02ac03900aa04a408a83e5089e306a094c0550b12108434d822d001a0c5c1cd8d6f1a360d241808385015e12641e88d8b16ee04a209cc00b09d5015601c8055025b33cc08ac0011a862efa02ac0390842015205acc7f09d6073405a41138aca051a07ac475062a25a41808dd080ab015407a8d43022a315c089411598ae29dc5ec8acd1cca2fd4330812d06b903d607a8115022631fc275898d055a02d605a813e822729dc5ec8113163104566d3809281eb09d426781bd001a03d40f9833702dd015602a8d4318ae29e202acc771a86315c5184039807201544ec803900aa273c0008e2313a1037607f89ba80ab015401c816700720154000820701fe31dc05140c78172220202ac0550072031c06e8249036609d406840c780aa00e451d807f018e037607f8ada818f03f454780c70206034c5fa8144818f035460b8ebd02d605a419b81bf0292029400183a50349015601c80550d76108406383171cea253c2488489069a00dc6ab80850d72373402f80dd1091031e1fc8e23062e39d41cf8ec7129e0d3401b88f3070a035405783330256145c24c83d51d2a31ec0528ea900221f544068ef905a502ee1a284cd1a2a045202ac03900aa388c07f8ae480ab0154711822a80ab388c21080c716c610ec1ae866117ea034478481c118d2291201cc03900aa02ec0008d4313f902ee01c8055017504b621c814c8177108405d40f5862a03d205dc0bb07f204b44d28317003a09e47148e33066e0fcc179830119ed04b609680ba81270b1c13a8d7d0512153c049412d98f6213c1c280d5029a002c008832d014a05ec1108b770922089a04bcc4b012e38a2049c59d09ae024a07ac4cf04ea07cc0de833702ee) (ReplayFast.packedGroup 6 0x299a025c03501fe299a024c03500460194018804900ea014a024c02300ca00c401a81b10092012c029c06d1465012e01181b1008e145418f80310226085c03d808900b500e601c805301f6011c01a804b00c601bc50d406380460c7c0188113082a011c1a38035042e14544638d47009a163c0318a2680a700e4021c043082a011c01a80230a2a01346778a36807300d4023801b0096264452185150071012e0008047099e00d451e8515107a293201cc0250071010e01a802300ea28a201cc047004601dc01a899114f500d601a8039028601740118081032a010c01a803901fe030a021c035007200040a1805d00460204021819500020174023800506aa23dc004c00901a1010e02380231b6e0f9407d80d103e62a4201ac0230072000401a80ff1e26011c0a1821712ca14541b488a516f500d601a804300ce0c2c1fc8023008e000428a81b1123e014a021c0470072001400d804301fe2ea407d8b7503f62ada021c0470072085c00d80ff0086252426780fb156201845b74043808e00040a1805d0036008c041835d01f6012c0398031063a02540fd8ab9156604142d48042812b006c0118d791099020e00d8023088611345cf8db7175d01ce023801b16d607ec556404b808e133c10b801b07ca264449f8b6b155a0e343da40438cd2198434e86311a26012a01cc0390086028c0118031063e01740408698809305d4024406780ba0142032c0390145011e03281430046011c0008067010606545a5406780ca008c7898023008e230c028830b036203640ef8d7701fe041a032c02300ca039c0118cef00cb008c03a8ae4808f006c0328b030352011c00d80650b262c0a032c01b004633bc59f405393da2dea025c4f300ce1092024c49103960682021c04301ce008a021ccef004500e6011807500f6008c67680748037012401c8001003600145a540398046010c0258039046d012e00d80231c420004011801b000a32bc5df40498046010e710801a8073006c07780228037008c65780231b3200e400d8106807303fc011801b014600a667780748037008c6cc8043007200d40148bdd17b22c6407180390035010e0118d9901fe00e401a8ae48073008c018843700e9006e01a80810036008a01ac023006206c46c98022805336dc011c001006a008c01489fc804700e401181fb006a000401489ad008603ec051404380722a9c0114039806a00040148023008626b4014803510ba085c01c4043806a00a400080fd13f100e626780608053010c0118053006a00e4449804901f600a44da40499126271a014c3eb005100e601c803500a6010c0248a2305c202ac17080ff0a2a00944e540498086008c0298039009236cc028830b02710126021802300a600d401c842100922694185803b8d0e00ec001800b06920c040db827101b605fa024ca2300a200141cd8349006e042404c8308808701240118053006a00e4210804300ca048a021c12305c2012c0398515008627fa025ce6d009501ce028817100e6282c4fe8a11061a10ec1eb8079058e07f450a80d502d2040c50b88351c0501ce03c82c701aa05a4090812500022174039404b8002069c4fc40498046014c01c804900960c2c04b404b91060142024c02300a600d401c842100920254185804b00ca268c4da845501be28441f1810f0702035450b80a907990256025805080cb0d1c2cd8455081e14546b5404b80f20d3401b8e191b9a074c08a4049806a01240e18a0a809300e4029803505c201241a4804a8093008c01c80530586341c01a82e100a20c2c1808049009714540218a0f01fa26e2024c30b0046108445e888d0016000c06d4023800200d44f080490046014c21080408093000401a89e100a6012404a80468093008c024808d12562e142db81288047008c01a89bd01f626a2024c023006a3c344de4023807200d4029806500921084011804b1bde3b542cf892680970b8400287d907d605841aa804b0a2a0094439404980a6019401180490419008e73680530072108404e8035084201944c880b9099e0d1c1f28da3071a317c1bc858f004502e6000885c80cb0194023409d81723c0404e40b980f2027602880ad0519019604e8e6d00c902ae28a8025141d027602980958a2a0462032c03503aa00d40e34053806a276401a806513aa014c4dd80fb134e01be0fd80d080cb00d406e8053806a2764029803510a2108400089d102220342029c03513aa00e442882d50842014c4eb813d00ca070a029c03513aa00044e88b7d03d500d601c803500a60b84189809506b5014e01a805300720c4c05584651c560dac78d80d080ab0d1c0948189070202f2029c03500aa014c01c806f15c22d6c086809d107101be0c382d5084203fc73388bb15c6198c685822f00cb13140688061842209d47244053806a015401c806115c20c4c0298de51481014e000805280c320dc189806500de03fc73388b900c228a2037c0ff0189019618983fd1c55015601a812b00aa064c01c831300ca399c331864d05ce01bc04ec12b03262d6c733866500022d1c189800516be02e46988a4080cb00d40958055032600e4032831305c2399c04ac6651a620872032c0390626000401a812b00aa064c0a182e105aa001401280eb1c56399c306836b06de0db406886630cc203f420083fb12de2fd4317809500fe))) (q (q (ReplayFast.packedGroup 6 0x44210805d00aa02b418d809701f601bc01d809e80bb0104007805d1a1a018402d84c1018501860078421001600441f6805d068e113c1c08c951bee2e2409b858f189e04fa020c00b0082070c020800b002239b407f80488083010407f8072808303f4020800f0016004402e8e6d00c231a40e08d59001a36c4686806709820252030c04101fa002c0088e6d023a10840308095015a352c033407381fa0dec020805d0192027a020c04100db03f4032404180160044736801781fe0272007c0170016004402e80f3020a003c67980c6801f24c4260805102020c2c2278381001e0f940568cff05d204c4020401781c2005c00580111cda03f404140618842022a020c39b1ade22346c58ec48043002c0088021008202ac1c083e5089e204c092404181fe00840058011022239b407e807a802f03fc07a400b80160184677804100ba025c07d801700dd0186030806c802f005c04f406d80ba027c00b822e80c333bc005404189aa002e03a800b013a03fc073400b80ea0174040800a804f0ddc020401180ba01b4008807f1da6018400880fb01390046039808f00c239942f7864d0be201b421080fb013e009c1be83430022166c0fc841102120fa2008c4210232004407a402788420174013811901ea031c1c08455124e3b54698814909fe3be4185812c804f009c55380be804f166c28a802680c301b4030808300ca224c04f406d80c201f4046808300ca1454012806c811b3434041407d81fa038468680fd011a0382039c09f00c201cc03e80dd01ee2a9c07d80da80fb018407e807280c301f4089810d013e38a419f806080fb032c03e8093013e045462580e6812701f404f805d0192039a03ec09f00fa02a402e84ed018203ca03ec0a909da01740528103016e16a421e807d10be024a03ec07d08ae09e42da87e4814b023c05480d30be61a0405280b781fe02640878c4a814b0f5c60c408f813e0334024805d008e032408b408b813e00461c280d518f6054c008808f011602946558b77044202da066c00102460414267809f00c22a9c0ea80fd0095032e74f809e8153032c010812501d6145401280a88197008406580fd004233cc05540cb80ba01ec0668385003a31dc06580aa819b31dc07f8110816f04d412240b3839a2be2046c0e70a2a009406f4007811a073c68f81db0426001c6e1409180d20402031c203013d011603b806900c500f66ab834d124a347c78380ed000e0aa409d8235016602dc6208e7511d2126c4194021807a0014041802119e603f4070403d807a31dc0104041873204ca01ec03d000a03ca01ec03d000a03d201ec03d000a04f201ec90f013d00860a580451da200140798091004200f400282d5008a0d2c02e8421023203dc289848d00820334041810b116502460028091008a051466c81048123011418d800501ea017407d80ff010603841f58979047232341c0834b0602057c048811f1b1604a41ce825f1ab9052e00280c68197305406587ca808b001402280f2801726540058d76808b031c02e8051051a06c40228d9282930a34028414782ae05b200bc0d902a6005a020c93100a20104146414580ea011a0a0c3eb02b103c60cb8158802f023448a823904ea03c475e852702ee328c1568016822f03ec0ea40c1899e09d408b80c110bd005e671801681e3023413a82390f8e090c12080f0819309d4714833f047206f400380c8816b02d44c640c9811a38a4784827904ea0cfc1f981cd01e23af40de8243019104fe4b48138827b03ec041412f913e04ba09cc89f028904d60ba8d6482670fcc74040619d3e0182066c513019904be2678d591aca3442000c00110c104960008bd482470004431411d8002229a08cc00112f504560008972813f000404f4113800225d2088c0011625043e0008982821b00044bb410980022342083c001111504160008a04820300045dc40f780022f4207ac001162103ce0008b5481df000459c40eb80022d5a073c00116a1038e00088fc81c300045e540df80022f3a06ec0011791036e0008b0e818f00045d140c580022e62061c001174102fe0008afc817b000452d40b98002250a055c001179902a60008bd6814700045a9409d80022b7a04cc0011629025e0008b0c812b0004557408980022882041c001158901ee0008ac680e70004561406f80022b02036c0011591019e0008aba80cb00045494063800227da02dc0011769014e0008b44809b00044b0404b80022802024c0011385011e00089d2808700045174039800229ba01ac00114d900c600088888057000453240238002267a00dc00114e100560008a72801328fc000c01501fe00d402380050062000401183270056002400d8bc11b62253c30584a3004a2f8201ac023006201dc00a803901c600d201cc023006201dc00a8009006a36dc05f4035804600c403b801500020024118401580460c9c018807700ea011c051894f1b6e182c251804d0255002601180310056011c10b83270012044c1a6894f1cea12241cc818b030616541bf84d88013002407d8001004600c403b8d7915210026018802300ee01d4051834d002a00d43df8009008d00c601180390062010c0a1804900a62a7201cc0390086000402540538002105402380230a2a06c4026860b006a29aa021c043009300e401180350092000407f8a751b6e) (ReplayFast.packedGroup 5 0x12019cdcd000900c673a8004805f00140038838805b24f4002402b9d9e0012013c0070109009600380f28047001c075401b800e039a00cc0070145005e003809c802b001c0324013800e014a008c121000900361a68004801300dc0024007813e00140038013000a001c1638079084204640e781ff035606bc633807100d60ce40198054800f0014003800901b636cc0504009800a001c20a80f50a2a028400480250131002e01380048013001418a800d01d20e64763834d001210841a280bb18d611d440c80f11199001e006813d0842001c0058005001a00f2005c0fb0021001e0028db3000a02840038ded001500460028017001b018c002400b80960014034805a80130014034804c800f0244002c0190012001400340098012002c1c080408013006c004800b0082115446d80b08013002c0208009013e003405a8038801b039401880fb00710016002801a800f002c00080410012006c01680031bd2021c003400b80363434005801b001a1454004400d85c2006c0068415004a0052006c02f000603fc0184001820a011c00080490026006401140038006003404f8ee301fa00e2006c0030082000c027801a800f00d4015400383ba3c0c00181b508a6011415585610842049c1a884cf03760abc06885b7019e0fbc75d8006800707747818453008a1584210812706a23b1c001852907de00442c185b118d63aec28b80cf199208cc24a82ec8007077402282ab0ac210842db86ad055e000c0068e3f180101162068f0308a6039c2f0806c806b130400540018002008407f8381006900060828047008a0002026cd57009901160918023028601141a68138808703bc05c800b008602fc03480c5018e0d3402581390185010e06380130017002c05e403980160222018c00b008500be0058038805b002c018402b801600aa011c00b0045006e005801a802b002c00a400980160022010c09f003201dc01080ef1186076c071842101ad00866cc801900ee03ca00cc00b0036001400c84cf064e036401080588033002c00d8d99001602f4028830b003614540d88005020e006406c88af0c16077c006802f005a029c04d825f025d015609a80b30489012e0a1800e802f01a4033400f801e005a013c05f00ad003e031822e80030004082400783b6051a000c00b0246008c000804b008e24940e78013008a08bc013800704fa0e1c007403581ce002c02580770069010600580348077133c0a04021810201d403f401187de160c0ac400f9956046c298400b801e002c0088041004200ec0254021801e002c008802100770e0457740218042010407340218082003c01084ed0016)) (q (ReplayFast.packedGroup 3 0x6a000c003001200340088005062e007401b8035092203e40578001004e127424b80330f821f3c6c5803f0f59000e0158015063600c41c7802d003600e4001801907ae008c23e8029001a10f42d484f70382001c01e401598ae00540178042802b00340088005005a11544938ed50702122427f821503d90046008801701fe006c07d80cb0029004617c801f004a010c017834700060e0422a80d5124e2a94553840b002239f41e7402599e6007e012801b008600bc04f80fd003e005201ec0fd002900966868024800b0134002400f801e001200fc9550009001e003801f000900e6003812a806f253c00240358432) (ReplayFast.packedGroup 1 0x8011002500060018001008600bc0028347001a0e0401080270076002a002c003001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23865 : (runProg 6 (evenMask 217) (s23865,get4 s23865 0) p23865).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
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
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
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
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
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
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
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
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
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
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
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
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h18 h38 h39 h56 h74 h85 h104 h108 h116 h128 h134
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u134 := negOk (f:=f) (i:=134) (fun eq => h134 ((endpointIff z 5 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u18 (R u6 (R u1 Z41 1) 6) 18)
  have u70 := (R u6 Z247 6)
  have u10 := (R u74 Z459 74)
  have u82 := (R u18 Z883 18)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u14 := (R (R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38) u134 134)
  have u22 := (R (R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38) u134 134)
  have u78 := (R u14 Z671 14)
  have u86 := (R u22 Z1095 22)
  have u24 := (R u22 (R u18 (R u6 Z1107 6) 18) 22)
  have u30 := (R u22 (R u18 (R u6 Z1112 6) 18) 22)
  have u54 := (R u22 (R u18 (R u6 Z1114 6) 18) 22)
  have good : Claims4 f s23865 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R Z5689 u56 56),(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R Z1249 u86 86),(R Z6857 u104 104),(R Z1249 u86 86),(R Z1249 u86 86)⟩,(R u14 Z2348 14),Z3433⟩,⟨⟨(R (R Z403 u70 70) u104 104),(R Z6125 u30 30),(R (R Z403 u70 70) u104 104),(R (R Z403 u70 70) u104 104)⟩,⟨Z1527,Z7297,Z1527,Z1527⟩,(R Z2616 u52 52),Z3754⟩,⟨⟨(R (R u14 (R Z694 u10 10) 14) u30 30),(R Z6470 u24 24),(R (R u14 (R Z694 u10 10) 14) u30 30),(R (R u14 (R Z694 u10 10) 14) u30 30)⟩,⟨Z1812,Z7448,Z1812,Z1812⟩,Z2850,Z4244⟩,⟨⟨(R u22 (R u18 Z896 18) 22),(R (R Z6626 u104 104) u128 128),(R u22 (R u18 Z896 18) 22),(R u22 (R u18 Z896 18) 22)⟩,⟨(R u108 (R u74 Z2156 74) 108),(R (R Z7704 u30 30) u128 128),(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,(R u121 Z3138 121),Z4644⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5829,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u74 Z1345 74),(R Z7060 u104 104),(R u74 Z1345 74),(R u74 Z1345 74)⟩,(R Z2404 u39 39),Z3542⟩,⟨⟨(R u74 Z509 74),(R Z6249 u30 30),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u91 Z1584 91),(R (R Z7345 u30 30) u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u116 Z2679 116),Z3835⟩,⟨⟨Z755,(R (R Z6502 u30 30) u104 104),Z755,Z755⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z7482 u128 128),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R u121 Z2932 121),Z4380⟩,⟨⟨Z985,Z6742,Z985,Z985⟩,⟨Z2207,(R Z7742 u104 104),Z2207,Z2207⟩,(R Z3207 u128 128),(R Z4712 u56 56)⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z5960,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨(R u91 Z1389 91),(R Z7112 u24 24),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2443,Z3614⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R Z6308 u30 30),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨Z1640,(R Z7371 u104 104),Z1640,Z1640⟩,(R u116 Z2698 116),(R Z3984 u8 8)⟩,⟨⟨Z776,(R Z6538 u104 104),Z776,Z776⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z7650 u24 24),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u57 Z2954 57),Z4488⟩,⟨⟨Z1148,Z6784,Z1148,Z1148⟩,⟨(R u108 Z2265 108),Z7785,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3267,(R (R Z4795 u8 8) u56 56)⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R Z5998 u104 104),(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R u91 Z1425 91),(R Z7134 u54 54),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u121 Z2529 121),Z3689⟩,⟨⟨(R u108 Z610 108),Z6341,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1712,(R Z7428 u24 24),Z1712,Z1712⟩,Z2800,Z4060⟩,⟨⟨Z820,(R Z6572 u104 104),Z820,Z820⟩,⟨(R u57 Z2067 57),(R (R Z7677 u24 24) u128 128),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 (R u91 Z3038 91) 121),Z4556⟩,⟨⟨(R u85 Z1189 85),(R Z6830 u30 30),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u37 Z2290 37),(R Z7842 u128 128),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3339,(R Z4886 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5734 u56 56),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1253 u86 86),Z6869,(R Z1253 u86 86),(R Z1253 u86 86)⟩,Z2376,Z3445⟩,⟨⟨(R Z429 u10 10),(R Z6138 u104 104),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R (R Z1547 u78 78) u86 86),Z7302,(R (R Z1547 u78 78) u86 86),(R (R Z1547 u78 78) u86 86)⟩,(R u116 Z2623 116),Z3775⟩,⟨⟨Z729,(R Z6476 u24 24),Z729,Z729⟩,⟨Z1817,Z7455,Z1817,Z1817⟩,Z2856,Z4268⟩,⟨⟨Z936,(R Z6663 u54 54),Z936,Z936⟩,⟨Z2160,(R (R (R Z7711 u30 30) u104 104) u128 128),Z2160,Z2160⟩,(R u121 Z3150 121),(R Z4660 u56 56)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5847 u56 56),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u27 Z1363 27),(R Z7070 u24 24),(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2418,Z3572⟩,⟨⟨(R u27 Z518 27),Z6269,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1591 91),(R Z7351 u30 30),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u116 Z2685 116),Z3859⟩,⟨⟨Z760,(R Z6513 u30 30),Z760,Z760⟩,⟨(R u37 Z1885 37),(R (R Z7634 u24 24) u30 30),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2939 121),Z4412⟩,⟨⟨(R (R Z1014 u24 24) u52 52),(R Z6768 u30 30),(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,⟨(R u108 Z2252 108),Z7757,(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3219,Z4728⟩⟩,⟨⟨⟨Z172,Z5969,Z172,Z172⟩,⟨(R u27 Z1395 27),(R (R Z7117 u24 24) u128 128),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2450,Z3620⟩,⟨⟨(R u74 Z593 74),Z6314,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1649,(R (R Z7376 u104 104) u128 128),Z1649,Z1649⟩,(R u101 Z2729 101),(R Z4004 u8 8)⟩,⟨⟨(R u14 Z781 14),Z6548,(R u14 Z781 14),(R u14 Z781 14)⟩,⟨(R u101 Z1995 101),(R Z7655 u24 24),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2976 121),Z4512⟩,⟨⟨(R Z1173 u24 24),Z6791,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u108 Z2269 108),(R Z7803 u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3274,(R Z4846 u8 8)⟩⟩,⟨⟨⟨Z335,Z6008,Z335,Z335⟩,⟨Z1446,(R Z7142 u54 54),Z1446,Z1446⟩,(R u18 Z2561 18),Z3694⟩,⟨⟨(R u14 Z621 14),(R (R Z6452 u24 24) u30 30),(R u14 Z621 14),(R u14 Z621 14)⟩,⟨(R (R Z1737 u2 2) u38 38),(R (R Z7433 u24 24) u128 128),(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,(R Z2804 u86 86),Z4096⟩,⟨⟨(R Z824 u78 78),Z6593,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z2112,(R (R (R Z7686 u24 24) u54 54) u128 128),Z2112,Z2112⟩,(R (R Z3076 u44 44) u52 52),Z4580⟩,⟨⟨Z1199,(R (R Z6836 u30 30) u54 54),Z1199,Z1199⟩,(R u101 Z2310 101),Z3353,(R Z4892 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5771,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6875 u54 54),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R Z2380 u78 78),Z3462⟩,⟨⟨(R u65 Z443 65),Z6148,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1553,(R Z7334 u24 24),Z1553,Z1553⟩,(R u116 Z2630 116),Z3787⟩,⟨⟨Z742,(R Z6487 u24 24),Z742,Z742⟩,⟨Z1825,(R (R Z7465 u54 54) u104 104),Z1825,Z1825⟩,Z2889,Z4288⟩,⟨⟨(R u91 Z967 91),Z6681,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z2193 u44 44),(R (R Z7722 u30 30) u128 128),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3193,(R Z4680 u56 56)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5870 u56 56),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z1379 91),Z7076,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2431,Z3578⟩,⟨⟨(R u27 Z531 27),(R Z6284 u54 54),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1598 91),Z7356,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u116 Z2690 116),Z3863⟩,⟨⟨Z766,(R (R Z6522 u30 30) u54 54),Z766,Z766⟩,⟨(R u101 Z1891 101),(R (R (R Z7640 u24 24) u30 30) u54 54),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2945 121),Z4432⟩,⟨⟨(R u116 Z1034 116),Z6773,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u108 Z2256 108),(R Z7766 u54 54),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3253,(R Z4775 u8 8)⟩⟩,⟨⟨⟨Z188,(R Z5984 u24 24),Z188,Z188⟩,⟨(R u27 Z1401 27),(R Z7122 u30 30),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2465,Z3639⟩,⟨⟨(R u74 Z602 74),(R Z6320 u104 104),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R Z1657 u128 128),(R Z7387 u128 128),(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R u101 Z2740 101),(R Z4020 u8 8)⟩,⟨⟨(R u14 Z793 14),(R Z6559 u54 54),(R u14 Z793 14),(R u14 Z793 14)⟩,⟨(R u101 Z1999 101),(R (R Z7661 u24 24) u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2980 121),Z4524⟩,⟨⟨(R u85 Z1178 85),(R Z6820 u24 24),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u108 Z2273 108),(R (R Z7809 u54 54) u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3283,(R Z4866 u8 8)⟩⟩,⟨⟨⟨(R Z350 u69 69),Z6024,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1476,(R (R Z7149 u54 54) u104 104),Z1476,Z1476⟩,Z2573,Z3716⟩,⟨⟨(R (R Z665 u69 69) u78 78),(R Z6456 u24 24),(R (R Z665 u69 69) u78 78),(R (R Z665 u69 69) u78 78)⟩,⟨Z1760,(R Z7438 u30 30),Z1760,Z1760⟩,Z2824,Z4120⟩,⟨⟨Z828,(R Z6606 u104 104),Z828,Z828⟩,⟨(R (R Z2140 u10 10) u44 44),(R Z7692 u30 30),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,(R u57 Z3106 57),Z4600⟩,⟨⟨Z1235,Z6842,Z1235,Z1235⟩,(R u101 Z2317 101),Z3385,(R Z5294 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z5787,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z7053,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2389,Z3508⟩,⟨⟨(R u74 Z501 74),Z6234,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u27 Z1565 27),(R (R Z7340 u24 24) u54 54),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u116 Z2675 116),Z3822⟩,⟨⟨Z751,(R (R Z6492 u24 24) u128 128),Z751,Z751⟩,⟨Z1848,(R Z7476 u54 54),Z1848,Z1848⟩,(R u57 Z2915 57),Z4304⟩,⟨⟨(R u91 Z977 91),Z6732,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u108 Z2198 108),(R Z7733 u104 104),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3203,(R Z4696 u56 56)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5906 u24 24),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1383 91),(R (R Z7107 u24 24) u30 30),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2435,Z3593⟩,⟨⟨Z560,(R Z6303 u24 24),Z560,Z560⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z7361 u128 128),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,(R u116 Z2694 116),Z3875⟩,⟨⟨Z772,(R (R Z6530 u30 30) u128 128),Z772,Z772⟩,⟨(R u101 Z1896 101),(R (R Z7644 u24 24) u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u57 Z2949 57),Z4460⟩,⟨⟨(R (R u85 (R Z1091 u69 69) 85) u86 86),(R Z6778 u128 128),(R (R u85 (R Z1091 u69 69) 85) u86 86),(R (R u85 (R Z1091 u69 69) 85) u86 86)⟩,⟨(R u108 Z2261 108),(R (R Z7773 u54 54) u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R Z3260 u128 128),(R Z4781 u8 8)⟩⟩,⟨⟨⟨Z192,Z5992,Z192,Z192⟩,⟨(R u91 Z1421 91),(R (R Z7127 u30 30) u128 128),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u57 Z2490 57),Z3661⟩,⟨⟨(R u108 (R u74 Z606 74) 108),(R Z6337 u54 54),(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z7423 u24 24) u30 30),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2781,(R (R Z4036 u8 8) u56 56)⟩,⟨⟨Z810,(R Z6566 u128 128),Z810,Z810⟩,⟨(R (R (R Z2033 u8 8) u38 38) u39 39),(R (R (R Z7666 u24 24) u104 104) u128 128),(R (R (R Z2033 u8 8) u38 38) u39 39),(R (R (R Z2033 u8 8) u38 38) u39 39)⟩,(R u57 (R u27 Z3012 27) 57),(R Z4540 u56 56)⟩,⟨⟨Z1184,(R (R Z6826 u24 24) u54 54),Z1184,Z1184⟩,⟨(R u37 Z2281 37),(R Z7834 u54 54),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3321,(R Z4876 u8 8)⟩⟩,⟨⟨⟨Z387,Z6110,Z387,Z387⟩,⟨Z1483,(R Z7162 u128 128),Z1483,Z1483⟩,Z2584,Z3722⟩,⟨⟨(R Z670 u69 69),(R (R Z6461 u24 24) u104 104),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1765,(R (R Z7443 u30 30) u128 128),Z1765,Z1765⟩,Z2837,Z4224⟩,⟨⟨(R u22 (R u18 Z884 18) 22),(R (R Z6618 u54 54) u104 104),(R u22 (R u18 Z884 18) 22),(R u22 (R u18 Z884 18) 22)⟩,⟨(R u74 Z2150 74),(R (R Z7697 u30 30) u104 104),(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u57 Z3118 57),Z4620⟩,⟨⟨Z1245,Z6850,Z1245,Z1245⟩,Z2329,Z3401,Z5401⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5710,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1250 u86 86),(R Z6858 u104 104),(R Z1250 u86 86),(R Z1250 u86 86)⟩,(R Z2350 u38 38),Z3434⟩,⟨⟨(R Z404 u104 104),(R Z6126 u30 30),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1530,Z7298,Z1530,Z1530⟩,(R Z2618 u52 52),Z3756⟩,⟨⟨Z724,(R Z6471 u24 24),Z724,Z724⟩,⟨Z1813,(R Z7450 u54 54),Z1813,Z1813⟩,Z2853,Z4248⟩,⟨⟨(R u18 Z898 18),(R (R Z6628 u104 104) u128 128),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u108 Z2157 108),(R (R Z7706 u30 30) u104 104),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z3142 121),Z4648⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5834 u56 56),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u74 Z1349 74),Z7062,(R u74 Z1349 74),(R u74 Z1349 74)⟩,(R Z2406 u39 39),Z3563⟩,⟨⟨(R (R u74 Z510 74) u78 78),Z6256,(R (R u74 Z510 74) u78 78),(R (R u74 Z510 74) u78 78)⟩,⟨(R u91 Z1585 91),(R Z7347 u30 30),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u116 Z2680 116),Z3841⟩,⟨⟨Z757,(R (R Z6504 u30 30) u104 104),Z757,Z757⟩,⟨(R u108 Z1859 108),(R Z7486 u54 54),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u121 Z2933 121),Z4396⟩,⟨⟨Z989,(R Z6745 u54 54),Z989,Z989⟩,⟨Z2222,(R (R Z7745 u54 54) u104 104),Z2222,Z2222⟩,(R Z3208 u128 128),(R Z4716 u56 56)⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),Z5965,(R (R Z163 u2 2) u8 8),(R (R Z163 u2 2) u8 8)⟩,⟨(R u91 Z1392 91),(R Z7113 u24 24),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2444,Z3615⟩,⟨⟨(R Z590 u44 44),Z6310,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1643,(R Z7372 u104 104),Z1643,Z1643⟩,(R u116 Z2699 116),(R Z3988 u8 8)⟩,⟨⟨Z777,(R Z6540 u104 104),Z777,Z777⟩,⟨(R u101 Z1936 101),(R (R Z7651 u24 24) u128 128),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u121 Z2973 121),(R Z4500 u56 56)⟩,⟨⟨Z1167,(R Z6785 u104 104),Z1167,Z1167⟩,⟨(R u108 Z2266 108),(R Z7786 u128 128),(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3268,(R Z4828 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R Z6000 u104 104),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R u91 Z1426 91),(R Z7136 u128 128),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2537,Z3690⟩,⟨⟨(R u108 Z611 108),(R Z6348 u128 128),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1726,(R Z7429 u24 24),Z1726,Z1726⟩,(R Z2801 u86 86),Z4068⟩,⟨⟨Z821,Z6577,Z821,Z821⟩,⟨(R u57 Z2074 57),(R (R Z7679 u24 24) u54 54),(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u121 (R u91 Z3040 91) 121),Z4564⟩,⟨⟨(R u85 Z1190 85),(R (R Z6831 u30 30) u104 104),(R u85 Z1190 85),(R u85 Z1190 85)⟩,(R u37 Z2291 37),Z3341,(R Z4887 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5747 u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1254,(R Z6871 u54 54),Z1254,Z1254⟩,(R Z2377 u78 78),Z3446⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z6140 u104 104),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R (R Z1550 u78 78) u86 86),(R Z7304 u54 54),(R (R Z1550 u78 78) u86 86),(R (R Z1550 u78 78) u86 86)⟩,(R u116 Z2624 116),Z3776⟩,⟨⟨Z731,(R (R Z6482 u24 24) u54 54),Z731,Z731⟩,⟨Z1818,(R Z7458 u54 54),Z1818,Z1818⟩,Z2857,Z4272⟩,⟨⟨(R u27 Z941 27),(R Z6664 u54 54),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u74 Z2161 74),(R Z7718 u30 30),(R u74 Z2161 74),(R u74 Z2161 74)⟩,Z3155,Z4664⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5848 u56 56),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u27 Z1364 27),(R Z7071 u30 30),(R u27 Z1364 27),(R u27 Z1364 27)⟩,Z2427,Z3574⟩,⟨⟨(R u27 Z522 27),Z6272,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1592 91),(R (R Z7352 u30 30) u128 128),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u116 Z2686 116),Z3860⟩,⟨⟨Z761,(R Z6514 u30 30),Z761,Z761⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R (R Z7635 u24 24) u30 30) u104 104),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39)⟩,(R u121 Z2940 121),Z4416⟩,⟨⟨(R u116 Z1022 116),Z6769,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u108 Z2253 108),(R Z7758 u128 128),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3220,Z4732⟩⟩,⟨⟨⟨Z184,Z5970,Z184,Z184⟩,⟨(R u27 Z1397 27),(R Z7118 u30 30),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2451,Z3632⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z6316,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R Z1654 u128 128),Z7383,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u101 Z2732 101),(R Z4008 u8 8)⟩,⟨⟨Z784,Z6552,Z784,Z784⟩,⟨(R u101 Z1996 101),(R (R Z7657 u24 24) u54 54),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2977 121),Z4515⟩,⟨⟨(R u85 Z1175 85),(R Z6792 u128 128),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u108 Z2270 108),(R (R Z7805 u54 54) u104 104),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3276,(R Z4847 u8 8)⟩⟩,⟨⟨⟨(R Z347 u69 69),(R Z6018 u54 54),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R (R Z1469 u21 21) u30 30),(R Z7144 u128 128),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,(R (R Z2562 u52 52) u54 54),Z3696⟩,⟨⟨(R Z644 u5 5),(R Z6453 u24 24),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1752,(R Z7434 u30 30),Z1752,Z1752⟩,(R Z2805 u86 86),(R Z4108 u56 56)⟩,⟨⟨(R Z825 u78 78),(R Z6598 u128 128),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z2117,(R Z7688 u30 30),Z2117,Z2117⟩,(R (R Z3077 u44 44) u52 52),Z4584⟩,⟨⟨Z1232,(R Z6837 u30 30),Z1232,Z1232⟩,(R u101 Z2311 101),Z3359,(R (R Z4900 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5772,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z6877 u128 128),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R Z2381 u78 78),Z3463⟩,⟨⟨(R u65 Z450 65),(R Z6160 u54 54),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1554 27),(R (R Z7335 u24 24) u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2639,Z3789⟩,⟨⟨Z744,(R Z6488 u24 24),Z744,Z744⟩,⟨Z1831,(R Z7466 u104 104),Z1831,Z1831⟩,(R u116 Z2892 116),Z4292⟩,⟨⟨(R u91 Z970 91),(R Z6688 u128 128),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z2194 u44 44),(R (R Z7724 u30 30) u54 54),(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3194,Z4684⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5871 u56 56),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z1380 91),Z7077,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2432,Z3579⟩,⟨⟨(R u91 Z544 91),Z6285,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1606,Z7357,Z1606,Z1606⟩,(R u116 Z2691 116),Z3864⟩,⟨⟨Z768,(R (R Z6524 u30 30) u54 54),Z768,Z768⟩,⟨(R u101 Z1892 101),(R (R Z7641 u24 24) u30 30),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2946,Z4436⟩,⟨⟨(R u116 Z1035 116),Z6774,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u108 Z2258 108),(R (R Z7767 u54 54) u128 128),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3257,(R Z4776 u8 8)⟩⟩,⟨⟨⟨Z189,(R Z5985 u30 30),Z189,Z189⟩,⟨(R u27 Z1402 27),(R Z7123 u30 30),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u108 Z2468 108),Z3641⟩,⟨⟨(R u74 Z603 74),Z6325,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R Z1658 u128 128),(R Z7389 u54 54),(R Z1658 u128 128),(R Z1658 u128 128)⟩,(R u101 (R u85 Z2742 85) 101),(R Z4024 u8 8)⟩,⟨⟨Z796,(R Z6560 u54 54),Z796,Z796⟩,⟨(R u101 Z2000 101),(R (R Z7662 u24 24) u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2981 121),Z4528⟩,⟨⟨Z1180,(R (R Z6821 u24 24) u104 104),Z1180,Z1180⟩,⟨(R u108 Z2274 108),(R (R Z7811 u104 104) u128 128),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R Z3285 u56 56),(R Z4867 u8 8)⟩⟩,⟨⟨⟨(R Z352 u69 69),(R Z6028 u128 128),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1477,(R (R Z7151 u104 104) u128 128),Z1477,Z1477⟩,(R u116 Z2578 116),Z3718⟩,⟨⟨(R (R Z666 u69 69) u78 78),(R Z6457 u24 24),(R (R Z666 u69 69) u78 78),(R (R Z666 u69 69) u78 78)⟩,⟨Z1761,(R Z7439 u30 30),Z1761,Z1761⟩,(R (R Z2827 u39 39) u56 56),Z4192⟩,⟨⟨(R Z829 u78 78),(R Z6608 u104 104),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u108 Z2144 108),(R (R Z7694 u30 30) u54 54),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u57 Z3110 57),(R Z4608 u56 56)⟩,⟨⟨Z1236,(R Z6845 u54 54),Z1236,Z1236⟩,(R u101 Z2320 101),Z3386,(R Z5309 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5796,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z7056 u24 24),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2392,Z3512⟩,⟨⟨(R (R u74 Z506 74) u78 78),Z6236,(R (R u74 Z506 74) u78 78),(R (R u74 Z506 74) u78 78)⟩,⟨(R u27 Z1566 27),(R Z7341 u24 24),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u116 Z2676 116),Z3823⟩,⟨⟨Z752,(R Z6496 u30 30),Z752,Z752⟩,⟨(R u116 (R u108 Z1852 108) 116),Z7477,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,(R u57 Z2929 57),Z4308⟩,⟨⟨(R u91 Z979 91),Z6733,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u108 Z2201 108),Z7735,(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3204,Z4700⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5910 u30 30),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1385 91),(R Z7108 u24 24),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2437,Z3595⟩,⟨⟨Z565,(R Z6304 u24 24),Z565,Z565⟩,⟨(R (R Z1632 u24 24) u30 30),(R Z7362 u104 104),(R (R Z1632 u24 24) u30 30),(R (R Z1632 u24 24) u30 30)⟩,(R u116 Z2695 116),Z3881⟩,⟨⟨Z773,(R (R Z6531 u30 30) u128 128),Z773,Z773⟩,⟨(R u101 Z1898 101),(R Z7646 u24 24),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 Z2950 57),Z4464⟩,⟨⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),(R Z6781 u24 24),(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,⟨(R u108 Z2262 108),(R (R Z7775 u104 104) u128 128),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R Z3262 u128 128),(R Z4782 u8 8)⟩⟩,⟨⟨⟨Z193,Z5993,Z193,Z193⟩,⟨(R u91 Z1422 91),(R Z7129 u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u57 Z2493 57),Z3663⟩,⟨⟨(R u108 (R u74 Z607 74) 108),(R Z6338 u54 54),(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z7424 u24 24),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2784,(R Z4040 u8 8)⟩,⟨⟨Z811,(R Z6568 u128 128),Z811,Z811⟩,⟨(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56),(R Z7673 u24 24),(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56)⟩,(R u57 (R u27 Z3014 27) 57),Z4544⟩,⟨⟨(R u85 Z1186 85),(R Z6827 u24 24),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z2284 37),(R Z7836 u128 128),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3327,(R Z4882 u8 8)⟩⟩,⟨⟨⟨Z396,Z6112,Z396,Z396⟩,⟨(R u85 Z1487 85),(R Z7166 u128 128),(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R Z2592 u82 82),Z3724⟩,⟨⟨(R u14 (R u6 Z673 6) 14),(R (R Z6463 u24 24) u104 104),(R u14 (R u6 Z673 6) 14),(R u14 (R u6 Z673 6) 14)⟩,⟨Z1773,Z7444,Z1773,Z1773⟩,Z2839,Z4228⟩,⟨⟨(R u18 Z887 18),(R (R Z6620 u54 54) u104 104),(R u18 Z887 18),(R u18 Z887 18)⟩,⟨(R u74 Z2152 74),(R Z7699 u30 30),(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R u121 Z3132 121),Z4624⟩,⟨⟨Z1246,Z6851,Z1246,Z1246⟩,(R u14 Z2336 14),Z3403,(R Z5414 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5711,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1251 u86 86),(R (R Z6860 u54 54) u104 104),(R Z1251 u86 86),(R Z1251 u86 86)⟩,Z2367,Z3437⟩,⟨⟨(R (R Z405 u70 70) u104 104),(R Z6128 u30 30),(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨Z1533,(R Z7299 u104 104),Z1533,Z1533⟩,(R Z2619 u52 52),Z3757⟩,⟨⟨Z726,(R Z6472 u24 24),Z726,Z726⟩,⟨Z1814,Z7451,Z1814,Z1814⟩,Z2854,Z4252⟩,⟨⟨(R u22 (R u18 Z901 18) 22),(R Z6661 u54 54),(R u22 (R u18 Z901 18) 22),(R u22 (R u18 Z901 18) 22)⟩,⟨(R u108 (R u74 Z2158 74) 108),(R (R Z7707 u30 30) u104 104),(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,(R u121 Z3143 121),Z4652⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5841,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u74 Z1352 74),(R Z7065 u54 54),(R u74 Z1352 74),(R u74 Z1352 74)⟩,(R Z2407 u39 39),Z3564⟩,⟨⟨(R (R u74 Z511 74) u78 78),(R Z6261 u104 104),(R (R u74 Z511 74) u78 78),(R (R u74 Z511 74) u78 78)⟩,⟨(R u91 Z1586 91),(R Z7348 u30 30),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u116 Z2682 116),Z3854⟩,⟨⟨Z758,(R Z6509 u30 30),Z758,Z758⟩,⟨(R u116 Z1860 116),(R (R Z7487 u54 54) u128 128),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u121 Z2935 121),Z4404⟩,⟨⟨(R u18 Z992 18),Z6764,(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R u108 Z2250 108),Z7754,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R Z3210 u128 128),(R Z4720 u56 56)⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z5966,(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,⟨(R u91 Z1393 91),(R (R Z7115 u24 24) u54 54),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2445,Z3616⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z6312,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨Z1644,(R (R Z7374 u54 54) u104 104),Z1644,Z1644⟩,Z2700,(R Z3996 u8 8)⟩,⟨⟨(R u14 Z778 14),Z6545,(R u14 Z778 14),(R u14 Z778 14)⟩,⟨(R u101 Z1937 101),(R (R Z7652 u24 24) u104 104),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z2974 121),Z4504⟩,⟨⟨Z1168,Z6787,Z1168,Z1168⟩,⟨(R u108 Z2267 108),(R Z7790 u128 128),(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3270,(R Z4839 u8 8)⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u39 39),Z6005,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R u91 Z1427 91),(R Z7137 u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2541,Z3691⟩,⟨⟨Z618,(R (R Z6449 u24 24) u30 30),Z618,Z618⟩,⟨(R (R Z1734 u2 2) u38 38),(R (R Z7431 u24 24) u54 54),(R (R Z1734 u2 2) u38 38),(R (R Z1734 u2 2) u38 38)⟩,(R Z2802 u86 86),Z4072⟩,⟨⟨Z822,Z6580,Z822,Z822⟩,⟨(R u121 Z2093 121),(R (R Z7681 u24 24) u128 128),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 (R u91 Z3041 91) 121),Z4568⟩,⟨⟨Z1193,(R Z6833 u30 30),Z1193,Z1193⟩,(R u101 Z2304 101),Z3351,(R Z4888 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5748 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6872,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R Z2378 u78 78),Z3451⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z6145,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R (R Z1551 u78 78) u86 86),(R (R Z7332 u24 24) u30 30),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,(R u116 Z2626 116),Z3784⟩,⟨⟨Z733,(R (R Z6484 u24 24) u54 54),Z733,Z733⟩,⟨Z1819,(R Z7462 u104 104),Z1819,Z1819⟩,Z2858,Z4276⟩,⟨⟨(R u27 Z945 27),Z6665,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u74 Z2162 74),(R (R Z7720 u30 30) u54 54),(R u74 Z2162 74),(R u74 Z2162 74)⟩,Z3158,Z4668⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5849 u56 56),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z1365 27),Z7072,(R u27 Z1365 27),(R u27 Z1365 27)⟩,Z2429,Z3575⟩,⟨⟨(R u27 Z524 27),Z6276,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1596 91),Z7353,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u116 Z2688 116),Z3861⟩,⟨⟨Z764,(R Z6515 u30 30),Z764,Z764⟩,⟨(R u101 Z1889 101),(R (R Z7637 u24 24) u30 30),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z2941 121),Z4420⟩,⟨⟨(R u116 Z1025 116),Z6770,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u108 Z2254 108),(R Z7760 u54 54),(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3221,(R (R Z4747 u8 8) u56 56)⟩⟩,⟨⟨⟨Z185,Z5972,Z185,Z185⟩,⟨(R u27 Z1398 27),(R Z7119 u30 30),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2455,Z3633⟩,⟨⟨Z596,(R Z6317 u104 104),Z596,Z596⟩,⟨(R Z1655 u128 128),(R Z7385 u54 54),(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R u101 Z2734 101),(R Z4012 u8 8)⟩,⟨⟨(R u14 Z789 14),(R Z6557 u54 54),(R u14 Z789 14),(R u14 Z789 14)⟩,⟨(R u101 Z1997 101),(R Z7658 u24 24),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z2978 121),Z4516⟩,⟨⟨(R u85 Z1176 85),(R (R Z6818 u24 24) u30 30),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u108 Z2271 108),(R Z7806 u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3277,(R Z4861 u8 8)⟩⟩,⟨⟨⟨(R Z348 u69 69),(R Z6020 u54 54),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R Z1470 u30 30),(R Z7146 u104 104),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u116 Z2568 116),Z3708⟩,⟨⟨Z656,(R Z6454 u24 24),Z656,Z656⟩,⟨Z1755,(R Z7435 u30 30),Z1755,Z1755⟩,Z2806,Z4112⟩,⟨⟨(R Z826 u78 78),(R Z6600 u128 128),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z2122,(R (R Z7689 u30 30) u104 104),Z2122,Z2122⟩,(R u116 (R u108 Z3098 108) 116),Z4588⟩,⟨⟨Z1233,(R (R Z6838 u30 30) u128 128),Z1233,Z1233⟩,(R u101 Z2313 101),Z3382,(R Z5038 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5773,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6881 u54 54),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2382,Z3465⟩,⟨⟨(R u74 Z488 74),Z6161,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u27 Z1559 27),(R Z7337 u24 24),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2646,Z3791⟩,⟨⟨Z747,(R (R Z6489 u24 24) u128 128),Z747,Z747⟩,⟨(R u108 Z1846 108),(R (R Z7467 u104 104) u128 128),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u116 Z2898 116),Z4296⟩,⟨⟨(R u91 Z971 91),(R Z6701 u54 54),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z2195 u44 44),(R (R Z7726 u30 30) u128 128),(R Z2195 u44 44),(R Z2195 u44 44)⟩,Z3201,Z4688⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5874,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z1381 91),(R Z7079 u54 54),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2433,Z3589⟩,⟨⟨(R u91 Z550 91),(R Z6301 u24 24),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1625,(R Z7359 u54 54),Z1625,Z1625⟩,(R u116 Z2692 116),Z3866⟩,⟨⟨Z770,(R Z6525 u30 30),Z770,Z770⟩,⟨(R u101 Z1894 101),(R (R (R Z7642 u24 24) u30 30) u128 128),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u57 Z2947 57),Z4448⟩,⟨⟨(R Z1036 u82 82),(R Z6776 u54 54),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u108 Z2259 108),(R Z7770 u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R Z3258 u128 128),(R Z4777 u8 8)⟩⟩,⟨⟨⟨Z190,(R Z5986 u30 30),Z190,Z190⟩,⟨(R u27 Z1403 27),(R (R Z7125 u30 30) u54 54),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u108 Z2474 108),Z3642⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z6326,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z7395 u54 54),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u101 (R u85 Z2745 85) 101),(R Z4028 u8 8)⟩,⟨⟨Z808,Z6561,Z808,Z808⟩,⟨(R Z2009 u104 104),(R (R (R Z7664 u24 24) u54 54) u104 104),(R Z2009 u104 104),(R Z2009 u104 104)⟩,(R u121 Z2982 121),Z4532⟩,⟨⟨Z1182,(R Z6823 u24 24),Z1182,Z1182⟩,⟨(R u108 Z2275 108),(R (R Z7815 u54 54) u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3317,(R Z4869 u8 8)⟩⟩,⟨⟨⟨Z384,Z6105,Z384,Z384⟩,⟨(R u85 Z1481 85),Z7158,(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R u116 Z2579 116),Z3719⟩,⟨⟨(R (R Z668 u69 69) u78 78),(R Z6459 u24 24),(R (R Z668 u69 69) u78 78),(R (R Z668 u69 69) u78 78)⟩,⟨Z1762,(R (R Z7441 u30 30) u54 54),Z1762,Z1762⟩,(R (R Z2830 u39 39) u56 56),Z4212⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z6610 u104 104),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u108 Z2145 108),(R Z7695 u30 30),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u57 Z3112 57),Z4612⟩,⟨⟨Z1237,(R Z6847 u128 128),Z1237,Z1237⟩,(R u101 Z2322 101),Z3388,Z5383⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z5805,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1307,(R Z7057 u30 30),Z1307,Z1307⟩,Z2401,Z3515⟩,⟨⟨(R (R u74 Z507 74) u78 78),(R Z6245 u24 24),(R (R u74 Z507 74) u78 78),(R (R u74 Z507 74) u78 78)⟩,⟨(R u27 Z1570 27),(R (R Z7342 u24 24) u128 128),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u116 Z2677 116),Z3824⟩,⟨⟨Z753,(R Z6497 u30 30),Z753,Z753⟩,⟨(R u108 Z1853 108),(R Z7478 u128 128),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u121 Z2930 121),Z4312⟩,⟨⟨(R u91 Z980 91),(R Z6736 u24 24),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u108 Z2203 108),(R Z7738 u54 54),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R Z3205 u128 128),Z4704⟩⟩,⟨⟨⟨Z141,Z5930,Z141,Z141⟩,⟨(R u91 Z1387 91),(R Z7109 u24 24),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2438,Z3596⟩,⟨⟨(R (R Z587 u10 10) u44 44),(R Z6305 u30 30),(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨Z1634,Z7364,Z1634,Z1634⟩,(R u116 Z2696 116),Z3891⟩,⟨⟨Z774,(R (R Z6532 u30 30) u128 128),Z774,Z774⟩,⟨(R u101 Z1899 101),(R Z7647 u24 24),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 Z2951 57),Z4468⟩,⟨⟨(R (R u85 (R Z1093 u69 69) 85) u86 86),(R Z6782 u30 30),(R (R u85 (R Z1093 u69 69) 85) u86 86),(R (R u85 (R Z1093 u69 69) 85) u86 86)⟩,⟨(R u108 Z2263 108),Z7782,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3263,(R Z4783 u8 8)⟩⟩,⟨⟨⟨Z300,Z5996,Z300,Z300⟩,⟨(R u91 Z1423 91),Z7131,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u57 Z2499 57),Z3666⟩,⟨⟨Z608,(R Z6339 u54 54),Z608,Z608⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z7425 u24 24),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2790,(R Z4044 u8 8)⟩,⟨⟨Z812,(R Z6569 u104 104),Z812,Z812⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R (R Z7675 u24 24) u54 54),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56)⟩,(R u57 (R u27 Z3015 27) 57),Z4548⟩,⟨⟨(R u85 Z1187 85),(R (R Z6828 u24 24) u128 128),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z2285 37),(R Z7840 u54 54),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3331,(R Z4883 u8 8)⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u104 104),(R Z6121 u24 24),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u85 Z1493 85),(R Z7295 u24 24),(R u85 Z1493 85),(R u85 Z1493 85)⟩,Z2594,Z3743⟩,⟨⟨(R u14 (R u6 Z680 6) 14),(R (R Z6464 u24 24) u104 104),(R u14 (R u6 Z680 6) 14),(R u14 (R u6 Z680 6) 14)⟩,⟨(R Z1787 u39 39),(R Z7445 u104 104),(R Z1787 u39 39),(R Z1787 u39 39)⟩,Z2841,Z4232⟩,⟨⟨(R u22 (R u18 Z890 18) 22),(R Z6621 u104 104),(R u22 (R u18 Z890 18) 22),(R u22 (R u18 Z890 18) 22)⟩,⟨(R u108 Z2154 108),(R Z7700 u30 30),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u121 Z3136 121),(R Z4636 u56 56)⟩,⟨⟨Z1247,(R Z6853 u54 54),Z1247,Z1247⟩,(R u14 Z2342 14),Z3410,(R Z5568 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z5716,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1252,(R (R Z6862 u104 104) u128 128),Z1252,Z1252⟩,Z2369,Z3441⟩,⟨⟨Z406,Z6132,Z406,Z406⟩,⟨Z1539,Z7301,Z1539,Z1539⟩,(R u116 Z2621 116),Z3763⟩,⟨⟨Z728,(R Z6473 u24 24),Z728,Z728⟩,⟨Z1815,(R Z7453 u104 104),Z1815,Z1815⟩,Z2855,Z4264⟩,⟨⟨(R u18 (R Z907 u2 2) 18),(R Z6662 u54 54),(R u18 (R Z907 u2 2) 18),(R u18 (R Z907 u2 2) 18)⟩,⟨(R u108 (R u74 Z2159 74) 108),(R (R (R Z7709 u30 30) u54 54) u104 104),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,(R u121 Z3144 121),Z4656⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5843 u56 56),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1355 u82 82),(R Z7067 u128 128),(R Z1355 u82 82),(R Z1355 u82 82)⟩,Z2414,Z3569⟩,⟨⟨Z512,(R Z6264 u104 104),Z512,Z512⟩,⟨(R u91 Z1590 91),(R (R Z7350 u30 30) u54 54),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u116 Z2684 116),Z3858⟩,⟨⟨Z759,(R Z6510 u30 30),Z759,Z759⟩,⟨(R u116 (R u108 Z1864 108) 116),(R (R Z7633 u24 24) u30 30),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u121 Z2936 121),(R Z4408 u56 56)⟩,⟨⟨(R u18 Z1003 18),(R Z6767 u24 24),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R u108 Z2251 108),(R Z7756 u54 54),(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3211,Z4724⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u8 8),Z5968,(R (R Z167 u2 2) u8 8),(R (R Z167 u2 2) u8 8)⟩,⟨Z1394,(R Z7116 u24 24),Z1394,Z1394⟩,Z2449,Z3619⟩,⟨⟨(R u74 Z592 74),Z6313,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1646,(R Z7375 u104 104),Z1646,Z1646⟩,(R u37 Z2714 37),(R Z4000 u8 8)⟩,⟨⟨(R u14 Z780 14),Z6547,(R u14 Z780 14),(R u14 Z780 14)⟩,⟨(R u101 Z1939 101),(R Z7654 u24 24),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u121 Z2975 121),Z4508⟩,⟨⟨(R (R Z1170 u21 21) u24 24),(R Z6790 u54 54),(R (R Z1170 u21 21) u24 24),(R (R Z1170 u21 21) u24 24)⟩,⟨(R u108 Z2268 108),(R (R Z7795 u54 54) u128 128),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3271,(R Z4842 u8 8)⟩⟩,⟨⟨⟨Z334,Z6006,Z334,Z334⟩,⟨(R u91 Z1428 91),Z7139,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u18 Z2551 18),Z3692⟩,⟨⟨(R u14 Z619 14),(R (R Z6450 u24 24) u30 30),(R u14 Z619 14),(R u14 Z619 14)⟩,⟨(R (R Z1735 u2 2) u38 38),(R Z7432 u24 24),(R (R Z1735 u2 2) u38 38),(R (R Z1735 u2 2) u38 38)⟩,(R Z2803 u86 86),Z4080⟩,⟨⟨Z823,(R Z6592 u54 54),Z823,Z823⟩,⟨(R u121 Z2102 121),(R (R Z7685 u24 24) u54 54),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3052,(R Z4576 u56 56)⟩,⟨⟨Z1194,(R Z6834 u30 30),Z1194,Z1194⟩,(R u101 Z2307 101),Z3352,(R (R Z4890 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5749 u56 56),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6873 u128 128),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R Z2379 u78 78),Z3456⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z6146,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R (R Z1552 u78 78) u86 86),(R Z7333 u24 24),(R (R Z1552 u78 78) u86 86),(R (R Z1552 u78 78) u86 86)⟩,(R u116 Z2627 116),Z3786⟩,⟨⟨Z739,(R Z6485 u24 24),Z739,Z739⟩,⟨Z1822,(R Z7463 u104 104),Z1822,Z1822⟩,(R u116 Z2886 116),Z4284⟩,⟨⟨(R u27 Z954 27),(R Z6672 u128 128),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z2170,(R Z7721 u30 30),Z2170,Z2170⟩,Z3192,Z4672⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5869 u56 56),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u27 Z1377 27),(R Z7074 u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2430,Z3577⟩,⟨⟨(R u27 Z528 27),(R Z6282 u54 54),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1597 91),(R Z7354 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u116 Z2689 116),Z3862⟩,⟨⟨Z765,(R Z6516 u30 30),Z765,Z765⟩,⟨(R u101 Z1890 101),(R (R Z7638 u24 24) u30 30),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z2942 121),Z4428⟩,⟨⟨(R u116 Z1033 116),(R Z6771 u104 104),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u108 Z2255 108),(R Z7762 u128 128),(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3251,(R Z4774 u8 8)⟩⟩,⟨⟨⟨Z186,(R Z5981 u24 24),Z186,Z186⟩,⟨(R u27 Z1400 27),(R (R Z7120 u30 30) u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u108 Z2462 108),Z3635⟩,⟨⟨(R u108 Z598 108),(R Z6318 u104 104),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R Z1656 u128 128),Z7386,(R Z1656 u128 128),(R Z1656 u128 128)⟩,(R u101 (R u85 Z2736 85) 101),(R Z4016 u8 8)⟩,⟨⟨(R u14 Z790 14),(R Z6558 u54 54),(R u14 Z790 14),(R u14 Z790 14)⟩,⟨(R u101 Z1998 101),(R (R Z7659 u24 24) u128 128),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2979 121),Z4520⟩,⟨⟨(R u85 Z1177 85),(R Z6819 u24 24),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u108 Z2272 108),(R (R Z7807 u104 104) u128 128),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3280,(R (R Z4864 u8 8) u56 56)⟩⟩,⟨⟨⟨(R Z349 u69 69),Z6021,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1475 85),(R Z7147 u104 104),(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R u116 Z2570 116),Z3713⟩,⟨⟨Z660,(R Z6455 u24 24),Z660,Z660⟩,⟨Z1759,(R (R Z7436 u30 30) u104 104),Z1759,Z1759⟩,Z2819,Z4116⟩,⟨⟨(R Z827 u78 78),(R Z6605 u104 104),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z2134,(R Z7691 u30 30),Z2134,Z2134⟩,Z3105,Z4596⟩,⟨⟨Z1234,Z6839,Z1234,Z1234⟩,(R u101 Z2316 101),Z3384,(R Z5053 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z5785 u56 56),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6882 u54 54) u128 128),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2388,Z3495⟩,⟨⟨(R u74 Z499 74),Z6233,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u27 Z1564 27),(R Z7338 u24 24),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u116 Z2674 116),Z3792⟩,⟨⟨Z749,(R (R Z6490 u24 24) u128 128),Z749,Z749⟩,⟨(R u116 Z1847 116),Z7474,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R (R Z2909 u104 104) u128 128),(R Z4300 u56 56)⟩,⟨⟨(R u91 Z973 91),(R Z6709 u128 128),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u108 Z2197 108),(R (R (R Z7731 u30 30) u54 54) u128 128),(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3202,Z4692⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5882,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z1382 91),(R Z7081 u128 128),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2434,Z3591⟩,⟨⟨(R u91 Z557 91),(R Z6302 u24 24),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R (R Z1627 u24 24) u30 30),Z7360,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,(R u116 Z2693 116),Z3868⟩,⟨⟨Z771,(R (R Z6529 u30 30) u128 128),Z771,Z771⟩,⟨(R u101 Z1895 101),(R Z7643 u24 24),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 Z2948 57),(R Z4456 u56 56)⟩,⟨⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),Z6777,(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86)⟩,⟨(R u108 Z2260 108),(R Z7771 u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R Z3259 u128 128),(R Z4778 u8 8)⟩⟩,⟨⟨⟨Z191,(R Z5988 u30 30),Z191,Z191⟩,⟨(R u27 Z1404 27),(R Z7126 u30 30),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R (R Z2485 u104 104) u128 128),Z3645⟩,⟨⟨(R u74 Z605 74),Z6328,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7396 u54 54) u128 128),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u101 (R u85 Z2746 85) 101),(R Z4032 u8 8)⟩,⟨⟨Z809,Z6564,Z809,Z809⟩,⟨(R (R (R Z2032 u38 38) u39 39) u56 56),(R (R Z7665 u24 24) u104 104),(R (R (R Z2032 u38 38) u39 39) u56 56),(R (R (R Z2032 u38 38) u39 39) u56 56)⟩,(R u57 (R u27 Z3003 27) 57),Z4536⟩,⟨⟨Z1183,(R Z6824 u24 24),Z1183,Z1183⟩,⟨(R u37 Z2278 37),(R (R Z7817 u104 104) u128 128),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3319,(R Z4874 u8 8)⟩⟩,⟨⟨⟨Z385,Z6109,Z385,Z385⟩,⟨(R u85 Z1482 85),(R Z7160 u54 54),(R u85 Z1482 85),(R u85 Z1482 85)⟩,(R u116 Z2581 116),Z3721⟩,⟨⟨(R (R Z669 u69 69) u78 78),(R Z6460 u24 24),(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,⟨Z1763,(R Z7442 u30 30),Z1763,Z1763⟩,(R (R Z2831 u39 39) u56 56),Z4220⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z6612 u104 104),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u108 (R u74 Z2147 74) 108),(R (R Z7696 u30 30) u128 128),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,(R u57 Z3116 57),Z4616⟩,⟨⟨Z1244,(R Z6848 u104 104),Z1244,Z1244⟩,Z2325,Z3390,Z5388⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z5819 u56 56),Z88,Z88⟩,⟨(R (R Z1330 u10 10) u30 30),Z7058,(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,(R Z2403 u39 39),Z3539⟩,⟨⟨(R (R u74 Z508 74) u78 78),(R Z6246 u24 24),(R (R u74 Z508 74) u78 78),(R (R u74 Z508 74) u78 78)⟩,⟨(R u91 Z1580 91),(R Z7343 u30 30),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u116 Z2678 116),Z3830⟩,⟨⟨Z754,(R (R Z6501 u30 30) u104 104),Z754,Z754⟩,⟨(R u116 Z1854 116),(R Z7480 u54 54),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u121 Z2931 121),Z4372⟩,⟨⟨(R u91 Z982 91),(R Z6740 u104 104),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u108 Z2205 108),(R Z7740 u128 128),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R Z3206 u128 128),Z4708⟩⟩,⟨⟨⟨Z161,Z5946,Z161,Z161⟩,⟨(R u91 Z1388 91),(R (R Z7110 u24 24) u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2439,Z3613⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R Z6306 u30 30),(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨Z1635,(R Z7367 u54 54),Z1635,Z1635⟩,(R u116 Z2697 116),(R Z3976 u8 8)⟩,⟨⟨Z775,Z6536,Z775,Z775⟩,⟨(R u101 Z1901 101),(R (R Z7649 u24 24) u54 54),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2953 57),Z4472⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),Z6783,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u108 Z2264 108),(R Z7784 u54 54),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3265,(R Z4786 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R Z5997 u104 104),(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R u91 Z1424 91),Z7132,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u121 Z2516 121),Z3670⟩,⟨⟨(R u108 Z609 108),(R Z6340 u54 54),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7426 u24 24) u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2796,(R Z4048 u8 8)⟩,⟨⟨Z813,(R Z6570 u104 104),Z813,Z813⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z7676 u24 24),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,(R u121 (R u91 Z3029 91) 121),Z4552⟩,⟨⟨(R u85 Z1188 85),(R Z6829 u30 30),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z2287 37),(R (R Z7841 u54 54) u128 128),(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3337,(R (R Z4885 u8 8) u56 56)⟩⟩,⟨⟨⟨(R (R Z402 u70 70) u104 104),(R Z6124 u24 24),(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,⟨Z1496,(R Z7296 u30 30),Z1496,Z1496⟩,(R Z2615 u52 52),Z3750⟩,⟨⟨(R u14 (R u6 Z686 6) 14),(R Z6469 u24 24),(R u14 (R u6 Z686 6) 14),(R u14 (R u6 Z686 6) 14)⟩,⟨(R Z1788 u39 39),Z7447,(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2843,(R Z4240 u56 56)⟩,⟨⟨(R u22 (R u18 Z894 18) 22),(R Z6624 u104 104),(R u22 (R u18 Z894 18) 22),(R u22 (R u18 Z894 18) 22)⟩,⟨(R u108 Z2155 108),(R (R Z7702 u30 30) u54 54),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 Z3137 121),Z4640⟩,⟨⟨(R Z1248 u86 86),(R Z6855 u128 128),(R Z1248 u86 86),(R Z1248 u86 86)⟩,(R u14 Z2345 14),Z3432,Z5598⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23865 ok23865)
