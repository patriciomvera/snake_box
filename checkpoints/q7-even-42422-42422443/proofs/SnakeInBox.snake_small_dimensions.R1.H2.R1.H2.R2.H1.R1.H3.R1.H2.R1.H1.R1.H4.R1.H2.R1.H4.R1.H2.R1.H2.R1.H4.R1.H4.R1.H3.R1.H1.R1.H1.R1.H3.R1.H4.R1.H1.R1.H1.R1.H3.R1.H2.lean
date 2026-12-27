import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s13953 : Store4 := (node (node (node (node (node (lf 57349) (lf 1564851) (lf 70927023808577) (lf 1062947927477813256)) (node (lf 81605370723245044522893318) (lf 117661100425350) (lf 3539321) (lf 15973376110)) (node (lf 86321998758028) (lf 1099008067021611234) (lf 1135032463510175844) (lf 1062926485121908748)) (node (lf 15772115119) (lf 15906709681) (lf 7084324430306089467934) (lf 792723698397610020))) (node (node (lf 872488965) (lf 12416622745) (lf 3293455) (lf 12013649934)) (node (lf 83418980840616371454885892) (lf 7449862223) (lf 1116999920173121560) (lf 76974940848136)) (node (lf 1297071879269613592) (lf 66527500755045) (lf 86871887822876) (lf 9530507278)) (node (lf 59927477723149) (lf 8389599349) (lf 9371810772940340330536) (lf 129754184122416))) (node (node (lf 10134560903) (lf 35738221977645) (lf 3211569) (lf 1466400)) (node (lf 18143619751945) (lf 712789) (lf 878307491996762156) (lf 90169080578056)) (node (lf 8412526040113556504708) (lf 1117020816129425576) (lf 98967723868206) (lf 9933160468)) (node (lf 16040452239) (lf 1040503) (lf 6862999539014284247086) (lf 15972810846))) (node (node (lf 221195) (lf 17114325151) (lf 3318163) (lf 135801497960496)) (node (lf 981886983952621714) (lf 2072733) (lf 1135014320964337722) (lf 6493992581253686394892)) (node (lf 128104447402121) (lf 1957999) (lf 139654620758136) (lf 891802890870751264)) (node (lf 1466531) (lf 16980598971) (lf 9150449853951027707962) (lf 1466531)))) (node (node (node (lf 1106053) (lf 1564823) (lf 3547567) (lf 98415686189068)) (node (lf 11678236815) (lf 581641) (lf 3309953) (lf 108863664685126)) (node (lf 52229017165839) (lf 1099008066820260004) (lf 1135043458626453624) (lf 84671925010446)) (node (lf 128655344107682) (lf 2007267) (lf 8412499016312405999656) (lf 1062939679261163556))) (node (node (lf 2483200005) (lf 12416524441) (lf 3244315) (lf 1071955127135223822)) (node (lf 7822122132367603810436) (lf 14698602707) (lf 878300893987373086) (lf 78074452492296)) (node (lf 55528894308389) (lf 66527500754985) (lf 98967321215016) (lf 891794094777696276)) (node (lf 11611185293) (lf 7852564533) (lf 8412499018511429255212) (lf 770108))) (node (node (lf 13355835527) (lf 68723570810925) (lf 3326257) (lf 135805524607008)) (node (lf 84122774184073) (lf 696345) (lf 878307492130979886) (lf 108860778528776)) (node (lf 11745435815) (lf 1958123) (lf 126455917625396) (lf 96767358402586)) (node (lf 35737416622121) (lf 2023655) (lf 7084387489496965791790) (lf 15570305128))) (node (node (lf 1206988891270258698) (lf 70922862469153) (lf 3178861) (lf 1466428)) (node (lf 33537319477275) (lf 12913288357382309134366) (lf 1035935129564659776) (lf 8707601870102859120652)) (node (lf 128105521160329) (lf 13503584176538449985582) (lf 7084252369413516525592) (lf 1071953475719790624)) (node (lf 93091568025198314593337364) (lf 16846119099) (lf 9371909865326282195008) (lf 93091568025198314593337364)))) (node (node (node (lf 1204359) (lf 9076653869361316282518) (lf 3195149) (lf 891811141905858572)) (node (lf 10403094675) (lf 12175328519692063621130) (lf 13087653934) (lf 1071984266676387944)) (node (lf 104464276209814) (lf 108203214755541699262988326) (lf 86871619387416) (lf 90169483231246)) (node (lf 26941055082509) (lf 2023603) (lf 7084360464600666636328) (lf 129753378816036))) (node (node (lf 10000375941) (lf 1126004372998078618) (lf 3211553) (lf 9932529684)) (node (lf 10671562903) (lf 16443416725) (lf 878307491728326696) (lf 81372987424776)) (node (lf 99517145063587) (lf 8121032745) (lf 136350717116456) (lf 96766955749396)) (node (lf 130304007577741) (lf 16712114357) (lf 9298023798844391161900) (lf 1048636))) (node (node (lf 9740061028098481635332) (lf 12953575599) (lf 3473719) (lf 12013830180)) (node (lf 101165338640520) (lf 2056411) (lf 878304193998700596) (lf 130851011411976)) (node (lf 15503581351) (lf 68726792429613) (lf 126456722931776) (lf 127553684439066)) (node (lf 106114751783081) (lf 136905708437736) (lf 9298023799943902789678) (lf 1071986461069115486))) (node (node (lf 11543879812) (lf 106115624272048) (lf 3211631) (lf 130853897093180)) (node (lf 18143888187405) (lf 15504007331) (lf 1026937276360065108) (lf 9395732492)) (node (lf 8560118005452542083208) (lf 16040911023) (lf 9150296715071022415900) (lf 770080)) (node (lf 1098979476296319124) (lf 139105000128748) (lf 9372081002112122585152) (lf 1098979476296319124)))) (node (node (node (lf 1597587) (lf 8120639541) (lf 3326221) (lf 1071955127001006092)) (node (lf 46731190542357) (lf 15705260226) (lf 16644595832) (lf 129754385612908)) (node (lf 10625612834976808796184) (lf 9076843046387410583718) (lf 105563317338136) (lf 9530228750)) (node (lf 59926672416781) (lf 1859795) (lf 8412580081105698816040) (lf 1062946276330930224))) (node (node (lf 1006706695) (lf 68723839311931) (lf 3195173) (lf 98416625942554)) (node (lf 14429642899) (lf 135254360342726) (lf 1035935127954047016) (lf 738665108095631368)) (node (lf 6641602578041397330052) (lf 16712016101) (lf 125355869110316) (lf 9932881940)) (node (lf 61026184060943) (lf 16443547829) (lf 9371972904725949218860) (lf 130855172161606))) (node (node (lf 92369178402950) (lf 12819325087) (lf 3162443) (lf 98418102337584)) (node (lf 85232590831888008332066826) (lf 1794205) (lf 1144021519816441908) (lf 84671790792716)) (node (lf 57727649128457) (lf 16980484325) (lf 126459138850916) (lf 8707755000186771390490)) (node (lf 12953460909) (lf 136905708339384) (lf 9150449850652492824628) (lf 12953460909))) (node (node (lf 9961448981879698046982) (lf 1859779) (lf 3342703) (lf 15570231400)) (node (lf 86322065875085) (lf 13134604255219359170596) (lf 1026938375871692886) (lf 127552744914956)) (node (lf 15772016813) (lf 16040960177) (lf 7084360458003596869660) (lf 1048608)) (node (lf 1564857) (lf 140204511772862) (lf 9127223304) (lf 1564857))))) (node (node (node (node (lf 155655) (lf 1466535) (lf 70926889590849) (lf 1071955126732570632)) (node (lf 96217938911367) (lf 126457193447558) (lf 3187075) (lf 1466496)) (node (lf 1302559) (lf 9003074085041039229092) (lf 1144039662764933220) (lf 1071933684510867468)) (node (lf 102266259734690) (lf 1941681) (lf 6641602578033813061672) (lf 96768029491236))) (node (node (lf 2483101701) (lf 16711622837) (lf 3227925) (lf 891811142040076302)) (node (lf 86321931657363) (lf 6375989263) (lf 1135014318682636312) (lf 630578720930889736)) (node (lf 1351843) (lf 7047274597) (lf 94568469331996) (lf 84672327663636)) (node (lf 11879686309) (lf 8121131061) (lf 8486529186987256873000) (lf 130853695766576))) (node (node (lf 11208302727) (lf 35738221977629) (lf 3244337) (lf 974880)) (node (lf 2214797333) (lf 991319) (lf 1035935128222482476) (lf 96766150443016)) (node (lf 8412526040113757855876) (lf 1925227) (lf 102266258800686) (lf 1071938082557378580)) (node (lf 8781505959783715618958) (lf 974951) (lf 7084360467899201519662) (lf 1048670))) (node (node (lf 1155085) (lf 35738221944865) (lf 3342687) (lf 1044933531652653104)) (node (lf 1286173) (lf 138553096568988) (lf 1144021520219095098) (lf 738667308729532428)) (node (lf 97318121808009) (lf 69826438291503) (lf 139654889193596) (lf 1062939679260966944)) (node (lf 1466515) (lf 17114816747) (lf 9298023806540972556346) (lf 1466515)))) (node (node (node (lf 1204357) (lf 1368215) (lf 3178761) (lf 806234502648332300)) (node (lf 95668115988614) (lf 7047012361) (lf 13087506460) (lf 129754385449054)) (node (lf 52228882915343) (lf 1099008067021611172) (lf 1144050657881211000) (lf 9529720846)) (node (lf 128655344124066) (lf 2007251) (lf 9150368779262130241576) (lf 108862657576996))) (node (node (lf 9463472261) (lf 16711622825) (lf 3293467) (lf 98415821193230)) (node (lf 7822230220957885309074) (lf 14430134419) (lf 954870333990141982) (lf 5682263782215928414216)) (node (lf 55528894341157) (lf 7047274537) (lf 105564391079976) (lf 1044916484389994516)) (node (lf 15906218149) (lf 16980582645) (lf 7084360466799689891884) (lf 15570108476))) (node (node (lf 13355901063) (lf 68723570810909) (lf 3391797) (lf 12013535264)) (node (lf 101715094446217) (lf 8120868889) (lf 1116999921649516590) (lf 9127575560)) (node (lf 15503532199) (lf 1925347) (lf 138550545711156) (lf 10335256602)) (node (lf 1369121227842879528) (lf 2023639) (lf 9150422825756193669166) (lf 130857722298476))) (node (node (lf 9887652997285959254020) (lf 106115624272048) (lf 3195245) (lf 2023484)) (node (lf 15944730714125) (lf 6913040483) (lf 1116999922857476160) (lf 738667313292935180)) (node (lf 6789194545579406164104) (lf 13503584176538181550126) (lf 6198817661073102192664) (lf 491552)) (node (lf 93091568007182266614972436) (lf 70926889492541) (lf 9298185939426093072448) (lf 93091568007182266614972436)))) (node (node (node (lf 1335431) (lf 1515577) (lf 3244301) (lf 98415686696972)) (node (lf 14161191059) (lf 1794243) (lf 13087703092) (lf 127555362357352)) (node (lf 104464276209806) (lf 131407277777095) (lf 92369177608216) (lf 96766553096206)) (node (lf 59926672416805) (lf 2056419) (lf 9297969753449839362088) (lf 130852890460196))) (node (node (lf 11074117765) (lf 35738222026805) (lf 3277089) (lf 12013699092)) (node (lf 10268893319) (lf 134154714497172) (lf 954870334661230632) (lf 8781316786604770230280)) (node (lf 125906229436579) (lf 15638257893) (lf 138549740404776) (lf 9932603412)) (node (lf 130303739076749) (lf 16980549845) (lf 9371810775139363586092) (lf 13288325190))) (node (node (lf 83572078723204) (lf 12953575583) (lf 3326269) (lf 1062947929356861476)) (node (lf 101165338624136) (lf 1794203) (lf 878307492533633076) (lf 9127854088)) (node (lf 1384489) (lf 1639370194860933164) (lf 136352327729216) (lf 129752707727386)) (node (lf 11879702697) (lf 1121531563521933496) (lf 9150620984139798331438) (lf 11879702697))) (node (node (lf 11544002701) (lf 12953518256) (lf 3260783) (lf 13289021510)) (node (lf 33537319477269) (lf 1876069) (lf 1117009268907638868) (lf 1062926485121630220)) (node (lf 8560118009301034123400) (lf 17114718383) (lf 6641584557038233780252) (lf 15570108448)) (node (lf 1098977826827436180) (lf 70927023726687) (lf 9150621013826612281444) (lf 1098977826827436180)))) (node (node (node (lf 1597603) (lf 4362543145) (lf 3162383) (lf 98415686975500)) (node (lf 46732801155093) (lf 6375989319) (lf 16913031292) (lf 130853897240686)) (node (lf 1297054836638056472) (lf 9076870068535266164902) (lf 125354526933016) (lf 127552879132686)) (node (lf 33538124849165) (lf 1859763) (lf 8486367057400671240232) (lf 108863462883376))) (node (node (lf 1543626759) (lf 33539064504349) (lf 3457321) (lf 98417296834592)) (node (lf 10671546503) (lf 135254360342678) (lf 1116999921246863400) (lf 9127067656)) (node (lf 8412526040113757855906) (lf 15638241449) (lf 126455380754476) (lf 127553281785876)) (node (lf 12819243183) (lf 16443416757) (lf 9298276000423524368428) (lf 13288603718))) (node (node (lf 92369178402948) (lf 17114325179) (lf 3211615) (lf 12013928496)) (node (lf 102815008792731) (lf 16980336797) (lf 878307492936286266) (lf 8781343810401557757964)) (node (lf 89464347826477860678582308) (lf 15906676909) (lf 136354743648356) (lf 1071941381092261914)) (node (lf 434227) (lf 17114833147) (lf 9298023803242437673012) (lf 434227))) (node (node (lf 9961593097067773902854) (lf 1630279) (lf 3482023) (lf 16577790056)) (node (lf 10537361557) (lf 130307497681061) (lf 1135024766928781398) (lf 129751768203276)) (node (lf 12550774947) (lf 1958121) (lf 7084387479601361141788) (lf 108857959956512)) (node (lf 1515687) (lf 140204243271870) (lf 12013600776) (lf 1515687))))) (node (node (node (node (lf 286727) (lf 1466519) (lf 1729453183866994752) (lf 98415418540040)) (node (lf 10604372102) (lf 1035945575395639430) (lf 3219847) (lf 1044943977214443590)) (node (lf 18144022454287) (lf 1062977070778040484) (lf 1117019164512288870) (lf 1062926486464200716)) (node (lf 128654538801314) (lf 1908913) (lf 6641611585233067819048) (lf 8707655926492527198244))) (node (node (lf 1409392645) (lf 12953526441) (lf 3162395) (lf 1044933529370951694)) (node (lf 86321931657349) (lf 7449731087) (lf 1144021517937393688) (lf 8707493781512778776584)) (node (lf 1351717) (lf 57731273498665) (lf 105563585773596) (lf 8781343814799604269076)) (node (lf 11879686285) (lf 8389566565) (lf 9150611973642008690728) (lf 11812208688))) (node (node (lf 13355786375) (lf 68723839311925) (lf 3260721) (lf 127555362160672)) (node (lf 1677893641) (lf 8120885273) (lf 1116999921515298860) (lf 9127297032)) (node (lf 3154452519) (lf 7449976939) (lf 126455514972206) (lf 10335027226)) (node (lf 1450033) (lf 2040055) (lf 9150395804158429397038) (lf 129757942218856))) (node (node (lf 1206980094170578948) (lf 70922862567473) (lf 3539301) (lf 1062947930162167856)) (node (lf 18143888236565) (lf 12913148743045081579550) (lf 954870336271843392) (lf 90169349013516)) (node (lf 101716168319113) (lf 13503584176538450182222) (lf 6420169582758764707864) (lf 11811553312)) (node (lf 33538661720085) (lf 17114816731) (lf 9371810782835944980538) (lf 33538661720085)))) (node (node (node (lf 1335429) (lf 2023591) (lf 3227913) (lf 98415686418444)) (node (lf 1812111379) (lf 860169) (lf 13087604776) (lf 130853897093214)) (node (lf 87421577519247) (lf 1892455) (lf 1144052856904466556) (lf 891790796242812942)) (node (lf 1417261) (lf 2007219) (lf 9297942731852075089960) (lf 11006623780))) (node (node (lf 10000343173) (lf 16711622809) (lf 3326235) (lf 98416223059988)) (node (lf 7822230220957683957892) (lf 14698569875) (lf 878296496611885096) (lf 6051198663690790535176)) (node (lf 88255274378863047984037892) (lf 8121032805) (lf 125355600674856) (lf 1071938082556870676)) (node (lf 15906218125) (lf 16712114405) (lf 8412580083304722071596) (lf 15838576700))) (node (node (lf 7305658333200028598407) (lf 95509714830349899516968988) (lf 3473717) (lf 806241101328810020)) (node (lf 84122707067016) (lf 6376087579) (lf 1135014320159031342) (lf 127552476479496)) (node (lf 15503515811) (lf 2056427) (lf 105565599039546) (lf 108861986488346)) (node (lf 1369129474381430828) (lf 8658034793) (lf 9297996778346138517550) (lf 15838740588))) (node (node (lf 95118293049477) (lf 106115624272048) (lf 3309933) (lf 108863664209980)) (node (lf 33537051025429) (lf 15772459235) (lf 1135014321366990912) (lf 96766418878476)) (node (lf 8560118009301034123428) (lf 16040943847) (lf 6346391613663047041048) (lf 108856349261856)) (node (lf 101716973625493) (lf 16980599021) (lf 9371981922920320254016) (lf 101716973625493)))) (node (node (node (lf 1597575) (lf 4362543157) (lf 3260685) (lf 1044933529236733964)) (node (lf 10403111059) (lf 1925315) (lf 13087801408) (lf 1071986465699643500)) (node (lf 104464276177038) (lf 9076870068535266394310) (lf 94568200896536) (lf 9529950222)) (node (lf 33538393350157) (lf 2056403) (lf 7084387486198430908456) (lf 11006902308))) (node (node (lf 11074183301) (lf 35738222026797) (lf 3293473) (lf 9933086740)) (node (lf 14429659287) (lf 1761367) (lf 963877533915988008) (lf 6051225685288554807304)) (node (lf 95119098552453) (lf 16712016103) (lf 98967589650476) (lf 1071938082557100052)) (node (lf 1062946280693858444) (lf 16980549813) (lf 8486529189186280128556) (lf 127556637229126))) (node (node (lf 92368171745412) (lf 17114341567) (lf 3350935) (lf 1071955128611618852)) (node (lf 1269787) (lf 1794261) (lf 1116999922052169780) (lf 78074720927756)) (node (lf 26940786647049) (lf 1639378441399517228) (lf 138551351017536) (lf 130852219371546)) (node (lf 12953460911) (lf 136905708437688) (lf 9298194936729743179822) (lf 12953460911))) (node (node (lf 94568470126724) (lf 1630403) (lf 3285391) (lf 15570108467)) (node (lf 33537319477261) (lf 59930430971941) (lf 1135023667417153620) (lf 108861046964236)) (node (lf 8560118009301034107016) (lf 131407411994799) (lf 6862945485923151052828) (lf 15838576672)) (node (lf 93696104730989123072213014) (lf 140204511772910) (lf 806222407751811080) (lf 93696104730989123072213014)))) (node (node (node (lf 873787397950718084) (lf 8120639529) (lf 3211535) (lf 806234502782550030)) (node (lf 46732801187861) (lf 7449731143) (lf 878294296514854936) (lf 6051162634893771505672)) (node (lf 1297071879269629980) (lf 9076870067985174806694) (lf 138548666662936) (lf 129751902421006)) (node (lf 59927477723173) (lf 1728691) (lf 9150449844055423057960) (lf 11811930160))) (node (node (lf 4764852231) (lf 68723570860085) (lf 3522857) (lf 12012978208)) (node (lf 14429708439) (lf 1108003719927611542) (lf 1135014319756378152) (lf 6493992579054663139336)) (node (lf 8412490009117514285188) (lf 136904835899561) (lf 136350985551916) (lf 129752305074196)) (node (lf 11879702671) (lf 9298276040562678857908) (lf 9372062976718496792620) (lf 15570108510))) (node (node (lf 106507) (lf 12819226783) (lf 3277151) (lf 891811144321777712)) (node (lf 981871590655615122) (lf 2072789) (lf 954870335869190202) (lf 9395503116)) (node (lf 89464347826474012186542088) (lf 16980484269) (lf 136354877866086) (lf 792723697592205344)) (node (lf 1482931) (lf 16980599019) (lf 9371810779537410097204) (lf 1482931))) (node (node (lf 9961593105863866925062) (lf 127008023044231) (lf 3252619) (lf 15839158380)) (node (lf 10537361549) (lf 130307766132901) (lf 1035953271707844708) (lf 130851279847436)) (node (lf 15772115117) (lf 1958065) (lf 9298023790048298139676) (lf 1044943972181000224)) (node (lf 1515671) (lf 70927023841401) (lf 9127780360) (lf 1515671))))) (node (node (node (node (lf 548883) (lf 1564839) (lf 1729453183732744256) (lf 806222408020246540)) (node (lf 11678113926) (lf 860231) (lf 3416479) (lf 1062958375723958342)) (node (lf 52229017165851) (lf 1099005867797004452) (lf 1135033563021803622) (lf 81373390077966)) (node (lf 128655344124076) (lf 130857723297968) (lf 7084333443002902364200) (lf 11006345252))) (node (node (lf 2483134469) (lf 12953526425) (lf 3195163) (lf 1062947927880466446)) (node (lf 6641530511650192507012) (lf 14430150867) (lf 878307490923020316) (lf 630578723212591112)) (node (lf 55528357437477) (lf 8121032807) (lf 105563719991326) (lf 9932374036)) (node (lf 15906250925) (lf 8389566517) (lf 9150620980841263448104) (lf 13288128572))) (node (node (lf 10134610055) (lf 68723839311917) (lf 3309873) (lf 129754385448992)) (node (lf 2214797321) (lf 991317) (lf 1135014320024813612) (lf 1071931485487333384)) (node (lf 6912548903) (lf 1941739) (lf 105565196386356) (lf 90170288537626)) (node (lf 26941189365801) (lf 2089207) (lf 9297969756748374245422) (lf 130857453863016))) (node (node (lf 1206988890263601156) (lf 70922862567457) (lf 3457383) (lf 1071955129416925232)) (node (lf 18143888236557) (lf 12913288357382577569822) (lf 1026927930309902400) (lf 738667311011233804)) (node (lf 128104447385737) (lf 13503516619794991923246) (lf 6641530511643681980440) (lf 891809487940616224)) (node (lf 93091568025198314593337380) (lf 17114816699) (lf 9298185936127558189114) (lf 93091568025198314593337380)))) (node (node (node (lf 1597573) (lf 2023575) (lf 3178765) (lf 12013633548)) (node (lf 10134659219) (lf 876623) (lf 13087637548) (lf 1062977067421630568)) (node (lf 87421510402190) (lf 61029942616135) (lf 85772107743256) (lf 1044913185855111182)) (node (lf 33538393350181) (lf 2023651) (lf 6862999535715749363752) (lf 127554355527716))) (node (node (lf 11074084997) (lf 12819325083) (lf 3178785) (lf 98416223289364)) (node (lf 7822230220957885309060) (lf 14295916693) (lf 878300894658461736) (lf 6493920521460625080328)) (node (lf 95119098552483) (lf 7047258153) (lf 126455112319016) (lf 90169885884436)) (node (lf 97318390243469) (lf 16712114389) (lf 9150449846254446313516) (lf 15972810812))) (node (node (lf 1122313) (lf 8523341855) (lf 3522869) (lf 98417297031204)) (node (lf 101165338640532) (lf 1794259) (lf 1144021519413788718) (lf 129751499767816)) (node (lf 11745419399) (lf 1941613) (lf 138550948364346) (lf 10335535130)) (node (lf 1369129474381414440) (lf 113643749955258445950943288) (lf 8486367060699206123566) (lf 15972958318))) (node (node (lf 10470137988) (lf 12953567408) (lf 3342701) (lf 127555362160700)) (node (lf 33537051025421) (lf 15772475619) (lf 1144021520621748288) (lf 8707655913298387664908)) (node (lf 8560081976655523119240) (lf 17114718439) (lf 7895918118056491204636) (lf 13288128544)) (node (lf 1098979476296319140) (lf 16980549869) (lf 9372062987713613070400) (lf 1098979476296319140)))) (node (node (node (lf 1335443) (lf 3825639465) (lf 3293453) (lf 1062947927746248716)) (node (lf 1220629) (lf 1925339) (lf 15436636262) (lf 1112519965682810988)) (node (lf 35736342749213) (lf 9076870068535266394278) (lf 98966247473176) (lf 108861181181966)) (node (lf 59927477755949) (lf 2056371) (lf 9297996775047603634216) (lf 11811651632))) (node (node (lf 1105927) (lf 35738222026781) (lf 3326241) (lf 98416625713178)) (node (lf 10671546515) (lf 6376054855) (lf 1026927928699289640) (lf 84671522357256)) (node (lf 125906229436549) (lf 15638257833) (lf 105564659515436) (lf 108861583835156)) (node (lf 1433647) (lf 16443547861) (lf 9150611975841031946284) (lf 129755660517446))) (node (node (lf 756688309476966532) (lf 12819325103) (lf 3547567) (lf 98417297588260)) (node (lf 32437673631771) (lf 2072795) (lf 1135014320561684532) (lf 81373255860236)) (node (lf 57727649128485) (lf 1639378441399468076) (lf 139650862661696) (lf 10335813658)) (node (lf 11879686313) (lf 1121531563521933496) (lf 9298276001523035996206) (lf 11879686313))) (node (node (lf 1171471) (lf 1728707) (lf 3309935) (lf 15570722920)) (node (lf 33537050976269) (lf 13134604257418583777378) (lf 1144030866671910996) (lf 9396011020)) (node (lf 11745468579) (lf 1958125) (lf 7084306414808068325404) (lf 15972810784)) (node (lf 1515699) (lf 1148555360443678910) (lf 98415417982984) (lf 1515699)))) (node (node (node (lf 1089541) (lf 12416622761) (lf 3260687) (lf 98415820636174)) (node (lf 83417800140907063963435012) (lf 5302181903) (lf 878307490654584856) (lf 6493884492663606050824)) (node (lf 1297071879269629976) (lf 1908841) (lf 139648178307096) (lf 130851414065166)) (node (lf 59926403915789) (lf 9224480056518695862450) (lf 9298023796645367906344) (lf 127555160834096))) (node (node (lf 9597689991) (lf 68723570860077) (lf 3178801) (lf 417824)) (node (lf 14429642887) (lf 135254360244374) (lf 1144021519011135528) (lf 738665109706276872)) (node (lf 8412526037914533249156) (lf 16712016041) (lf 139649520484396) (lf 130851816718356)) (node (lf 16040468655) (lf 991351) (lf 9372080991117006307372) (lf 15838576734))) (node (node (lf 122891) (lf 17114325167) (lf 3293535) (lf 1112497971423395888)) (node (lf 981886983818403986) (lf 1745053) (lf 1116999922454822970) (lf 1071933684510359564)) (node (lf 97318121824393) (lf 1135037413930598572) (lf 138555109113976) (lf 11006148640)) (node (lf 1532083) (lf 16980599003) (lf 9298185932829023305780) (lf 1532083))) (node (node (lf 9961593105864873598986) (lf 126458200121538) (lf 3408249) (lf 16577822828)) (node (lf 10537312397) (lf 134706081079461) (lf 1117018065000661092) (lf 9396289548)) (node (lf 15772016803) (lf 1941737) (lf 9372062967922403770396) (lf 127550328913952)) (node (lf 2023609) (lf 70927023841345) (lf 1044933528968298504) (lf 2023609))))))
set_option maxRecDepth 524288 in
private def p13953 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xbd43284857811a03b442b88978faa0efa230c19906a901fe230807e912b01141404079839a110421f84110fae019c000807890e306e4438489381ce06640344891817602c40294811902201aa447c1ad111b0d1c0c4407b882e1084033800100f50f7e09c813d0672121a1eec3dd07be0a62442c02705ea2212445c049010d06be013819f00cd01d60d780748feb03f4039444d80661fd221dc43b089921ce4398802911300c407f8074910f1f8c1a9488586a60fe40334883804a019a08bc117039922060e5805f10ff1f5c21f48518692214243ec03d053e01ea436c0c710d921ee0dc805e90f300ac3f047e5854a1f9243bc21901b121d6046886490e7096406f41b1836201c2438c105054a017c1b3886f8286108223ec47d00a51f7608287dc90db00e4431486b868a0d4a0dec03f037907c611081f09083048c420486981f6024406f413382660072433c1f90221219608382cd00fd218e084885d10c3046c42fc433083d2176151810900f5216e01e829f020a039c03d87d900c9212e091884a836706cc019807490b3064403340af876202ba42bc2a30216017a098c091014e04c400e4855814e02a4429c3bb03dd21460e0818a90931fcc205c40b00a1211e1518850815f088c1ea40ab815e002c0554841835604f2168c2d105a621021f7c347034e06121f6c3ef07da2124423839e90a3042c03d484f835a01c2233c41100d507d623381f4854f0a9c15d47f3854a1fca426c257108108c61f48230903b02dc05d801c90370c4c13f4807808a00723f9c0390fc9022e02481b701151fc602280548fbb00e403d44898332207a242c03900f9120e0dc82aa88ff042c1df8461800601ea22cc34503720da222bc049101d11560248084879f011413a881c82c300b40b0405d80ba201a0bdc02502f50efe030847e86230f0c18840d9877e0f3a03fc06101b1017e02f807e83cf076c0f341eb83b607aa03cc05f00f1020602f808080f7017c03d406580ba0192034c05d00d101ae02e806a887b115c21e445388aa114a216c455085910e6242843888a3118424442918906116414841f588a207d2155c29f00be1f720a5c3c9029502e615580b88fa70f143f94475878a1fc20bac3c902e909fe13a827e87eb0f1c1fa43f7878e0fda1e9c3c507a50f461e283d087f70f1c1fd43d5878a0f520f8c1dd03e10c661e48318863b0f2418e431587920c521c8c3c90fa50c5e1e48316850b09d4142428184ea0a0209ac3cb02690ae61e582b885770f2c15d42bf87960afa1c4c39110350cf60d5838884e70cf41394473809206f222ec36905ce11cc15ec47508b905ee02e80eb011a0af40354017802e05ec06f47df808a00bc3ef430b83460c2a425c1a3027921261688848903b00bc40e4477805a014a0a1c46108ed010e1f9836880830104021405b834a01ca021c0430421016602c800900b504ee0a1800d02752126167839e884f12142134411890a1042423c2770531211613487b084b7077c12d484387ca0292113c22704120342118c1df04b208c2420c1df046120fe2198118907b098c0e6483b82fa0a6240cc1230311112622a844888d711ac242881890730bcc1a9447d81622022211c47d084520de091813e86970d341a5839e906b00fc0158054886f115421b41e9879607a2419c263023920ae019882a906309e41cf482f805601ba2cbc1230271164e2cb82330b251ff60d487fc904f00cc0918826905b00fc043441988aa1062415c1a900e910ce23a8432903311040e641878692062c40c818690530d2414c4827835204e2412c0910609208e1a4818a904300fc042481f8042019a40ec1230039206e101839b062d206609181b4902f011414147ef82ae1fba40ac81100cd204e0f181e1003920461fc83548fdb00840ac87ec901f0c4c141480d8382021a223c461088d05864068161042120360b480cb00ad202e02e802501e20192404c05500a608a40674807804a01ac1fc835288db118423640b981720aea20dc3e107e1102e20d84830815103623e840c87b30f141ec47e3890a11aa392c3c50fc511fe166810b01b108261048270857b0364212840e83d30a9c15e409b813607a20a5c14b063111ee39386d701ce1c8a227c0e70e49112e19f84868813102422741e983b607a221dc47b087507ce0ee81f28227112c23f410f821e08240894805823615de20884850861119e23d8466890f0f141d8822307a5112e243844a87af077c1e383e7073d07be0ee81ee87130d1c185c12303090c1616980dc85e315dc2c8823b0b2909ce1e283ad07ad05361e4814d05e20c5a069c30507120c2a066c0d303fa0332137c27303f209ba401c09101b92006018806e8fff06cc3fec03300e11fee103826c8ff300c407f806e850709d414147f7878a08ac1ec47f5835e01c218dc0b501a105d60a5831a82df05bc0fd817487af08ac1eb47f3845a0f623f8c3ad07a11fbe01381910fdb019c3f5c1cb0fd3104424284408fcf0d1c14c47e5837201f2033c05d00cd1f8e1d583d480fb017c03e47e1834a01c20dec1bd010d1f7e0b180548fbb00f403e47db84c20f6c05247d9881e1f5e241841a884b120c21247d5884e121420e43f988da118420b40a5878e0fe2051c0a3014a007212dc25b07ce08c23e9c14b062d04d605a82ba825f0a5409781350039) (q (ReplayFast.packedGroup 6 0x15f411e857a8dcf0b4c43b464981520884056400781ce001a203c6490dcd046e1e6840680c310bc08d4007884a018400388648e5f068447542ef85de0c5a173c10704460b34173424d81e607940ce83eb0499114e05c8304849b09342298356885b0a2435d427b84f620ec14386cc85230a4411142e9853a0fcc15b82e885230a4421684628dd71cec1438736872b0e541f8405d85ea017205ac0b5057d1a5e34b86d700521b9234bc027004a1cba22dc02f11dd0b9e213845b05cd19261f986ea872702c442a42118d2a1a5c10843658c8e1924108420b82860d920f6c0b1022101760cf834500b9024e15780930151033e10581fb019d06ee0d18163005e23bc2a48123027207b41dc8301071e09e41c982ed109a061404881bb115523c611680ce84b3096408a48ef83ba078409c47258e4a0f541d782e2837f06fc411411387fa044a126c3eb04ce0932476c1df03c2062a475c3eb119923a6184834091cf0fcc095454982c61522472c86f0085238e0d1818891c30d1446fc3eb01ee204246ec0f700d5047607381070239236e01680cb807e20b40658820912303ec44848d981ce046a46bc269023d1fae3f588b891ab077c0f0882280c30a8403048d3829205b2468c25104d90b9606182e4919f041c16682e6863702e405680a904420c6a202c26907e61012466c34506a9232e1228112919307740f0813e918b07740f0838d07360c0409f48c3805a032404780a8917b0adc148483d832e20f20f6c02f02ca07b2045c1cd0206022a45dc0e91065114e229846e915b03fc41548a781fa20aa08ec2690239038604a80e0913f03f4448c2d305c50b96079812083db07b409c4291820e0b34172406180c20a42442c0b9079d094e129826a90d303d408e43cb85a621a209bc03f005e204a099c13702650f260ee81e102810a161e483cb00920a12148c2cd052121de0f181df01bd21360c4884d030921d61dc81ee80870a84021485d8162033a098c035026108660cf888482270864089483b851a22b240cc1a1113d1e060cc87808a4b06ac2924311864a0c422b1c347103102e61e580b88ac315842ab84030ac520d60588114906309a40e6482584a2070a404c2750fcd1fa61dc83008cff03ec4124525805e059c09182fd027911f611683d487f700ac022880885af0b5c14c43d1807221721d8c27710610da607e82d300de01cc005800f1076037a111c0e510e9061e1d783d0810306e40404113830e044c43b40d9843a03620e0c33f0fed061e1d181e682c3097c1fd412b854a0da206dc223076207ba060c67d0cfe030436780db0e3a00fc410882d0256032e12e805300aa224423e80cb02920842095c1610df6030436780db0e3a20b40db812b0f421dd43e68269003e00b4017873d0f2203c40c881cd0fd201aa0b0c0c10d9e036c38e882d1042097401f812b0cfa19fc01581c1070e22ec41a889102c1036e03b812b0f421dd43e682690f7e042445e86fb01b61d4c073811d114e10ba06dc0770eea1efc08488bd0df61f3409587a104d2036c3d6826f032a14da06dc0770eea1efc08488bd0df61f3409587a104d2063403c81b703721f2c37d812b0f421dd43e682690f5a09bc0c380f50a4e036c29248bd82561e843ba87cd04d20304367802b00de09bc29380fd021d1f563e987f700b1020608583bf0faa02020e0c0c10d9e0704416405f80be22be43f81cc90b3072c10d81cc8f6f1eb40ca86fa869b009c42c40c1918604ac3d087cd018208c613287ac81830dec3e5812b0f4208c438e81b90f6e030437d88bd039908c63d682310f9a1edc09587a101821bec0ca8265115e0732118c7ad0f9a0dec3db812b0f42030437d819504ca07340db8089002a004c1a6829903160b4c118434d8f9a1f2c3df83f3069a0fd41378556915f06dc0434801809200723dbc441082204ac3d080c10df6008445e80668abb039c3a9455b831e1eb22acc7f3037205d643f81ca818305d4060875282eb03f40ba40c18f5a04ac3d0877502ea038c13187f90e7a03040908431084e21d43df4513819a14620bac775105604ac3d0804f0f220554037880100121cf406080cd05120a340ba85128a77030c08d436986d201f2095c12b0d9e0e1446143698842050c1b4414d80260534141412b825614ec02c4549805e212a29dc38502561f343e287d3050e0f343db804500aa00bc29880d3065e156a225c7c505170a1c3db41758f6e22bc3e2412b83ae074c1c2837d0f8a1f2c46287b702ea0c3c29d828b0d9e058c3c880d30ab204ac2a4844b065a1572463c02b00e1231646186cf008a0a0c1c8814d05de0612461c28d0f8923063f58068917f03f441748bd832a1eb222ec085010e040c0db845c8623051c1758310903306ac40c48bb807e11f441048b98332019a45bc0bd057520260298281016a202245ac47f081d22ce077847e83d710ec0f5456783ca159a458c049050122be19b8282915309841fd46f391521bca377c7850ddd22b614487b49157010400e48a983321e12453c71d0f7e1d4c23fc4250fae0a8c23f4799850e1bd23c4c2870e2d1e060d0819f0f011e163c4879903361e123c4c19503221e22379c8a30de622960c786e8810300f414f808091470664450c193032e1b8a43bc3a310ed227e0778068913b012c141489b8cc61976143865c9133) (ReplayFast.packedGroup 6 0x2ce09282030402070c1cb838d03ee077c0ee833904da0fc406c80b30b0e170c2e485cf0ba2085c1d381448167077c0ee81e3043602cc2e385cd0bae175411983a3022502ce10d81df03ba08742e985cb0b8a051c11c83a7016508760ef81dd080610ec3d882390b81078e2c2858b0876163206cc0d9039206fc33881b90c3d0366100839707ee077c0ee80d90bde17742f885e50bda168410e83a1028b08f4089c147016503660898555028a077c0ee80d90bb2178410b83a7047a02ca06cc3a10b4e0ff421e848101b1044e0ef81dd0b2216542ce859f047a044a026c01f02a601340fb820302e60cdc40b81e308d619720f1c6630d2218941228684809b007c1cb838d040207dc1bf804d0cce1a6c13683f1121219c20bac26507d61742026c65b003e0cdc1bf804d050600dc0a9812f04020e5c1c681f704da0fc4485412f83720a940ba404d803e0cdc2948167040608040e18205009a07840ef81e3069204bc0c54529840607dc0b5881702a6196c235c6810c4209143394337866e0e221b6c02f11910c8632781550bed0a7e0ef81dd053e08dc479429f83be07742b982330ae9091601e829f037205d20dfc1df03ba164c0ef81dd047209142c7401f803e21dc190801f06f60e6c1c6820303ee07840ef81bf0d1e0df40b983d308d60c0c41183710b4506fe0df836c88d70774413436d86420dec235836c84770fac2bc85e30476176a248c26504d218f2235c46b0f4a0e5c1c6820103ee077c0ee826d07e219641f5854b0a8d11ae0fb838d07a6080c0b983970402077413683f106ae056429885290a5614cc12284030f610db61bd867686af181448485f686430c842974355892205d401b881286430e6c1bd8203003e15f418c838d06ee0c0443d81c503ee080c0b6838d07a60e5c100826d07e20aac190815708d6242432742ab838a07dc100826d0d262424337401f86f607840ef837d003e0aac44d881706e2208a155c01f06fa1a541bd820303ee0d540a9816d0556054c0f081df104606dc460862d0af618f2155c1e103be078c30d86070c1209a40e7843f10460f3c3eb81b7055618421aac69506ee007c1aa81e103ba0db4017813f05e616640f081df03c6208c1e781b706ae192c34487b1111e0aaa1abc3570cda18f4155887f106116660f081df0c56208c0db83570c3d0db61bd837703ee0e341e9839b060616643c785a306da0dc4476459986f60ddc0fb837d040209c40f081df0b32121420b84470bd61a4c3228807106117ae0f081df100e1fba2ccc38d07360c0c30d861511a618240ab82690b31121647f865088d71a4c0ab865686ab185c313869900f2191a147c02f118901e631c826900f20424345401f86ee0df434a837b0a5e007c30b868f121e189c31c87ec803f07dc1018173003e0a3c302885106ae17da147c1e103be0a3c31285eb0c0d0a3e0f081df051e18542448417081e11b43eb846b06a50a3e01c81e103be0564403817503960a3c4438440803f18842fd81e103be007c30a8489082e103c23687d706aa11ae14788070909007e01c81e103be056400f828f08d50d561aa801f0d260fac337401f85e60bd448888c911aa007c319860f0d06237c334491183c2077c30585eb900e1fb2297c37d0cb50c86298852f064214b22f3c32709fd177e2f585df0466179a487c3770c0124361f582650b3d153e01988c888d7201c0ba435787d6099423583568a97152c119854e921718ac30f890984ca151a43ac1d507dd17ce14a835e81a3013c06845a7843a05140ae45a5863e0c642d140ef81ea03bc3a245a38b460c8c197832d0b4d168e2d18327065616922d1c5a3066217ca3dbc7b7032e06643784133826621d2030c10508fe0182212c425085e14ea426c109107d0f8e1f183f4829305240e147e187d2213215fc0310fc109f63b9877505ea1d7a05fc0b9003a09f405f82be920f0cbc094878e84b306b4444404b8cfe0f2c07d804b04b124160aa81590f1d1166152845890e70244439462d81ea18b2471c12311c51176150845c92070f8c14c416191520584044489d902e00ac19b87f0825b064c096487b8352231a230c34508c120fe152887a860b09a40638120812b20fc20f404b8096025414080bd060909fe13f889d054d17a62f782c30bd1240614386f891ff009c03347998f321be23c2c37304be0fda3c0c7810f090036009800d00a923461cc8134873b08141ce82ba83a3074411288d09143228437648d381820bd4372417582ea01f21bac1d311a505461ba815105dd23f6131805e91f7099c09048f984ea0a62465c02100d510ee20188ca8167079c21d815c816302c4059808491ef0ff42aa425d810e09740424075806601d247ac049050523560f081dd006a04fa400c1e103c609d44004639836e06e431c488d868e23b2428c1b711a91a560f081df10a118e60f081df10461a52317c0690af703d40ef80f101ce18bc1e586388af3077c0ee857b0af11b9e0c6863783c2077c446462d83be1b9c077862d079618da479c2430b1d15360d48349840608040f081df030606241a481c28a8f077c0ee85470a9a08f42aa48ab8c06055432a488f90fe20f243bc1e103be223a432c0f500d115f6015857c837f07840ef81be900f06dc411445b82c6116a373c0e301d61b9c31b457d83c2078c13a88068af7))) (q (ReplayFast.packedGroup 6 0x50607d82d30cfe21cc08a4137832605542ac4125850e1d82089c1950ed5036615181b907e60daa059c25d02210286189827e8107050c021407d875e11f203cc3a9025207ac0ae404d81420b2404f403381ce0414290401f809a196c00f818d0c6e00cc00f80790326194203cc033003e156c3294033803e063431b801f006601b60cc80c0806701b403c801f031a07840ee807d067600cc0a0407d803e06340f081dd027200ce019860e80f3013400f818d040607dc0b9807c80db0494036801f031a00bc477816700f21a3c0cc80830c2901b600f818d0c6e01b418f804d003e06341cd838d040607dc0598665033e193403e8173005e0c041e440b380da0c7c026801f031a080c0fb81e103be06640c880b30ca501b618f804d003e063410181f703c2077c03680790106182c059c349031201f414a813702e5020e00f804d031a080c0fb88c702e601f432840798dce007a036c01f031a18dc060804d003e064c32d404d803e0e141c18079009a020c1c6839b024a0c0c0fb83d306fa0e240c681e103be01b2041c615033e1a3a026c3850706007c0c681e103be01340418652809b0e0c1c2801f031a07840ef804d0107020c03ec39b071a0774180813a809b013403cc38503ee0e341e9837d07120e0c00f818d0736080c463844d02e20c0c03c85a30f1d01e603c8385003e06743378385003e06342268383071a0e6c181820303ee231c0b883d306fa0e242d14079870a0e0c1c6839b089a0c0c00f818d040607dc463817107a60df41c485a30d1d0136026801e80db060c0e985a2809b01340cf81a10c9d0136305819d0c19007e0a2804d003e0e6c1cb838d040207dc036838507060e241fb83d300f2116c18180c10d0601f42da85b90b6e0d8c20085a903aa16b203cc04d070619f4026838d07060e5c1f8804d070a01e40368383071a0e6c181801f0712205c0eb81f707a6080c05985a50cdd02ce0268383070a0e341cd80790606075c0ec801f071207dc1e985a303be077434983eb00fa177a041c1d3030501e60d1804c80db01341c180c100f205141a285fb0c1e1a0c010806c80f301341c2804d003e0e6c1c6820303ee0e2433b8383089a0c041e981710b4501b640a83eb0cd101360fb804d06fe0e341e9801f0712196c10181df0ac618dc0b6835b06ba168c155404d8182196c026801f00da1a0c0fb820104e20e5c1fb839b0406190413485570c5e105c2238831036e20b4476888b06860c7403c821a80db01b41008397003e0fdc30d86190cb60e340fb82710c1209a41ea8613073a0fcc2f4407986c61542036c01f009a196c03c87fd00da01c401886690cb6080c0fb816b0ca2020c0aa85fa810707742c181e50c6501b63fe806d0182007c32d804d00f219a41c6820303ee05ac1cb820103be077404183f104da02cc132823a816703643024083840207dc0ef81dd053e09b4178406d803e013432d81f70ffa0804059801500da02240bc829904d60b6c101801f009a196c03c81f702d6020c2a383210a55020e16d8203003e013432d807903ee05ac0418265037e0d5c06cc1550cad020e0ac865a80db007c026865b0ffa02cc101839b00da200418e807903ee05ac1cb838d0402020c12983f707e2044c06c81bf02b312443d840d983be07740e480d90641044e08985470641044e0ef81dd0b0e16542cd85910b42167c1b1823d0ce102ce036820300f207dc0b580851026094c05986830bf619a41328155096102ce1c6839707e2194c327865704ca0fac276407983ee208401f802b04a601e4409407d913219da03cc397071a08041fb83f102261a0c24884eb09da0ff4277404d8cb6013400f80790166056440b82030402070c143888d0d0d013600f804d00f202cc0ac8817039a01f410182010386078c152817500561514195835482eb0d3c18f839b071a0c04339836d061e05d20f1c34f063e080c10081c303c2077c102821103160d0c0f1421180562312102c34f063e0e6c1c683030caa055c17a858883c70c7c30c8219051e19520e6c07902b2205c05982870c45056603c80b3003e18842fd8159007204bc340407d83721a0203cc621003e080c1cd831d07120dfc199830d009a08040fb820500fa15f41b681750d32185c03c836482eb007c34081b9054a0d141b3847108221214307407d8bf6007c1c4837f009a1a0401c81b9025e01f40e68155046102ce059804d003e0e340fb81750c5218942fa837f0c4e0d140f186070042019c20b846d06a60bcc1ea834083c717d4313862b072e0e3410081f70a9a187413683f10c3e0554486417584020e5c00f80b3009a080c0e1838d03ee078410281df02ea06e4446818b04221a6c1a181e3043618642a6821c82eb02cc1018201003e070c11985ff06fe05d2119c04d0406080400f81c304660dfc03e81cd0396055434082318fe6107421084110fc6050c40f82310cae09a431d423184620d1422c82450c3620e42a7424587fe2332118c2310d3108ce00f888d070d0876455826d07e219c41f5859e8437180c010881507d619c20f1c2650ce105d63008605072e0e3410081f70bee09b41f88174828b007c340407d807210fc3eb87f300fa0a8c34640b3809a02cc33b837f07360e344748113871a07dc1ea40b3809e013400f802f06da23bc1ad80b3118903662a082330a85) (q (ReplayFast.packedGroup 6 0x1c9c07a806f0dad02660e682770802061400a81cd01321ccc13387268133038c149801901321f6c06e825b027e035c268809d09b9035e11b80d6827f12a404e84aa813313dc04e84d880eb0054071813d001e006427582dd09e601d426a80ad048602743994075839a005409e84eb05ba13cc04d812709be08dc03a8129094202643994129876a07c203ac0e3001e006403a80a8824f0ed420d407584420ed407182930032037c26f8237003707bc3a581650ed601d407386f0802b071c09380150136006c00781c1027e09e41d683390601005600a80db038e049e24581cd0932100c170849a802b071c245813d0136073413c827703360bcc093815b01820b7c1de81b10a1213540d3835107d60f5c26280150f0e04a40f582950036062a0d8c15b039a071c201849a8317075c0e8818a82b70b84245412789160b840cd82f3038e07340d884d7042a0ea40e084bd024e04a419783350a0e051c17582f908ca102421e81e704ca056a0d8c1b1039a026c06083eb0336124c09487868363122c0e082df036212cc16084b48337122c170848b03360b7c0d884f1058213e20cdc09b033612640e6809b038e09e418483b708060b1c27a41d184be0dcc0a4413f815e04fa0e3c13d092906c613b82750571005600a8085010e0dcc454419b84f20eb4184418587660aca0a5c7650e920394398413d84de076414a801b03aa0612093c4bd0a02241c26b409b8136066c137409b8136125206bc0d70e95026e093819b01360dfc3cf409b829606c404d813d039a09940cd80af02a6003c00a81c700aa078209ec1cd027a126a0d8c12703a207320a5c19b039a0a5413c81b1029619ac1f6414b8336052c0e641e18f2e1b140aa8786838f006c00782fd027d06c6248865a81370dfc04d41a78a160ffc284416582961e5c134876a829709941338764813705940d8809b0be6052c13981a682970734093814b093607ac10f813d09a6130412487aa827b100c24c409b8362052c10981fd027a049c0cd879f069e073413a835b038e08ac10f822903c6078428484ed0a02135c25183a304ca0bac17b84650812026c27a82c503d213ea0f0c1cd0362052c1ad81c70456087c093819b0f3e078413c827704ca13ac26983fd049608f427784a709b60b7c1de83d683c3049c3d541c78296084c09e812703361e7c1a781cd097207ac25884bd096e121c116826505d60e94257849d05ee061c23284b30812026a0d8c14b044a12320a5c14b02cb049c33b867b04f20a541f6414b891a0ddc093819b0f3e07340a581c7036205940e8c2650f55071e0cd81270f8e052c3cf81cd06ea05bc41681c10e3606e426684cf07fa132a0d8c1d1067905960e684ef09da0ff41ec84ea8297066c0b281270f8e1e7c0a58295003607820b2c78506ea0f9c2b1414b802a052c0dc80870e35052e0e683d902c904f6186812703361e7c0e682090f560994103412783360c7c0d8820104060d741ac8127065a0812093c2790036003c13a850509fe131418a814b06e212ec09e84cb024e071c3c1420984f209d418c81fb0ff5081e13c827509d2052c258420586b2073413c827509fa0c5418c836f03f6081c281826d0802139a101c20104060814197833109fd081614a801b04ea0c7c13c81b10402080c102831506e20d6c0c2420586621412101c20103620c7c0e6849704f209d418a827904ea052c1b784bb097a0ff425f4201863e09e413a8201063207ec1ec42018362125a0e9c3c707b60ec20d8c1b103a60c8c2f341d3838208140d8c35b03620c7c0d3832b039a0f3425d41b186ee06c20e4c49b0932100c24a41b184e60d6c186819b040606c40e9416582ca13220d8c1b1001e06540388218836309d43d1830f0f35066e00d82110362066c1ac835b04ea0e0413c8379062a07340d3820903d608043d581c9043608742608403098d087613c82770462138427682410802135c10e850c846309e413b8249048e0ff426984db09de08761dc83d68437086c26242018402074c194821a83d707ac25e421b8a12091c275421984ea1bd418786fc8413006c43a41d384ea1e9c18787ae8363066c1ac835b04ea0e0413c8379062a006c0d883ee834f09e400d800f034d06c60e682790036003c0e981d503c6069e1ef83ad060d066e13a838104f20de418a82950036066c10484fd036206140e981a68363075c0d3c32f0971066e3d58219001e06c437c81a710961e3c0cd848e8433006c108c1d307dd082614a8209034e0d7a104c29500360d740c281d3040b0c8c19584b683c7078c2834203898a0c9c2614201898a130c19484ac83d712c420184ba83c7141420184e8825706e41a2812a83c309541fb83e7031507360e687a503c209e413a838506fa0c5424b87c9061e1f3a0f0c2750f7507363bc81c504de125413187b08393072411a8239098d0726260823f09d906fe0fe8208833f0e2c1ca4183833204bc0dc80010fd505962668403099500360b2802f00b20034110813882d708a442e40eb88f603ac36e80e50db10206046808082bb05ac0ae4175901e206c004831a81d703ac07b874a82e70a243a6417191721f643f2416d83fa07e408a416b82d616c41fe85ae82d710041ff85ba82bb16fc2d984030b79016e07e805a82b30d1410c4145833221ac234846f0fae10643f280011171) (ReplayFast.packedGroup 6 0x3640d980e301fe058c14686b70d8a1ac408282630186025206cc44d02c60a940dc828d0d6e1b1406c86ce812b025441f40d9832e035e08288fc8133026438d812f0e3600ac1b080bf0f11026606c815101ae1e3c3cf80990d99035e0b7813701ae058c0ab828d04b2049c06686b10d960b4c0618109021e15aa09bc0d702c6000409b4163851a1b0a0a8c02b109e00ac06c8361118e22fc05f818d02a21e7c3e287b5030a1eaa0a8c2a502c605940dc800102ae0a1c0a84165850e1e6a0b1c2870f1505460a88758829b0424426885f0a7503661c180d8825f0a3435440d990f20afc06680d901a6069409787c50d9a031c28a819d0f5504be0978137851a1b3a097c2f50a72067436280c70a3503663c780d7851a1b02002c081000a035c1bf80d881af1b5406b812f026e00e437686fb0dee072c37f41378d4a1a7c35186a7068a06e4472884c825f0e1406cc12d01af1b5406b852501b104ae442889481b303640dc86fb0dee21342108447107a1bc206cc00d0dd9035e017836103a900361c18385003e058c0178549034608741c782ed11c60c2c12b800c800b020400280d706fe04b206bc0d70daa036401c812b0dda04dc37d412b8dd21b84203812a81b30a94352869f0d3a064c0dc86a70d4609a40ee40d7870a04b2002c08101ae1b54002837f0dda04bc0dc82a5102e0c340a681650e0a1c04426886f01b105961a2819306ce11e422488310dfd05360dc82a50dd20d141b38479089220f4371412f8dda1bec37a81850de100160a686d48003055c0c98005000204ba0a6c361120205340b2802d03ab02fc3cc4165854a1bd444a82b5024e0b4c0b2414d92020d8437a8817008a0534186823503aa1bb437d86d9068a21c211ac6f90dda1b9434b86fb000b055c0dc819300090456169811481af035c1c2890106c21bd4119c02d112a205c02287f108ee23441c840bf912a02fc40b40d7870a02041c180d682cb1b5c37b82910db1035e37c86f10dca1b5c37d88d3049a1bfa04cc0390fe6031c01181550815020606b86dd01021c2c44e83850eca0dfc0dc86bb0ef21dac3f98165013222ba040c6dd070a1c2c11887f9105e22fc07187450ede1d9439380810ee108c6216876e845b1a8414486f4839706e41a288e68147014c0a680a281af1b74116882f117e1fe4071874507f6072c3be870f0e56035c3bf41cb8ff20fec45f874510f2072c11882870e1908c60dc82870e521dec42b876c83970a1c3b3412d8df20a343504005825e072c002812d088108b635d828d0ee508ae0a681d48453040c082867f0e8d04b621c812c83cb041446c4151820a220208cc15101b9031606380c50e59022e045811883af0f041e1836a81db038c0c48120811b048c0d58563024e010411782d0809b06840eb4029811a00a40f280ed077e10a4211804c844b041443087dc843f03a4436421d90961fa42cb421b88e61b2210cc78b02b21ed210bc03b0425019e0cc80670077105c01d840e8237114408d41498292210210ac2b70521045607d81148077111c0a187d70075084e0cc8882842301a410480ef81ce03bc3a542098dba03bc3b541c9839219fa103c8b3081e20620e4c2d3006a03ec43981c880ff0a8c16680e900fe22ea08ac80310e6230c08a412d82ae0bd40964205831600942338430840703cc2b3420182da21720fbc7bd05ea1e320fac105117500ee0cc834503720a940a281830fca1164241883f10b20d9c0a383110076093c0fa40bf829a02fa0f8c2d9024d07be1f183f507ca03720efc01b024d052619e807980f20522030c0e700c104ee0ef81ee815311d409d4041852e02a2006c02f00aa003402041ef87d20ab41cf4015802a1c643b881050e9d005600a870b020e1c2209dc4870fee04ea052c561014a23dc2a941eb84c2026a0f4c8b500d102ce059808480ff10c421784270fae01fa0eac02d03a9079e084883283c7098c43441e183f609aa0eec10900bd07661378526802b042400a41d7804a23720eac0910039074e0d081990f2d074608181050cfe1d4a0e6c0f501e21cd20e4c13f0229035e046803d01ad071e169812683630b4c09e41a78d62088c35b419b855e0ac41a5418b84c60b920c4c15b0f4a099c3cb4185890606e4447415b84c62112007c00f05ad04fe007881c8267003c09940bf801e02fa09ec00f105104c600783dc8253003c0984127801e1f9a06ec00f0531028e00780a2803b003c00e40d7912e211a054c7e10311005e07f888905a6003c048803101ba21cc08a8017103902961ff84010abd02760b683930229026e00788431206029204cc1970ee901f63d68781114a1bba03cc2570ac501d610b807880df0a6c45e4019804a006200dc2a9116d00660d088e0802b042c3a2400f802a038c00d80750132006c1d58075078a00540718293001e0064392806f03ee0ec41f080df01d501d603a801b002a038c0078019015a01f40534099852609dc17183af056501d6057801b839a006c09e81c88037073403a809903ba0ed40e9801b0136100409482dd094a0b2c27b409b876a04f40f882dd093e0b2c272401b8136049c00a813d039a12540ee83b503a60064071829301be003c20084e305ba08dc05482210035026600a80e3001e006404c82dd0159026609e809909a604f400a80e3001e0b74272809d0e66)))) (q (q (ReplayFast.packedGroup 6 0x1dc000800d06c201e400180770102000401e811300c601dc3ba863f0c8600ec03480a9041100e600180390d750116006872702c61b72018c82f0062227402280a280870114115403d800600343b2402981f602a43cb81d3036a001607a8522800701dc0018063000a1ffc0214005800601dc0028029118e22fc0c680d8805300e40338003000a00a436280f3029a1b2a014c6b10e7a1ccc1fd81850e6d00160018039001a01dc36188c7035200a2001c0770006001401e8061018603c40a687a9012a071c3a7406180ce1ce4033803d00ee0014084884d083e10cc0f18732807b00343ce8077000a0034033873101e2030c001806110c61d2401e82d310121e6a001c06700ee01ac002806f01860304078802503720a940cc821302e201ec209800303ae108c04f81db042d01be318873d0c6a00ec0cc806901ea1cca035c00d0f421bb4006813700cf01dc03380750131019e033800d06c201dc03c8097005a033c03b800501b601bc03540db812e01d41b08232812f019c03a8077000a00e40068361021601e4360406f80ee0014067884d083a107c20882bd069a1e2c04e806f0e8d01ae03b87b30f1a120c0138191083a104403580e7013a1d3a03ac37f00cf019c456806700c604ca033c0cf007200340608067006a01dc00281b9054a06640a2818300f60bcc0a981d702ca0c3419280750cea02a401d821080eb0d04057883680cf01dc0028067005a01d43c881d1004e064441f841d082202742ae806a80eb01dc00281b9054a228c0a2818300f6059403a83250f1e009c07b407580ee01d4002407b88e211e40a18411089201ec08b806880eb0c7c0c18153028a0bcc45181b9012e0a940da813b02ca0c340a3834100ea036c0ad826f0b5504ee15284710286104403d81af0451019e35080670d81033e0678039001a1b0c09cc0ff105d033e0068039019e1b0c016836106fe1e7c14380bf0f35033e0068077000a033c3d080a90e921e5c103879c819f1e843c181af082e11b43d2872f0f2d027633f83cb012203ec117809c8153048c0e4403981521ff401c8132815304e401cc0a9018e008401c828d019e05c43f9841f018210cc1bf87bd0212235c3e440cf801a01dc14480c70f361e74436806101e21d24025873081530034010828d02a20dfc3b9400d834a0c7c0a480cf001a04ec36983cd03460e0c05486cf03461b140d0853c834b00340a4819d870a1b320afc0f11016042420a84330a75052614683850276057c0a440cf870a0524067813b051a057e3d580f510da1ef2006c04f001a033a0acc0f503420fac408405f81ea201402f40cf870a0e0c09d8149019e05640af86cd054a205c3e2830d0f920d140d787bd07e6082c20b415f804e01dc0af82d3033a19fc04880fb10e620d40b68855005a1b320cec73b0f6a03c4061803d10c61ef20afc75110b61ed20acc0cf070a1e3a067c383063e04ec1b080cf02b208cc0ce40cf80ee04ec18f806306c205640ce8895102e057c06781a5062d057e18f8361027601dc0ce8817112a018c02c815f07220696177839911f222dc16982d901d6005429041598d820564367419d85160c7c09d82870431053e1c281ba829305240a7418f809e08c20a4c28d0292053e1c28772829301dc00086bb0fbe03a209dc139089a04ca09cc077000904ce03b804280f300d41a381ab0ac60cf4091814904ae01e417d82ff038604e410681fb029e04cc09d80dc830f09ec41d86c882cb0d141b340f78cf203da09bc7a500321cc2055c7d3015504960e286f2800300041c280810ebe009c1bf815080cf009c36185f90bfa019c3674001800202040b28773051a04dc092810b06c20a1c119876e824b0d8435c8233024904de13e8137004e05420b2c38301021d7c3b981590ee9042e36186cd032206e415281571102049c36582d302161ada06bc1650f3d02ae24381870155006600c879680031c9c040800101ae0dfc0b1c02502a31d943ba86430c7e019a09bc75d028a1d8a06bc3850003035c3af877301020a943b281b902ae044c00088810eea049c169801481ef19d403387c481af1d7c1c180d681d30a1c3b740d781021dcc3b587750e4e03dc02e405f834201aa021c081000a00a402f801700b6033402180e9018e06cc06b873081d3016c0668043019a03f40b186b1026e1b1206bc0fd02c604dc3cb404385a6035c3c181b90fe610840a182890f1623e41a1879500861e3206bc15101fa0d8435e86ad03721af435f826301e615a42b2882504a2078202fc09900520a9402f82bf031e035c06381b3033a03a43cb419d857e1d22074c0c701d2089206bc0990052017c0ce81b91112063415286b701ae1b120cec2bf0d85063e15f818f018e06720c7c2bf0d7a1ad4082883f083e10cc45d86be80bf0e140d2805f018e06cc0c787968367008c01c81551091063e39882a501e61d24063822480bf1b1402f80c30d86025435b405f8d5e1aac0c7805e834b05440cec7830f0e02543a3416383e60ed41dd889e80bf098c0dc82a5020a017a0a8c0c701861ab209bc0c3040500a604c88c7117e0e143fc818d005203660dc82a5002a056c02f40298f2e1d243c1873100521e7204cc09901b21c6c06c887b025d036643d844d01b21b343cf87ab018e02544538750812b098c08280e90129036643d88a7089a) (q (ReplayFast.packedGroup 6 0x1b1436982650d821b340b7815704de1682002c6bb00d20b4c02d86c3024e1b3c0cc80050d62084c20b8415088e10cc03f81b70112040c0404005802e03ec1e5817d000a1b12040c0f10a7501fe41e86c480b7016c03440518d7601a435b80510d421b2c36982a107e6233c2318437023a1b0c02dc21b050e0672028c6b70d761fe436586d300b61ac201bc25f013500c60d688c700d20a34011c37f00cd0056018806900c602040418023002a01ea011c0c7007601d4131803104de22b42894015810600c4031808100d200ec0aa8193004600c4063806f04d2073c2218445081a10cc02880ed023e01fc01b82810206114c00a408380c602041c2809880ff01fc0344031905e0d84018806301fe03f40408045009a01dc03e829d042901fe1448044805303c40144001800204ba03ec0010e1101ee000871080f3000436a407780021c1a03ac0010e2901be000872080d7000438f406980021aa2033c0010e3501960ca820480c31094111405b87e60a841734033833200ca02bc0010e1501360008718808b000438b403d80021c7200cc019007700043894019807e20844168103036e1e9400c820f050a197c33080b305d2005c22f83430105006600f80cb11b600ac01d87310dda1e9400c80c080770dfc3ea801f019600ac46d836102c21e943cf83cd0f3a1cc4376876507e603c40f8857e803b05dc00e403180620fea019c06907f21182016c1130ed100361bb80c08007228403e40018002000c3bb8003001a0dec3b9400d851a003400180e90d76008641780ff07f500360008003001a1dda00bc2d301b900361bb800d000606c43a287750ee2081c3b5400d8dba000e00b8003005a003415f8001007a1d543d187c100fe1eba006c021005a005c03b810f008a0b640008032800700b400b800300020032001c03b0056213c001403b805a04040008017007600b4417800d801a0334030403b805a005c03b810f000200f402285210076113a016c2d30043049c001401786ee000e01687f90042000c000803d00ee043c02b800d019a1442001c057005a008400181c5000201dc00b800d019a016c131806501e61d0c02686b280cb03f4137856880b7000401087ae80af000c010802d117e000403b810f007a0192016c05b00060084016805701ea01b403484150866000c131805b00ce0084000803d10d1019e02d8003004200b402b80f504c601b40008069082a10cc07a88690242040c33f800c80af000436387ad0912103c3eb83d10f510136063810907a2217c08f402d805a0084001804500da013407a8069082a10cc00081f50ea9013600087ae805b013403b8067005a024407d867f02820454053816d0176214c094805680cf0084001800100b601b40e6806700d2030c20a87350e8610cc0f3404d80ee0134064814080cf00040e6802900d2042420a87430f5210cc0c5404d8042000c00080770402019408487430f521c0c3e8826305ca15dc0264065838a056c0ec406180ee043c01e8510806700cc3aa405b8042011201ec10502121d6a01dc0f101ca1b6a010c05b007a1efc001803b004201841bd804f038a05bc069890503ee14b201ec02100b6031c027800302120f44436841f01c610cc144811f04c60a343d3803d0f5500ee00180650f52098c02d81b1000601dc0878015009e071429382270075019602d8003018e04241e8841d083e1044219811f04c61eb424486f080b7016c03286cb0212016c0328021000601dc362807f002e1ada02dc05b000607140da812500cd019609c802080b7008402d80618352048c415813d01f2010202dc05b00c206c409e82d900c9018602d8021036201ac03b810f00c200cc35b405b80b601ae16c813c80cf019c001405b825606c402d837b01de1e62033c1b100ee043c0e2815b04de00542c0406580ee043c00a8521045a039c0b986b680c300f4096405b804200b4030837b00b5018615c80b50125016e03b810f004200542b780ab058615c201cc26f0a6d008601c800300421ce4084805b0d62031c1e8841f0866047c131873280b70dec1fd86ea80730084001873d0dae1ce40cc81b10dae03ac0f487228043008403b80cd018606c408780150a210086010803906f60fec225403980421efc0af86fa8043000c0e28077004222fc137810f002a056c29340218186016c03b8039027a0b4c07580150041016e44a80b90006071403b81b1021e005409e83cf059e228c09a81b50ad900e637a815f0f65000e00080030f4600e40308077002e000c02d87970d861e7410f874880c3000c02d81b10d861e740a5886c80b7000c01c882f01fe0fec1bd80d6807300e4001c00306fa000403b8879057e033402d810f0da2005401d400386fa000c022c0010df900f605081748077031c288403980061bb2010c86110f9000e00187a1000600041be87ca80070084001837d03a6039c034840f08fe1e72001c02100060df43a44021800600043aa87a30072000401086d1070a08cc3dc885b004e053c3c9402181ce031c0108065082a10cc0f240038362000c00080398e7e057c3e04029900a01a2006c0c501861aca001c0770152000c01680770139000e031807700520df400083850f8e0a343684001801a000c03b8001007200bc1b085250ee60a1c05f876e801b003403b80030102018c022400d8006) (ReplayFast.packedGroup 5 0xea012c04f0199001601280048047008c002405180b20012026c169000901260b38004805700ac002402f805e001201fc03f0009006e048801a808b1edc0034025807e014a011c03f00a9006e008808f011100661f9806a800f00641bd8049000e008a00cc051003200140228007800e01a4016801b000202f415d82a706fe067c4484007800e017402b80c300d2040c1b48061004a0b4c040805f10120192003c04d00ae016c02e8085000d007600e8070808b0a240224023850e011200ac0790009003601180148003003400040198046006201cc0230071022e0458000811302cc000408780460622042c0230295020e01181be8103008c3cb407f80461e9203ec0b1000101ee12e800080f3236c0004077901a000203ac88b000101be22b800080d71174000406988aa0002033c023070d019601187a080c3008c376405d80461d9202dc0230f39015e011873080a3008c3d1404d80461d22025c02304dd0126011879e808f008c0da404580461e6a01fc03f0001010e0448000807b0214000403b810e0002001c023000500de00081eb006e0222019c0230eca044c36e401b800222c447a888b08aa006c08c403183fa219a016c8b10001009e000810d01c1008e0008023070a06f40c3402388e60002010c001008e04340424015805a05ec39640038f02000a000c00106fe019c14380150046000200ac01500d60ddc0004015808a0a3400a8361063e08cc00240018042000401d838500cd008600a80210ff201e2010c03d002a015c010802700d601bc054807501de00ca013c057036201f402680491125008602b807b035e1054219802100d606c403e80310099008603d802700ae0d14037815900e9000602b831f002a0a1c000803d008a00841be823280430c7c0008287008a010c03e802100f200ec0258892808700540d88042809700ec0008287008a008403c8015009a012c03e8049882a10cc018c11d00dd005602b801500ee00f41c1803100f203c4028803a802b01dc0248067070a00ec00a807901e201460328074802b00541bd806a8093014403c800100420122028c07701e20144035805d00f60004017831f050e02fc022405180ee01340788007036201f2019c3eb006501261438044801b012422a88b104ba02f40884007820e0182002c0050da20df4361800d0d8a065c35d8007082e10ac02888650d41014636587f906d2069a003c0050da21b4c1be86c30d8a099400683eb06f6046c3664005800a03540284005800a1a841b486b6800b001c00286b6800f1b2c03486cf068a016c36186bb1126001c2074069811a1b2c02d83610da607bc1f9837f0d86))) (q (q (ReplayFast.packedGroup 4 0x361ff8778800b00c40398005008a1452005c04b010e1462002c003000e01cc018805300da002c29a8523000a012c29b82430ed5002e001800700e600c4029806d000a012c0578537006e14f429f84010ef100160638003807e013c01e800b011202dc001802b0039000e01f800b0112020c01e807b03da01dc01381ef009e00c40288067067e000c0bc800f0149000e01f807b007a002c0f68005005e00340188003010e00e2005c027007e01dc027801702f206041e587f500420b4c01f803d03de00c403380150092006417080df001600140b58022804f00340278031004e005c0bc81810fea0f2c01f803d020601fc3e687410dfe030c0cc8028804f1f0c01f803d0112083c05e802d00aa1eec3a0875705360852006c779007e00f403b81ef009e015c024805906860a5c0bc818102fe00343fa83cb004e005400c82e101be002c0118005009a217200cc0310006012c0ae4015838223c4028400d807e00f4081801f0e8a0224107813f002a00ac3b882cd0032003202cc03f007a01ec0f7800f002e02240f6808300a20cfc052400d801a1b7a02bc031007e01dc033403186fe00c402b883a806300fc0e3837f009e00f403d81ed00620014028802f06e9015e01681df00d1015600f801480a7031c36e4049805e0124011404f807e) (ReplayFast.packedGroup 3 0xc0c780010066000c36e80310eea207c20b846d00121dcc03787770ef223ac3b54009851a000a000c003000a03f414480010edd00160018005004a006c03e80d1044207fc00f800d002e0f2c0cd8181015a002401d400d80060014012801b001a01f406881ff003e022400480130c9201040cd80dc801b0014001807d01a207e401287f90062011c008803503da006c021864902f20b5406e4005801a000c063800f00090046169801702fa05e406f80110075003e001818f00ea00040bc8016801b00c40068131001e145c1da83f0801f143c00a8243001d0056005876a801b002c28e80370a3e0034007c04b0a31)) (q (ReplayFast.packedGroup 2 0x2a003c0c7000e1bc437f86f7051a23ec1f586f9086a114420282890dfa01bc37a40098002000c003800501c600c40318009008a232c20a8433060a1f32004c0070006122420a843300020014071800905120c143dd4009800e000c24484150866105c2238199000a038c00380010006031c043808a8003) (ReplayFast.packedGroup 0 0x8003018e002400280e30062002c00386fa8017000400187f9004a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13953 : (runProg 6 (evenMask 217) (s13953,get4 s13953 0) p13953).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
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
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h34 h36 h38 h44 h72 h85 h94 h98 h103 h104 h108 h110
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u110 (R u104 (R u101 Z1933 101) 104) 110)
  have u112 := (R u104 (R (R (R (R Z2059 u72 72) u100 100) u102 102) u103 103) 104)
  have u120 := (R u104 (R (R (R (R Z2060 u72 72) u100 100) u102 102) u103 103) 104)
  have u48 := (R u112 Z2435 112)
  have u111 := (R u112 (R u110 (R u104 Z2463 104) 110) 112)
  have u128 := (R u112 (R u110 (R u104 Z2475 104) 110) 112)
  have u80 := (R u112 (R u110 (R u104 Z2476 104) 110) 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s13953 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u91 Z1383 91),Z3271,Z6018⟩,⟨Z326,(R (R Z1813 u100 100) u103 103),Z3864,(R (R Z6562 u34 34) u98 98)⟩,⟨(R (R Z718 u80 80) u94 94),(R Z2588 u98 98),Z4688,(R Z7028 u111 111)⟩,⟨(R u85 Z1083 85),(R u120 Z2898 120),Z5211,(R Z7501 u94 94)⟩⟩,⟨⟨(R u1 Z36 1),(R u91 Z1423 91),Z3388,(R (R Z6130 u34 34) u98 98)⟩,⟨Z484,(R u37 Z1972 37),Z4112,(R (R Z6721 u34 34) u98 98)⟩,⟨(R (R Z803 u8 8) u48 48),Z2649,(R (R Z4751 u8 8) u72 72),(R (R (R Z7136 u34 34) u98 98) u128 128)⟩,⟨Z1115,(R u57 Z2947 57),Z5372,(R (R Z7649 u34 34) u98 98)⟩⟩,⟨⟨(R u65 Z116 65),Z1511,Z3546,(R (R (R Z6310 u34 34) u80 80) u98 98)⟩,⟨Z576,(R u44 (R u36 Z2225 36) 44),Z4328,(R (R Z6796 u34 34) u98 98)⟩,⟨Z934,(R Z2697 u100 100),(R (R Z4813 u8 8) u72 72),(R (R (R Z7256 u34 34) u98 98) u128 128)⟩,⟨(R u85 Z1190 85),(R u57 (R u27 Z3012 27) 57),Z5509,(R (R (R Z7761 u34 34) u98 98) u111 111)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R u91 Z1598 91),Z3756,(R Z6476 u111 111)⟩,⟨(R Z670 u69 69),(R u112 (R u110 Z2371 110) 112),Z4508,Z6947⟩,⟨Z1025,Z2806,(R (R Z4902 u8 8) u72 72),(R Z7402 u80 80)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R u121 Z3138 121),Z5660,(R u121 (R u91 Z1295 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u91 Z1388 91),Z3339,(R Z6042 u80 80)⟩,⟨(R (R (R Z350 u69 69) u72 72) u103 103),(R u44 (R u36 Z1827 36) 44),Z3891,(R Z6598 u128 128)⟩,⟨Z733,(R Z2592 u98 98),Z4724,(R (R Z7058 u34 34) u98 98)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R u121 Z2932 121),Z5334,(R Z7519 u94 94)⟩⟩,⟨⟨(R u1 Z43 1),(R u91 Z1428 91),Z3445,Z6162⟩,⟨Z507,(R u121 Z2102 121),Z4204,(R (R Z6738 u34 34) u98 98)⟩,⟨Z898,Z2656,(R (R Z4786 u8 8) u72 72),(R Z7193 u80 80)⟩,⟨(R u85 Z1127 85),(R u57 Z2955 57),Z5425,(R (R (R (R Z7692 u34 34) u94 94) u98 98) u111 111)⟩⟩,⟨⟨(R u65 Z127 65),Z1518,Z3551,(R Z6340 u80 80)⟩,⟨Z593,(R u44 (R u36 Z2238 36) 44),Z4380,(R (R Z6839 u34 34) u98 98)⟩,⟨(R u91 Z967 91),(R u101 (R u85 Z2742 85) 101),(R (R Z4833 u8 8) u72 72),(R (R Z7333 u34 34) u98 98)⟩,⟨Z1206,(R u121 (R u91 Z3040 91) 121),Z5521,(R (R (R Z7765 u34 34) u98 98) u128 128)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z1626,Z3810,(R (R (R Z6494 u34 34) u94 94) u98 98)⟩,⟨Z674,(R Z2407 u48 48),Z4536,Z6956⟩,⟨Z1035,(R Z2830 u56 56),Z4910,(R Z7432 u80 80)⟩,⟨Z1330,(R u121 Z3150 121),Z5731,Z1330⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u91 Z1393 91),Z3373,Z6066⟩,⟨(R u65 Z437 65),(R (R u37 Z1888 37) u38 38),(R (R Z3996 u8 8) u72 72),Z6694⟩,⟨(R (R Z773 u80 80) u111 111),Z2618,(R (R Z4734 u8 8) u72 72),(R (R Z7085 u34 34) u98 98)⟩,⟨Z1107,(R u121 Z2938 121),Z5341,(R (R Z7528 u34 34) u98 98)⟩⟩,⟨⟨(R u65 Z66 65),(R Z1496 u94 94),Z3470,(R (R Z6193 u34 34) u98 98)⟩,⟨(R u91 Z544 91),(R u110 Z2162 110),Z4272,(R (R Z6754 u34 34) u98 98)⟩,⟨Z911,(R u36 Z2667 36),(R (R Z4796 u8 8) u72 72),(R (R Z7228 u34 34) u98 98)⟩,⟨Z1137,(R u121 Z2976 121),Z5462,(R (R (R (R Z7696 u34 34) u94 94) u98 98) u128 128)⟩⟩,⟨⟨(R Z162 u8 8),(R u91 Z1584 91),Z3577,(R (R Z6362 u34 34) u98 98)⟩,⟨(R (R Z616 u80 80) u108 108),(R u110 (R u101 Z2310 101) 110),Z4424,(R (R Z6846 u34 34) u98 98)⟩,⟨(R u91 Z980 91),Z2771,(R (R Z4854 u8 8) u72 72),(R (R Z7358 u34 34) u98 98)⟩,⟨Z1232,(R (R Z3099 u108 108) u128 128),Z5540,(R Z7846 u111 111)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z1657 u80 80) u128 128),Z3820,(R Z6526 u94 94)⟩,⟨Z682,(R u121 Z2529 121),Z4600,(R (R (R Z6982 u34 34) u94 94) u98 98)⟩,⟨Z1039,(R u120 Z2839 120),Z5070,(R (R (R (R Z7448 u34 34) u80 80) u98 98) u111 111)⟩,⟨(R Z1356 u94 94),(R (R Z3206 u94 94) u128 128),Z5752,(R Z1356 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u27 Z1398 27),Z3380,Z6094⟩,⟨Z472,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R Z4040 u8 8) u72 72),(R Z6706 u128 128)⟩,⟨(R Z798 u8 8),Z2644,(R (R Z4740 u8 8) u72 72),(R (R (R Z7132 u34 34) u98 98) u111 111)⟩,⟨Z1111,(R u121 Z2942 121),Z5367,(R Z7640 u94 94)⟩⟩,⟨⟨(R u1 Z89 1),Z1504,Z3489,(R Z6250 u94 94)⟩,⟨(R u91 Z554 91),(R (R Z2217 u108 108) u111 111),Z4296,(R Z6779 u80 80)⟩,⟨Z930,(R u120 Z2684 120),(R (R Z4807 u8 8) u72 72),(R (R (R Z7252 u34 34) u98 98) u111 111)⟩,⟨Z1158,(R u121 Z2981 121),Z5498,(R (R Z7739 u34 34) u98 98)⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),(R u91 Z1591 91),Z3661,(R Z6450 u94 94)⟩,⟨Z640,(R u112 (R u110 Z2359 110) 112),Z4468,(R (R Z6922 u34 34) u98 98)⟩,⟨Z1008,(R u120 Z2790 120),(R (R Z4889 u8 8) u72 72),Z7367⟩,⟨(R u120 Z1242 120),(R (R Z3103 u108 108) u128 128),Z5605,(R u120 Z1242 120)⟩⟩,⟨⟨(R Z321 u8 8),(R u101 (R u65 Z1704 65) 101),Z3825,(R (R Z6555 u34 34) u98 98)⟩,⟨Z702,(R Z2565 u34 34),Z4628,(R (R Z6997 u34 34) u98 98)⟩,⟨(R u85 Z1072 85),(R u120 Z2889 120),Z5116,(R (R (R (R Z7452 u34 34) u80 80) u98 98) u128 128)⟩,⟨(R u91 Z1379 91),(R (R Z3260 u111 111) u128 128),(R (R Z5989 u34 34) u98 98),(R u91 Z1379 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u91 Z1384 91),Z3277,Z6022⟩,⟨Z343,(R (R Z1814 u100 100) u103 103),Z3866,(R (R (R Z6566 u34 34) u98 98) u128 128)⟩,⟨Z724,Z2589,Z4692,(R Z7029 u111 111)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R u120 (R u104 Z2901 104) 120),Z5314,(R (R Z7502 u34 34) u98 98)⟩⟩,⟨⟨(R u1 Z38 1),(R u91 Z1424 91),Z3415,Z6134⟩,⟨Z486,(R u37 Z1973 37),Z4116,(R Z6726 u111 111)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z2650 36),(R (R Z4753 u8 8) u72 72),(R (R Z7178 u34 34) u98 98)⟩,⟨(R u85 Z1122 85),(R u57 Z2950 57),Z5403,(R (R Z7650 u34 34) u98 98)⟩⟩,⟨⟨(R u65 Z117 65),Z1512,Z3547,(R (R (R Z6311 u34 34) u80 80) u98 98)⟩,⟨(R u44 Z578 44),(R u44 (R u36 Z2231 36) 44),Z4352,(R (R Z6819 u34 34) u98 98)⟩,⟨Z935,Z2700,(R (R Z4814 u8 8) u72 72),(R Z7285 u111 111)⟩,⟨Z1199,(R u57 (R u27 Z3014 27) 57),Z5510,(R (R (R (R Z7762 u34 34) u98 98) u111 111) u128 128)⟩⟩,⟨⟨Z247,Z1620,Z3757,Z6478⟩,⟨Z671,(R u110 (R Z2380 u102 102) 110),Z4512,(R Z6948 u94 94)⟩,⟨Z1027,Z2824,(R (R Z4903 u8 8) u72 72),(R Z7408 u80 80)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R u121 Z3142 121),Z5661,(R u121 (R u91 Z1296 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u91 Z1390 91),Z3351,Z6046⟩,⟨(R (R Z352 u69 69) u103 103),(R u36 Z1828 36),(R (R Z3980 u8 8) u72 72),(R Z6678 u111 111)⟩,⟨Z739,(R Z2593 u98 98),Z4728,(R (R (R Z7072 u34 34) u80 80) u98 98)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R u121 Z2933 121),Z5337,(R (R Z7522 u34 34) u98 98)⟩⟩,⟨⟨(R u65 Z62 65),(R u91 Z1429 91),Z3447,(R Z6166 u128 128)⟩,⟨Z508,(R u121 Z2106 121),Z4220,Z6748⟩,⟨Z901,(R u36 Z2657 36),(R (R Z4788 u8 8) u72 72),(R Z7198 u80 80)⟩,⟨(R u85 Z1128 85),(R u121 Z2973 121),Z5432,(R (R (R Z7693 u34 34) u94 94) u98 98)⟩⟩,⟨⟨(R u65 Z129 65),Z1519,Z3564,(R (R Z6346 u80 80) u128 128)⟩,⟨Z605,(R u44 Z2239 44),Z4412,(R (R (R Z6843 u34 34) u98 98) u111 111)⟩,⟨(R u91 Z971 91),(R u101 (R u85 Z2745 85) 101),(R (R Z4836 u8 8) u72 72),(R (R (R Z7343 u34 34) u94 94) u98 98)⟩,⟨(R (R Z1224 u8 8) u56 56),(R u121 (R u91 Z3041 91) 121),Z5529,(R (R Z7766 u34 34) u98 98)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z1653 u80 80) u94 94),Z3811,(R (R (R Z6496 u34 34) u94 94) u98 98)⟩,⟨Z676,(R u57 Z2490 57),Z4544,(R Z6958 u128 128)⟩,⟨Z1036,(R Z2831 u56 56),Z4921,(R (R (R (R Z7434 u34 34) u80 80) u94 94) u98 98)⟩,⟨Z1331,Z3173,Z5741,Z1331⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1394,Z3375,(R Z6082 u111 111)⟩,⟨(R u65 Z441 65),(R u101 Z1898 101),(R (R Z4000 u8 8) u72 72),(R Z6698 u128 128)⟩,⟨(R (R Z774 u80 80) u111 111),Z2626,(R (R Z4735 u8 8) u72 72),(R (R Z7108 u34 34) u98 98)⟩,⟨Z1108,(R u121 Z2939 121),Z5350,(R (R Z7529 u34 34) u98 98)⟩⟩,⟨⟨(R u65 Z67 65),Z1501,Z3472,(R (R Z6194 u34 34) u98 98)⟩,⟨(R u91 Z546 91),(R (R Z2167 u98 98) u108 108),Z4280,Z6762⟩,⟨Z918,(R u120 Z2674 120),(R (R Z4797 u8 8) u72 72),(R (R (R Z7238 u34 34) u94 94) u98 98)⟩,⟨Z1140,(R u121 Z2978 121),Z5463,(R (R (R Z7736 u34 34) u98 98) u111 111)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),(R u91 Z1585 91),Z3604,Z6390⟩,⟨(R (R Z617 u80 80) u108 108),(R u110 (R u101 Z2311 101) 110),Z4428,(R (R (R Z6847 u34 34) u98 98) u128 128)⟩,⟨Z989,(R (R Z2776 u38 38) u56 56),(R (R Z4856 u8 8) u72 72),(R (R Z7359 u34 34) u98 98)⟩,⟨(R u120 Z1234 120),(R Z3100 u128 128),Z5578,(R u120 Z1234 120)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z1658 u80 80) u94 94) u128 128),Z3822,(R (R Z6534 u34 34) u98 98)⟩,⟨Z683,Z2541,Z4612,(R Z6989 u94 94)⟩,⟨Z1040,(R u120 Z2841 120),Z5075,(R (R (R Z7449 u34 34) u80 80) u98 98)⟩,⟨(R Z1358 u94 94),Z3219,Z5854,(R Z1358 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u27 Z1399 27),Z3382,(R Z6098 u128 128)⟩,⟨Z475,(R u37 Z1969 37),(R (R Z4044 u8 8) u72 72),(R Z6710 u128 128)⟩,⟨(R (R Z799 u8 8) u48 48),Z2645,(R (R Z4745 u8 8) u72 72),(R (R Z7133 u34 34) u98 98)⟩,⟨Z1112,(R u121 Z2943 121),Z5368,(R (R Z7643 u34 34) u98 98)⟩⟩,⟨⟨(R u1 Z99 1),Z1506,Z3512,(R Z6294 u80 80)⟩,⟨(R u91 Z555 91),(R (R Z2219 u108 108) u111 111),Z4304,(R (R (R Z6783 u34 34) u80 80) u98 98)⟩,⟨Z931,(R u120 Z2686 120),(R (R Z4808 u8 8) u72 72),(R (R Z7253 u34 34) u98 98)⟩,⟨(R u85 Z1176 85),(R u121 Z2982 121),Z5506,(R (R (R Z7740 u34 34) u98 98) u128 128)⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),(R u91 Z1592 91),Z3752,(R (R Z6454 u34 34) u98 98)⟩,⟨Z647,(R u110 Z2365 110),Z4472,Z6930⟩,⟨Z1011,(R u120 Z2792 120),(R (R Z4891 u8 8) u72 72),(R Z7390 u111 111)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R u121 Z3132 121),Z5606,(R u57 (R u27 Z1258 27) 57)⟩⟩,⟨⟨(R Z322 u8 8),Z1765,Z3830,(R (R Z6556 u34 34) u98 98)⟩,⟨(R u110 Z704 110),Z2574,Z4644,(R (R Z6998 u34 34) u98 98)⟩,⟨(R u85 Z1073 85),(R u120 (R u104 Z2891 104) 120),Z5127,(R (R Z7456 u80 80) u111 111)⟩,⟨(R u91 Z1380 91),(R (R Z3262 u111 111) u128 128),(R (R Z5990 u34 34) u98 98),(R u91 Z1380 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u91 Z1385 91),(R (R Z3288 u48 48) u56 56),(R Z6026 u128 128)⟩,⟨(R (R (R Z348 u69 69) u72 72) u103 103),(R Z1815 u100 100),Z3868,Z6586⟩,⟨Z726,(R Z2590 u98 98),Z4700,(R Z7035 u128 128)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R u120 (R u104 Z2904 104) 120),Z5327,Z7509⟩⟩,⟨⟨(R u1 Z40 1),(R u91 Z1425 91),Z3441,Z6154⟩,⟨Z496,(R u37 Z1974 37),Z4120,Z6728⟩,⟨Z883,Z2651,(R (R Z4757 u8 8) u72 72),Z7186⟩,⟨(R u85 Z1124 85),(R u57 Z2951 57),Z5405,(R (R (R Z7651 u34 34) u98 98) u128 128)⟩⟩,⟨⟨(R u65 Z118 65),Z1513,Z3548,(R Z6334 u80 80)⟩,⟨(R u44 Z580 44),(R u44 Z2233 44),Z4360,(R (R (R Z6829 u34 34) u94 94) u98 98)⟩,⟨(R u27 Z941 27),(R u37 Z2703 37),(R (R Z4821 u8 8) u72 72),(R (R (R Z7297 u34 34) u80 80) u98 98)⟩,⟨Z1201,(R u121 (R u91 Z3029 91) 121),Z5518,(R (R Z7763 u34 34) u98 98)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z1621,Z3783,Z6482⟩,⟨Z672,(R Z2404 u48 48),Z4520,(R (R Z6949 u34 34) u98 98)⟩,⟨Z1029,(R Z2827 u56 56),Z4907,(R (R (R Z7424 u34 34) u80 80) u98 98)⟩,⟨Z1324,(R u121 Z3143 121),Z5662,Z1324⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u91 Z1391 91),Z3353,(R Z6058 u94 94)⟩,⟨(R u1 Z411 1),(R u44 (R u36 Z1838 36) 44),(R (R Z3988 u8 8) u72 72),(R Z6682 u111 111)⟩,⟨Z761,Z2594,Z4732,(R Z7073 u80 80)⟩,⟨Z1095,(R u121 Z2934 121),Z5338,(R (R (R Z7526 u34 34) u98 98) u111 111)⟩⟩,⟨⟨(R u65 Z63 65),(R u91 Z1430 91),Z3449,(R Z6174 u80 80)⟩,⟨Z510,(R u121 Z2109 121),Z4256,Z6750⟩,⟨Z906,(R u36 Z2661 36),(R (R Z4793 u8 8) u72 72),(R Z7200 u80 80)⟩,⟨(R u85 Z1131 85),(R u121 Z2974 121),Z5458,(R (R (R Z7694 u34 34) u94 94) u98 98)⟩⟩,⟨⟨Z139,Z1526,Z3568,Z6354⟩,⟨(R (R Z613 u80 80) u108 108),(R u37 Z2291 37),Z4416,(R (R Z6844 u34 34) u98 98)⟩,⟨(R u91 Z977 91),(R u101 (R u85 Z2746 85) 101),(R (R Z4838 u8 8) u72 72),(R (R Z7353 u34 34) u98 98)⟩,⟨(R (R Z1225 u8 8) u56 56),(R u44 Z3069 44),Z5530,(R (R (R Z7767 u34 34) u98 98) u128 128)⟩⟩,⟨⟨Z290,(R (R Z1654 u94 94) u128 128),Z3816,(R Z6498 u94 94)⟩,⟨Z677,(R u121 Z2519 121),Z4548,(R (R Z6972 u34 34) u98 98)⟩,⟨Z1037,(R u120 Z2833 120),Z4922,(R (R Z7435 u80 80) u94 94)⟩,⟨Z1347,(R u110 Z3192 110),Z5746,Z1347⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u27 Z1395 27),Z3376,Z6086⟩,⟨(R u65 Z443 65),(R u101 Z1899 101),(R (R Z4008 u8 8) u72 72),Z6702⟩,⟨(R (R Z775 u80 80) u111 111),Z2641,(R (R Z4736 u8 8) u72 72),(R (R (R Z7118 u34 34) u94 94) u98 98)⟩,⟨Z1109,(R u121 Z2940 121),Z5352,(R (R (R Z7530 u34 34) u98 98) u128 128)⟩⟩,⟨⟨(R u65 Z69 65),Z1502,Z3473,(R (R Z6195 u34 34) u98 98)⟩,⟨(R u91 Z548 91),Z2170,Z4284,Z6765⟩,⟨Z921,(R u120 Z2678 120),(R (R Z4800 u8 8) u72 72),(R Z7246 u94 94)⟩,⟨(R Z1147 u94 94),(R u121 Z2979 121),Z5494,(R (R Z7737 u34 34) u98 98)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),(R u91 Z1586 91),Z3613,Z6394⟩,⟨Z618,(R u112 (R u110 Z2356 110) 112),Z4460,(R (R Z6891 u34 34) u98 98)⟩,⟨Z1001,(R (R Z2777 u38 38) u56 56),(R (R Z4857 u8 8) u72 72),(R (R Z7360 u34 34) u98 98)⟩,⟨(R u120 Z1236 120),(R (R Z3101 u108 108) u128 128),Z5579,(R u120 Z1236 120)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R u101 (R u65 Z1698 65) 101),Z3823,(R (R Z6553 u34 34) u98 98)⟩,⟨Z685,Z2554,Z4616,(R (R Z6992 u34 34) u98 98)⟩,⟨Z1041,Z2845,Z5076,(R (R (R Z7450 u34 34) u80 80) u98 98)⟩,⟨(R u27 Z1377 27),(R (R Z3258 u111 111) u128 128),Z5958,(R u27 Z1377 27)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u27 Z1403 27),Z3384,Z6114⟩,⟨Z478,(R u37 Z1970 37),Z4060,Z6717⟩,⟨(R (R Z801 u8 8) u48 48),Z2646,(R (R Z4749 u8 8) u72 72),(R (R Z7134 u34 34) u98 98)⟩,⟨Z1113,(R u121 Z2944 121),Z5370,(R (R (R Z7647 u34 34) u98 98) u111 111)⟩⟩,⟨⟨(R u1 Z101 1),Z1507,Z3515,(R (R Z6306 u80 80) u94 94)⟩,⟨(R u91 Z557 91),(R Z2220 u108 108),Z4308,Z6794⟩,⟨Z932,Z2688,(R (R Z4810 u8 8) u72 72),(R (R Z7254 u34 34) u98 98)⟩,⟨(R u85 Z1177 85),Z2998,Z5507,(R (R (R Z7759 u34 34) u98 98) u111 111)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R u91 Z1596 91),Z3754,Z6458⟩,⟨(R Z666 u69 69),(R u112 (R u110 Z2367 110) 112),Z4480,(R (R (R Z6936 u34 34) u80 80) u98 98)⟩,⟨Z1013,(R u120 Z2794 120),(R (R Z4895 u8 8) u72 72),(R Z7399 u80 80)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R u121 Z3136 121),Z5607,(R u121 (R u91 Z1284 91) 121)⟩⟩,⟨⟨(R Z323 u8 8),Z1811,Z3854,(R (R Z6558 u34 34) u98 98)⟩,⟨(R u110 Z706 110),Z2580,Z4676,(R (R Z6999 u34 34) u98 98)⟩,⟨(R u85 Z1077 85),(R u120 (R u104 Z2895 104) 120),Z5146,(R Z7457 u80 80)⟩,⟨(R u91 Z1381 91),Z3265,(R (R Z5991 u34 34) u98 98),(R u91 Z1381 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u91 Z1387 91),(R (R Z3290 u48 48) u56 56),Z6030⟩,⟨(R (R (R Z349 u69 69) u72 72) u103 103),(R u44 (R u36 Z1826 36) 44),Z3875,Z6590⟩,⟨Z728,(R Z2591 u98 98),Z4704,(R (R Z7043 u34 34) u98 98)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R u120 Z2907 120) u128 128),Z5329,(R (R (R Z7512 u34 34) u94 94) u98 98)⟩⟩,⟨⟨(R u1 Z41 1),(R u91 Z1426 91),Z3443,Z6158⟩,⟨Z506,(R u121 Z2093 121),Z4148,(R Z6730 u128 128)⟩,⟨Z896,(R u36 Z2655 36),(R (R Z4773 u8 8) u72 72),(R (R (R Z7192 u34 34) u80 80) u98 98)⟩,⟨(R u85 Z1125 85),(R u57 Z2953 57),Z5409,(R (R (R Z7688 u34 34) u94 94) u98 98)⟩⟩,⟨⟨(R u65 Z125 65),Z1515,Z3550,(R Z6338 u80 80)⟩,⟨(R u44 Z583 44),(R u44 (R u36 Z2237 36) 44),Z4364,(R Z6837 u94 94)⟩,⟨(R u27 Z945 27),(R u101 (R u85 Z2736 85) 101),(R (R Z4827 u8 8) u72 72),(R (R Z7310 u34 34) u98 98)⟩,⟨Z1202,(R u121 (R u91 Z3038 91) 121),Z5519,(R (R Z7764 u34 34) u98 98)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z1622,Z3789,Z6486⟩,⟨Z673,(R Z2406 u48 48),Z4532,(R Z6954 u111 111)⟩,⟨Z1031,(R Z2829 u56 56),Z4908,(R Z7425 u80 80)⟩,⟨Z1329,(R u121 Z3144 121),Z5696,Z1329⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u91 Z1392 91),Z3372,(R (R Z6062 u34 34) u98 98)⟩,⟨(R u65 Z434 65),(R u37 Z1880 37),(R (R Z3992 u8 8) u72 72),Z6690⟩,⟨(R (R Z772 u80 80) u111 111),Z2600,(R (R Z4733 u8 8) u72 72),(R Z7078 u80 80)⟩,⟨Z1106,(R u121 Z2936 121),Z5340,(R (R Z7527 u34 34) u98 98)⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1487 85),Z3469,(R Z6190 u94 94)⟩,⟨Z511,(R u110 Z2150 110),Z4264,Z6752⟩,⟨Z910,(R u36 Z2663 36),(R (R Z4794 u8 8) u72 72),(R (R Z7205 u34 34) u98 98)⟩,⟨Z1133,(R u121 Z2975 121),Z5461,(R (R (R Z7695 u34 34) u94 94) u98 98)⟩⟩,⟨⟨Z141,(R u27 Z1572 27),Z3570,(R Z6358 u94 94)⟩,⟨(R (R Z614 u80 80) u108 108),(R u110 (R u101 Z2307 101) 110),Z4420,(R (R Z6845 u34 34) u98 98)⟩,⟨(R u91 Z979 91),Z2753,(R (R Z4847 u8 8) u72 72),(R (R (R Z7357 u34 34) u98 98) u111 111)⟩,⟨(R (R Z1227 u8 8) u56 56),Z3074,Z5537,(R (R (R Z7768 u34 34) u98 98) u128 128)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z1656 u80 80) u94 94) u128 128),Z3817,(R Z6518 u94 94)⟩,⟨Z679,(R u121 Z2525 121),Z4552,Z6979⟩,⟨Z1038,(R u120 Z2837 120),Z5065,(R (R (R Z7444 u34 34) u80 80) u98 98)⟩,⟨(R Z1355 u94 94),(R u110 Z3201 110),Z5751,(R Z1355 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u27 Z1396 27),Z3378,Z6090⟩,⟨Z459,(R u101 Z1901 101),(R (R Z4032 u8 8) u72 72),Z6704⟩,⟨Z780,Z2642,(R (R Z4738 u8 8) u72 72),(R (R Z7128 u34 34) u98 98)⟩,⟨Z1110,(R u121 Z2941 121),Z5361,(R (R (R Z7633 u34 34) u94 94) u98 98)⟩⟩,⟨⟨Z88,Z1503,Z3475,(R Z6234 u80 80)⟩,⟨(R u91 Z550 91),(R u44 Z2175 44),Z4292,(R (R Z6769 u34 34) u98 98)⟩,⟨Z929,(R u120 Z2680 120),(R (R Z4802 u8 8) u72 72),(R (R Z7248 u34 34) u98 98)⟩,⟨Z1148,(R u121 Z2980 121),Z5496,(R (R Z7738 u34 34) u98 98)⟩⟩,⟨⟨(R Z191 u100 100),(R u91 Z1590 91),Z3620,(R Z6398 u128 128)⟩,⟨Z621,(R u112 (R u110 Z2358 110) 112),Z4464,(R (R Z6907 u34 34) u98 98)⟩,⟨Z1002,(R (R Z2779 u38 38) u56 56),(R (R Z4858 u8 8) u72 72),(R (R (R Z7361 u34 34) u98 98) u128 128)⟩,⟨(R u120 Z1240 120),(R Z3102 u108 108),Z5584,(R u120 Z1240 120)⟩⟩,⟨⟨Z300,(R u101 (R u65 Z1703 65) 101),Z3824,(R (R Z6554 u34 34) u98 98)⟩,⟨Z688,(R Z2562 u34 34),Z4620,(R (R (R Z6996 u34 34) u98 98) u111 111)⟩,⟨(R u85 Z1069 85),(R u120 (R u104 Z2888 104) 120),Z5077,(R (R (R Z7451 u34 34) u80 80) u98 98)⟩,⟨(R u91 Z1378 91),(R Z3259 u128 128),(R Z5986 u94 94),(R u91 Z1378 91)⟩⟩⟩,⟨⟨⟨Z35,(R u91 Z1422 91),Z3386,(R Z6126 u94 94)⟩,⟨Z480,(R u37 Z1971 37),Z4080,Z6719⟩,⟨(R (R Z802 u8 8) u48 48),Z2647,(R (R Z4750 u8 8) u72 72),(R (R Z7135 u34 34) u98 98)⟩,⟨Z1114,(R u121 Z2945 121),Z5371,(R (R Z7648 u34 34) u98 98)⟩⟩,⟨⟨(R u65 Z115 65),Z1509,Z3545,(R (R (R Z6309 u34 34) u80 80) u98 98)⟩,⟨(R u91 Z558 91),(R (R Z2221 u108 108) u111 111),Z4312,(R Z6795 u94 94)⟩,⟨Z933,(R u120 Z2691 120),(R (R Z4812 u8 8) u72 72),(R (R Z7255 u34 34) u98 98)⟩,⟨(R u85 Z1178 85),(R u57 (R u27 Z3003 27) 57),Z5508,(R (R (R Z7760 u34 34) u98 98) u111 111)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R u91 Z1597 91),Z3755,Z6460⟩,⟨(R Z669 u69 69),(R u112 (R u110 Z2368 110) 112),Z4504,(R Z6944 u80 80)⟩,⟨Z1021,(R Z2804 u102 102),(R (R Z4901 u8 8) u72 72),(R (R (R Z7401 u34 34) u80 80) u98 98)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R u121 Z3137 121),Z5641,(R u121 (R u91 Z1293 91) 121)⟩⟩,⟨⟨(R Z324 u8 8),(R (R Z1812 u100 100) u103 103),Z3859,(R (R Z6560 u34 34) u98 98)⟩,⟨(R u110 Z715 110),Z2585,Z4684,(R (R (R Z7000 u34 34) u98 98) u128 128)⟩,⟨(R u85 Z1081 85),(R u120 (R u104 Z2897 104) 120),Z5191,(R (R Z7479 u80 80) u111 111)⟩,⟨(R u91 Z1382 91),Z3268,Z6014,(R u91 Z1382 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13953 ok13953)
