import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s43459 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304359002337) (lf 9445732849527552720922) (lf 57349)) (node (lf 122606352326799) (lf 1080956277062393896) (lf 122606352326799) (lf 122606352326799)) (node (lf 12953575611) (lf 1135030262943416416) (lf 12953575611) (lf 12953575611)) (node (lf 141302345490593) (lf 8191020976244990836744) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 900812294652502150) (lf 3326235) (lf 8781641074365243818044) (lf 900812294652502150)) (node (lf 2751782921) (lf 136350046027806) (lf 2751782921) (lf 2751782921)) (node (lf 963883583378350214) (lf 806229005090111500) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 24428544100) (lf 5903624713299868942348) (lf 24428544100) (lf 24428544100))) (node (node (lf 1237015) (lf 3260747) (lf 1237015) (lf 1237015)) (node (lf 106114751766697) (lf 131955623329876) (lf 106114751766697) (lf 106114751766697)) (node (lf 131956429430990) (lf 1112503467505221658) (lf 131956429430990) (lf 131956429430990)) (node (lf 2023651) (lf 8191020979543525720078) (lf 2023651) (lf 2023651))) (node (node (lf 51129505521691) (lf 3391869) (lf 51129505521691) (lf 51129505521691)) (node (lf 16711622809) (lf 9298023790048298139676) (lf 16711622809) (lf 16711622809)) (node (lf 12839492374438441811996) (lf 13960110160) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8389615709) (lf 8191147083631627206676) (lf 8389615709) (lf 8389615709)))) (node (node (node (lf 1335443) (lf 9482770506747171700928) (lf 8191246169420499304480) (lf 1335443)) (node (lf 35736342749213) (lf 1116994971498381370) (lf 35736342749213) (lf 35736342749213)) (node (lf 70922862469153) (lf 8855446067257749012544) (lf 70922862469153) (lf 70922862469153)) (node (lf 1053968771944571042) (lf 87970057289736) (lf 1053968771944571042) (lf 1053968771944571042))) (node (node (lf 25840603750407) (lf 3424553) (lf 9445732873716808532038) (lf 25840603750407)) (node (lf 19998916654) (lf 14228488276) (lf 19998916654) (lf 19998916654)) (node (lf 14027399305) (lf 1071933684510515212) (lf 14027399305) (lf 14027399305)) (node (lf 132507192058031) (lf 8781343810401557757964) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7895918115861830975622) (lf 3195229) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466515) (lf 136355548954736) (lf 1466515) (lf 1466515)) (node (lf 14295916693) (lf 16577200160) (lf 14295916693) (lf 14295916693)) (node (lf 7852564533) (lf 8117288046444081840142) (lf 7852564533) (lf 7852564533))) (node (node (lf 51131384569869) (lf 10470121500) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738222026805) (lf 837764099965665320) (lf 35738222026805) (lf 35738222026805)) (node (lf 1826911) (lf 1153057308252569680) (lf 1826911) (lf 1826911)) (node (lf 1153060609606975676) (lf 8781587009179482718228) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 1006706695) (lf 3178761) (lf 9445732852826087604256) (lf 1006706695)) (node (lf 106113677910169) (lf 1144037459983581280) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197728417) (lf 108863664611398) (lf 141300197728417) (lf 141300197728417)) (node (lf 131407143526567) (lf 108860778528776) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 5570207763) (lf 3424565) (lf 140752387571806) (lf 5570207763)) (node (lf 4228243471) (lf 139649654702126) (lf 4228243471) (lf 4228243471)) (node (lf 6376005711) (lf 1112503466699915278) (lf 6376005711) (lf 6376005711)) (node (lf 7584211025) (lf 103363488743436) (lf 7584211025) (lf 7584211025))) (node (node (lf 101715631349897) (lf 3195245) (lf 101715631349897) (lf 101715631349897)) (node (lf 1515687) (lf 1026915283241828376) (lf 1515687) (lf 1515687)) (node (lf 1108007568553853078) (lf 999895882286219312) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 974935) (lf 8781541969884674048014) (lf 974935) (lf 974935))) (node (node (lf 121508719763613) (lf 15033172035) (lf 121508719763613) (lf 121508719763613)) (node (lf 106115557187741) (lf 9297996775047603634216) (lf 106115557187741) (lf 106115557187741)) (node (lf 123710025195679) (lf 1112519964609069148) (lf 123710025195679) (lf 123710025195679)) (node (lf 140204578824415) (lf 8781370839695903424538) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 13356032135) (lf 3326223) (lf 140749300564016) (lf 13356032135)) (node (lf 160535408967720) (lf 109961363914776) (lf 160535408967720) (lf 160535408967720)) (node (lf 14228717700) (lf 9127223304) (lf 14228717700) (lf 14228717700)) (node (lf 16711983305) (lf 9445723832432693313544) (lf 16711983305) (lf 16711983305))) (node (node (lf 83418980840616371454885892) (lf 3350935) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8781505959783715618958) (lf 136351925076026) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040845519) (lf 891811142442729492) (lf 16040845519) (lf 16040845519)) (node (lf 17248952529) (lf 122055186694156) (lf 17248952529) (lf 17248952529))) (node (node (lf 10404368998033204142098) (lf 3391859) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3825639449) (lf 810742501396086812) (lf 3825639449) (lf 3825639449)) (node (lf 14967070875) (lf 1112503470458011718) (lf 14967070875) (lf 14967070875)) (node (lf 8389615707) (lf 7305604288900155785236) (lf 8389615707) (lf 8389615707))) (node (node (lf 34636831121423) (lf 94568470110236) (lf 34636831121423) (lf 34636831121423)) (node (lf 7084401006900703232156) (lf 1008905284121002036) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 53332690051105) (lf 5903597689503081414664) (lf 53332690051105) (lf 53332690051105)) (node (lf 70927023743073) (lf 8191246166121964421146) (lf 70927023743073) (lf 70927023743073))))) (node (node (node (node (lf 548871) (lf 141304358904001) (lf 8117360113933724549152) (lf 548871)) (node (lf 122606218076303) (lf 102266125246522) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819325103) (lf 1135043457082949752) (lf 12819325103) (lf 12819325103)) (node (lf 141302345375905) (lf 6493947543058389352456) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1269899) (lf 3211553) (lf 8117504250012521594950) (lf 1269899)) (node (lf 3825541129) (lf 95668786282536) (lf 3825541129) (lf 3825541129)) (node (lf 1646665) (lf 846775145632071692) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 7674512144379207122956) (lf 1957999) (lf 1957999))) (node (node (lf 2080563219) (lf 3211601) (lf 2080563219) (lf 2080563219)) (node (lf 8855301943827497320616) (lf 138552827412566) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 5839151123) (lf 999897533902471194) (lf 5839151123) (lf 5839151123)) (node (lf 2056371) (lf 6936669404126758780942) (lf 2056371) (lf 2056371))) (node (node (lf 33537051025421) (lf 3359103) (lf 33537051025421) (lf 33537051025421)) (node (lf 8254890043) (lf 9372062967922403770396) (lf 8254890043) (lf 8254890043)) (node (lf 121510733455517) (lf 990906279244038224) (lf 121510733455517) (lf 121510733455517)) (node (lf 70926889361469) (lf 8117414150532183326740) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 1409359877) (lf 9482761497348356702400) (lf 8117504229121800667168) (lf 1409359877)) (node (lf 53330676293663) (lf 1008911876090257472) (lf 53330676293663) (lf 53330676293663)) (node (lf 96718788228421268288176160) (lf 9298194946625347829824) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1876195) (lf 9445453616455050592264) (lf 1876195) (lf 1876195))) (node (node (lf 1216014783430647814) (lf 3244331) (lf 130855843250256) (lf 1216014783430647814)) (node (lf 11812577420) (lf 16912842876) (lf 11812577420) (lf 11812577420)) (node (lf 745551) (lf 806225706689396750) (lf 745551) (lf 745551)) (node (lf 131407411994799) (lf 87970325725196) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 18143619768329) (lf 3162463) (lf 18143619768329) (lf 18143619768329)) (node (lf 103916265447573) (lf 139654620758136) (lf 103916265447573) (lf 103916265447573)) (node (lf 16443416725) (lf 1153057305031344160) (lf 16443416725) (lf 16443416725)) (node (lf 16712114389) (lf 7674638246268285353998) (lf 16712114389) (lf 16712114389))) (node (node (lf 121506840682651) (lf 1409163) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723570860085) (lf 1135001675372658728) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690001951) (lf 14898937907) (lf 53332690001951) (lf 53332690001951)) (node (lf 2089087) (lf 130851816718356) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1543626759) (lf 3326217) (lf 8781496952580097933360) (lf 1543626759)) (node (lf 123705863938201) (lf 1144046255204073539) (lf 123705863938201) (lf 123705863938201)) (node (lf 141300197630113) (lf 806225706286743560) (lf 141300197630113) (lf 141300197630113)) (node (lf 16711999717) (lf 9445624753240890982408) (lf 16711999717) (lf 16711999717))) (node (node (lf 10134659219) (lf 3473719) (lf 10134659219) (lf 10134659219)) (node (lf 91277957943850287122137102) (lf 123157382692916) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7449731143) (lf 16577052686) (lf 7449731143) (lf 7449731143)) (node (lf 62129856716849) (lf 7674737324360576057356) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 828746454143238280) (lf 3342701) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1466535) (lf 8486313005409049673752) (lf 1466535) (lf 1466535)) (node (lf 6241869907) (lf 1112497972228702268) (lf 6241869907) (lf 6241869907)) (node (lf 2023639) (lf 8191291195521168441358) (lf 2023639) (lf 2023639))) (node (node (lf 121508719730829) (lf 16107044931) (lf 121508719730829) (lf 121508719730829)) (node (lf 103916399599773) (lf 9371810772940340330536) (lf 103916399599773) (lf 103916399599773)) (node (lf 140202833862815) (lf 1153052358504087662) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445881521099734106302) (lf 96767358402586) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 9740061028098481635332) (lf 3195157) (lf 7674737350748855124028) (lf 9740061028098481635332)) (node (lf 6912548903) (lf 139648178307096) (lf 6912548903) (lf 6912548903)) (node (lf 1630279) (lf 990890333439754248) (lf 1630279) (lf 1630279)) (node (lf 16712081577) (lf 5460875833932270125068) (lf 16712081577) (lf 16712081577))) (node (node (lf 117110136283283) (lf 3522881) (lf 117110136283283) (lf 117110136283283)) (node (lf 62125695688745) (lf 116561118134336) (lf 62125695688745) (lf 62125695688745)) (node (lf 53331750412361) (lf 990890334245060628) (lf 53331750412361) (lf 53331750412361)) (node (lf 1153054011731607728) (lf 8781641047976964751372) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 87421711769747) (lf 3539315) (lf 87421711769747) (lf 87421711769747)) (node (lf 8120705081) (lf 1008900885000749084) (lf 8120705081) (lf 8120705081)) (node (lf 1810525) (lf 16577511494) (lf 1810525) (lf 1810525)) (node (lf 8255135803) (lf 8781343814799604269076) (lf 8255135803) (lf 8255135803))) (node (node (lf 52228882915343) (lf 954848892238331932) (lf 52228882915343) (lf 52228882915343)) (node (lf 9298010295745849426076) (lf 1135009372222488634) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 70925010313297) (lf 78074452492296) (lf 70925010313297) (lf 70925010313297)) (node (lf 70926889590881) (lf 8117504225823265783834) (lf 70926889590881) (lf 70926889590881))))) (node (node (node (node (lf 1138821) (lf 141304224686305) (lf 103364830920736) (lf 1138821)) (node (lf 7010483411371519295630) (lf 123156846174304) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114325167) (lf 9150593962542034059310) (lf 17114325167) (lf 17114325167)) (node (lf 9445746397716005126304) (lf 84671522357256) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 17985404941) (lf 3178789) (lf 120959567364166) (lf 17985404941)) (node (lf 11342766217) (lf 131952670539816) (lf 11342766217) (lf 11342766217)) (node (lf 180325276262408) (lf 936847138179645452) (lf 180325276262408) (lf 180325276262408)) (node (lf 69826572574767) (lf 5903651734897633214476) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10671562903) (lf 3342673) (lf 10671562903) (lf 10671562903)) (node (lf 1080969475564863656) (lf 138553498501216) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14295916691) (lf 1112492472791433248) (lf 14295916691) (lf 14295916691)) (node (lf 9224480056518695862450) (lf 8191048001141289992206) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 33537319477269) (lf 3473791) (lf 33537319477269) (lf 33537319477269)) (node (lf 105016045559963) (lf 783720903766032414) (lf 105016045559963) (lf 105016045559963)) (node (lf 139103322218653) (lf 999913478498795600) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224768221) (lf 108861583835156) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 172037) (lf 3252619) (lf 120957017227296) (lf 172037)) (node (lf 10625612834976808796184) (lf 1144019867797536832) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115691421857) (lf 9372062987713613070400) (lf 106115691421857) (lf 106115691421857)) (node (lf 13208400242012121219110) (lf 8117360100739585015816) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 783713206178758790) (lf 3440943) (lf 9445723872015111913552) (lf 783713206178758790)) (node (lf 1433647) (lf 105564793733166) (lf 1433647) (lf 1433647)) (node (lf 1925327) (lf 1112477078420455438) (lf 1925327) (lf 1925327)) (node (lf 9372026984762366017742) (lf 9445453618654073847820) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10330320810210796666888) (lf 3375457) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 9002857885867424759956) (lf 8855139800492854706200) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232641372183) (lf 11811577904) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980549813) (lf 7305757407988951777294) (lf 16980549813) (lf 16980549813))) (node (node (lf 103914386186381) (lf 12080144436) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723839311901) (lf 7084360464600666636328) (lf 68723839311901) (lf 68723839311901)) (node (lf 69825364451359) (lf 15972884590) (lf 69825364451359) (lf 69825364451359)) (node (lf 115457138711704186634616894) (lf 9445723839029763080212) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 9597689991) (lf 3260685) (lf 8781541988576371720240) (lf 9597689991)) (node (lf 1008894837821505688) (lf 85772107743256) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 9445602264933595480224) (lf 806241099449761800) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16175128777) (lf 8781587002582412951560) (lf 16175128777) (lf 16175128777))) (node (node (lf 14161240211) (lf 3391803) (lf 14161240211) (lf 14161240211)) (node (lf 131404458762415) (lf 138550545711156) (lf 131404458762415) (lf 131404458762415)) (node (lf 7449731087) (lf 1153019920428040206) (lf 7449731087) (lf 7449731087)) (node (lf 70926083956785) (lf 8781541968785162420236) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 32437673631771) (lf 3285391) (lf 32437673631771) (lf 32437673631771)) (node (lf 2023615) (lf 9372026936926361485336) (lf 2023615) (lf 2023615)) (node (lf 6107586587) (lf 16577429564) (lf 6107586587) (lf 6107586587)) (node (lf 13872528070710259515448) (lf 122055320911886) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 8117414157133615939724) (lf 17046683715) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557138589) (lf 9372062974519473537064) (lf 106115557138589) (lf 106115557138589)) (node (lf 8265145767599913156766) (lf 7305541231908302716936) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 2105473) (lf 7305757414586021543962) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9740205152083657170948) (lf 3227927) (lf 8781541995173441486908) (lf 9740205152083657170948)) (node (lf 11745435815) (lf 123155772080156) (lf 11745435815) (lf 11745435815)) (node (lf 98531217821735768226848834) (lf 999873892053663752) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1117019166727536808) (lf 6936615359831718608908) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 99516339626117) (lf 3227975) (lf 99516339626117) (lf 99516339626117)) (node (lf 1369155862660497448) (lf 131954281152576) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 1513271052884099144) (lf 1153019920830693396) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 811091) (lf 9445804899425009385484) (lf 811091) (lf 811091))) (node (node (lf 8043492070650799079562) (lf 3424633) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953526453) (lf 1144008873822109724) (lf 12953526453) (lf 12953526453)) (node (lf 68725987057749) (lf 999907980940656710) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980598971) (lf 7674566191972782178324) (lf 16980598971) (lf 16980598971))) (node (node (lf 86441664369572064459407374) (lf 1134992877333479452) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592287) (lf 1135012670757371968) (lf 4362592287) (lf 4362592287)) (node (lf 12987084341976450695248) (lf 9445372551661757775880) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 70926621089889) (lf 120956614574106) (lf 70926621089889) (lf 70926621089889))))) (node (node (node (node (lf 1204359) (lf 141303956250817) (lf 9445579730438756728864) (lf 1204359)) (node (lf 8191210140627843072142) (lf 138550008840259) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 35738222010417) (lf 9298239976024551850036) (lf 35738222010417) (lf 35738222010417)) (node (lf 15504023779) (lf 9445426594857286320136) (lf 15504023779) (lf 15504023779))) (node (node (lf 94567463469188) (lf 3309861) (lf 8191345269503022563398) (lf 94567463469188)) (node (lf 12416524425) (lf 12081004596) (lf 12416524425) (lf 12416524425)) (node (lf 14027399367) (lf 9396215820) (lf 14027399367) (lf 14027399367)) (node (lf 13503584176538181550126) (lf 7674539165976971395084) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14429642899) (lf 3539287) (lf 14429642899) (lf 14429642899)) (node (lf 417811) (lf 138553766936676) (lf 417811) (lf 417811)) (node (lf 1744981) (lf 936836691409895456) (lf 1744981) (lf 1744981)) (node (lf 8121131093) (lf 6936696425724523053070) (lf 8121131093) (lf 8121131093))) (node (node (lf 51131384602653) (lf 1138755) (lf 51131384602653) (lf 51131384602653)) (node (lf 1126004373065261234) (lf 1144008873956327454) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9298167940976811344028) (lf 1071971072536854608) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224719037) (lf 9445624759837960749076) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 10000375941) (lf 3326211) (lf 8191345248612301635616) (lf 10000375941)) (node (lf 10625756967207516209176) (lf 1080987065200279648) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115557171377) (lf 9372063005305799114848) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504007367) (lf 103363220307976) (lf 15504007367) (lf 15504007367))) (node (node (lf 7600842271574514024582) (lf 3244337) (lf 122060555403356) (lf 7600842271574514024582)) (node (lf 7449485359) (lf 126455514972206) (lf 7449485359) (lf 7449485359)) (node (lf 1925259) (lf 1112492471583473678) (lf 1925259) (lf 1925259)) (node (lf 9372026984762097385646) (lf 8117360102938608271372) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 88520954929289) (lf 3424615) (lf 88520954929289) (lf 88520954929289)) (node (lf 466967) (lf 8855148807692109463576) (lf 466967) (lf 466967)) (node (lf 122609976533143) (lf 990890336124108848) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023543) (lf 7674737325460087685134) (lf 2023543) (lf 2023543))) (node (node (lf 103914654638229) (lf 13422911560) (lf 103914654638229) (lf 103914654638229)) (node (lf 11658900734477227950108) (lf 9371756729744811786280) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 105784551419033653416149022) (lf 17181892736) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304358985951) (lf 7674566195271317061658) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 10134610055) (lf 3211535) (lf 8781587024572645507120) (lf 10134610055)) (node (lf 1008911880453062808) (lf 95667712540696) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 680003) (lf 1112497968739041288) (lf 680003) (lf 680003)) (node (lf 15503794345) (lf 130851011411976) (lf 15503794345) (lf 15503794345))) (node (node (lf 46732801155093) (lf 3178813) (lf 46732801155093) (lf 46732801155093)) (node (lf 855780697969049742) (lf 123157785346106) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448463) (lf 1112477078823108628) (lf 14027448463) (lf 14027448463)) (node (lf 16175194289) (lf 8191291194421656813580) (lf 16175194289) (lf 16175194289))) (node (node (lf 50029859659795) (lf 3441009) (lf 50029859659795) (lf 50029859659795)) (node (lf 9076653869361316282518) (lf 6862945485923151052828) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16846135515) (lf 999902483382517820) (lf 16846135515) (lf 16846135515)) (node (lf 17249018041) (lf 9445723835731228196878) (lf 17249018041) (lf 17249018041))) (node (node (lf 18144022454287) (lf 783709902542848024) (lf 18144022454287) (lf 18144022454287)) (node (lf 139101174472861) (lf 1008901985586118702) (lf 139101174472861) (lf 139101174472861)) (node (lf 9371950412022486253726) (lf 8190984947447971807240) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023841345) (lf 8781496940485470027802) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 756688309476966532) (lf 3162395) (lf 122058407919676) (lf 756688309476966532)) (node (lf 15503515811) (lf 102265185058846) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821735768159698950) (lf 1153057303420731400) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846282987) (lf 8117206980551277395980) (lf 16846282987) (lf 16846282987))) (node (node (lf 7822230220957885309074) (lf 3490121) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 106114751783085) (lf 117661166649416) (lf 106114751783085) (lf 106114751783085)) (node (lf 132506252353737) (lf 1112492472388780058) (lf 132506252353737) (lf 132506252353737)) (node (lf 2007267) (lf 7305577264003856629774) (lf 2007267) (lf 2007267))) (node (node (lf 1286173) (lf 3539321) (lf 1286173) (lf 1286173)) (node (lf 12953526441) (lf 7896071240443822080028) (lf 12953526441) (lf 12953526441)) (node (lf 12839492374438441861204) (lf 1153030368271532102) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16846250171) (lf 8781370836397368541204) (lf 16846250171) (lf 16846250171))) (node (node (lf 122606352326811) (lf 1116979578335592478) (lf 122606352326811) (lf 122606352326811)) (node (lf 8523341883) (lf 1008923975818674262) (lf 8523341883) (lf 8523341883)) (node (lf 141302345490653) (lf 7305577260705321746440) (lf 141302345490653) (lf 141302345490653)) (node (lf 116061638510497148659695680) (lf 8191345245313766752282) (lf 116061638510497148659695680) (lf 116061638510497148659695680)))))) (node (node (node (node (node (lf 155653) (lf 141304359002305) (lf 7305703374689027883040) (lf 155653)) (node (lf 122608365609119) (lf 1116985074618228776) (lf 122608365609119) (lf 122608365609119)) (node (lf 12953575599) (lf 1144037462198173792) (lf 12953575599) (lf 12953575599)) (node (lf 141302345474257) (lf 8781316786604770230280) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 900812294652502148) (lf 3440927) (lf 8781650081564498575420) (lf 900812294652502148)) (node (lf 26940786663433) (lf 138549069316126) (lf 26940786663433) (lf 26940786663433)) (node (lf 1035941177416278150) (lf 1112473779751305228) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 24428642416) (lf 6493920523659648335884) (lf 24428642416) (lf 24428642416))) (node (node (lf 1677910035) (lf 3293515) (lf 1677910035) (lf 1677910035)) (node (lf 132503030833321) (lf 138552693194836) (lf 132503030833321) (lf 132503030833321)) (node (lf 131956429430984) (lf 12013748250) (lf 131956429430984) (lf 131956429430984)) (node (lf 2023635) (lf 8781316789903305113614) (lf 2023635) (lf 2023635))) (node (node (lf 15944730714125) (lf 3416479) (lf 15944730714125) (lf 15944730714125)) (node (lf 9150449853405299277976) (lf 8855401011470265925660) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123709890978005) (lf 13959618640) (lf 123709890978005) (lf 123709890978005)) (node (lf 70926889558109) (lf 8781442893991406600212) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 729663413244969092) (lf 9482770506747171569856) (lf 8781541979780278698016) (lf 729663413244969092)) (node (lf 53328528793629) (lf 1135009370007896122) (lf 53328528793629) (lf 53328528793629)) (node (lf 96716463925156082222497824) (lf 9150593972437638709312) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1876069) (lf 8117288043145546956808) (lf 1876069) (lf 1876069))) (node (node (lf 43433863536647) (lf 3457321) (lf 9445804931310846591046) (lf 43433863536647)) (node (lf 2441274) (lf 15033794656) (lf 2441274) (lf 2441274)) (node (lf 1646729) (lf 1071955127001006092) (lf 1646729) (lf 1646729)) (node (lf 140203907735759) (lf 6936696424625011425292) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1253401) (lf 3277149) (lf 1253401) (lf 1253401)) (node (lf 1482805) (lf 138554572243056) (lf 1482805) (lf 1482805)) (node (lf 16443482325) (lf 990890335050367008) (lf 16443482325) (lf 16443482325)) (node (lf 7852433461) (lf 8781370833098833657870) (lf 7852433461) (lf 7852433461))) (node (node (lf 88521223397525) (lf 10604339230) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738222026781) (lf 864785697729937448) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332690034775) (lf 14764703795) (lf 53332690034775) (lf 53332690034775)) (node (lf 1153060609606779068) (lf 9445669795834234535956) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 1543577607) (lf 3211529) (lf 9445804910420125663264) (lf 1543577607)) (node (lf 123705863954585) (lf 1117024658312331376) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115288670369) (lf 135803645329459) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143297191) (lf 8117459179931387346952) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1812127763) (lf 3359031) (lf 140753461313646) (lf 1812127763)) (node (lf 7449600047) (lf 102266661453876) (lf 7449600047) (lf 7449600047)) (node (lf 7449747535) (lf 9529876494) (lf 7449747535) (lf 7449747535)) (node (lf 7584210993) (lf 8117414146134136815628) (lf 7584210993) (lf 7584210993))) (node (node (lf 6789122479188201341064) (lf 3244397) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1515671) (lf 1080958478770372632) (lf 1515671) (lf 1515671)) (node (lf 9076798001593970114710) (lf 1112511165563125808) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2040055) (lf 9445624756539425865742) (lf 2040055) (lf 2040055))) (node (node (lf 103914386137229) (lf 15301959780) (lf 103914386137229) (lf 103914386137229)) (node (lf 139101174472891) (lf 9371783751342576058408) (lf 139101174472891) (lf 139101174472891)) (node (lf 140202833862871) (lf 1153042462899437660) (lf 140202833862871) (lf 140202833862871)) (node (lf 140204578824383) (lf 9445453626350655242266) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 7305658333200028598407) (lf 3358995) (lf 8191345257408394657840) (lf 7305658333200028598407)) (node (lf 160535408869380) (lf 123155503644696) (lf 160535408869380) (lf 160535408869380)) (node (lf 15302459524) (lf 12013600776) (lf 15302459524) (lf 15302459524)) (node (lf 16711983273) (lf 8781650052977196253192) (lf 16711983273) (lf 16711983273))) (node (node (lf 83418980840616371656237060) (lf 3375425) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1071961176664227982) (lf 138550948364346) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14966972559) (lf 1112497969544347668) (lf 14966972559) (lf 14966972559)) (node (lf 17248952497) (lf 130851279847436) (lf 17248952497) (lf 17248952497))) (node (node (lf 10404369013426501156891) (lf 3424627) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8120639541) (lf 837764099160358940) (lf 8120639541) (lf 8120639541)) (node (lf 14698569883) (lf 13288128563) (lf 14698569883) (lf 14698569883)) (node (lf 8389615675) (lf 7674539170375017906196) (lf 8389615675) (lf 8389615675))) (node (node (lf 52229017165839) (lf 783712106397941788) (lf 52229017165839) (lf 52229017165839)) (node (lf 9298023808194401697964) (lf 1135006073687605300) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 70925010329681) (lf 6493893499862860808200) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023743041) (lf 8781541976481743814682) (lf 70927023743041) (lf 70927023743041))))) (node (node (node (node (lf 548883) (lf 141304224751857) (lf 8191147090228696973344) (lf 548883)) (node (lf 122608365592731) (lf 105564660129856) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819325087) (lf 1144050656337707128) (lf 12819325087) (lf 12819325087)) (node (lf 1153045214564942032) (lf 6936669400828223897608) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1155085) (lf 3244321) (lf 8191291226307494019142) (lf 1155085)) (node (lf 10920724719606218145800) (lf 102265856147496) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 44535120453641) (lf 891789696731340812) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826572574823) (lf 81373255860236) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5838725143) (lf 3244369) (lf 5838725143) (lf 5838725143)) (node (lf 1080961229026328744) (lf 126458870415456) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 6107586579) (lf 1071955127940530202) (lf 6107586579) (lf 6107586579)) (node (lf 1859795) (lf 7305604285601620901902) (lf 1859795) (lf 1859795))) (node (node (lf 51129237069837) (lf 3383707) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228341787) (lf 9372080982320913285148) (lf 4228341787) (lf 4228341787)) (node (lf 139103053766813) (lf 990906275217506384) (lf 139103053766813) (lf 139103053766813)) (node (lf 8389566557) (lf 8191201126827155750932) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 73733) (lf 3162371) (lf 8191291205416773091360) (lf 73733)) (node (lf 35736342732825) (lf 1080969473014235200) (lf 35736342732825) (lf 35736342732825)) (node (lf 96718788228421268019740704) (lf 9150666030031676768320) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 2007269) (lf 7305703361494888349704) (lf 2007269) (lf 2007269))) (node (node (lf 1216014783430770703) (lf 3260715) (lf 140751448047696) (lf 1216014783430770703)) (node (lf 103365905588364) (lf 17047060606) (lf 103365905588364) (lf 103365905588364)) (node (lf 745539) (lf 806229005224329230) (lf 745539) (lf 745539)) (node (lf 140203773485231) (lf 8117288045344570212364) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 18143619751945) (lf 3211615) (lf 18143619751945) (lf 18143619751945)) (node (lf 134702859460757) (lf 139654889193596) (lf 134702859460757) (lf 134702859460757)) (node (lf 1098999269653364884) (lf 891811144321777712) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712114357) (lf 96766553096206) (lf 16712114357) (lf 16712114357))) (node (node (lf 86322065875085) (lf 11678081070) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723570860061) (lf 1144008874627416104) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825498701855) (lf 14899634270) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023726687) (lf 140747421515796) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 2617368583) (lf 3178765) (lf 7674737344151785357360) (lf 2617368583)) (node (lf 123708011454621) (lf 1135043454868357240) (lf 123708011454621) (lf 123708011454621)) (node (lf 7121298999747529801888) (lf 806229004821676040) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15504023753) (lf 114358336749576) (lf 15504023753) (lf 15504023753))) (node (node (lf 10403094675) (lf 3506487) (lf 10403094675) (lf 10403094675)) (node (lf 97318524477583) (lf 126455917625396) (lf 97318524477583) (lf 97318524477583)) (node (lf 5302181903) (lf 990890333842407438) (lf 5302181903) (lf 5302181903)) (node (lf 8657969233) (lf 108861046964236) (lf 8657969233) (lf 8657969233))) (node (node (lf 828750302635278472) (lf 3162479) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1466519) (lf 8855247886883911794712) (lf 1466519) (lf 1466519)) (node (lf 8255152219) (lf 12616958003) (lf 8255152219) (lf 8255152219)) (node (lf 2039929) (lf 8781587005880947834894) (lf 2039929) (lf 2039929))) (node (node (lf 6936696433977169445004) (lf 16644137080) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 139100906021037) (lf 9150593959243499175976) (lf 139100906021037) (lf 139100906021037)) (node (lf 122610245099679) (lf 5682227753418909384712) (lf 122610245099679) (lf 122610245099679)) (node (lf 9445881521099733975230) (lf 8117360110635189665818) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 9740205143286557491204) (lf 3227925) (lf 108864268189756) (lf 9740205143286557491204)) (node (lf 3154436103) (lf 86871887822876) (lf 3154436103) (lf 3154436103)) (node (lf 47834058006599) (lf 1112510063367127048) (lf 47834058006599) (lf 47834058006599)) (node (lf 16711753897) (lf 5682236762817187397644) (lf 16711753897) (lf 16711753897))) (node (node (lf 99516339658901) (lf 3547567) (lf 99516339658901) (lf 99516339658901)) (node (lf 62126769446959) (lf 117660629778496) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192777) (lf 999897533499818004) (lf 62128917192777) (lf 62128917192777)) (node (lf 1007733) (lf 9445723834631716569100) (lf 1007733) (lf 1007733))) (node (node (lf 102815008792731) (lf 3252619) (lf 102815008792731) (lf 102815008792731)) (node (lf 3825541145) (lf 1080958479038808092) (lf 3825541145) (lf 3825541145)) (node (lf 68725987057755) (lf 990900775847247923) (lf 68725987057755) (lf 68725987057755)) (node (lf 17114833147) (lf 6493974571253223391252) (lf 17114833147) (lf 17114833147))) (node (node (lf 52228882882575) (lf 1008892087766876188) (lf 52228882882575) (lf 52228882882575)) (node (lf 1564735) (lf 1008911881190768704) (lf 1564735) (lf 1564735)) (node (lf 53332555735073) (lf 8117206978352254140424) (lf 53332555735073) (lf 53332555735073)) (node (lf 70926889590849) (lf 8191291202118238208026) (lf 70926889590849) (lf 70926889590849))))) (node (node (node (node (lf 1204357) (lf 141304224686273) (lf 8117414157129253093408) (lf 1204357)) (node (lf 8191075032088930599054) (lf 131952939196528) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114325151) (lf 8855274923874838855732) (lf 17114325151) (lf 17114325151)) (node (lf 1153045214564843680) (lf 8117261021547782684680) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 147336437276676) (lf 3195173) (lf 122059079008326) (lf 147336437276676)) (node (lf 101716705222793) (lf 138549740404776) (lf 101716705222793) (lf 101716705222793)) (node (lf 14027399367) (lf 1112503466565697548) (lf 14027399367) (lf 14027399367)) (node (lf 13503584177088541540430) (lf 6493947545257412608012) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 10268893319) (lf 3375445) (lf 10268893319) (lf 10268893319)) (node (lf 1466419) (lf 139653010145376) (lf 1466419) (lf 1466419)) (node (lf 14698602707) (lf 891811143248035872) (lf 14698602707) (lf 14698602707)) (node (lf 2007157) (lf 8781343811501069385742) (lf 2007157) (lf 2007157))) (node (node (lf 51129505521685) (lf 3506559) (lf 51129505521685) (lf 51129505521685)) (node (lf 138001528627387) (lf 864785697058848798) (lf 138001528627387) (lf 138001528627387)) (node (lf 139103053717661) (lf 999913474472263760) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224768189) (lf 8117459186528457113620) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 9463472261) (lf 3260675) (lf 122056528871456) (lf 9463472261)) (node (lf 10625756950164884652056) (lf 1008922874092453972) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115691323553) (lf 9150666047623862812768) (lf 106115691323553) (lf 106115691323553)) (node (lf 13208400238163494748198) (lf 8191147077034557440008) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 927828394254614662) (lf 3522863) (lf 8781650092559614853200) (lf 927828394254614662)) (node (lf 3288719399) (lf 109962840309806) (lf 3288719399) (lf 3288719399)) (node (lf 1695883) (lf 806241099852414990) (lf 1695883) (lf 1695883)) (node (lf 9372026984762366017710) (lf 7305703363693911605260) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10330428900450345598996) (lf 3440993) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1098979476296319124) (lf 9371648634557661675544) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12618104422856248672278) (lf 12013928496) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16443547861) (lf 103363622961166) (lf 16443547861) (lf 16443547861))) (node (node (lf 121506572230797) (lf 12483387450) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570810909) (lf 8264952085320225423400) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825364418591) (lf 16577839214) (lf 69825364418591) (lf 69825364418591)) (node (lf 115457138711701987074490430) (lf 8781650059574266019860) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 10134560903) (lf 3293453) (lf 114361021104176) (lf 10134560903)) (node (lf 8265006124671624773784) (lf 86871619387416) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 9445602264933327044768) (lf 1112485874110955528) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16175128745) (lf 9445669789237164769288) (lf 16175128745) (lf 16175128745))) (node (node (lf 7748434236364146507923) (lf 3440955) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131403519221903) (lf 139650057355316) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027448519) (lf 806229005626982420) (lf 14027448519) (lf 14027448519)) (node (lf 13577380161132323012656) (lf 9445624755439914237964) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 32437539397651) (lf 3309935) (lf 32437539397651) (lf 32437539397651)) (node (lf 1368215) (lf 774706007795548188) (lf 1368215) (lf 1368215)) (node (lf 104576584825608357357961242) (lf 990895284127760444) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1693419988264583224) (lf 130851414065166) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 8117414155484147122316) (lf 702645109250031640) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 139101174472885) (lf 9372080988917983051816) (lf 139101174472885) (lf 139101174472885)) (node (lf 9371954918371161194654) (lf 7674476113383164837896) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023841401) (lf 103364428267546) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 92919001325703) (lf 3375385) (lf 9445624781828193304636) (lf 92919001325703)) (node (lf 11342766215) (lf 131951865233436) (lf 11342766215) (lf 11342766215)) (node (lf 98530627489893313900199942) (lf 1112511162878771208) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1117024664419893416) (lf 7305550241306580729868) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 117110136348821) (lf 3342663) (lf 117110136348821) (lf 117110136348821)) (node (lf 1369155863667154990) (lf 136352327729216) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1513271053890756686) (lf 806232304564568090) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 111830139851395718072385586) (lf 5682263785514463297550) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 8043618172539944263818) (lf 3449251) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12416622761) (lf 6641611578635998052380) (lf 12416622761) (lf 12416622761)) (node (lf 53332555767837) (lf 999907976914124870) (lf 53332555767837) (lf 53332555767837)) (node (lf 17114816747) (lf 87970862596116) (lf 17114816747) (lf 17114816747))) (node (node (lf 88521357615255) (lf 94568604327966) (lf 88521357615255) (lf 88521357615255)) (node (lf 8523358271) (lf 1144019870012129344) (lf 8523358271) (lf 8523358271)) (node (lf 12987084341976450695200) (lf 5903624711100845686792) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 70926621089857) (lf 122056126218266) (lf 70926621089857) (lf 70926621089857))))) (node (node (node (node (lf 1335431) (lf 141303956119745) (lf 7674737335355692335136) (lf 1335431)) (node (lf 8191210140077751713934) (lf 139649520590974) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738221944865) (lf 9298239979323086733370) (lf 35738221944865) (lf 35738221944865)) (node (lf 15369789603) (lf 6936696422425988169736) (lf 15369789603) (lf 15369789603))) (node (node (lf 94568470126730) (lf 3326245) (lf 8781641079862801956934) (lf 94568470126730)) (node (lf 828759099802173576) (lf 12483657786) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 114912455614601) (lf 16577036300) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507192090855) (lf 84671790792716) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10671546503) (lf 3490139) (lf 10671546503) (lf 10671546503)) (node (lf 1482931) (lf 131956831289446) (lf 1482931) (lf 1482931)) (node (lf 1531287650685304852) (lf 1112503467907874848) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 8121131061) (lf 7305631307199385174030) (lf 8121131061) (lf 8121131061))) (node (node (lf 33537050976269) (lf 85771235647516) (lf 33537050976269) (lf 33537050976269)) (node (lf 1126003273486450842) (lf 6862999530218191224862) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1135030266232520860) (lf 1071971068510322768) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224522429) (lf 114359142055956) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1155205) (lf 3514795) (lf 8781641058972081029152) (lf 1155205)) (node (lf 88521357631641) (lf 1080987063388209219) (lf 88521357631641) (lf 88521357631641)) (node (lf 141300197728441) (lf 9372063014101892137072) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040911047) (lf 8117414143935113560072) (lf 16040911047) (lf 16040911047))) (node (node (lf 1204243) (lf 3309873) (lf 130856648556636) (lf 1204243)) (node (lf 61026184060943) (lf 131953073193006) (lf 61026184060943) (lf 61026184060943)) (node (lf 128657491869834) (lf 891811142040076302) (lf 128657491869834) (lf 128657491869834)) (node (lf 9372022478413690945710) (lf 8191147079233580695564) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 88520954912905) (lf 3457383) (lf 88520954912905) (lf 88520954912905)) (node (lf 93696104730989123072213014) (lf 9371657641756916432920) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1108007568553951430) (lf 1112510066051481648) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 991351) (lf 108861181181966) (lf 991351) (lf 991351))) (node (node (lf 121506840682645) (lf 14228217940) (lf 121506840682645) (lf 121506840682645)) (node (lf 11658900736126696718364) (lf 7084387486198430908456) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 105785658228184424664121374) (lf 999920075568562268) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304358887647) (lf 87971265249306) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 11208351879) (lf 3244303) (lf 120958090969136) (lf 11208351879)) (node (lf 124256760676515) (lf 98966247473176) (lf 124256760676515) (lf 124256760676515)) (node (lf 811075) (lf 936823494652878856) (lf 811075) (lf 811075)) (node (lf 16712081637) (lf 140746616209416) (lf 16712081637) (lf 16712081637))) (node (node (lf 83417800140907063963435012) (lf 3244349) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1071961176731410598) (lf 125356808634426) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14966972615) (lf 806241100255068180) (lf 14966972615) (lf 14966972615)) (node (lf 141303419363537) (lf 8781587004781436207116) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 50031738740763) (lf 3457393) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515577) (lf 7084306414808068325404) (lf 1515577) (lf 1515577)) (node (lf 14832853147) (lf 1112511166368432188) (lf 14832853147) (lf 14832853147)) (node (lf 1153058410315284664) (lf 8781650056275731136526) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 52229017165851) (lf 1080947480969371672) (lf 52229017165851) (lf 52229017165851)) (node (lf 103915996946589) (lf 837768498280611892) (lf 103915996946589) (lf 103915996946589)) (node (lf 1843297) (lf 8781280757807751200776) (lf 1843297) (lf 1843297)) (node (lf 70927023808625) (lf 7674737332057157451802) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 900803497552822404) (lf 3195163) (lf 130854501072956) (lf 900803497552822404)) (node (lf 15503581351) (lf 105563719991326) (lf 15503581351) (lf 15503581351)) (node (lf 127008023060679) (lf 806222408020246540) (lf 127008023060679) (lf 127008023060679)) (node (lf 137454927306978) (lf 8190993956846249820172) (lf 137454927306978) (lf 137454927306978))) (node (node (lf 7822230218758660702340) (lf 3539273) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 132503030849709) (lf 123158724870216) (lf 132503030849709) (lf 132503030849709)) (node (lf 1080987069898670280) (lf 891811142845382682) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 2007251) (lf 7674512145478718750734) (lf 2007251) (lf 2007251))) (node (node (lf 18143888236565) (lf 3187075) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953526425) (lf 8265006121918684200988) (lf 12953526425) (lf 12953526425)) (node (lf 12839366271999406669852) (lf 1153030364848906310) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16846119099) (lf 7674638249566820237332) (lf 16846119099) (lf 16846119099))) (node (node (lf 88521357582479) (lf 1134993976845107230) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228243487) (lf 1080981569856733270) (lf 4228243487) (lf 4228243487)) (node (lf 123710025212065) (lf 7674512142180183867400) (lf 123710025212065) (lf 123710025212065)) (node (lf 116061638510497148122693696) (lf 8781641055673546145818) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))))) (node (node (node (node (node (lf 548869) (lf 141304358969569) (lf 7674638256163890004000) (lf 548869)) (node (lf 87421577519247) (lf 1134999473396146216) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953575583) (lf 1080990365949755494) (lf 12953575583) (lf 12953575583)) (node (lf 123709890896033) (lf 9445399573259522048008) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1155211) (lf 3490079) (lf 9445732868219250393148) (lf 1155211)) (node (lf 3825606697) (lf 139648580960286) (lf 3825606697) (lf 3825606697)) (node (lf 1035945575462789254) (lf 806241099718197260) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 24428642404) (lf 6936642381429482881036) (lf 24428642404) (lf 24428642404))) (node (node (lf 2080579607) (lf 3342667) (lf 2080579607) (lf 2080579607)) (node (lf 132504104607917) (lf 123159664394326) (lf 132504104607917) (lf 132504104607917)) (node (lf 5839167571) (lf 16577151002) (lf 5839167571) (lf 5839167571)) (node (lf 2056419) (lf 5903651735997144842254) (lf 2056419) (lf 2056419))) (node (node (lf 33537051025429) (lf 3441021) (lf 33537051025429) (lf 33537051025429)) (node (lf 1531963) (lf 9298239962830412316700) (lf 1531963) (lf 1531963)) (node (lf 123709890977949) (lf 16577593424) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658067549) (lf 7305757411287486660628) (lf 8658067549) (lf 8658067549)))) (node (node (node (lf 1089541) (lf 9482770506746634698944) (lf 9445624766435030515744) (lf 1089541)) (node (lf 35736342749209) (lf 900825483422752832) (lf 35736342749209) (lf 35736342749209)) (node (lf 96718788228421268288241712) (lf 9298167925027583557696) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 827491) (lf 8191075019440519381000) (lf 827491) (lf 827491))) (node (node (lf 1215997190170861574) (lf 3162411) (lf 120960238452816) (lf 1215997190170861574)) (node (lf 103915728511117) (lf 16107536496) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027399305) (lf 1071933685114978316) (lf 14027399305) (lf 14027399305)) (node (lf 140203907735727) (lf 7305631306099873546252) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 18143619768341) (lf 3293533) (lf 18143619768341) (lf 18143619768341)) (node (lf 4094074901) (lf 139654083887216) (lf 4094074901) (lf 4094074901)) (node (lf 14832803989) (lf 1112510064977739808) (lf 14832803989) (lf 14832803989)) (node (lf 16980582645) (lf 9445453619753585475598) (lf 16980582645) (lf 16980582645))) (node (node (lf 88521223397517) (lf 10603749406) (lf 88521223397517) (lf 88521223397517)) (node (lf 68723839311931) (lf 900814494748966952) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332690034719) (lf 14765416540) (lf 53332690034719) (lf 53332690034719)) (node (lf 1139548161054572732) (lf 120956211920916) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 2617319431) (lf 3227913) (lf 7305757426680649449520) (lf 2617319431)) (node (lf 123708011454623) (lf 1135039056821846128) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197695665) (lf 806221308240166920) (lf 141300197695665) (lf 141300197695665)) (node (lf 9076870067985174806694) (lf 8191246156226359771144) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5570256915) (lf 3408183) (lf 8781650099156684619868) (lf 5570256915)) (node (lf 7449468943) (lf 105565196386356) (lf 7449468943) (lf 7449468943)) (node (lf 5436465167) (lf 12013649934) (lf 5436465167) (lf 5436465167)) (node (lf 70926084202577) (lf 8191201122429109239820) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 720660063086346376) (lf 3260781) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 2023609) (lf 1135001674298916888) (lf 2023609) (lf 2023609)) (node (lf 1794139) (lf 1071955129416925232) (lf 1794139) (lf 1794139)) (node (lf 2089207) (lf 114358739402766) (lf 2089207) (lf 2089207))) (node (node (lf 121506572181645) (lf 15436177510) (lf 121506572181645) (lf 121506572181645)) (node (lf 103916399665325) (lf 9150449844055423057960) (lf 103916399665325) (lf 103916399665325)) (node (lf 123710025162911) (lf 1071978769118249054) (lf 123710025162911) (lf 123710025162911)) (node (lf 140203773386943) (lf 7305703371390492999706) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1122313) (lf 3391763) (lf 8781641067768174051376) (lf 1122313)) (node (lf 160535408967684) (lf 131951596797976) (lf 160535408967684) (lf 160535408967684)) (node (lf 125358554284164) (lf 9127780360) (lf 125358554284164) (lf 125358554284164)) (node (lf 15369576617) (lf 9445732839631948070920) (lf 15369576617) (lf 15369576617))) (node (node (lf 99516339626131) (lf 3408193) (lf 99516339626131) (lf 99516339626131)) (node (lf 1450033) (lf 139650460008506) (lf 1450033) (lf 1450033)) (node (lf 16040714383) (lf 936847138716516372) (lf 16040714383) (lf 16040714383)) (node (lf 16174948529) (lf 140746884644876) (lf 16174948529) (lf 16174948529))) (node (node (lf 10404369013426366930962) (lf 3473779) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 4362543145) (lf 864785696924631068) (lf 4362543145) (lf 4362543145)) (node (lf 16846119067) (lf 13289021510) (lf 16846119067) (lf 16846119067)) (node (lf 8523833435) (lf 84672327663636) (lf 8523833435) (lf 8523833435))) (node (node (lf 17044242358287) (lf 837755301926486044) (lf 17044242358287) (lf 17044242358287)) (node (lf 9298023808194401697948) (lf 864793394579767354) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 53332689952801) (lf 6936615357632695353352) (lf 53332689952801) (lf 53332689952801)) (node (lf 70927023611969) (lf 9445624763136495632410) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 1161964988953313284) (lf 141304224751841) (lf 8781442900588476366880) (lf 1161964988953313284)) (node (lf 122606218043535) (lf 116559776407636) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325179) (lf 1144052855360962684) (lf 17114325179) (lf 17114325179)) (node (lf 1013431976714698912) (lf 7305604282303086018568) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 147336437276676) (lf 3277089) (lf 8781587036667273412678) (lf 147336437276676)) (node (lf 97318121824393) (lf 105564391079976) (lf 97318121824393) (lf 97318121824393)) (node (lf 180325276262470) (lf 891811141905858572) (lf 180325276262470) (lf 180325276262470)) (node (lf 62129856897071) (lf 8117234002149041668108) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 84023517438318590189256710) (lf 3260753) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1080969475564880044) (lf 131956428636256) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14430150867) (lf 1112519960179884058) (lf 14430150867) (lf 14430150867)) (node (lf 1859763) (lf 7674539167076483022862) (lf 1859763) (lf 1859763))) (node (node (lf 51131384569883) (lf 3408255) (lf 51131384569883) (lf 51131384569883)) (node (lf 8254873627) (lf 6641584558137745408030) (lf 8254873627) (lf 8254873627)) (node (lf 139103322218709) (lf 1112510068198965328) (lf 139103322218709) (lf 139103322218709)) (node (lf 8389369917) (lf 8781496937186935144468) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 1409392645) (lf 3195139) (lf 8781587015776552484896) (lf 1409392645)) (node (lf 53330676293661) (lf 1116998270033264704) (lf 53330676293661) (lf 53330676293661)) (node (lf 96718788228420168508112928) (lf 9298239982621621616704) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 1892455) (lf 7674638242969750470664) (lf 1892455) (lf 1892455))) (node (node (lf 9961593105864873598982) (lf 3309867) (lf 8191345275000580702288) (lf 9961593105864873598982)) (node (lf 12617883788) (lf 98967723868206) (lf 12617883788) (lf 12617883788)) (node (lf 181425459019842) (lf 1112473779885522958) (lf 181425459019842) (lf 181425459019842)) (node (lf 131407143362735) (lf 8191075021639542636556) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 31338296188949) (lf 3318163) (lf 31338296188949) (lf 31338296188949)) (node (lf 846777897163571348) (lf 774704908015468568) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1761367) (lf 936847140595564592) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 8117360104038119899150) (lf 16980549861) (lf 16980549861))) (node (node (lf 103914386186389) (lf 11677491246) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738221977629) (lf 6641611585233067819048) (lf 35738221977629) (lf 35738221977629)) (node (lf 69825364451415) (lf 15972810803) (lf 69825364451415) (lf 69825364451415)) (node (lf 115457138711704186634747998) (lf 8191345242015231868948) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 4764852231) (lf 3195149) (lf 108863462883376) (lf 4764852231)) (node (lf 123708011454617) (lf 1144050654123114616) (lf 123708011454617) (lf 123708011454617)) (node (lf 9445602264933595545776) (lf 1112473779482869768) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15504023721) (lf 8117504215927661133832) (lf 15504023721) (lf 15504023721))) (node (node (lf 14161191059) (lf 3522871) (lf 14161191059) (lf 14161191059)) (node (lf 131403519221927) (lf 131953475846196) (lf 131403519221927) (lf 131403519221927)) (node (lf 7449862223) (lf 999897533097164814) (lf 7449862223) (lf 7449862223)) (node (lf 8657969201) (lf 8117459182130410602508) (lf 8657969201) (lf 8657969201))) (node (node (lf 828750302635262088) (lf 3211631) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1564839) (lf 9297969744653746339864) (lf 1564839) (lf 1564839)) (node (lf 6241869851) (lf 12617932860) (lf 6241869851) (lf 6241869851)) (node (lf 1693423836756623476) (lf 9445669792535699652622) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 8117288054694580748428) (lf 16912572540) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 139100906021021) (lf 9298167911833444024360) (lf 139100906021021) (lf 139100906021021)) (node (lf 140202699579551) (lf 5903588682303826657288) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445881518900173848766) (lf 8191147086930162090010) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 9740205152082650513412) (lf 3277077) (lf 8117459208518689669180) (lf 9740205152082650513412)) (node (lf 6912598055) (lf 11544002588) (lf 6912598055) (lf 6912598055)) (node (lf 56630687899719) (lf 999873890375589896) (lf 56630687899719) (lf 56630687899719)) (node (lf 1117024664420122792) (lf 5903597691702104670220) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 117108525703317) (lf 3162439) (lf 117108525703317) (lf 117108525703317)) (node (lf 1369129474381430824) (lf 123158187999296) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 12396716473473078771784) (lf 1071938082557026324) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 958563) (lf 8781650055176219508748) (lf 958563) (lf 958563))) (node (node (lf 120407194837147) (lf 3375481) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120639529) (lf 1116987276057837596) (lf 8120639529) (lf 8120639529)) (node (lf 53332555816989) (lf 990900781685899334) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599019) (lf 6936696429023057936404) (lf 16980599019) (lf 16980599019))) (node (node (lf 86441664369572614550798358) (lf 1080949681804935196) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4362592315) (lf 1080969475228827712) (lf 4362592315) (lf 4362592315)) (node (lf 70925010313249) (lf 8190993954647226564616) (lf 70925010313249) (lf 70925010313249)) (node (lf 70926889525313) (lf 8781587012478017601562) (lf 70926889525313) (lf 70926889525313))))) (node (node (node (node (lf 1335429) (lf 141304224555201) (lf 8191201133424225517600) (lf 1335429)) (node (lf 8191210140627843104918) (lf 136350985707640) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1581121) (lf 9297996781644673400884) (lf 1581121) (lf 1581121)) (node (lf 1153045214430625952) (lf 8191047997842755108872) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 774704907278172292) (lf 3227941) (lf 130855172161606) (lf 774704907278172292)) (node (lf 12416589993) (lf 139649252048936) (lf 12416589993) (lf 12416589993)) (node (lf 1646791) (lf 9395658764) (lf 1646791) (lf 1646791)) (node (lf 13503521126143398363182) (lf 6936669403027247153164) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14429659287) (lf 3359063) (lf 14429659287) (lf 14429659287)) (node (lf 434227) (lf 131956697071716) (lf 434227) (lf 434227)) (node (lf 14430134419) (lf 936836688792412192) (lf 14430134419) (lf 14430134419)) (node (lf 8389599349) (lf 9445426598155821203470) (lf 8389599349) (lf 8389599349))) (node (node (lf 33537319477261) (lf 3539327) (lf 33537319477261) (lf 33537319477261)) (node (lf 138001394393243) (lf 963864888861179934) (lf 138001394393243) (lf 138001394393243)) (node (lf 1135030266232520916) (lf 1112511167710609488) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 139105067049149) (lf 8191246162823429537812) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 10000343173) (lf 3293443) (lf 130852622024736) (lf 10000343173)) (node (lf 10625756967207516225564) (lf 1080980466318344259) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 141300197744817) (lf 9298240000213807661152) (lf 141300197744817) (lf 141300197744817)) (node (lf 13208400242012120989734) (lf 8781442887394336833544) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 927837190347636870) (lf 3178801) (lf 9445732879214366670928) (lf 927837190347636870)) (node (lf 4228259887) (lf 117659421818926) (lf 4228259887) (lf 4228259887)) (node (lf 1925339) (lf 1112485874513608718) (lf 1925339) (lf 1925339)) (node (lf 8855513644349823500462) (lf 7674638245168773726220) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10330428900450345582600) (lf 3514795) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1098981675319574676) (lf 6862900447727854010392) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 12618104419007622332438) (lf 11812134960) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16443547829) (lf 8117414147233648443406) (lf 16443547829) (lf 16443547829))) (node (node (lf 121508719730843) (lf 12886040640) (lf 121508719730843) (lf 121508719730843)) (node (lf 11658630518499585720348) (lf 9150395800859894513704) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 69825364353055) (lf 17180917811) (lf 69825364353055) (lf 69825364353055)) (node (lf 115457101795695841518534718) (lf 6936696432321592819738) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11208302727) (lf 3326221) (lf 8117504237917893689392) (lf 11208302727)) (node (lf 1008911880453079196) (lf 92369177608216) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 9445602263833815416992) (lf 846775145363636232) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16711999689) (lf 120955406614536) (lf 16711999689) (lf 16711999689))) (node (node (lf 1220629) (lf 3506491) (lf 1220629) (lf 1220629)) (node (lf 131403384938639) (lf 105565599039546) (lf 131403384938639) (lf 131403384938639)) (node (lf 14966989007) (lf 1112473780288176148) (lf 14966989007) (lf 14966989007)) (node (lf 17248952559) (lf 114358605185036) (lf 17248952559) (lf 17248952559))) (node (node (lf 50031738724379) (lf 3342703) (lf 50031738724379) (lf 50031738724379)) (node (lf 2023591) (lf 774711505353768988) (lf 2023591) (lf 2023591)) (node (lf 14967087323) (lf 990895280101228604) (lf 14967087323) (lf 14967087323)) (node (lf 1693423836756623416) (lf 140747018862606) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 8117414157133615890572) (lf 711652313336627224) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115557073053) (lf 810743601981456430) (lf 106115557073053) (lf 106115557073053)) (node (lf 9371954918371161129118) (lf 76974940848136) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023841393) (lf 8117414153830718210074) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 92919001325701) (lf 3424537) (lf 114361826410556) (lf 92919001325701)) (node (lf 15503532199) (lf 95668115193886) (lf 15503532199) (lf 15503532199)) (node (lf 98531217785703672605851654) (lf 1071955126732570632) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117024664285675688) (lf 7674485122781442850828) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 6641530511650192507012) (lf 3375433) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1369155863667154984) (lf 138551351017536) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1513271053890756680) (lf 806241100657721370) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 2023669) (lf 5903624714399380570126) (lf 2023669) (lf 2023669))) (node (node (lf 8043618171440365453450) (lf 3473785) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12416622745) (lf 7084360458003596869660) (lf 12416622745) (lf 12416622745)) (node (lf 68725987057693) (lf 1071965574978715718) (lf 68725987057693) (lf 68725987057693)) (node (lf 17114816731) (lf 8117288049742616723476) (lf 17114816731) (lf 17114816731))) (node (node (lf 88521357615247) (lf 837756401438113822) (lf 88521357615247) (lf 88521357615247)) (node (lf 4228341807) (lf 1026930677746794568) (lf 4228341807) (lf 4228341807)) (node (lf 12987084341976450596896) (lf 6493920521460625080328) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 70926620958785) (lf 130852219371546) (lf 70926620958785) (lf 70926620958785))))) (node (node (node (node (lf 1204363) (lf 141303419248833) (lf 108862389141536) (lf 1204363)) (node (lf 1318945) (lf 1135006070465912884) (lf 1318945) (lf 1318945)) (node (lf 70922862567473) (lf 9298059838636526469184) (lf 70922862567473) (lf 70922862567473)) (node (lf 15504007331) (lf 7305631303900850290696) (lf 15504007331) (lf 15504007331))) (node (node (lf 774704907278172292) (lf 3375401) (lf 9445723866517553774662) (lf 774704907278172292)) (node (lf 19998916654) (lf 12886310976) (lf 19998916654) (lf 19998916654)) (node (lf 13490512009) (lf 990890333708189708) (lf 13490512009) (lf 13490512009)) (node (lf 140203907735787) (lf 8117261023746805940236) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14429708439) (lf 3539291) (lf 14429708439) (lf 14429708439)) (node (lf 1532083) (lf 138553901154406) (lf 1532083) (lf 1532083)) (node (lf 14832804051) (lf 10737836064) (lf 14832804051) (lf 14832804051)) (node (lf 8389566565) (lf 7674566188674247294990) (lf 8389566565) (lf 8389566565))) (node (node (lf 51129237020685) (lf 131950724382787) (lf 51129237020685) (lf 51129237020685)) (node (lf 1126004372998078618) (lf 783720904437121064) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1135028616763703452) (lf 1112519963803762768) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 139104664395965) (lf 8117504222524730900500) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1220741) (lf 3547567) (lf 9445723845626832846880) (lf 1220741)) (node (lf 106113677910173) (lf 1117015862219309152) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557105825) (lf 98415686901772) (lf 106115557105825) (lf 106115557105825)) (node (lf 16040911015) (lf 8191201120230085984264) (lf 16040911015) (lf 16040911015))) (node (node (lf 1543675923) (lf 3326257) (lf 140752253354076) (lf 1543675923)) (node (lf 3154436111) (lf 136351119769646) (lf 3154436111) (lf 3154436111)) (node (lf 1695823) (lf 1112497969141694478) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 8781442889593360089100) (lf 1974385) (lf 1974385))) (node (node (lf 101715631349909) (lf 3539303) (lf 101715631349909) (lf 101715631349909)) (node (lf 1515699) (lf 810742501127651352) (lf 1515699) (lf 1515699)) (node (lf 1108007568553951382) (lf 999895880608145456) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1040503) (lf 8117459183229922230286) (lf 1040503) (lf 1040503))) (node (node (lf 103914654638221) (lf 14362435670) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115557187765) (lf 8264979106917989695528) (lf 106115557187765) (lf 106115557187765)) (node (lf 123710025195735) (lf 1071977664975962163) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304358887615) (lf 8117288053041151606810) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13355835527) (lf 3260687) (lf 122057602613296) (lf 13355835527)) (node (lf 6778429481) (lf 102264782405656) (lf 6778429481) (lf 6778429481)) (node (lf 15369674953) (lf 936847137911209992) (lf 15369674953) (lf 15369674953)) (node (lf 16175112393) (lf 8191345235418162102280) (lf 16175112393) (lf 16175112393))) (node (node (lf 83418980732527781374738436) (lf 3277117) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1071953480082833550) (lf 126456320278586) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16040714439) (lf 1112485874916261908) (lf 16040714439) (lf 16040714439)) (node (lf 141303419363505) (lf 9445669791436188024844) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 50031738707987) (lf 3482023) (lf 50031738707987) (lf 50031738707987)) (node (lf 4362543157) (lf 9150341751067296202780) (lf 4362543157) (lf 4362543157)) (node (lf 14967070931) (lf 1071960077420576828) (lf 14967070931) (lf 14967070931)) (node (lf 2056315) (lf 9445804900524521013262) (lf 2056315) (lf 2056315))) (node (node (lf 18144022421519) (lf 1134990677303123992) (lf 18144022421519) (lf 18144022421519)) (node (lf 139100905971885) (lf 864790096044884020) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332690051153) (lf 5460875831733246869512) (lf 53332690051153) (lf 53332690051153)) (node (lf 70927023808609) (lf 108861986488346) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 900812293645844612) (lf 3277083) (lf 140750105870396) (lf 900812293645844612)) (node (lf 8486285992611741450374) (lf 123155906297886) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023044231) (lf 1112467182681440268) (lf 127008023044231) (lf 127008023044231)) (node (lf 8389533797) (lf 8781289767206029213708) (lf 8389533797) (lf 8389533797))) (node (node (lf 7822230220957683957892) (lf 3162443) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132503030849705) (lf 131954818023496) (lf 132503030849705) (lf 132503030849705)) (node (lf 123159329751240) (lf 1112497969947000858) (lf 123159329751240) (lf 123159329751240)) (node (lf 2007219) (lf 81373390077966) (lf 2007219) (lf 2007219))) (node (node (lf 18143888236557) (lf 3219847) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711688377) (lf 8486367050803601473564) (lf 16711688377) (lf 16711688377)) (node (lf 12839492374438441861148) (lf 1153057307581481030) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9372081034554964132026) (lf 96766955749396) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 122606352326807) (lf 1144001176099864606) (lf 122606352326807) (lf 122606352326807)) (node (lf 8523341871) (lf 1144031964640034902) (lf 8523341871) (lf 8523341871)) (node (lf 141302345490641) (lf 81372987424776) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304359002361) (lf 9445723842328297963546) (lf 141304359002361) (lf 141304359002361)))))) (node (node (node (node (node (lf 155655) (lf 141304358969537) (lf 96767761055776) (lf 155655)) (node (lf 105014032031887) (lf 98967590363188) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114341567) (lf 1135039059036438640) (lf 17114341567) (lf 17114341567)) (node (lf 141302345474209) (lf 5903651732698609958920) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 1171595) (lf 3178785) (lf 114362497499206) (lf 1171595)) (node (lf 3288670217) (lf 11544100904) (lf 3288670217) (lf 3288670217)) (node (lf 1035945575865442438) (lf 1112485874379390988) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 200119438671972) (lf 7305577262904345001996) (lf 200119438671972) (lf 200119438671972))) (node (node (lf 5838675991) (lf 3178833) (lf 5838675991) (lf 5838675991)) (node (lf 864788446912544936) (lf 131955757547606) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6107619411) (lf 990890334647713818) (lf 6107619411) (lf 6107619411)) (node (lf 2056403) (lf 6493947546356924235790) (lf 2056403) (lf 2056403))) (node (node (lf 51129237069845) (lf 3539325) (lf 51129237069845) (lf 51129237069845)) (node (lf 4094124059) (lf 9372026939125384740892) (lf 4094124059) (lf 4094124059)) (node (lf 139103053766869) (lf 990906273405468723) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658067517) (lf 103364025614356) (lf 8658067517) (lf 8658067517)))) (node (node (node (lf 872488965) (lf 9482770504547611443392) (lf 114359947362336) (lf 872488965)) (node (lf 53328528793625) (lf 1008911878976176192) (lf 53328528793625) (lf 53328528793625)) (node (lf 96718788228421268288241696) (lf 9371954901322555981888) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 958565) (lf 8781370829800298774536) (lf 958565) (lf 958565))) (node (node (lf 1216014782356905990) (lf 3195179) (lf 122059750096976) (lf 1216014782356905990)) (node (lf 12617908397) (lf 16644407416) (lf 12617908397) (lf 12617908397)) (node (lf 647235) (lf 1153019920293822476) (lf 647235) (lf 647235)) (node (lf 140203773485287) (lf 7674566187574735667212) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 13745439023113) (lf 3342685) (lf 13745439023113) (lf 13745439023113)) (node (lf 93091568025198314593337364) (lf 138555109113976) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134705007206549) (lf 1153019921635999776) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712114405) (lf 7305703364793423233038) (lf 16712114405) (lf 16712114405))) (node (node (lf 103914654638235) (lf 11275427880) (lf 103914654638235) (lf 103914654638235)) (node (lf 33539064504349) (lf 1008900885806055464) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825498701911) (lf 16577691740) (lf 69825498701911) (lf 69825498701911)) (node (lf 1153060609204125884) (lf 122055723565076) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 4764803079) (lf 3260681) (lf 103365904662576) (lf 4764803079)) (node (lf 106113677893785) (lf 1135039055815114819) (lf 106113677893785) (lf 106113677893785)) (node (lf 141300197695649) (lf 806222407751811080) (lf 141300197695649) (lf 141300197695649)) (node (lf 16175128805) (lf 8781541966586139164680) (lf 16175128805) (lf 16175128805))) (node (node (lf 82814444134824463330082835) (lf 3424567) (lf 9445732885811436437596) (lf 82814444134824463330082835)) (node (lf 61027123585039) (lf 109963242962996) (lf 61027123585039) (lf 61027123585039)) (node (lf 6375989319) (lf 9530433550) (lf 6375989319) (lf 6375989319)) (node (lf 70926084202545) (lf 8781496932788888633356) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 828750302635278484) (lf 3309933) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1564851) (lf 1144008873553674264) (lf 1564851) (lf 1564851)) (node (lf 6376104027) (lf 891816092325429308) (lf 6376104027) (lf 6376104027)) (node (lf 2023655) (lf 8117504219226196017166) (lf 2023655) (lf 2023655))) (node (node (lf 121508719730837) (lf 16107266160) (lf 121508719730837) (lf 121508719730837)) (node (lf 139100906021045) (lf 9298023796645367906344) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202833862863) (lf 1153057309192093790) (lf 140202833862863) (lf 140202833862863)) (node (lf 9445881521099734106334) (lf 7674638252865355120666) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 40134926082057) (lf 3178773) (lf 8781650074967428808752) (lf 40134926082057)) (node (lf 3154452519) (lf 138548666662936) (lf 3154452519) (lf 3154452519)) (node (lf 15302557828) (lf 16577003528) (lf 15302557828) (lf 15302557828)) (node (lf 16712081609) (lf 9445804897225986129928) (lf 16712081609) (lf 16712081609))) (node (node (lf 117108525670547) (lf 3440961) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737416622121) (lf 109964048269376) (lf 35737416622121) (lf 35737416622121)) (node (lf 1712209) (lf 12013699092) (lf 1712209) (lf 1712209)) (node (lf 141303419117745) (lf 8191345237617185357836) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10404369013426501148690) (lf 3506547) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 4362543129) (lf 963864888726962204) (lf 4362543129) (lf 4362543129)) (node (lf 9224371956933029675162) (lf 13288529990) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8523833403) (lf 8117261028144852451348) (lf 8523833403) (lf 8523833403))) (node (node (lf 34636696870927) (lf 864776899690758172) (lf 34636696870927) (lf 34636696870927)) (node (lf 9298023808194401632412) (lf 1080966176693944378) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 70925010329633) (lf 7305550239107557474312) (lf 70925010329633) (lf 70925010329633)) (node (lf 70926889590897) (lf 114359544709146) (lf 70926889590897) (lf 70926889590897))))) (node (node (node (node (lf 1106053) (lf 141304224751809) (lf 7305757417884556427296) (lf 1106053)) (node (lf 122608365592719) (lf 117659288035414) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819226783) (lf 9298023799943902789678) (lf 12819226783) (lf 12819226783)) (node (lf 1153045214564941984) (lf 7674539163777948139528) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 17985282052) (lf 3326241) (lf 9445669823322025230406) (lf 17985282052)) (node (lf 11879653543) (lf 123156577386536) (lf 11879653543) (lf 11879653543)) (node (lf 180324806475784) (lf 1112497969007476748) (lf 180324806475784) (lf 180324806475784)) (node (lf 69826572574799) (lf 8781316788803793485836) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10268893331) (lf 3293521) (lf 10268893331) (lf 10268893331)) (node (lf 1080969475564880040) (lf 136354475212896) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14698586323) (lf 1153019921233346586) (lf 14698586323) (lf 14698586323)) (node (lf 1728691) (lf 84671925010446) (lf 1728691) (lf 1728691))) (node (node (lf 18143888187405) (lf 3441023) (lf 18143888187405) (lf 18143888187405)) (node (lf 94905178124558541550665754) (lf 9297915704756752678942) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890928797) (lf 999913472794427443) (lf 123709890928797) (lf 123709890928797)) (node (lf 114852675792889672658288700) (lf 7674737328758622568468) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 106501) (lf 3227907) (lf 9445669802431304302624) (lf 106501)) (node (lf 53330676293657) (lf 1135012668542779456) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691421873) (lf 9372026958916594040896) (lf 106115691421873) (lf 106115691421873)) (node (lf 61029808136231) (lf 96766150443016) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 96217938911367) (lf 3326251) (lf 8781641085360360095824) (lf 96217938911367)) (node (lf 103365905588364) (lf 102266258800686) (lf 103365905588364) (lf 103365905588364)) (node (lf 1794255) (lf 806232303759261710) (lf 1794255) (lf 1794255)) (node (lf 140203773255855) (lf 8781370831999322030092) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 31338296188937) (lf 3342687) (lf 31338296188937) (lf 31338296188937)) (node (lf 1098981675520925874) (lf 6641530511643681980440) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 52232641470535) (lf 1112503468981616688) (lf 52232641470535) (lf 52232641470535)) (node (lf 16980549845) (lf 8191147080333092323342) (lf 16980549845) (lf 16980549845))) (node (node (lf 121506572230805) (lf 12080734260) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723839311925) (lf 6862999535715749363752) (lf 68723839311925) (lf 68723839311925)) (node (lf 52232909938719) (lf 15973376110) (lf 52232909938719) (lf 52232909938719)) (node (lf 115457138711704186634747966) (lf 8781641052375011262484) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 4764917767) (lf 3244301) (lf 8117459201921619902512) (lf 4764917767)) (node (lf 864779649745649816) (lf 1144052853146370172) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 9445602264933595545760) (lf 806232303356608520) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16712081639) (lf 8191291192222633558024) (lf 16712081639) (lf 16712081639))) (node (node (lf 10403111059) (lf 3359035) (lf 10403111059) (lf 10403111059)) (node (lf 105015240155279) (lf 136351522422836) (lf 105015240155279) (lf 105015240155279)) (node (lf 6375989263) (lf 1071955127135223822) (lf 6375989263) (lf 6375989263)) (node (lf 7583965233) (lf 8191246158425383026700) (lf 7583965233) (lf 7583965233))) (node (node (lf 1269787) (lf 3244399) (lf 1269787) (lf 1269787)) (node (lf 1564823) (lf 8855301930079440338968) (lf 1564823) (lf 1564823)) (node (lf 6376087579) (lf 12617441340) (lf 6376087579) (lf 6376087579)) (node (lf 13872528070710259515448) (lf 120955809267726) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 8117414157133615939732) (lf 17046790270) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115557138605) (lf 9298275998224501112872) (lf 106115557138605) (lf 106115557138605)) (node (lf 9371954918371161194702) (lf 6936606350433440595976) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9408965512754617893054) (lf 8781442897289941483546) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 9740205152083657170950) (lf 3293461) (lf 8191246184813662093372) (lf 9740205152083657170950)) (node (lf 11342766243) (lf 105563585773596) (lf 11342766243) (lf 11342766243)) (node (lf 56630687948871) (lf 999897532694511624) (lf 56630687948871) (lf 56630687948871)) (node (lf 1080990369708572840) (lf 6493893502061884063756) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 117110136316053) (lf 3211591) (lf 117110136316053) (lf 117110136316053)) (node (lf 11216124835161333678120) (lf 126456722931776) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1513262256791076936) (lf 1071955127537877012) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1007699) (lf 9445732841830971326476) (lf 1007699) (lf 1007699))) (node (node (lf 6862900449933387776138) (lf 3408249) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120639513) (lf 1135001674567352348) (lf 8120639513) (lf 8120639513)) (node (lf 68725718605853) (lf 990900777659367494) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599003) (lf 7305631310497920057364) (lf 16980599003) (lf 16980599003))) (node (node (lf 86441664369572614550765582) (lf 1116978478823964700) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4362592303) (lf 1116998272247857216) (lf 4362592303) (lf 4362592303)) (node (lf 70925010214945) (lf 8781289765007005958152) (lf 70925010214945) (lf 70925010214945)) (node (lf 70926889394241) (lf 9445669799132769419290) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 1138823) (lf 141303956250849) (lf 8781496943784004911136) (lf 1138823)) (node (lf 8191210140627843104910) (lf 138550008963196) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738356260913) (lf 8855301945472603127860) (lf 35738356260913) (lf 35738356260913)) (node (lf 6913040483) (lf 8781343808202534502408) (lf 6913040483) (lf 6913040483))) (node (node (lf 85771370446980) (lf 3260709) (lf 140750776959046) (lf 85771370446980)) (node (lf 11879653513) (lf 11678351406) (lf 11879653513) (lf 11879653513)) (node (lf 13490512009) (lf 12013633548) (lf 13490512009) (lf 13490512009)) (node (lf 13503584177088541343790) (lf 7305604284502109274124) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 10671546515) (lf 3424599) (lf 10671546515) (lf 10671546515)) (node (lf 483379) (lf 136354743648356) (lf 483379) (lf 483379)) (node (lf 981902380739747986) (lf 936847139521822752) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 8121131109) (lf 6493974567954688507918) (lf 8121131109) (lf 8121131109))) (node (node (lf 51129505521677) (lf 3211649) (lf 51129505521677) (lf 51129505521677)) (node (lf 855787295844221082) (lf 1008900885134966814) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1008927827197329564) (lf 1071971067906097203) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 141304224719069) (lf 8781541973183208931348) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1122437) (lf 3318163) (lf 140748226822176) (lf 1122437)) (node (lf 10625756967207516225560) (lf 1135023663659057236) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 141300197744801) (lf 9372026976508780085344) (lf 141300197744801) (lf 141300197744801)) (node (lf 16040911075) (lf 7305757404690416893960) (lf 16040911075) (lf 16040911075))) (node (node (lf 927837191354310794) (lf 3211569) (lf 9445804936808404729936) (lf 927837191354310794)) (node (lf 3288719375) (lf 123156980039726) (lf 3288719375) (lf 3288719375)) (node (lf 1794187) (lf 846775145766289422) (lf 1794187) (lf 1794187)) (node (lf 9372026984762365821102) (lf 96766418878476) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 84122774184073) (lf 3408231) (lf 84122774184073) (lf 84122774184073)) (node (lf 516153) (lf 8486213926217247342616) (lf 516153) (lf 516153)) (node (lf 122609976631495) (lf 16577331248) (lf 122609976631495) (lf 122609976631495)) (node (lf 16443416757) (lf 8781496933888400261134) (lf 16443416757) (lf 16443416757))) (node (node (lf 88521223348365) (lf 12885450816) (lf 88521223348365) (lf 88521223348365)) (node (lf 11658900736126696767516) (lf 9297969753449839362088) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 105785658228184424664186958) (lf 17181335680) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304358985967) (lf 7305631313796454940698) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 13355786375) (lf 3162383) (lf 8191291214212866113584) (lf 13355786375)) (node (lf 1008911880453079192) (lf 11543969816) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 581699) (lf 891811141637423112) (lf 581699) (lf 581699)) (node (lf 16711999657) (lf 122054918258696) (lf 16711999657) (lf 16711999657))) (node (node (lf 29138736029715) (lf 3522875) (lf 29138736029715) (lf 29138736029715)) (node (lf 131404458745999) (lf 109963645616186) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040730831) (lf 806232304161914900) (lf 16040730831) (lf 16040730831)) (node (lf 16175194321) (lf 8117504218126684389388) (lf 16175194321) (lf 16175194321))) (node (node (lf 32437673615379) (lf 3375473) (lf 32437673615379) (lf 32437673615379)) (node (lf 2023575) (lf 6641584557038233780252) (lf 2023575) (lf 2023575)) (node (lf 14832853203) (lf 1112510066856788028) (lf 14832853203) (lf 14832853203)) (node (lf 17249018101) (lf 8781641049076476379150) (lf 17249018101) (lf 17249018101))) (node (node (lf 1302559) (lf 94568201674776) (lf 1302559) (lf 1302559)) (node (lf 139101174472877) (lf 963865989312331822) (lf 139101174472877) (lf 139101174472877)) (node (lf 9371954918370892693662) (lf 8117197971152999383048) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023841377) (lf 8191201130125690634266) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 110512261243017) (lf 3490073) (lf 120958896275516) (lf 110512261243017)) (node (lf 11745419427) (lf 98966650126366) (lf 11745419427) (lf 11745419427)) (node (lf 98531217821732469624815622) (lf 1153019920025387016) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943843) (lf 78074720927756) (lf 16040943843) (lf 16040943843))) (node (node (lf 7822122132367603810436) (lf 3424585) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 97318524526761) (lf 139650862661696) (lf 97318524526761) (lf 97318524526761)) (node (lf 123709085573321) (lf 846775146571595802) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056437) (lf 6936642382528994508814) (lf 2056437) (lf 2056437))) (node (node (lf 8043618172539877081226) (lf 3506553) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711622837) (lf 8264952078723155656732) (lf 16711622837) (lf 16711622837)) (node (lf 68725718556701) (lf 1112519963132674118) (lf 68725718556701) (lf 68725718556701)) (node (lf 17114816699) (lf 8191075026037589147668) (lf 17114816699) (lf 17114816699))) (node (node (lf 105014166282395) (lf 864777999202385950) (lf 105014166282395) (lf 105014166282395)) (node (lf 4228341791) (lf 1080973873275338824) (lf 4228341791) (lf 4228341791)) (node (lf 123710025212113) (lf 6936642379230459625480) (lf 123710025212113) (lf 123710025212113)) (node (lf 70926084087873) (lf 140747824168986) (lf 70926084087873) (lf 70926084087873))))) (node (node (node (node (lf 1335435) (lf 9482770506747171700960) (lf 8117459193125526880288) (lf 1335435)) (node (lf 18144022470681) (lf 1080966174479351866) (lf 18144022470681) (lf 18144022470681)) (node (lf 70922862567457) (lf 9298122889031309770816) (lf 70922862567457) (lf 70922862567457)) (node (lf 15772442787) (lf 7674566185375712411656) (lf 15772442787) (lf 15772442787))) (node (node (lf 1171471) (lf 3408169) (lf 8781650087062056714310) (lf 1171471)) (node (lf 2441262) (lf 13423181896) (lf 2441262) (lf 2441262)) (node (lf 1712329) (lf 999897532962947084) (lf 1712329) (lf 1712329)) (node (lf 132507192090799) (lf 8191048000041778364428) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14429642887) (lf 3178845) (lf 14429642887) (lf 14429642887)) (node (lf 1466531) (lf 139653412798566) (lf 1466531) (lf 1466531)) (node (lf 121510330785941) (lf 12013797408) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389566517) (lf 87970459942926) (lf 8389566517) (lf 8389566517))) (node (node (lf 51131384569877) (lf 10201686040) (lf 51131384569877) (lf 51131384569877)) (node (lf 1548349) (lf 810742502201393192) (lf 1548349) (lf 1548349)) (node (lf 1135030266232471708) (lf 1153035865829670992) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1153060609606975708) (lf 8191291198819703324692) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1105927) (lf 3383707) (lf 8781650066171335786528) (lf 1105927)) (node (lf 123705863954589) (lf 1135030260728823904) (lf 123705863954589) (lf 123705863954589)) (node (lf 141300197728433) (lf 98418102820912) (lf 141300197728433) (lf 141300197728433)) (node (lf 15503777959) (lf 7674737322161552801800) (lf 15503777959) (lf 15503777959))) (node (node (lf 1812111379) (lf 3391797) (lf 130856782774366) (lf 1812111379)) (node (lf 7449468967) (lf 138550143057966) (lf 7449468967) (lf 7449468967)) (node (lf 5436465223) (lf 936847138313863182) (lf 5436465223) (lf 5436465223)) (node (lf 8657969263) (lf 7305757406889440149516) (lf 8657969263) (lf 8657969263))) (node (node (lf 101715094446217) (lf 3178861) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564857) (lf 900814493675225112) (lf 1564857) (lf 1564857)) (node (lf 1108003719927611542) (lf 999897535378866224) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 974951) (lf 8191246159524894654478) (lf 974951) (lf 974951))) (node (node (lf 121506840682637) (lf 15033524320) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115557187757) (lf 9150422822457658785832) (lf 106115557187757) (lf 106115557187757)) (node (lf 140202833862875) (lf 1071977669606621276) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304358756543) (lf 8191075029336124031002) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 13355901063) (lf 3293455) (lf 130853695766576) (lf 13355901063)) (node (lf 160532187643908) (lf 105563317338136) (lf 160532187643908) (lf 160532187643908)) (node (lf 15302557896) (lf 936823497270362120) (lf 15302557896) (lf 15302557896)) (node (lf 16175112361) (lf 8781641045777941495816) (lf 16175112361) (lf 16175112361))) (node (node (lf 83418980840616371656237074) (lf 3309885) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1071961176731410574) (lf 131953878499386) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 13893165199) (lf 846775146168942612) (lf 13893165199) (lf 13893165199)) (node (lf 132507191877809) (lf 120955675049996) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10404224882845128286226) (lf 3359091) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3825639465) (lf 9297915703657241051164) (lf 3825639465) (lf 3825639465)) (node (lf 16846151899) (lf 936857586157355078) (lf 16846151899) (lf 16846151899)) (node (lf 8523849851) (lf 6936669407425293664276) (lf 8523849851) (lf 8523849851))) (node (node (lf 52229017165847) (lf 711654512359882780) (lf 52229017165847) (lf 52229017165847)) (node (lf 139100905906333) (lf 900818893063913524) (lf 139100905906333) (lf 139100905906333)) (node (lf 70925010329693) (lf 5682236760618164142088) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023808577) (lf 8117459189826991996954) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 7379454317793297612932) (lf 3293467) (lf 8191345264005464424508) (lf 7379454317793297612932)) (node (lf 1384489) (lf 131951999451166) (lf 1384489) (lf 1384489)) (node (lf 1035945575865450695) (lf 806225706555179020) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 200119438671972) (lf 9445372553860781031436) (lf 200119438671972) (lf 200119438671972))) (node (node (lf 7822230220957885309060) (lf 3195211) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 132504104607919) (lf 138551887888456) (lf 132504104607919) (lf 132504104607919)) (node (lf 131955422773448) (lf 936847139119169562) (lf 131955422773448) (lf 131955422773448)) (node (lf 2056439) (lf 8117234003248553295886) (lf 2056439) (lf 2056439))) (node (node (lf 33537319477275) (lf 3375485) (lf 33537319477275) (lf 33537319477275)) (node (lf 12416524441) (lf 8855301932278463594524) (lf 12416524441) (lf 12416524441)) (node (lf 12839492372788973043740) (lf 13959299123) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2072701) (lf 8117360107336654782484) (lf 2072701) (lf 2072701))) (node (node (lf 105014166282383) (lf 864783491928686632) (lf 105014166282383) (lf 105014166282383)) (node (lf 8523341855) (lf 1026943871886327904) (lf 8523341855) (lf 8523341855)) (node (lf 123710025113761) (lf 8117233999950018412552) (lf 123710025113761) (lf 123710025113761)) (node (lf 141304359002353) (lf 8781650062872800903194) (lf 141304359002353) (lf 141304359002353)))))))
set_option maxRecDepth 524288 in
private def p43459 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x472e10e82271346270c202844b07aa26a28e3c37b235203b40a351bb8c9e1dfc4dec4b71342166c4de51a9803e004400b84b3022a44f27e5c64f137e1dfc25b8595137615c482d49a78c9e08744df89b50fde46ac8d4822f045a270c4cf89a10222269c0a3464f8c9e271e04480871e5607647e4464f8c9e268a4dec089010a26f474981971f950e3e18b838e8c9f193c10e84b9011212cc04391972376273c4da8405103a08444e3835305b226ac35b869120bd46ee10e864f0cd226d24e1c089010e26361a1833f042119a604480872375193e10e866920c21f643279197139d193e32789a28cd31f443278669043a022404280871346465c10985a1139e1cf43af898d07e61ec44cf898904560d9c4c589a111c607441cf8424931b273c3af873d0112087404382130b4202140888211067e0fac20581471366269c3d88317074a26844c6898311a20e3c4dec17d03023ae24d3c089010e044410883eb042616844e791bd0e7a1d7c3d888e30e47262c4c4464f8cd2105410e8089010a075c1f8864f0fa2469c11081d1039a0e7c06a80eb01da26bc4dd835d0e460c9c8bf84248c9f19a483087ed0fb21fac79789a7002e12cc4e389cf139613e42e189b9090226f4826864f08da27124d3c21d0c2919a68e391cb0bf241848d387ed0fb21fac4e389cf13961d141c0875b0cd2196c39589a7138609744d751cba38e47264d18f2f8112021c8e48fcd03b23cba8e4c089010e076c0f18f06a38f08740448087232e084c2fc90610fb2273a8e2d1871459470e2a781e902c1114e1a78452a38302fc0b051bf811a000c0b051bd8112021c08880eb042226bc20584051366432c4da51bb880a114c1a18210a37305848dbd0e9109546d608e91b38a1a14fa8d8c011003a09641e980f4a35f103c16c8353042146b6478896b10b546ae10e8089003e004400b84b3010e46a410985cd0826084489e89bf045e267a8d4c9a3045226fa8d3c9a3044a267a460c9731181233e4c588cea287450c50d51a58b2208864d082211345468e04483c722d145de4da89cb0fbe273a8a1ca0b0fbe285245fc8bf064d28e620886b49457450c51c8a430fea28aa8a1d17722861fc451351438fe61fd451c4a419482450a8d0c7310665463e0f69145867645144414a41a31e29028cfc7e7142546562069194864f0c54193519d8e8a1dac3e34221844226d28cdc31b07a60dc43988330a333262c4b64a45948a1fac3f38a2a948b29143f98a2e92bb27343f589b49147257445151978112021c2e48212a32b022418e87770739290651887f51481464e473919192e625c219ac31b0669463e3ee87df144d45d6044831d22e946363b587a0a3170c6c1b88330a3130f4c1ee8a0b0fea284245fc8bf12dd461e8c38a3f0fd6289a8c3c7e90fea28ba8c2ca110fd2285a10bc4130421084e109834f042d460e1199181909a257e4be888891d3104c4af483d907a23a243ac97310e945d6200839692bf0224043811d22e924ee4ae893a907f20fc4af86f2a2ff239445fc983117d45f63bb87ca918720fc461833aa2f7239c450c973114143ee099833b21f621ca4adc95d12b545e639a8332a2ef28b43fb8a3c90ef04841ac483b907621da8bac5cd043545ce18d832e86670c6c1994a4d949629343ec8a2ca2e31fbc52549159316245216fc76b0f910b7616e834d05bd45be0878148a2db04540a4516b92a221b23d3c55b02e10cb618d832c8f471e9c37b87a296b72d6c5d883a7177545a618e87710735459e3a481150a1a14f28b2c31d072d458e39787a4a2c30fbc8afc42b08ab0cec87d88e2829b1bdc383852a828b05341a1814488a3115419f8450a2bb309c61b87f31871456e0dd85250b2d45660658170a2af06fc8aac03b012d454e0db914ea2a303b48a7c0850072025a8a6c14b04060d628a5c445086a0d628a4c039038a025a8a3c03b08c522c6164833b116245164b988c68133021401d8098a287293451e87e5145945061bc837f04ad44fe08a814aa27b044408785d1096e008a89dc087016944e62ff85d6a26f04742e684130a7a1c1c3e55135805e023c1789133909a25f445b4275810e02cc05a807d00f60474207837f04e944c60428098a25f25ec452512d82563eaa895c1a10f1a44a604891278afa4496428912392a2248a890c1d9223f013426580a6a23b1cb43884837906e22b288dc13b01e92266496889885c7135c26c82e2a233439414f511792fa229a88ac2bb0151444e05490e5a1ca229a888c4d909fd443e2b084baa21b13543074831805e20c2885c4d70dae13fa884c78d0d09441e023806ca20b0ae414f51038e4a1d6a00ac01b002a440614b807c912b260c4b0483184c62254418884f011d23b64bd88eca1ff224c4be8842a1fb1b0c34050fb9316230a87cc63b090543de0958232a1eb22944bd884aa1e7013405450f189ae13fa86cc4130ed64362877c84b21db25ec42b50eb82720d62874c97b10f1439e43d90e592fa2162871c2c5053d43864a3892d10a5437e42790dd92d6225286dc4d9016914162828532a1b31d142e488010f95435e27086b884eb1d1c13a8358a1ab139405c407786fe045429f90cf0292136c02b80770905434e1bd8247028d434613d8644a19f045429e50cd852a0a3c1ac50cb86ba0e8421250c98c2e18c23a6c73b0e99) (q (ReplayFast.packedGroup 6 0x2fc0bc8f6f0b2e489e28f853ea443106c91d520d898642526bbc4c51aee3cea6fcc4a9244135de2618df9098212f40438d7720de41cc8388d49241a1a0c914894520da25444919227201e18049245227898241bc25485eb0afa05e40c081931fa2484c7c24d77810e130c6fc84c1097a489c90e8d771c8a391c62c8e490c021eec924c5d50ba615740598d7b80b214fa6bbd227010e130c26084bd1af635dc84f8683243224fc4a08ecf12f625f445288b7016e0ac417982a107460e1c36a8fe1034a29ca6bdc4c3098237e49248087097a428c6bd87a30d06250405b8b2312fa0ac435086a5116e2c7459582f305e209a431a83f30f6624e44b9898e9aef130c9138087097a180492580b3016e016c02c82b11aee1eec2ea92518ba6493e2ae924d8e9214fa6bbc4a91aee35d421b868304ae095449f89411286048c0bc81b7034a25ec4be896b1f2e3f8c43c88b710d602fc01480db05e60e840b2524b898612f491f87bb0baa12d42b084bd0d06486449f8e9712f62294922d2392489492625e9233247e490c91492191d9d490e90c8ed2a47f48647685233810e482c00780b2a44f13142618df9098212f425492330116485c91f9227245e1a0c9218e42a48f0bcc15892458daa1ada910c5eb2441490e2f5819924832514891857ca47f407420d923d8d0625044be88b724770a1c17a5239856248de1c382a0a46b15542ea5233810e12f4916841b240a48c64be88b7242148be7228e471c9248a62aa87bb245148b626084c3097a4094810902323e61eec80f922b8aaa48a62fc85d4a44f3c6c75292171c3937e62628df91e7548962628f3aa4471cbc3d05217810a485a910c1990af937e66fc80850d0625044be88b7097a02dc15882f3083a41aa6fcc683128e24b442984c51bf239cc79891df012247740c4802d02f23cf47858ef92437022490f4df98d06251c4968853097a021c90d921d1ba238dc8ef809123ba062401681791c8638346fc921f81961e9a90ec087242d486e7659219804e477a90bc051016548560ca8090a427032c2b08170a4230bcc15880b6a41f164457a520da0e61eec838520b810e48260df8096a40f1a74374520592821a0a901c027011d48063a487450bb147fe2ed859aa3fb1d243a285cea3f70e1c80b51f98db21ad28fbc1c104b147d6013806ca3e7477475251f1840208247db51ef82fa46bc05f91b890fb254443e51458dba1ada0f7c16302ca04248a281eea3db02448f5c84b23d325ec43c91e7870e058a8f2c7bb0ba91e6601b807e8f271e4c3cc8710a3c7015c24b8482a3c309ec16d51bf927e251c4bd892d10f2214c8df51dfa3a2023a8eec78d0342476e34191d9a1c202428ebc68323ab175c4924437886e111c1ac51d386420c7c01151d1a1c21a0a8e7d0b90bd640ca8e6c14100f5472e2609092a39318ec24a8482a38f24b445d51c5840217428dec299027e01fa8ddc03d0a4a11828d7c02d031e02328d5c07d00f60dfc0a351a983f607fc1ac51a584d243228ccc5eb09e9461e016809321c21a022ebc92d128d174e2eb84af0ba51a8e25884b50ba11a76351869d097545f608c853ca2e31d14206917c8f971d143e54a4f879629363b887a0865f0c741e2832e94970c6c0758375066129160448397863a0e5a521c6db0a0128c60e081b90a5528be5268a43145e1f4c5184a438fbe1fac5274a2d948a28b452587ed1485440e15e91609f97215c4bd88409e5f1b842804a3da38a461c8b88a3c93f70d0c19f821a92bb25744e549f993ee27ec3f589f8948317ec2cd4905920a12b24fec08f138f13bc4e1c85511c224421cbc40b072d1d6e3a1875a937b28240a889f2908b023c427806d0cd325ac422464f83d2268a1ecc37900f1085e32789cd0cd2085c10e83d913861142334c9c7042e08744de8669138727f410b821d1006270c8e449bd937a27f632789cd138e085c10e88150cd319a44d149c3896e12cc2ea8fcb0b9d085e3278217139926568cc898887d72164110c97d1281085e10b821d0442270c4fe8a41043a022404384b7042612cc2e7811d0422102c1f585a1138626fc4da89cf136608b4117873d0ece26844cf87b1028e265441e91bc94831f445138a4093fb193c4e68221043a27f44e18217097212cc797906110221adc8dd89aa9e5f1f448bb8a278e86440a4fec089010e46ba110c217044226d4830864f096e12cc4fe8f2f0bb2273c3ef8749234e272c8e789cc93fb27f44fd87df13f21d0c8e791a68443085c25b84b3238e26d48d387d10c9e087404480852392268c11089cd0bf20fc40e681d1079a203406a80ed01d60e7c4d989cb137626bc1b487192196269e8bf8326842f4694327821d134e465c10b89cd1002289a10bc21d134e465c3278217100217f479789faa34b269c10e9197234e26d210bc21d042e465c8e54a27843a469430a42178f52087451391cd20c217b42f3821d0112021c114822d083e1fd482e905b208e46a48d58147038e085c4ef51ab8702270c4fc4a27a356289a8e7c381220547368e689c713ed47360448087022219a410884131461472e4e389a2a377021c8dd51c78baa47228ddcf2b058a417a7e5c089010e101408e8210934f46ac4da464f8c9e26fc4d391bb1f96472c4cf4fcba39246ec4d3864f043a471c7e551c9843a022404382132391) (ReplayFast.packedGroup 6 0x48c404b81b70d0612a44a0894512fa254445b892305e6107491f85db0c1215f484e523f928225f445b82f3082a12f427e850104ae048c91f5281a14249963048f2ea47f12244a0897d1086390403580290dc23e62918c4bd2466485c25492311c7e42243418415127e250c4a2897b12d6254443c886b124615f42ed825504ae06dc0d281231f1e3f6c05f802902ca0e8406d50698b6a08dc91f8ebf20d248648ef8e37004a00b402892971f09495609d807aa47f16d411b923f02f24a3492a926503ea4a04266928f252a3a5c90c91df033638340128f6100a24a5e09d84a100f54a5625e818d03123b34949c60525231b5c280528f9da206247f152819d9e06247f052658b6a08dc91f925502f24a3404382e5097a481494080b712fa181415888b724ca095292ac4bd1d9249540c4921d03ea3f6a946c087097a0804902921d12fa22dc92a85ff016e09541589265882a0bca92acec9243238fa91fc5b5247e075c0fa8683128e49544968e9710a6024291fd23f0b6a08dc93a82e5097a499490e9281083a494c30284cd0a0248e436d9243a4863922945c2ab15494a1e76891dd21354a0625e921d24a6133491c82ab154a2aa436d87a2a4a73b3c90c8e44a47f16d411b9275010e12f410085ff240a02dc4be82b1116e0bcc20e85010d06251c496885301221b847695239a47e391a839c77707313f4609e83590e1e14fa2dac087046e0b947e89253247241bc80790690d0625044a2897d12a222244cb892324e21334838928120e610842f387fb0b6a08d2940c4bd09521b6c28085db0c0615f48365239a4a6021c172923924e305e492ec2a7013548e611b92531fa248e420d927103ae421c92e9281010e12f444488b7046208d417985db0562140486d800f00a2025c94384cd0bce178494481b3213a1b6c84d52899fc61b6c7f252879c8a3f8409581ab1f29497693881d724b949c69389238a50b0bcc45b928192fa481291cc23724a63f44172901b0d06408449f8941128a13344bd897d12a2408c43c88a5116e248c91c81d725023edc9418451204a10745378af503661e8a941c4bd09521b6c28085db0c0615f480f52818952479a91cc087097a12a405980b7001e0ac491c809705e63edc0d9841d203e40942be86db0bb61402929c4bd24a63afc90c86831c6e24fc028897b2276229493fc2b1053d494e11b925324fa0654765527da0363a948f9819b2432407c7b78e1d24f712848dd5253a3b21a0c20d84bd128225f445b82f305ea0ac4929927980a244ea93ad1db1d91499604384bd240a25f445b82f305ea0ac405c80510d06494e4a3892d10a602441438dd09fa3021c25e926524a605e493a900f229e025c7c2800f02f602cc1048fd0a4eb494c0bc926524ea08248a7927923e206447b0527982fe06147b75277a03605fc7ed5275a4a605e49328087097a49b6059800f012d494e9298087097a1a0c49f897b114a49b47e882090ac202cc05b8019056205dc1c282a0a4db494c341894112fa22dc49f897b114a21e4932823720d2403c04382e5097a12a4936907308a2108457a82f30f460ac48a480b71f0a075c8e0526d897a17f428086db220a41c2929d26d041e08249298fdd08360b948b2838715aa2b7c571881308a149ce28c857ea4a749b40eb84a90d06494c8f8526da4da49c620d9231897a48c4341526f870e0eda918c08724622502936c087046e12f480d8683128202dc4be82b1116e0bcc20e902524d71b842fe8500a4cb021c932817924ce403c75f817d031e065c7e88f8520da49a6104921ea4cf021c933820924ae3edc0c48ea4a4cf05e49338ea524ae06442b091591d0d499e0bc8195034206240cd901f1f6e487c7b75265a3b63b2a912c95111b9476634191d91d4948364708854846f08dc9124df9824601aa6bbc189012108de6bb81d7098212a411b820103ea41bc3418fe1127e25ec43c8df9241a3b3a6fcc08709520e1c0b1818d030a42648a48f94846f021c6bb81d7098237e4837900f041208343418fd1127e25044a2897b12fa254443c8889124608dc71b92671d7e00cc9328179012d499e254817d237d08de341894512a2248c4a0897d121222dc444893f12f621e46a484c320e2130483784bd24323afc932818102f641b47c2926320e617bc2108236a4cb35242619071098241bc25e84a902c202fc7c2926520da498c83985ef084208d2931c7bb24c5499625485eb0af9498e2aa81c50bf2165c91385ce9bf337e48e552498daa1edc35b4df99aee075c10492491bf2407420d926302fe3f9434185ef128225f444488b7121208de11b82f500ce13d2931c41b24ba3f9434185ef128a08d4446c951111949869298682a4bf24b445d923aa49335dc0eb82092492106c92f817f24b9497e04384bd1c1a1a0c0288941016a25f415888b705e5497692a8682a4b70ac491c82f324b322944bd88b4a4af06540bf8e96a4ab12a4929d1e9127d49266bb84bd0d0638748f8893f00a225ec4529239227548360c491be9bf335dc104920d249237e40bf81991fbd37e66fc8682a49725f44904df9883625144a888dd12460edc6fc83871fbd49266bb81d709521a0c8f8901f127e06348f4520d9aee483434187bb097a15542fc85cf127e25044bd897d116e48840b3c8790e92155410681d7095247c41c3816702c6))) (q (ReplayFast.packedGroup 6 0x472a447c051006601f2445c91110db238444748478986131411b877f097a15544238cbd1e821e1c8ff48478986059c11b877f108e075c104820d0f0e155404284bd111646cc8128d791afa3f9420d817f10da3e640e2859d0a4e147c724c8b9097521b694a887912f622d444382f5046209fc091812b10da39228d9c5550bf21eec2ca90a38b9e42763a491b2917319e433b87109117155485190231fc617e420d817f0b3607147cb929510f225ec45a888705ea08c413f81230256391c436c051006601e2423c2370efe059c3c38555010a0b9425e884724521144812841b10da05e40bf81911fca45647cc486d810a12f443681b302e22dfc00c84bb0d3e02e2436c085097a3f9492d80b6908f12f426184c1242e48bc2aa80852146408c2fc841b0b3616540bc81c5036614647cb8fe3025602fc01480dd10d621b44b589511172222c42382f304720ac427480b9007e01aa0b3c237097a059c91392b3098a130c26091f3253e4a1c3c3909d254e08043dd92b5243a12d42b092a9004e023c429892d115a477425e92451fbd4ad61008de6a5671e3484451f3846e059c91384bd095213148f9841b032a4854429884b109a24b44bd897d117621e444482f305624a7c8e592b103ae08246fc85eb23ce3f7a958c087016d4a7e3c68f3ca44f1e3476651f3a3e6407a6fcc41b0469059e11b8167244e472c764908b099e37e479c522da46e0e1c455887d02c537e63c3908f0c0e1dfc25e929f0ab63f6c0c48d7710a6212c426892d12f625f44a388bb115a21e44218681245a188c6fc81d7252a3e3c0dd92ab8a4a167a6fcc0870c0e357c6b0921d017238fc007803f00b60164013846708c610dc2c484891bf2094a94fc77f0952166c2ca8179037606a428c929ea44f1dfc25485550bf6166c2ca8179037606a428c92271d924a7e7c792ab1fb5489e2aa84bd098a130c9138e731e823c2c77c878701223d0c4258de712f6075c94f522789861e1c91352ab812200b405f884b109e25ec4b5887910d64aaa913c4bd040248742aa85a10952489c9178091004e212c427897b12d621e443592b324523e649588fe4a56712a47cb8fe3256302fc955c16507520382933c43706b21d64414522d85620bcc1d282a0a44f3b4c6f38ed082cf4aac84384c50986155411b877f097a1e1c0b38cbd1e8247fe7a185f91d4b48a43dd8595236a173a0b3c4c524ce130c2aa82370efe12f404381671d4a106c90a8853109a24b44be88bb11120bcc15880b703ae082411a85db23fe47c62ca852503953a962aa8c8f1da63b442fc92290f76166c2ca8209041a173c91381ca82cf130c2aa84bd245a3a94812902323e235dc2fc87bb1096173c4bd8166a4cf499c78d81951ce54abe9148451255b0aac54e52aba396421a929d205211a133484552058986130484f518d8d4a42861558bec846f08dc8354857817e036a333c555245246342ea45b58c0a13f211bc5b51e76133c8498857046e12f42ff850110ae199c11b85b51e76428426890950db61e8c55482e5054d428604282e51d0f06fc92e4237846e421a6f3c60123c9199e42b85b5046e12f47438de7240a134426792532556199a3e2c7c50ba9199e17282ab214226a45528aa9153a1f443d1860509fa2a8c3338aa70fba2aac3b5869d080e15543e552ab90ae08dc2da8e871bce481426784bd083a4282953d1dd2131427676991dd2139494e25e92872487181491cc4a109f9428617282ab13522a9455492390db642843d182b70aaa4a5c54b523985ca0b7415b8a96a40b39cc8ef91dd005a3cf493d8ef89bcf16d4902897d116e4a9c11b85b510ae3a1c6f384cf24a617fc2689239097a10745219242a54f4a9c17952a99ba2477472152a7856e379a5f3c2ab22ca2f9a952c6db25471eec35b52a18db649f61558b6aa4eb20942ea88270ede495e39287a49bcf39cc90c8de69d0f3b2493a8f3923ba06240cd84cf21123f6c7c7908b0ab617ec8ad4857a4fa215a526c7710731215e92b8179149a02142da823720363c6c341893f128225ec4be8857114a22dc7438e1d250700cc04b5257a4ae49f62da927d056e3cea93ec41b05e6229e45b897d114e0a7a92bc5b5046e406c78d868309a225044a2902312fa254445b89232506409420e9020a3b3048c0344e879d0e408615b82f29d0f0104267902109a2408c20e90250f7617f42679021097a0adc91b80a51f6e075c2b085d4949b16d411b84bd23b205e493e81910332495c0ca8e871d9a02247648e730196156c26884cf02ea3b4476785f70a02165c2cd86db0a4e29328ecc5b523b2106c902897d116e0bcc3418947125a214c04882b71ce54a7e43c9294a53b069404b529ba46e48fc341529997820e845db52978d3e12ea946c37b08954a261c39237076e22944bd88d8a503177c2be527186f211328dfc4a9237d48fe897893e8b6b16d4835506991021a0c47089488b6b41a404382e524e216d434152318c12290a2dac5b520d208dc91881d7040207d491f9153128225f445b9281010e1f4420e82f30562436c007920b012e1e8c11e8af4a50324fc4bd8879097a4a04266928d252a4a249478fe4a52b12a48e0528da51a3e64947c6090a014a367cb86db1f314a0625e9280a47f12a49308fdaa46308dc83485b5010e12f490b9233016602dc007803f0562) (q (ReplayFast.packedGroup 6 0x12f495882ab05ae30a420d899703a215848f2918c985306540cc8ed6932f2d945a98b690896089c1bd8b2c8ff742bc8ee8eda8b0f40a48ee8ea6813b161c934861302ce132c25f809d1e8911be1c38f0c813b059c2c38ea524d24b342ed84bf08de05fc04e82091fcd02760c8817f02f2106c2aa808502ce12fc25e920116f21e1c341894112fa265c3fd87a90bb2027496e87a716fb0344067853e813b02141728039054e02725bccfa3243e3fba34dcfed243e3e82237c1670b0e3a9493482e508a24b3420d8555010a132425f84bd2596481c2e28c2916fe2de425d846f0d362df2614c085097e12f42c890ab0f0e30b460f84bb08de1a6c6145207883615541728451010a48049428b7f0976481c34f86790bb202e402c853f0df614343d0859ca50b106c94290aaa59b12fc81346a78aaa02141c283871f720824353526982ce161c26384bf0bf2429a752c5db099612fc1728ea50bf211449348e751e3a3d340ca841b14de4a163c3920ea4d312fc26485db1d4a17e4934841b0aaa0b9425e92cd03ae082494287870d0625044a3897d125a222442992151bf205fc74c52cd810e114495892cd02f206540bf81911d32487c74452cd810e4b2c155929717d94b2e85b86e90f0e2dfc2c88c2c9d4b132c26384bf097a3b647a4902b032a106c9698853109a24b44be88bb11120bcc11a8cc18562075c958458782ce132c26384bf05ca3a9422892cd010a161c7a48f1d1e9a155420d87870d0625144a888dd198205e40bf81910b36165c7868efb0e5e032c3d0877102e9330626384bf09963d242aa84c91e9632fc6608085097a0edc1c2838725b63c32353c1b302e5161e966808505ca114426384bf097a1a9c85a902b0f0e1074341893f128225144bd897d12a221e445b88dd25be075c2c3817902fe06449658feb1f3e156c01c80cb0b2e02740ba872f149d161e26384c9097e42cc25e84a9076e0eec19192e10ab63fac94a81611f3e02ec01c81c501fa161c5c052e1870a36546c88085070e3fac96dc1b3170205d42cb84bb01a21cbc45c52d1876e058c87488d8a4231aac25d46a78aaa4b3404282e508a212fc25e86a7083636843418941128a25f44a88889116e237490881d704124b448a492dca5a312fc96852d9899212fc7f692951f414b4620d808505ca12f457886e925b607145c0859709761cbc33c87a09b43021426484bf097a1dfc3c38da1216e1fe66cf92ba8d4f155496682e508a2132425f84bd205e40b43c3841d0d0625044a2897d12a222dc4cb88dd0d4e08247dc84bf24de05e40c285970a4a3dc2353c555010a17543d487f90e9615542ea82f504fe12ec34e86a7185a19b43968666a59b132c25f92d1259a39d478e8f4d0f0e474490a52d1898e12fc85a878723a24b4a966c4bf0aaa49a48c6c41b097e46340eb8209250a1e1c3418945128e254449688dd10a6485474c817f24dd4a1676e91eb1fdd463620d82e5099212fc25e92b10baa0ac48c6878725094636228918d216d49a6043902f1d4e1e1c3418947125a214c04881790312066c7dc92691ee1498e25191baa3d705fc25491eb24293a960b384c90996131c25f84bd1d4a1a0c49f894512f6254443c88dd25a202149668cc1197e3d247a58f1d0aaa1eec914841b0b9e075c08e92631df6064494a83b71e1a0e140d981750b3603443cb8e48a59b4b6496652df883648460429210a5b31a0c4a2895111ba25044be88b7111224fc4bd8879099212fc25e855525ae4b643dd92290b9e075c104820d0e92498c96dd2dd083612f417982b124f24b6a96ec17f03223d8a96dc3b704620e1c7b1812b1c1d4b6620d84bd05e60bd41589279050e394296bc4c9097e12f468d902d2452075c104820d1f72498c7b8818525294b467528683128e24b44298167099612fc96992d11cea485478e52d3898e12fc76c921520554b460b38ea50d06251c496885325a224fc4bd8879097e12f4254922903ae082496992151d3205fc8f352d58952485474c817f252a05841dd82311d1202ec191812301f14b4e7538fb9031246fa968c4c9097e40b490a8edaa59f131c85352cb82f205fc2cd855b1fd53a963bf81670992132c26384bf097a4b2c6608f491e96155475252cb82ce1dfc26484bf25964b3626384bf214d4b2e25e8847215146ce3dd91b2a59304448d54ae795e213e457352c78af64b169258908a58725044be8908a367209440f837d0896083c16b85d5096a1ada434c2b105e5211e914820d2365059e0b3906a80e325f4434406f80e2000403742378246095a0b3c23702ce211a95ec34f08954aee95d8594a4b7148c28e88b882cf059c11b878724b6180c84b525b846e059c92d8787097a4af428086db212d4b0625e8a42a57f21444468238a57b42542669092a577148c95cc51d1c914ade3dd85cf236b1d248da52b3926623de4b988f6a5531b5c27d52a78b9e1d2494fc11d0a7d4a1e4b5886aa4bf02fc0b2525b897a059c2fb9245893e13f248bc973122d48be13882da9af7021c90085d1016614346bd52278122497c42950258f7e40928ffc01902ee47ce18e8398a04b1434043853f06a6016416d80b89fcb1b8427d416782ce421a743c0851d0d32f60959295046221e44bd888682cf08dc0b388478f1a42420b3c167010a0b947438846948315545204847908e) (ReplayFast.packedGroup 6 0x34047f783590c021eec36a8759104d21ae1d282a715351fe64b989388d37021c25e80b3001e4a7405b82b1246642bc7f684178f1a4a6a0f7c09d02ce131c25f81ef03ae08040fa8feb1db2062425491ec83df059c04e869b010e131c25f84bd243a07bc0bc87f9082e374c0c4819b1c1e487c6fd47f9883242b40d08ed8883305e420c8ed7031a067c74c92131d1110660bc8189033606844b84417882e05e404384191db206240cd8feb243e3e7a20cc087097a48a420c878724791eb647088bc8b330954128837b089910660bc8edd0312066c5bc4417897a487420e84171ba6393c72981a12452393220bc3b1083a12f420c841724323b5c76e818d256a158474c4419a4323b6220bc4bd2452486476e41ef897a027490e8167097e1a6c26381ef1ba6393c20b84bd243a48a472982838f0e476a0f7c1ef02ce12fc04e84c7050610648568ed90f1a486220cc167013a07bc141869b247a12fc25e87870f1a3b5c8588091256a214c2b0892d126622b41514283897e1a6c04384c7097a0a0c76c8d911b2a4864048877f0f0e214c85a892d0c0e22ec17982b10172016c02c86d5086e20943de926685071a6c25e85fb0aaa48a4900923d097e021c25e877f0f0e1fe20f7c4bd013a48740b384bf0d36021c0f782831ba6105e8ee8e4c8507059c04e80870d3612fc25e921d03de131c3d68167013a021c34d84bd243a07bc20e8415082e02740b384bf097a486476e86010f764ad42af82830f4a1c9436a8826882f1dfc3c684bf216218043dd82838daa20920f7c41d098e12fc25e81ef1c9e48a472941ef882e106420e8415098e12fc4b08ed9216a4864013860701221dfc1d2884b109a213c4bd897d12d621e4421886b03de3fac0d4855b0b321e9c12985190176032c09180dd1f3d07be25f84c71b26363c023821d099612a40f78165050602fc0348b891f3d258620e84bf097a17ec2aa922924023b746cf92190efe4aea34dc0870992131c25f8edb216608048ee90af12c205e40c4819b0d35258625f84c91db612f426390b3040248747288027011e214c496884f12d621ac426897d1086212c4bd8879117648648ee90af010e258491d4b8b8a1a1c424b0c4c7099212fc85985fb008e365c6cd821d099612a420a8419074a105c1d7896103de059414180bf00d23e845c4c1230376094a4b0cfed03521e9c129869b0176048c06d45878daa258204ec167013a161a5c3d2410d0525863ac88208b0f12fc83a43b992c21bca04ec1670996131c25f84bd095202742c383b9215a3d24815878d0332106c3418941128a25f44a88889116e237449183bb0afe0c8c28c8b8703ae2e2c5c48b931f3d2e2e26384bf09962e2c7a44b878836485c91d8e4e90d30e1c237c4a925a10ee62c3809d02ce132c25f84a90772106c43481d7170e3d1c3c681990d0625044a2897d12a2222446e892307760edc2bf83230a3211bc5c48efb172703641184b89807206ac06580fc88df132c25f846e970f21a425f8209170e05fc0cc8fe8970f21a410481d7097e2e1c5c48683128225144be8951116e23745c5c41b097e12f417982f5056249e4143926f1c1d2e2620d82e5097a12a43bf87870f1a42c47f4893302c621e44bd88870daa46cc2ed8234970f106c26484bf095242bc7f6878d0d0624fc4a0894512f625f44a888791112237449192d902c20eec2bf803901760c8c28c80fb132f048c11848698836021426484cb097e12f4254899710d23d1c7a5878d0d0625144a888dd12460edc2be85db0bda3d343dd85d50ac211ba4cbc17902fe06440cc89719fd2484c7ce48698836021426484bf12e215844cb87fb0d0625044a2897d12a222dc46e83b7070a05dc00c886921a9265e20d84bd215e1e343418941128a25f44a888b711ba0bcc1db82b1070a02e400c817692e312f420d84c9097e12a44b8841b215e3fb43c68683128a254446e926e92e31fec3418941128a25f44a888b711ba248c1db89330afa17b44c985db12e1264e1c38fee92e3106c3dd85d5096a491a499c3871fd11fee3c685f5897e42921dcc09d02ce132c25f84a920523c743c68683127e25044a2897b12fa254443c884311ba248c1dc81d704123ee40c691e68773059c25f84cb1e3a02748148587010a12f42fa83b9076e0e141c38fb90ac205dc3a8c019016517d60bc818d033e3ee49098f708773059c25f84c9205a107481787bb082e106468c809d2052161c26384bd095215fc2be85190bb617542b0855f077217d4499893112e6262c4b889890f662e2c5c3880b0f4a2e243898750877312fc7dc8417083212f42658f1d242e387c0238d151a32131c25481cf00720e1c1dc81ef02ca0c8c14180bb0006476407d4587813a059c26384bf0b0e1eb685691dd1db1161e04e8167099612fc2c38e7523ba3d1a2c3c167097e02742c38c29083612a43d681d7041207443fd878d0d0624fc4a08945128e25ec4be8951125a21e444488dd1246214c93992d48ff73b5c8f58fe88f5b059c25f84c9013a132c2c387fb010e30a420d84c705ca12f495882d70556265c3d684510f462fc43c3878d21611eb63e887bb03e22d9440e8b6a83e307440ea814f0ac2032c90085d902ee0c741cc87070eba14fc080834308962e4c5f983ff0e7a1eb40f88993110b24d4442499785ca12fc26485870ff6)))) (q (q (ReplayFast.packedGroup 6 0x199c95b87a10dfe1c1c3e0841689f31f0485142df8aaa05e42de819502fe064416f8ccf1cfa3c4c781808501961e9c0ba820b14990b7e2aa808709f20b7c8a482091ed113e60438ea109f23a3a2dec5551e46021c2de8eaf05be45241048f79030a3f022dec08702f206240cd8fc11ef213e610491588507059c61482831726176c26589511e9d11de3168476882f4a7c2e7428398520274141841702ce0b9425e886b08a21e8c45284f9041e08242e285bd083623743c3878d0d352546254878d170d1a6e8b28d288b7b12f4435869a89f312f443587a305ca114404280b705ae1a6c20d84f90f0e307227cc4bd185a4a5c27c85bd12a1307620d84bd10d6248c27c869f097615842de91651a521e344a8cc1d08d6307a491c41b15e11a6e2ed84a90d361a0c4a28951124615f481848a5897a0b9404e8417050630a469388a510d61e8c2288209041e106c25e886b22ca364c6cac78715e9364e20d8d291b1f1e3457a4d2988363ff41c38ad49a4f14040428d26914b027420b8283097a30a443587a3114a107425e82e510d6114434d8af49a4f02dc4cb80b30d4a157402c924d0ba5229625e850110d60214254903d0f1a1a0c49f897b10f2229469381d70412479c7e14d27897a02dc4cb82b10ac248dc7e14c29813a17dc5c9c417013a2e2625e929097030a9c8984997816e1a942ea48bb8bda15f2435c5fd1485211e94b80b68507105c04e816709960b94141841b117621ac4cb884702ce027420b8283117621ac4cb841b05ca12f42fe86db170212d42b092a503a2103c5bf82110686112a5c0c7bb2142173c202844b0e92047429f837d0df61c1c3d2881e932f075c20d82e50412074495084510f462e043c3878d1dd647ac7fe486b8836132c17284bd10d6265c2fe8846932f290c423c4510f46211c4a0c7870f1a3d62435c41b05ca12f443585fd08a21e8c20d82e5108e1e1c3c690bc90d72504228886b0ac20744537486b90d6175245dc09d0506106c20b82e51176114436b90a0917717dc960486b810e22ea293c50d0a4e14fc1a58e488507105c04e816709960b94141899710d6075c10481d1254211443d1869b17021a0c20e8fc3237e3ac24cbce6d23ba3c82435c2e5097a487443585fd128121ae4358e2323ba37324a0c7bb0db617542b081d124f921ae17284510f461a6c90c8eb1083a211e1558bf08d371e1c3c6903c8507105c04e8167099612f42fb82830d3639b44238de123b617dc3c38f250db6129427d48479cda12f490c87870a021b6c792469b83ae17dc2aa84bd010e0824423869b0d0614044358051252e02d2435cdcd237e381a34dc5f70aaa1a6a423c4a9108e1a0c90c893f23d23a42423c0870aaa12f43bf8787108e34a443542838bee155426584bd2452175490089411cda0a0c7924941897a48744a08dcd050638a24a0c08705ca114443592191d62107445dc2ab0d3a2fb2435c4bd0efe1e1c69392ba8d371dfc8f8859a882f02740b384170d36132c264886b1ea6265c0eb8209117523766168c1f09f211ac60e48bb9176106c04284a90d0625044a2897d12a2222445b88dd124608c449c83b70776048c158832321b600640078097039e0e1c07d92731ff5265e0eb84a91e4640ec104878d1f821a0c49f897b10f247ec0b14971864603ea435c1d712e2265c104886a932f106c25481d117121e34341893f128225144a3897b12fa25444968879111223744918853077615fc04883230a323a8494a81611d1e02ec4cb80f897133ba48f58ffa92e3075c7918eaf207608243c68fc112c346fc341469b82ce13242658f5302ce132404e841703ae1a6c1048085229225844b884bd0bee13f42508e5896f321e406e897b10cd25c620d8ff5197a3ea24b0c4c920691a6e26484cb1ea6075c10484c9206a3b8c8f58ff4882f059c26484cb082e1a6c7a98085099212f405b82b111761a0c4a0897d116e40d449cc41b05e522ee3c690ba8d37105c0b384c909961a6c435ce7d23ba3d5a34dc41702ce132434d91db1dc51a6e25e921d09921e3481d8ee90d36397a20bc09d02ce132426584bd082e3d4c16fc0850aaa48042fb85d50a0202dc6bd84110b2a1ffc16f4417897a02742fb81670992132c20b8e7d0122214c49689470d061e1c7978f5c8d37106c9134417897a48740b384c9082e1a0c4a0897d116e476c75792211bb5105e25e809d0aaa48042fb85d50ba2059c26482e50efe1e1c2ca8417204a3bc220bc4bd013a17dc2aa85d10efe16543c3921d240217540b384c905ca105c8128e66882f12f404e85f70aaa17443bf85950f0e17540b384c90122214c49688bb082e488482144178aaa48041729024813b059c25f809d20e907be10088ac813b059c26584bf1e8a02740b384c7097e0b940f7869b082e08040fa8feb1d0e0634856469b813a07bc0b384c7097e0b94254841703ae08040fa8feb1d0e42b43c69260882f02740f7808702ce131c25f84bd246602cc05b800f05624a7434d90ad082e3faa34dc167097e02740f784c90d3621ac0b384bf010e07bc04e84bd016e0ac491982f3116e25f44a08683117b1e1c3c688ad216121ae04381ef013a12f4059800f253a02dc16b8167097e016402d886a915b021c05980590c021eec92892b490d7459415882e510d61a0c20e8415127e25ec452923719fe) (q (ReplayFast.packedGroup 6 0x2dc16b81f088d7021c0b386bd05ca12f42aa85f9171222943dd92292366173c104879708d613e425d446b9712229425e922905ca059c35e85f9236608243dd846b0b42132410789890d4e459415387b28d4f0bac20d86a725ae0a8454dc83710fd26268b282e505562f9c3d9c7d114da2aac54e8a9b0b261cf41fc87b3101e2a844c48aa713161c644b6874c97cf106c54d83871f7122962358b8911492e4e19280e0919b0cec47588cc88d72e242fc81670d7a0b9425e8283245246cc0eb82090efe49dc2354b898d9e059a5c3c82524ae209a5bec6cd2161257e11a895f0af92db64348fb892432db425f85f516f921ee4be887a8beb12fc04384a90bea15f44928921125a25f446f8889076e08e41c28e4b02563e6c1c38fe70ac206ac0b94b7d810e12f42548d1b205215f4492892d11be0edc1c283871f7215840bb8b7d0bb12db625f841b204d2d4e254902922523a9a573c78d20511ed63da818d03323ee23dad02902fe3fa220cc5a1010e4ac42ea841905ae15842af82ab22ca07443d28b6316e22d4c38987250e7a0ffc3b387b516da263c8c8874c92bf257c49049978cea19cc30c864488ef129c4a488f308ed229626490a888ef1a1431186750cda122423b48478eae20a234dc6cd1fde264c23746678d9a42da2c2c6cd1db9149e366902e89f31d240bc85970a1a149c45c92dd1a2d11ae80d8fdb083621a21ccc6cd0d9e423a16fc1670506132425f90a885071b0c367908c82cf0a0c0b384cb1e660a0c04e81670992131c17284bd010e0b7c0bc84f91ab2420c3338ec508d6161483f818b033a3f5c7c581f5019602dc0b8816f05ae0e622c2c179097a181491885010b0a3e2c0c18fd703ea156c4234585897a1814172869b1c7a487409d81ff04b249c42c2469ba4321dfc955446b898e35646ad8179010e0b9480a818f02fa065c7c58fd720fe032c2ad87a702ea081c10285bd0c061504842845108422b9c2358aea89f30b7c0bc8283013a059c26482e5097a229433381790ea21a6c27c89968ea3021c2b082090ea113e62aa85f70b2e21ac2cd85010e5e211c3d0820d09f11a6e0bc8ec7202e1a6c0be85550bee165c7ec82091af5265e4cb8ea31d2a06047614997932e05f40cb8fd4932f404c0c58fb48d373b1c8408197202d0b7e141816705be1a6a4a8c843109b25f4426469b898e41e216fc087050602740b384bd05be25442ff82010a0202dc05989970d4a016434d49619aa6355c1ac4951813a059c141895105be1b5c25e82df10d612f428084ff0bb6258424482e508a22e2457349618952404c4b08b869713108483e4961a0321e1480949518506059c16f84bd013a17dc94842df899241ea141c16705060b7c26384cb1ea116660449212882f15542cb4283850602740b384c9098e0b9425e841702f222944b089510cce166425e81f525262e222ccc179010e02dc05982d7003216643028b8902de05c418e83998aca0e624a8c179010e25447769153012e3ecc0078185016607d47ff4961897a48c44b047518ea205c25c4cb891dce063474f4b89831206847fc496182f2021c4a891551dd925460bc80870312066c0d08fff1f66431446ec1f5243d229604385ff0402487405b80b304a20954201805b00b20dec2cc8501101244e43a48fd122d9105e04e828302ce0b7c26384c9217e237417284bd114a199c0d29231082e2e22491c7750f95105e04384bd0bb608fc4a880b7218e3fe41588416914b131c26490bf11ba021c17284bd1246014490e80b503ae07fc0fa82ab17261e8c5f386a512c21e1c452823f16dd25868638eef20021e344b04be785562f9c5b58c07047a0e945f64b93897a48c24a3c78d0d05248e26384c9217e23744918e57098e3b8490c91dd0f0e431a491c6db05ca4a2a46ec4bd25252296172841d0f0e2fc46068c01089a1f741be8c088d371574926913885bf027414184bd0bfe4912141c2df0506059c26382e50d3605e445281950332199c77348a582f240e40d086671d591a6e04e8167098e132414182df114a176c34d48a5a0660b9445284510f46106c6c7841b1b2a431a452c4bd0a021b6c85f469b92a242e22c2c051006a01e216fc167098e0a0c2c2817905ca199c16f81951dc116f6526859a85bf059c14182de8b0b0a0c04e81670996131c34d8f51098e1324172860308a242fc4528667038a06cc2c88585098e16f436b8922908f021c42345bd810e12f482085bd083a1e1c0eb884718592296263860321821e1c3418947125a214c0488ee08d37059c26384c9013a0a0c5c490be8b7b3ddc7df9041252a1e1c8344417883a1e1c94442df898e40ca141c09d02ce132426582e5097a0a0c0bc82df0bee105c2de8667810a49722dec1790b7a1a6c0448561041248040b8817300320c8406880cf21aa14fc16b85d90f820e6216fc17905ca0b7c20b86670d3622940c88199229e3bfa452c69b02f23c840cf914f1de91a6e34d8195033239e234dcf21034239b2333c179010e199c92e85bd8b7a06540bf81991d39199e2b08209010e05c40b985d50f8a0c8483945bd8b7a06840c68e908b7b3aac0c48fbc882f05e420b85bd0cce3c8c0cc8f568ccf0214104926c8b7b16f40bf81991ff516f681d818d1f81105e20b903b03423aba20bc19503323ba216fc1790aaa166c2cb872f05be) (ReplayFast.packedGroup 6 0x35ee27292b09ab701040544d5789be017405c4d29819603da693c08f000202a268dc5d5197b1ddc20691f2985b0aec5be4c2983d2470c60fc007014d307615d869697db17ec2aa84e10ba90a4e02e88fe851b0a341498358949b137c02e80b28b7b0c742de498b8222453213ac05104e9260e089913c930305ec65e497d837246c203bc50d00ed257e016895e8a7f12fc29f446b897e11aa4bdc7d10eb525ce26b923090d71384435496b8cf249224b4c0352379259e2708de692cb139495a47c589c21f124b1c73f2349252e39f90c88c671cfc31946358e7e18d2318c73f0c6114ce3a085328a0b1d0428247558e761d523a7c73b0e9d1d4e39d87528a6b1d0429a47b18e7a1ec23d7c73d0f5d11e622b847888e3115c238447588ae11d2239c45708e524d61f690ca91bb068c46e492d863a29320f7c92903dd1d462718750925312fc90248ff89ba4722475c4e12451235e47588d6916723ac45948e192e623fa432c97310c920e64708838915f2384457489b91c2226a440c8e1110121864708860919325f4464482d92fa20b2449c97d1125232e49a88ca91f324d447c43b993060ee2419c983106524764c1898091a3260c46840c79316031a46fc92d11bd04364b5810c905f25ac41748f192d623c2462c97b118920ae4bd882a923725ec4a5490392f624a2379c9690de524064b386f291ff258c37948fd92ca1bca2a9c91d0aa5232e48d8552895b240425648c991fe12b2463c9030959231647e84ac8677232c19d487191920cea432c8c70675218e462833a821b21c408640c790c6031a419c865018d0036419800c905b20b400648399072003241ac835001920be417800c905720ac0064be78112021c1094b89834a025a5bec4cb21e52db601b846296a714548be47a781121e9a573c745226d05ce044817282df02240b74175811205d20bbc08902ed02c604380b09557021c86a40b9810e02e23e3c7450f8d0e7618e839c87370c741cd47cf8e8a1f3a3e4c7450f9105c604481708137021404d4095810a02523e6c7450f99034e19080d286630c6c1984aa78e8e4342322c7470c89096e18f825a8167021c0594aa1810e436a04bc085012d2a763a490ce8a771d2429d45438e92150a29ec7490a7915063a48540816b139405a4a6f89b248724c4c0852291257e0c180bf2372024a0b3c55902cd254e0f9835891bb021c46e4933810e07d43d382550032033c2198443016224861658358917b24b44a948ad8c5218ac38848a58f561a5a44ac4e30aaa17ec8e2487989ca0b4c35a486988861f5242ac84310b201ac053812303ae09423eac0530fa9212621982d1061d1fee316866e8fab01541ac47b3810a4822353c12304a11a6e27085550bf61742333c085037e4a0a29fc0270a7d161647088488a7f11dc2354527810a455a23bc90908df2134046446b891613c2041c29701030204007808288331cb43d043998f1a15f2175c04723e902de05b8b8920e90b7e19d86f3112a231205ac08700b60b5405a42838e5a1e920f8c20506b1059e2ab8710816f059c05b86cf259e059c367908683df494c26384c9216502de0b384bd03e208040f78399097e132433382830f4622f404380b705ae02cc00782e515520aac94e916515c61b344c9428382ce12f40f8820103de0e6425f8087016e132433385550bf648442ea41ef897a021c0f882010166016402d80b702ce07bc16f88ad0c02059c35e84bd050613246cc8d9d086e49d4300843704ae1efc3dc835924ce45041c087a50df21cb4868866c85bf180425e8087040202cc02c805b007e487435e8555245248cc91585d124020a0c3df852d099239446cc8edb004e0d6421b808f2282095c42a838124ce23843bf847683df07c40b384bd097e07bc14141f1810e059c25e81f1073212fc29382df02f206540bf819103321d442c28f6322922df216fc16703e20e6425f84c90cce149c20d82e508a20bac16f84190a4e106c1728451097a11ac104875103664aba235c41b0aaa12f4537920f0baa075c34d42df897e1324333852708360b9422882df08331e8c57a42df8a4e106c25e82df03ae082434d42eb82ce07c41cc84bf0992199c29382e508a2021c25e878d16fa15541758419041202dc05985d924020b5c02c853f0e0e47fa20cc4bd097e1324333878d16fa155420d808715ee12ec3ea86791b3e264c1cd8ad485d712fc3c68b7d0aaa1324333852708360b9422884bd05be17246d092ac85bf15540439211016d07c625e846b171207c40bc87510f6907c60b38b8908d612a40f881d704120b7c2ed82eb083611bc4af841888df106c254846f070e058c43c897b110e08d2237c78d1fd10bae57382ea85bf059c5c482df097a1af40f881d704120b948d9877f05d6106c23745f5a3aa1a12237c8691fcd10667f4893308dd0bae2548b6d1f720bac91641f183e212f40b386bd05be1eec5c4846b05ca10642ed84bd242e1a9c20d90870ff617d2353c4bd242e406c57389208833021c059800f003202dc16b87bb236617542b0855f012e2e1c8b181cf08960dec1b880fa83e311ac17282ab03e208240e88a6c83e312f416f87bb0d1211ac3e882e50832106c0f84419897a0b7c3dd82e505562e24344846b0fa22b9c5548b530bb6106227cc29906b107c62d0809f010e0aac53681d10412))) (q (ReplayFast.packedGroup 6 0x13ba9cac86112214e4e48390ed1b354e4605f854d1071187605f861ca71f0764053538d8bd613ba9c5c68104c64e2644d8948a70f161448848339066218a9c2c7bb0ba525c605d8970a707011c9c0c027240941162629044a6ff23c4485537da58a16029bdc4e30ba14de61108680a6ef175c48784f0a6eb009c9b9c68121c2023a9b8c9c3011d4dbe2a688c8a08b12fc26084c3201e41c48228f3120de4db61008d8ea6d700b40475369a1da22d230cc61b0c32008c242848309b62d4a9b3c5f90b354d9615b9363a25e0a7a9b0c63f06b14d7e26d8482a6bb43b488f535b803201fa9acc56104314d5e4308904a6ab147429e4599841216629a9c73522e54d4615c8fbca69f01ac9a6c48908c14d2e09180faa1ff43fc13153498c46451a9a3c3f511614d1613f830aa6871324464420d841a02ca9a0c681267f175c463533d84ee096a99dc22111114ce690b840f24f14cde2dc852d09014cd626e8e48a6670aec055533182ea4a5c0b8427589be015c2418275090144562689114a65f06cc04b532d8f0a17b42c0532b86c61d3a994c2c516f92286450828aa64f0d4c16d53258b36165c397876d0e214c8e05f92ea8eef1ddc20687c8a22710541874b0b881605d2582c2c52226438a57dcafb160a11b4585532189c6082490b531f861e0e04354867288ab1154212531d8a1a14aa98dc14d0cf54c660f185e125a54bd604282090ac202cc95884bb00320b3c97a8176a62f44f4956931590c2249a989c2c521c643945be531180824ada987c02900824a14421884110f643b495b52c9a59201ea850c1d91b35187622b804d03b220b4850427984f2187412d530d892e46ea985c0350a4a394c07b80fd0e6a04fc8b944f9852213e2984c84d235d4c1e2a79305899a2312490c0b3124244ea981c2d505ae0d62980c20d041e0d62490c40f12414bfe28a924ca27b178489e52fd856244ea97dc1af25f3032c0ba52f7897605d497ac77923e54bce2aa8594a5e302ec07e832304c94bbe0ed854f23dd1bce1c788d70de54bb619f8214a5d7076c2a78160a40b063c9029284a5d3016402d835883e3081c0f8529d81963a3c0ba820725394b9e65e85d88a0b233448c85330a0a15242bd52e58a9a07648628160a5c704fc3ea489d9186227414552e19172410a96fc6b70c8e1aea96ec2a321ea024296dc5d90ba24b663dd8614a5af439405552d583ae029a969d2ad25a308cc967c88d10b94b3628c80fc9a5306bc69452cb80c20d62956c4cf25594b060a28a50a56f076495ad295014d4abe05f80dca55b078c05352ab828a2982952c04d099607640be92a1814e43bc046529f817605da821c08920854a76496859ca53716740ba9297881624b2948c12b14a14a2e24b803d0a4a03dc07e811106ea052a944c04100d54a16095806aa50716743119084a1f3137487c527d8bbe15e293bc033012d49d61c5838d05bd035e12f80d7105d49ce046916b10a149c631f8484a4df1cac914526d83d2257a929d25316f949a626781e90155499e07a873701ed498610084e32439497627280b52352487292bc37322e5381e2728e06a4a72164426808ea49303d407b92478e6e45ca922c735066949060fc8170a47b02fc0c191c2a46f11d4158862d0d6948ce9019231a41a241207fc0ff04bd48b67d98fcb00d147c626791f0a4530ddc3ad5227819a145a8ffc28723fe0baa910c475235a2df207fc32301f303fc00980f8a43f0a1c8fad20312a247d2909c1f5017148462b18710a41f363c16980b503fe07ec8d490cd08860c3a904c2871089481e204892ca383060c8e051fba3f60232902c951011947fe4a89202a3f7213c334806aa3e307a405351eda1da45b28f5c4e5242d47a68778b7ca1ab00dc86a51e78d2a25348f2d117220947661468078a39300bc04991c5a1ea44128dfd16d237b21644268090a37320ac8d851b3801e118a8d8c84b012546964148827231b1dac3e7517d881a1ddc3e7516d856e2df28acc4d1058a356a438c93b10e1455e87a829ea2ab02cc02c8358a29b143429e4fb389a23eca8a4c87d095945062a68164a27b151c2bd50eb828243aa89cd20d011944de28c80dca253122424150f3807203f286dc51101a5435624b90d180ae01ea7d0c6d512ce1eec7d050cf8f76173a865c0bf030e0582864d0ed014d431643e885d014d42de35e90a384fe0c3a850c859014d42163bf8684a1074464056507f8f0a1b3434350738c7611fa834c0d704bd410e270910ea04b188c231501980ae008a800c4b512cd3ff635e86809ff31e1436686829faf188c1314fd590b202a27e8c2b7053d20e641c89049f83095c09180dc9f7b0a7c45789049f6b00ec04b4fb3808244527d0c4b50d613e7e15683109f1723fc24a800f08c93d760d18e8e9e2722b42314ef1852e0c3a777c42711a22392775c84b012111e629684789dcf151c4824ec789be017415880b89d8b15340b14eb18a421c42757c4490dba0c3a756c19d005a024a752c03d08cd3a860d18d289d3f15844b34e9d82720a32748d0e90a9a3a440b04e95a1d215340b28e9180162312747c0cb02e121a621988689d0f009c0464e53807a14942334e0785a644ea6fdd0cd061d379e24a91ba9b9b137431d86b49b43153c4af4d9b8082029a6cbc2d32561365626e84809b2718dc3104d8f85a6) (q (ReplayFast.packedGroup 6 0x17c96553c183664f02a3ecc29109551ee104817687130e2416f475392f21d4aa3cc55509b6173aa3bc189185151d601d8466a8e70104262939ba73601aa022c0451185243648684ee938f271c0465471864a2cbaa37c05d09be1202839c4dd20e551b61bd844ea8d7130c36484f0a8d300dc23354678996502aa32c4c509dd518e0f48d9aa8c3136405940f9838e03e2a2fc7190e9d4d7e2e4926988261f325f4c1c901292f96926935f0a792a8e39d836f020a219254fcaa309d62a7a5edcbdb17ca2d841d08b6497cb2f6c1d183a717b92f6605f802d28ae05925ebc31b17ae2f645f183ab16c12f6e5b18bdb075a2f925eccbd707520e9c5b74bd7863a0c6c5f48bdb07662d8a5c8c31d063649a2423cb9117ae16a45ec47978f2e211aa2ed45d17e22f8c1d08be8a8bb51745f283a917b951761d283af17b5086e088821aa8ab03bca2a410f8226043c011545b8376149401e80fca8b3131405446a18d42120aa1fc041008e32ea879c31b064243ca2cfc1c10f36167a934c1c108821e6c1f24c29a1d243b42678c2888df49a4a1f8859000611ba6e8c041009a3742a2bc87d10a2024aa2ac7370665514e08b8022a8a30104052517b87de0b9c133917a92631c8c498516185ce099c8b040ad809a132c056544f898a13c25a0cb45168619f45a0532b8e364caaa26d19112b1512e25f84f0a89312d425787470e8a1ac2a23c02b288b0104036544380be120aa20c06323a550fe934943da1ce470aa1dc7d500fd50e626b86db09f550de26188c4a86b1b3c27950c980824324425543389ea1a04244862308c945163dd9144a8630824537542f8d861a0aa16c1d70ba150ae60f8160a85306747569427a24a15eaa12c54709822322a11c04d08e9508620782daa61f05ec987541f82fa0242a0ec5db0465506e08d811100f5506626c84fca82f1eac2dd54158392504e152809aa823004c04b540fa41a25528e8d1d1012550360d487a6a817013423954098ac207e42e84275806e125c13a50cb8a9a432aa03c49b09f950162208258a80707d40595401938613ca9ffc13f27fb0ca407a53fb90a6217c0478001014d4fe60238472a62304ac0bd80bf01ba219c87690e9262145ee1b2917aa74f151c9d353f789ca49e29fac7cd0f8e0cfc37b875a8e2f1c5c3a653f38ac205ca8bdc28b22f610aa3b7c76d0ede12ea1fec3fd0f5d07fe16b81ff25614fc624e805721f14fbe3028500a7db1c6c3a943d18ece0e3a125c24b07a2113a9f5c05d09be44ea9f4c7d927cf0fcc21353e58d3a1f22525c73114954f8e06c8132a7c30fc49efc7eb06d21d3c8c98426a7bb1b3c23553db898a13c49ca80a8a7b31dac3e553d7801e120a940c54725014f560f4854f26ae029a9e9c55509c212ea9e8c02f011d4f3e000808ca6ff177427650d78f76435a4c2d37f08d5227e468889e914322844c253cd8bd21b1427653cb918a24fc34149178ff2245c31886f10a654f2635185cf08261f229e3c26d053d2c2e5858e8ea5374a6c0b8520f8db2483a499c1a912654f162aa937aa78706a49e0c55b0b2d08de11b8e38a77f01648a553bd8bf2433a9dbc0bb0f4d4a1601c81c501294816014928492e314a47584237a40a08dc835907509124edc0158970a77715849dcc1ab1d1d25c62448989008e12fc22b803b20ee17ac9c689091216492c334806b024625c423385191f6a05e40d5857b0a9a3f4a4b8c8930c461174132897110594ede9db93b9008e12fc7c39077250a4e1c9c653b7a76e4ee60148f86a76f011c25f8f87250a210433488ed121611cc277846b0a5a176c2f285ef20f241f42aa90cf0d8241ea9dad3b313864e329d7c52d219d481683a8237091248148358489097e4ebc83b938d1212213476093b3804e4ec60cb808ca75f12fc2448e530a4a188c31586291aa235347608167004e023c429884d0bae242434284ef0efe176c2ca5205a0d6011c902539ba70e13ba902d39b1d8248147c34237846e38e29d6c385208b156c0ba4237846e41148a99010a75315344625045a0d608dc83a904527524042867c4e1219d4eae8648840a75300ec02384571f0e1ecc01490771f6a06949c88fd2846f08dc71c46a78a9a15ea11bd06b046e1a9c76053a7895a4e968918578a31f068c0fc8e8e8d4f41d482284892022009c9d293711fa6068c2778027011e176c7e98d4f1a96009c023884f231e19a4799806b03ea1a9a9d2cd4f1a96009c02380d5011e214c425884f106e23b4334847308ea0bac035810704d20dac099887311860e2c15152418ac2490211bce39046e41aa9cfc4e3040202ca11bd04720ea12248228236a73b080412a53998e1619ea11bd075273e08dc9ce518f808e212c42790ed11da19a46ad80a708e601ac03682bd0582042c2d4836b231d08de80890751d82011c9cd82371aa235347c3819d20ee023c426890909de176c42a93a4846f011c9cd9399011a13bc42685db10aa35446a68237274b24cc799539d9d824e747e981831f0d4e769ce8fd2a747147438853a1a1de45629cfc047273e3f4c0bc939909de40440bc939b035208de2ed8ec120ee02342ee85e9109e41e483e866903f2112411b806aa73f05e49cec04708ae4e6c760808d10963e1c05f882aa7334e6c9cc8908a737009c0148e84a73321340468ec0a72f17ac0ec84c52726) (ReplayFast.packedGroup 6 0xf744f0551b896e165c04280872a3639dc76f81d90302277aa8dc4b70b2e12cc043817d283a27ac4ef8f4f045217b44f4917913ce546c7aa55178dee0a7407580ef096e022404284b31d363eeca8b85971fe2065c4f589df0bc208a42f689e91fe6279c7fb951b90061752a8bc089010a3a6c37b8fbb053a03aca8b8fd3032a2682a8bc089010a3a6c37b8fbb053a03aca8b95199fe2065c4d0551781120a7437b8fbb010e3c3c07580ef096e17dc2ce8ff307ba078c4f946f7853a03ac0778089010a462437b8e9b1fe226844dd81a10aee3f4c8d089cc8def0a7407780eb2312021437b8edf24e606347609517134609540a883bd1365545e14e80850dee03bc07591891dbe49cc0c68ec10656021c73b83750c1217fc1268ee50eb63b840f489f92a270f744f95273853a03ac4d046f7853a03bc0759189053a03ac37b5189896e18142cb46f7934226a44d181890316054483b83c51365193e2049164853b544c04495171eca462432786f7053a49cc7f8819d1341544e04495171eca462432786f7048626840ce95131fe1545e8c4864f0dee545c12189a12a265452a8bc29d2312193c37b9273134254560c1818b1f4949ce25b86050b36466c12a51898c9e1bdc1ba814702224624939941d1ee6060c4d052738646048c37b864f2312021c9398efca83b05f40ec89dea31302247b28fbb031e2682327ca4b011202143275179a2f23c7c0ed8f50a2f307a40ec90328def0dd40448085010e3a2c73b8e9b0dee45e40a38ea9022205ec0ec89df07b627ca8bcc08501123a6c745829d22f205e40c38edf0c0a544a8bcc9a10dee292e1ed89a88def02140448e9b1d160dd41988ec10dee0e1c0c2839b13ca193e0e582491496074a14ec3750112021414e8e9b0c9e0cc476086f7070e0e6c4d9464fa2f20214044829d1d363a2c19181232a2a12dc8c48179030e3b7c8d08a410b363b84121864ea3430f744d4518993520f6c4d05179810a022414e8e9b0646048ca8a8375028e3aa408881d913450a7619181232a2a022414e8f651fce00b48c4808d109e4a1c071851906ea00448bc8466a31313140168375011205e40c7819d03363eec7f88fd31306176c1268607136a3fdc04789a9109a0f7448489cd0fda13ca4c1c089096e166c39883dd0f363fdc3ad918914290a7619181232a2a0dd425b92731f3613144c1817902fa06240c58f731f0e3e949e88853109620dc876829d1efa10f4a0e89a3048646842cd541d83ae07a47d385fb04a90a7615b80ab02a20a724c1c983133700bc04649838646048ca8a927306ea266c4258c291f4e21444468123003e004425981471ee604544c181d92839266e19181232a2a49cc4258c291f4e48347cd84c51352545c1ee83db13362904482854d1f49545e7c3838725b954560448085010e3bf473b8f0f24e700b405f818324e6036aa2ac37528a9292e07584b706ea07041988a4b0e6e165251bc1871d3527a64f485730aea28da4f4c9e90ae227c2a89c4b706ea51542cb5511937e008a09fc40f00f601f4a0d92c9027e09c41ac550f80fa506c27c550d8f7e080c2ea54d5a9aa16e2497c861125d470e0f491c321ce02b21bfc37f06b111461ea8450aa1702ac9b482f2aa13065c048550785e20d941795505834202423cec79d0e2153ee2aa84d529f5540e0b792b107220b6aa80c28705e1030e061810502c101160218044a9ff010c03454fd80ba008aa7dc5f70ba953e60d5914ea9e73ecc15d94f2930306140ec841b02562602a31c4cf28c553de15b94f5a97653ce9b482f0a59f22e49e94981930208c49678d9aa9e317ac2794cc18a9a0e1c66050f7832643daa67c0470916533aa77c4df00ba293424081d70a5a16e2a76c5ff09f9533ea67846aa9d70dd4196547f825651faa74c25b0045539e34a94d9053d536ea6d80a8a9cb015c03e43b582be08941da52c5a58a15f2a71c2d327d5538602481dd014d4eae9d5806aa9bf075c0918252a9bb075c20a8234a9b7217c45e8696a9b322bc4aa54d789a6126c02b8482a9ab24bc43080a6a1eb438c87a8eac84af075c09185db04ad534e1928ad0a9a3131402084f1299f4e1c03654cd801e44c2a65c0511541527e019913082cb12ac0058165070e21fea4f887ea99306f4152809482cb0e1c0c68164a98f06cc93b41f3819e07cc0b854c586e60cb2a61c05d21f153060d68598a97f032409b80faa97b062c0b054bb856e02a2a5cc4e3016552dea008eaca96b1774a59c4c109e552c601b8464a95f1e348e854ad862e0fdc46654ab84d2185c31943d787ae1e8a8fcc4e505a647e2a54c1e11b35529e26186c109e5502e265940aa94b130c27854a3931e1ec291bc04d21da23b491b80a8a9430e1c463949f906e0a8aa4ec54d03020582a4dc1990bc20e662a38398a93306540494cc1a1d244bc0b18cc10539525e36784f3292b4b0c340549380a24b2490b542d89462db299bc547120643b42f092ad03c600fc99b540b91da43b4026940b014e14b4a1653c7a78e252aa48c04708e9523e3bf867ea91b17dc27e548b8166095c02c805b086d522608e853ca90f124c230548580f61204a41c115235544e62be9139124d52060918258a8ff0a1c0375427840229329f1c197268f509c0484339a68e0a8a09ac36127c504c609a8339026149c60309270a597))))) (q (q (q (ReplayFast.packedGroup 6 0x3b0407b818d0b1a3b7a122c0850112010c74d80871cee0cac1e287d124de0f3c0bf818d070e3aa476f8a411dc207a44ae83bd048a27d21e7c3c50fa249bc19580850112010c74d80871cee3b041e78ea903b2260c517919713f10f3e04280431d820cac0448e9b0aee0ef41e78245137915de1e287d124de25721e2c3c50656021404480431d363b944f5881712f63b044ea821d13750f1619580850112010c74d829d0aee3b944bd8ec113d627543038edf030e267c042804301123a6c2bb8ee50c023b843038edf0a9a08744da8085010e010c73b80891d3607a47608ee5192a32641b384cf0bb627344d489bb078a20144d989cf07da4fa4473887513ca04cc08394d493ab021404480431d36021c73b829d1d5206040ec8edf14562f9c4fb822b13a927ae042804301123a6c772897b1d820a741de881b079e110450b89d7142a2824754836f0e2a1d8c0c0874f12df1e3c48e896e92f705fc0c68ea90c0e3b7a2bbc0850112010c74d87d124de28b41de8577079e3b041c38a1f14421f9c5114577942e467c50a432b810a02240218e9b096e166c76f8187031a06041958e8b1d823aa439b832912f636d4772926f0aee27aa6dac0850086022474d84b70b363b7c0c68ec103023aa414e940492f7010c04280871cee0a746da897b1dca110412981d70daa3b8c51ec4d125ae438a4bdc97b0aee28f26dac085010e010c73b82b7058a3adc771843d0dba3b949378a3c9a3b1344a6d4a45a1be099251fc5fb04a515de1e783d30aed28ce2a694bd236e0242515c4b70f364d9a4fdc79b0b3527c63b387b093df078c7f949eb8fa249bc51549e9938602424f3c7670b561ec23f7c7d10fde1fd450b8a150e6248a24f2c049009621924f1c405089d1cae04482a3053e0b1483d83871fe90dde1bb872b22e5278626592368def163407b4577a30a28521edc6df27dd030e08280c30952029a098c29d096e02241c389b3232a45d48d18a4522ca10244e789b5139a469c4d189ab0e7a04c43ec81e9058a36b468e8db512ce36a2098c99f06ce02241d289b3232a29148b28409139e469c4d189ab0fb2041415b9102808726a402189a1010a0f6c1564043853a0224008801d02f215dc37b80431fe206740d08f651fa6499c194899f13520f741e783c5139a26ec4da89b30eb60d9c1f687630fa23bbc1c740438aee062ca8a818920ee00bc1948011053a00740bc92670306022437b899f133226a41ee83cf078a26ec4da89b30eb60d9c1f681530fa2109c473808f10ea212c0998131008620aa4e5c6f71f76062c81846f782fa065c7f845778aee149437b49bb936a27344d489cb0e2a0f149ef83ed136525f6008829d003a0dc425b859b12fa49221dec3bd22e91bde2bb8737053a1bdc8c58983879e26a237bc0890dee05e40438259049e16342fd860713f61d6c4c1818312ba3fda4c1c95d1f5515de0bc829d096e0224008801d01ee1674398919b0aee1bde37b817d03063dca37bcf65031e3eea2bbc179096e16742cb801d002203dc0448087049e17ec30390d913f61d6c2bb818322ee3fda2bbd1771f550cae4f48a3f0aee28ca14ec32b24e602140448e9b053a03ac07784b70dee3b041c3818d13663b7c8d1859c8def0a744d480ef13760cac939808501123a6c1ee8983139a15dc76f432b853a03ac19586f713410cae195829d01de048c0448011010e3c3c7dd813b1c22009c02089e08def06240c586f703160cac14e80ef1306048c818813b1caa009c020801113c3023c4278669269d260e195829d01d603bc1ba84b70b2e167439891a322e61e6c1e983dd0eb628240a889f321b2090c8a190368def0a7407580ef096e021c7998f4f23421672195c089010a021c939832b1cee05f4787432ba4e60cac14e80eb06ea022437b89e102fa06540cb8fe71fa63fc426289830bb600bc4fe49e18dee49cc195829d01d603bc25b8089010a3b5474d84c502fe06047608edf0b2e16742ed877f0f363b9436584ef0f074b0c34146f7853a03bc008934c86570a7407580ef01120214043832b0f063a6c4f082131f761bdca8c49e181121e0c195829d01d603bc00f8011002e00748c4824324e6278c7f8478386560a7407580ef010a007c0088017003a1e0c93989e11d5246241218edf13c726ec2b9951093c349cc3c1832b053a03ac07781230966021c0c4818b13c204ec8c482431caa3d3c83b899909fa009c020848900d6210c4d4882d078a054c4d949e18112021c10986f720611e0e1958089010e044410e8211053a03ac207841301de084c37b878302fa26823c1c4b9010a12cc0438e771dbe06044f182b7058a3adc77186df0d6d1bde25b85f70b2d0cae14e80eb01de12dc04280872a2e1e0c1958e7703b2277c0bf81811d823b7ca89859c86571e0c37b951713d60a740758375010e05f4a0e89df22f217dc2fe8f4f1eaa27944f887891e660cac3ad89ef0fd627824f2c29d01d6021c8d189e5070e547479947838dee545c4f5829d01d603bc25b8085010e3aa43c181890316404481885f70b3a45e4a8947838dee545c4f5829d01d60dd404389df22f217dc2fe9031206e546c4f887890f064044195875b13de4f844f0c9e1079e279aa8dc29d01d6547a4f5c29d01d603bc25b80850b2e546c7549031031627ac4f4951fa34627941c390112a3b) (q (ReplayFast.packedGroup 6 0x24829f4c4e327c3082405953df835207d43d393d5803202ca908c56524214f360288a4aa7271794a595391921252d29b3d40101194d3e271820125614d2e27180b8a353032c0bb5155a35245529a2cacb0d162b4a991c749023a0d62452c4cd11494c464e194f0a2c30d948b046198e0218628dcc02f23714c1626793d48c3b132c30e52b782f64ada972c18125c94a2e94591ba9a4f13146934a3d858a28f2519c18b146549b62a7926c97b3060c5ec52f589864f327d0c4e11f414b5e27192f4983b1b0c60e40778e9201da880c4a5220146160149184a5a71804a8652c9804e5262957c02926214aa601a93fe84970dc412540c78632031a357c4050d5d4a5601a94bea4e7132ca1149f187f227c2937c4d3280d167e303859e9d3f0d8c9f643d187f20f420ffc4e503fd0f4e0fc8e9e84770f4c11d525580761182924c11521392d4e3a48b52a4534dc4a27521b862e0a8a8ecc82b108201b28e1c2c503c628f28dbc4d3093613fa8d3c55b0352166a8d1c42105e5468620182e0a33f1b0c34a519b927e1a122dcc5470b7145060c58319062e450251cca390d6107de0fb843304a9465e269849b0b6946562aa918f8bf6165a8c5c5e909e500368b5800ca31317ac2bd518586320c5409580daa2ef05e47da5175835e486a8a1c49716d9440e2508b6ca1bf12fc24594909d3b156c0da859c8723069c1c881f702dd0a36146807b1d3a01f2146c05500a643ac1468080a1b307e42b081a702e143260e192769e0b1784777c547285116f62fb85bc9b6b17dc2804a4b806a4952517c65f09fd28b615d913494571d6c37c87270c8a19ba511c3810eb52886a7889c32a11287e01b84a32201286e0bd9294942f134c2404a15854e0262508c03300ae134c24d9484941f136c25d497b92f62422506c171095e02ca505d0dd115121560208854941313042ee84ee935313044d449f980824ab24fbc5470af91e3e41f897f0f1d27d626b92a893e705ec99149ed835616624f5c17b255d279ea4a846a93af00ac14394ce93ab134c24984fe8b0714742c18e48939f130c36084f0939b0ac49a249c58dbe43c24dfc4570a8e131c46249bd8d6a15dc20986790b921f2a4ddc62308bd26e624a8236936b15848c7490d8af61304891890c936700dc24b8460935f13149c9938c93570a1c020802b12fa01b24d4c5e509dd26860f184cf0bc2151ca6a4999898a4e324c1c4cf014d25f6421897ba22e3f424aec4d50a01252e372850291d3143429d4875894213fa3f7c05114de00dc2509419048601ea395c54726091c8636f84a121e11bde0f192d28d731354a7646b38576470a357c24128d915de35c84b10d650e662ee9437123e0e622b9c0cb02dd12de0ce819b1c7511ee35586af09750f3e3b1878e864f1c8419343bd84da1a344a5436f86de517a195c3f913cd0a7638f832684770dc40f3c73122e5054678c83871e09036620887cc81871d7c3d840a388120e72021c4090d6d00760428ee301123fd4051817d206a060c7d4801d0086062ca2d90ba8147021477180891fea036400080931096021c7a98853106e0a7c05080a31d2242ec395804d212a030c72c8011002e26844d181c1038e125c96440d9810a3b8c01780c31cb203642ed80891fea36cc0438f53010a3b8c6d784b30126212c8768c29217e054411d903503b2029c26284cb03cd08ee008801713420a744d1823b03fa080c8ec429d933212dc25981d70baa46544d981571055079e84a9407215105460438f5320be0b7415b89aa818702247fa80871ea6021477180270126212c61490bf109e19a487490ed008203642ed8db11b5a12dc2598151281601b4035909506d6030c4dc81e7092642a20f3c5db096e12cc26280a70152075c0f382bd0ba2233423d893d0c6a27120a8c9a9010a3b8c0138093109643b40438f53008203642ed80891fea004400b84b30912054485484c509d6122c053909503b2118c230862b0902120c81a850d0c8e0ab451889ec82a312cc27e40d981123fd40438f5301b240d40ec80851dc626fc4d089a317ce465c4e7809102a2214485d888d0b2217e411a89cd0fb2430a122c4c5045743247434151810a3b8c0448ff50a9a036481a9509268e214428c888d02a1036606c89bf134208fc4d140d9803e004400b801d2a22021c7a980891fea07a485f80851dc6010c008801d0bf642ec2a689af134209244cf93470a32036407d8fa882a302247fa80871ea602147718043002200740ec91ef04664d2c7d4413180624e42021c151073e021404480431d36021c0988e7682a30544042804314963b020a8c9a1010a02240218e9b048a08ac0a883d323363b040bf818d1d5225f476f415184560914042808900863a6c14e815102fe09647544151a346021404480431d360a7476083dd13ae28445058a0906ce08b43f7815107da3b9421389f30f36239c4718edf10ea1c8c0c38573026628340808107141e23a42868a1b0a7a16844f8422b848a010c14e808506560f3c76083bd07ba3aa44eb822b14150f3e12280850112010c74d829d002200740c2818d1d161bdc76f43bd843a468c042808900863a6c14e8ec107ba275c5058a0906ce05441f689f321b20ef47728427101a239c50a83c5a3221d521dec7d124de450a195c245010a02240218e9b053a004400e83d32336) (ReplayFast.packedGroup 6 0x10487d518f8aaa06ec8c747898f124a02b19c1db1e1958c62618f5aac5f10041874a2b8a061d0c301910b1456265a87dc2810152029c08283fb21f556f626294652b7a029ab16c7890b014eae26793aa882f17dc20b562b8196068c07a562983b252721e3c3c701f9589e2f78e60939b513c35e89ccab7b176cade49cda88a27346ad541789a2153c0f49416ac4b078c88f52e3806a01f49718080ac470e040a3562184161f12ac0c62d2b01546e35e86e3295e42c2205c40b043148dea8d907485a3132c2709236859b0b3416855a78642569a747c1ad1d1d587e2fe85028e871d1c3a18672ac3b075c88f54e589365392168c2d106b1586e0c781951bed58665be868d24e5585e0cb818f1bfd585637289d486174334185500fa026403c4df9014944f289c3ad87290b3954d621c830ea52f45d497d92972a69584e1c282a2ac23041c035560f8bb6140aad1c31b2b455836047884d1212212c87684c512a2366c1139464ac1723b44255181846646040465609a17e08247fa44f58d9613d2b03d585204d581622486e31de15766aec8ef0ac0707d40bb56018cf612eaaffc567097557f62a28176abf71dfc1f155db8f0e576aafcd27f269d57de31d907328861ac451c853d0e0e1f2a686cd0b1a1a0d62afac4cf118957ce3c295daabe3175cae744ad895a57be891857eabdb153c8a4923c890b015c24255eb90d20c3a33fc6bf0cfd4eae02093aaabd31d142bb43db89ae0f6aaf3c31b063a0f82af2c4af09fd578e2a38e3cabc31afcaee55df8276020aaeec78703364742aedc6bf0d055766185843d0559254690189512511575e1588306abab242411095ceaba71d0c3a28826a7434e8490155d18dce571aae0c6e309ba18ecae094432b7e4332ae7c6c10d0557363608680ab970ac418455c9858a5712ae0c6e32b8148469088176ab8f182428155c5a2ae023a24ec49d29c952be0d094aeab8718ec86b4f498e563d22ae0c4dd0c7643e4339944300c21d641ac95bf85a21ef42bb55bd83ae094aaddc05d090156e60cb88bb8f0a22eaadbc73d0e7e1a4a537c55b036a166a09fc051299604fc5374fe58c063f92a9ac1af2a694bce2fb92f2a52b1b0426194b2824b14ec37d850d024a4a540dc9172ab6b060c98391b093ef17844fb55b3aa96214aad8c2011f4156beaa495a4aa271584a8955ad835e1662abbc1a92a4d24b60649576878710041e1892ca97f06a42ad94beab570674ad4c78523a1548e2639406a8af548c429493182fa515c49855a7863603ea8d1c6cd23454bae2ad8176926305f497547b18efe1a0a2f9c7b1126217caad2c4c30d29232e06080bf1195512e9b8944aab470dc41ac44f58bde13d213dc05d09be120c9f5827b284128365068b88ab4317ec2aa87c4ab3f1dfc1f2559d836e03d2acdc4e3040202e28ead1d50d0d5666483937e941b003c00981f5034a2832127c0b3003203d41b8824eab2f49342ec55958f1a1a1aac9c4f921d60202ac8c5e909e9563e3c6818d0af94dfe260937eab1b07d4a06558ba5861a1aac4c40305b5215e0bf812b064a215aab3d10524b2559aac3c6c3215156160958f9aab07132446247cd95e22c9420387cc9203177427694251211232e4658900ab030ac42bb4cc1831a3302abfc779073555f61c382a2aaf705fc1c39404aaf340c43c69010aaef032c10a5575838a165a89fcb5301fa03dc1ba913eaae70c9412f40ff850e01bc09180feaae3106cab3556f8bba3892ab6c63b090d55ae3e0877caad307142ce556785720bca97cc1ab25f1258e1dc893712c555969028e8aaac7153ca5046bb8f521aeaab0c54d286d54e6a9c84eca64f0d3c993555f880a0f5422543998a8e0e62aaec7bb0bf2209aaadc0cf0045418e2f59062aab30724153413783860252092c035026e032407b410d8ec20b7a027c0bd009e0494298810caaaf06b40ba555582220d62090c137019204826fcc1db1bf1548e45e9522aaa71534a505551a47e0a7a9b0c5e5239d25a624e896926c2120aaa7c4c10bca13b2aa6c40905b53b1e0eb8ec69bf305fc6fc54d589be5352aa5c5d705d21a029eac4e304124f540bb42e9906e226413182e9053d55062a69540aa930ac49f55547a7121a12a97c6cd084254bc83f55458bae41faaa1c6c3279555060c0857aaa7f0b5c1078aaaaa7b26fc48f949aaa771534a789539a86e241a748d4f11d22241aa9bc1b32a6b156c2ce553383620a9a5bcc12b13e605ec05f8b78aa63153c8a489f2aa5f54ac17a552da9361e348eb552b844222da468c38f11a2218aa94c1b32a4f156c0b951a98ac246a2a92d32509755086526942127d5479e15c91e6aa470ae434a5521880a112aa8fc42105e95256a4a9392aa3b246c45a52fb8ab64beaa8dc19503363dc2186c2cf25621014186551989322a9aa8bc1d523520742106c059041954562a6818b0af9544e10495119556543600c81769243016c49054ed859e4ac2a6dc05d149a07ec49054d58e8e1d2402e8486a97f07d40b94f6da97e06840ce8f6ca97f404c0cd8f74a97b15342a38e14a9674dc42784e299c5217a47115023898612fc81150418bba17a482054999cb21b1472d5485832e44f2a11c4c927f1507626094078a9e23127f5c54d0a8e3faaa02c54f03b6058a9ffc321063a05d2863c5e50bde431a9f6c0b3040a))) (q (ReplayFast.packedGroup 6 0x1464818878d2b9e24fc4a2872b2246473c2c04e3dab9a387e9c482649a333ed415281b3202200ac02384571a2b5a447dd4b4ba84a24249bf432d865a00342a896590d822d2c2458d151bfe3ed404c82a51bee073ca9692d71c0134562a8832d001a2d2c24584891726115cb2c8fb5228e073c31192d72b9a24fc4a190dd006209941928e3b0e5638f25a5d6590aa2003419684c9169634546ff8099054a2d246fb4d1585ca2e4c36084c908d2279c3119147046e2d247d24b4b9f6a2d2c5c9c2a501312d2eb2c81cf25ae1b041da8b4b1c7638f42a3954e96971b041da84c91caa2d2636085eb0f1a575427643b5808e11ac9c39204865b00342a89659282a0cb42458dfd09163ed4018848902f206cc92a91471c2238e428c8623017e0c94070968910dd0cb6b2c832d1bfa15447da8551001a0cb4360941508d2596417281790366273c484822100e200c470880bf0d02188c8a39475046e14645c9432d8aa200341968fb5139e241c47694230a5a1324360890f117a24241108689010e06cc01d95cd0c4651d428e858f0b120ed47d384e3041a47f49e285cf0976034c10787a90ee619ec34b93c90e1a187c15886e3219a5a0401143b588ae4c1c7b2432d801a011c90286691216273a05ec78d2b9d003600685510992115cb2c8f711c3e345468c804700523ed401d809902f20a9483a83252d223ee496b932f205640a42a3878d2b063ef441c893f1122236405e95f304be45841dd400d9f36154422b9659001a0ed41968e4d03263ed404c82a520ea073c3c692d72cee393a196c4890aa200a40958fb5013249548a38179054a14643119075064a038c437889904c900362a884572cb255947da809902f20a9483a81cf25ae0034726968b1c9d030628c9254801b41d422b8325025600a402384690d12003418c80c101c6146492a94750cba192c3118145065a2d2c5a482650d1a4d8c44840c1808e132422b8867018223b439f9490aacb15441dad659282a3ed41da81b320ea04ac014804708ae003405f8fe6a91f082405c537b8ac208249bd52378c46523a2a8c5512aca48da97ad2f5258657caab2d5652d463aa2ab2d6a30916559442191170cd2242c42088ed21be5a842355565808e5592b51c48b0056132404794b310a6212c41b88ed21be5a86346829ea46f48dc813569f817e46e2b4ec77f1d3948de2a892371daa115c85293b310a6212cac188370e5615142a690a71fce5a6e27182092a1948de2a892371da95a5e0b385f90b2a209428e87b90e210cb619a8735065948de91b802b008e115c7cd808f031e212cac18545105602ec05f8fe7036a05d4b0dc38525b948deac2802b008e41d491b8093109e19a403584892d2e3e6ab0bd38d1ca929beb2c8dd4865b0ddc19a832d06e619b437c83410c891546b4c96590aa23754b2c84c90d823884b0b89e90f1f53c472a4551acb23754b2c961b2cb237f4b2c8e210d820e7c01785690992115c8d7818f109621348e89187286e24246328c610efe189431387612d2a529c3c785db0aa229bc708561bac3600bc26484570d82474404988531096175c45e94372b9a56dc3b086230c4a189c6fe8e21005e024c4268909109e4a1c2b494b32726122422f8e3918c2146419288cb01c15a66b2c8e4aaa1b0a7c15182b1070a543405c5697a35e213c943818f005e0c94071851913762912b4ac5ef0d8a13cab49c48b27055a4605f83871c1f20bc45482a297ff20dcabe43b582f250540d990751c1e0c9405f8387054622a4455928710fa48941da8bfead1f15841048170801b00345ff568d841246a2b45c78d2ced5a262eb8899106e5a1e342826507520a8ab42c54d030222eab41c78d20f95a06187805b229559fe592935f14fd19fe3c2867eacfb0a940d8809aacf7151c1c4c2b11f790306192803110de219c44c88371056099412f829f0546030405e86250c4e0a0414482c3071159e63c68580acef1cac48f89f6aceb1b9427f5673805e59c69b89392a9df24fcae6488b891253ba3f7c88b046504fe3f7813eacdf021c028966d806e474a837c4af02ed3f867f0906f2cd715340b294a0aa9f115c360954f2b06241ab34cfb5006a01ec0769254accf05f4498808d00165074425566583063f9aadac02f2b69598e1928387182559862f784f2827f00dc250813eacbf1b04261802f2965597638387a097ff00c40c8965c974f2f845d3825d17fd597619280daacb704542a0565980a2287a7cfc29708921b8c7cf5657855a2daa92fc54f030a0e1c43f925eacab0c941324a4583360c945228092aca74b0cae64137854a04da0afca9b02bd0836271820ca2d748fcae64c83990632041ac4897a2d6225a776c4c309823bb2a75d4eb01015946224860704b1593e0be81971fd159360bb8171034e47ca889c6bd2225592e0c79186ac93171429e479d8f3629ba3cac7950f392a7e54f8aa4a18f17ac86356478bda42b244fc89f05153ede7db818f02fa3d82b22c1971f393ede7db81831edd590e1d78b6eac8350040474307855a0c1ab1cd1570125586eb0d96391be5147e28f80cd01ed58fe0209204a93b4d640ba4c1f83b2307ca4e563d878205da50bc0570936285ab1dc3530682051a7d5cf730bde3eaa54cc25d15312dde0d48b76ac73586c0cd8e1aac6f015c24d8a4aac6b17bc84b50fb86d6) (q (ReplayFast.packedGroup 6 0x1af401390132c9e023442985d7007a405285ac43f204b1e4c4e95015a156017426f8495090618fcadd8539010e474ca6a914b13a61dfc8128684a027017426f93e0a01f03747d5c03d1f2b017426f8087092a56ec2418b530c7e18e4a744ec78a9e24c4266808d001648c24edc72b1095274e41488250eb21efc1ac43838efe477a06ec00d2cb20e0c720800d07060374765965913a605147c884c30d822ccc2d08027025646bc0c788531096213c42688bd250e2424adb9185294e5a542ed909721221b8c2aa89db286e47448c3877f0ec21c743128595119644da599d3112765274e36089d3235e213448493932125274e01386c12ce23e521c1c0dd2cb20e0c4e98dd494370014ab049d3acb2274c6fe468f8d824e4c72b438381ba1a3c5998e8b004e0e0c50d85eb1f490e0e0138a1b00ba137c24a84830c7218fcadd85370a72021c2aa84bb2cb20514a6a85db1f56339c371914b07061e5c91587730e212cce34780dd1d162ccc71ed4a712122d3e4269202966717947d34a1ba6e2529a347c0dd0d1e286a598c5eb1dbd1a3e4e99659028a017409584df29aa1b0424a95bb090614e429b863f0c721a3c598817b149a082474d468f8bde325c77286e30706452c3474b31a94e2444436812b1c79286e06e89d30256017426f86c1092a56ec241862d1662529c50d8909121e05e40c98221117a56941588d57023a14f4289850d1dbe167491b845e966317947704a1b8d82529c487891110da22f41198ec72b49274e02e84df0d82130c8d78853109a22f448484f10912120c31695ae9177403c85348458a7a047452640ddacb2392c7cd80dd1da90e0e8a586e3041e173486683828be308cc2dc8903110d037600680dd210d08c6314862b274503768d78851111a063c0958689046213342f88e3d0952017426f8495090618e431f95bb29aa46bc4289123111a213c9438669109643a40c780870bb6429c29b80dd0fa222ec85285550976211405c85d5059e1dcc3e4484583ae082450d8fe681bb59640a2812b01ba42ac3718b3103aa073421f82090d1f2d3c1148b388be304ac0c791af10a2223411884cd0d121afc3478e3d2cb2051402e84df092a120c31c863f2b7653548d78851111a213c9438669031e04ac853853701ba29342e68209039a2cca06ec5db010e155425d85f1005204ac07180dd064602ec00380bf00d2404c13f90150baa1ee433d4231892a04acb2c8231255517c62ed851908be12ec2ca862b0eda0a866c087108463017426f8495090618b48d78851111a214c45e920d031e04ac15086930d2a0ac46ab81d7046608c43f285f10256211437190aa8d3342c42f090b48543017426f8495090618b40c791af10a222344298837117a4834095800d0d7a1afc42285f10466075c05c82b105421a621c1c3590eb219d441083830c561e4c19a42a18b42123447a872313e20a822f8c12b001a17c4b2c8145214a4f847f381cd0a9a274c48245f18b4215a42f8501583ae0824107823119fe4c8c20a87590705404e7f7820902ee1ddc2ea45f1891a4acc2f84845a14e46bc428888d109643a40c789f31089403e2f090a4908b1a244228e3d9b9608ca422c4df092a0174241863f29aa176c6c090ab1fce21141a193ec908b017426f94d5229621143ac91a5104e0b3c2098d569bb30974ae64dcb83ae2932422c1f106b20b3c05c400d908a0034a7c8039026e262423a84c908ae11a4b2c82e51b961b046ec8e3d0d061a043c68fb98c4608dc8a34e3d927e55847dd4dd9931240c26e5d02920ea554c7dc4845acb211d47108475001a03546e5884508ea409a6ebd5cf0bae243c2354dcf8c4620ca6e5c4751d512116013848b008e132422b8845011e212c427884d11da19a4484942300d613bc083836b118a04cc28385a310e624542994509804e4a5223ac00d2cb211d42848989007204dca7c84c908ae395471c95531c2118beab089068a1311d4006850909125a648dd84c914de596436093d1109a24243c7450988ea0034284862e9a33188cae645098992596468c85092c2e368e4848b49909a4f42284d659099234646eb85eb0d8213b448485091692373a284d6590a11346672986232ca6273a2a9c8cd0aa518be23a96988a13115c9a194250a9a3764a608dca88eb11d40068039026e262406a965905ca18bc24584c908d21b044e788331212243c3118221117a451cae795b7046e1e346d185088c5f41d4a7c862f0992115caa98fe68c5f2624852447588ea5a8c31748338d82279a317c475001a035464a8c990a13122c4e7890711da508c48484c908ae232428390df0c5e242c33491170d82011c015829f0546533c035882b05860a24094815d106511d600684751daa009c02384c908ae023c429884b0bae20dc46285450a1234640cb854d008e115c15191b9070a02ecaab8fe69a331514151882b070a02ec0ae95571fd114260e385252506394a23ac00d20ea3b5406a92c910a620dc90d84750912009c01e90252d1111d6964884f0cd2212c4768853106e009c02384c908ae508c23a82eb00d60a7c15187410c5e0a24094882b05860e1c28488328aa300e409b432d8a9e4524a02400d865a5964710800d065a15447b98099054a346424586c108d23ed40bc81cf25ae38f480790132b32405271ec02b08ae0c9471e862328ea) (ReplayFast.packedGroup 6 0xd1c1a5831d064205bc9ac93fea6bb4d744254a5d870e2972988d2ad03ae43ce18e83211a0e38dc6dd4cf38f1a534a4e6c027098a212c427884d21da19a448489cc8be317c468f478f82f206740c18d230d4e33ca2f8cd330be21e3c87951fb8256339a879d0f300ba139c47f80dd1b5d43ce87993c509163592879d65918c6021c879803d23a600fc6b28c97097e00f418d8321004e4ed496480fb01fa048c0bc91faa59314946d250f39aca4f142738475008e43cc64f8c7f1946481416988410cd223b448590df08d61b2c31686bd21ae329a879d38319cd29862e685768f1f298469985f10f1e0b4c9f590f31a6602641528ce7131235346818da51aca05942a684bf294143ce18e8e4329f233aa530cd330be21e3c703800f05a64facb2c87090dfa0cf41a5831d01aa050c04c82a514c2390c9978c6f1ab236ec3d2812b0f1a299a530c31b21e604ac52d832509ce351c11b848b14c143ce18e831b18963154775c325070e2b0a3c7c08709ce0c7c18e83210f1e390c6e2847526fe35c23c7c087063e0c8477581d726fe5964273833d06960c7496490f308ea33ec3c7814319c204ac52e83871726351a3c7c4c3131235b4360878ea1e7139c9648349068e0cf41a58d0d1aea12fc2459311007243ca988d2c91aea011cb2c833d06960c740a18cef0256481452e8843070e21ec6ae90cb282a4f22775d65909ce0d241a3833d06960c7452692c91dd634346ba8dc508ae12fc245804709c602cc00790f302864c44677812b240a2974421815b119143ce1a3833d06920d2c6868989026e36fc2a693629dd7293427384c308ea35c467d84e325621b0477589891ada15349d14eeb949a4b24b2c833d0696050c670812b14ca0bec52b45f19a66139c1a3834b0b4217c410a90f31dd6363c52693c913124c440ed8d0b08ea33ea9e4cdbf08ea35b2988ca4d2592596419e834b0286294c09593109dd70d1c1a585a1042a596404384e7063e0c8468193c9188a3bac96493e100ba00940114eeb82fa59641698d5718ae115ca918eeaa793325c498c4c1004e24c40be800b1d0e501c42550f3810e0c7c19090f327aa4f229f0d66718894f56b2c8c6308ae151c260848b1412232448453a38072363c526813726c633ecb358d46a6c70d241a3833d0696115c23a8d5d29423432964d65918ea11d462b50f3acb2318cb2c834b067a050c1a385a1042a139c87993a31b1e29345048909121621ec33492c9262333bc23a8ce0a59348144f9804719f543ceb2c85e5098243cc4448909125626a4244848b2592076c9888c80a1e70d241a3833d0696213443d9363190627cc63f45f18bca34ccb2c90f31b4a17c4504890912162444426866910da4f549b193c527c231fc90290f7008e075c5268c8ca7c34f14043924b00763ed48e981b1007e4814a4d8cdea7ab34cc8798da50be2282448484c127aa21342a3965911920014a7c808f18894f5669990f31b4a17c450489090a8e13049da93d529f2323422b88c8a7ab021c18f832100ba008c01c8c968be3021c18f83210be24f1424593c99aca017401e80228be3596419e834b028617c49d193c5acb2318a9d1c31b09164e24670812b0132296c15283251a8d4e26043831f06424dfe02e8dcb8076008a2f8c4890bca1304b2c9311188a31fc245819302563234a37852d1b9617c29b1d1af27663122988d65918c6065c24485e509823a1c245884b10a2240c44692c903ae29346b252c98b7243dc296946f19c143ceb2c831d06424bec2ad86a702ee06cc0eb8c9719ce05e42f2802d011a214444682330256318a4e3c02d138d406618f83212031403e0d986a69c8b07148794e438ac24f524d3c3a1134e24d271bc56102ed38360da86a68e3f0cf41a5814a879f1c7c1e74b3195b22b241d08aec9437052c07a46a78ab64ffa1bac0f706ea03f2347c05d09be021cadd848316a618fca7440dd801a0374353868f1c8a3b2c36084c32cb22cc48078e43032e4774a788e371212241ca60884d1c1a286c0464b318d82130c5998b3121214ace9e892aba1c25732722c68f0d4e03740068ecb0d82596495596731c894aae36084c31666009c59896712131403e36084c32376394c24486232ca613c2748d5e31c752cc68dd84890a111a3e35380dd092a46ec347900f2026017459884df090618b436084c3294e243c45e95a50562355c0eb8e9b1dbe1e3e0c08e908d1f017426f8495090618fcadd91bb010e00f48e994d52cb21a3c80985392556368c3c752ab9b461b042618b33294e5a542ed90bd13961b8c8a58e8713a6214c3bf95f08d1f1a3c02e84df092a120c31695bb237600f4360965926c2529c484890f109a22f474395a502f20ac489f8d570a425222941c009286d1e3e36084c30f1d1a3e6d196590d1d421631190850b291a9e353800d210d1a9e3539698a46f24fc48f86810af64526311851908c944de06583952aad1a9e3538ed4a16b0664b3c46a781ba1a9c8075015a60202ca353cde700ba137c24a95bb226e452401390132c9e0234428912310a6175c02e84df092a120c31c863f2b7614dc29c8087007a474c80a90b50dc6191c91b84650a321a9caf990a48d4f42c43538feea16b535485a8b0d246f42ac2f690a4a02b41d4aed951b202944de6f3805d09be1254add86bf226e45262e280b2a26f)))) (q (q (ReplayFast.packedGroup 6 0x3a92b4cc08524aa496e92d93d2ad171b3ca56d4f1121208844a3534baa12214c2eb8ff8a1e317f4a1c4c39856e3fe4a9591a28d431a848784c3183163a1a613c6c9098613ca611c0512695206e04888530bae1a121e3c1c701960f1c97d4125824a15023a9d4ad0ea51c9e1be872710361d6a4b1c73f0c2e258a3fbcc270fee308c3f18c388fef1f843fb8c30984f1fcc3f887db184d5a262f190daacef044408980b2ace359c485e85dd215559ce3ef87d315e959c62ef85e32149436e86090a70bd242e20b4c11702d2039c86d566d8d9641f2b33c78523bd514e12d945306b146d62aa90cf236a23aa2e3d13b081e02ca2dfc5c70b7e12eaa6dc4df29b559560c5808cac9f122c25f93b48a2b145408c80d2930701044c156178e521d6aaf1c8af054526164c290deab7b44bc15149cdabc61af436586c1198a36bc017808f10a620dc04580a1053e0ac4b0b8c632b7a10f415689ccab7b00bc0478853106e213448484c5109643b414f82b10142022cb0b8c6312a2010405381d7109e19a4a22827f024656f418482ad0382508c0dc83df1b6e51942ed88250f76593c5048daaac9f341c674926d1b75585e14b95d8abe3041c45855e3805e48a466255db80ba137c24155d590f60582addc31d064207d40d1816eab63479448455af898a356a88dc035223553a62b0831d064253a2951c4e12545569e31695b0ab3b0c6c19080392b3953f61439134863f021c18f832129f956660d486a6aacb351c6708eeb19f5011602288e2aa5b0c7418d82a52a592b2656c8ac907522c42aabc1a524ed508e18e83212845553e2959474aa5b10f41f0551b8076325aa74c1f902ed534e18e832103ea508e0d3816ea7ab49641784eeb863a0c6c7754eef8bba3bba654c28727a909161548aa48143028465493d1109a2424a69824527ba318a122d423048a4fac6b254d3acde0912a11cca9280b4f44693c853106e49fa122ccc501420adc122422d898a08b469380ab10a621348e3890905e608a4279422d90b2217c876884d238e241c04882f3045a13ca122c24501420b941a4834705b22a5e1548a96995f0ae465753ff8572371203ac2b91b7d01ce03a807300454fb625494f0a6d3455ca8450f38c460a1c13150c9a6d20bb2657c2b7199d32a61228c96943701448e944a7875a2eba122d0f3094e43248798137094e01449f68245014200fc50d8caf006233846548cd3097e0adc0ec9082a7db06c49ac4caf814204dc0288245007e32bc65d93e1898a348e15b8cd7a23252ea657c0a1026e014401f85f1097e552c42f8a55a976331250dc137094e014412280a10be2335c6898caf006245b4aa5885e894f43cc2538a1b14aa348a50dc0a105ca43cc253833d06920a6c50d8c6914ab07247da4a1b81420d2c19e90f31436050c1438fb514aa07240958ce8a7ab04ac52a4d5389160ed2253d0f314360cf41a480a105ca0a6c09b8347094e313c143802b0d9e533c689805d05b2354c6574a1b80760cf41a5831b0642070c50d44a7894e3ed2988c6cf299d129e1a5833d028602841a482e5053643cc09b803f02f206c49888c4b1892153405f80310d9e129c24484952332315c4848457097e2322253c6cf0bd600ec8a392370c4620ac2539496a6230a1c8fd8a54a5d7122c90250f3814240661728a149c3f2b1456a83a915e9372e1438c749ab34da449c4d53856e2a22609c3af074a304a4d1ce1f0d0917c6311942c814334cc2f880a11a3d09160428d52826f021401d91d28143331409b80a102fa024412284c503b2212c87680a7007e0d1c1a5814f042200dc4d191d2848b02840ec813702fa091463149dd804e122cb0640a1826e028402684571a06131418e832126b205e4048884b21da029c0eb89dc8143340c050813726b205e46ac884b109a43b44848c63098a0c741908041048a356c95681d7056226940bb90f3096a15842f594f11ae2529c35e8dcd1b89028609b80a110964f426acc1791335269618e832125d5028687684c5063a0c8405080a7255a075c6e58d0300ae2692050c03f225e0d1c1a5966d0112084414f80a113452696044966c826f04dc64b808527aa26946ac803f2cd935660428033203243b4262831d0642029c95681d71ab2372e67d8e371ae1356626290ed014e075c22b8d03063a0c844eec1770a8a23124d2d3d521da269409b84c513ba31a402093111b35277664b89a51f6a4f5404284c50e121bf419e831f06960c849f081ab0362050c3d289dd007e372a4eed0ed063a0c8405392ad03ae05dc2a2856118de3564675878d0256277446253e1826e340a9eac9a5192e04dc68193590356241c9ea8489133236929eac6fd0e1e4f262959254a74700c4b2a537f854a073a4d2cc97026e403c6814137a6fe325c1a3834b029e08444d281369aa700cc80c49a582f603540ec814f14d62e4c0e74887a61e4abc060c489018104de04281d9098a1c2437e831f063a0c6c19088870066269453c8a77004600fc053885926c633a409b87a52746354a9b1c4c526dd221e4438ce9278a3122443c1d9098a00e49e48c690bd606042a69363110e247c119857b02461464ad353c99b4a4f1626281d91b362164020854d25ca002c46453a387522a0a9bfc3470696053c1088c97282a4dfc0ec831d14f14dfe1c38d4ca6c743b48748c1ea6b3) (q (ReplayFast.packedGroup 6 0x7940ee81eb1f7d09de2a8837715a219ac3308a9304ba2c62125c0eb14cd046e26a94f9007215448b28ae3012e44c48a980851646257427f85fd04962bd408d907d0fc61fcc5958b270b7e1dcc33587c90d560c3a125c2f90602092ca36844f157e2a4c5688a6706b60df41338105164e1cec38d875282370e8456880eb06ee299c59382250fe6300a072d4f900720e7c8b28ae3012e454c042830515ea0e8456880e506ee046c593821504220dbc13b805b015e0d5c1878373085a1bd48b9435795ea1b9c36f8c032ce61fd4595935f162109de26a9131010a008c89d827705f6096c4ae861f0b8212ea08dc31b06860d4c1ab811b22e61be4a294305862e44c4172839f010a0c1417c8301157e2a4c13383f5083e046cb8a8aa1042617262fe895c883f2c8c10a821112ba027c2fe85c90b8a278c3578b2b16120d6c533873d0d2257c21b7c5a1073e0e8420f8ad101e603ac1bb8b0314ce2c9c117836f162225b42e4872313e22caab8ac39f06860d2c1a983570236113ca298af50df20e84b89d17315a15c46af18948a31b1314b5c899897bb13542ff8201041a4ac42808bdd231a4932205c1f52439033e8ba92fb035e033c20550e7a47a439ca31570f8562560a4e3c19d138d5c363119653aca6529ab85c04727352786a0584b513c15c262b284baae0f17dcb6dc4d509f551f628c89eaa89b013409845658aca158c4565193acaa062ca3e518d8e0e1574b6d85d497bb17442e9855f2db50eb61d68bf107662f721d6c3b1075a2f8a31ac6d30c6a1fe44ac515fa89a1b4a2a1c7050e0e150c1a986449f870dcc0f34c03870e3f0a5fec73f06ca09a48af442d86360dcc1ac44298822463219bc42d066e10a25fcc7870f0a41da5ccc4d909f52e5e25784b10ef922fe38d88bf26552e568c9932a8b4f169c5fc8b970b66300a2d3cbfd172a169c5cc4bfd8b5216ac5fe50498d9e1b0482456dd86820d4c0a556bd80ae125c01b90d500fa459c3268484a72f26a49ca92aca3b3115c023848b23b11616b6e8ec12e0e5af44798585272e5c1c42d916cadbb122c901884b2e125b72b83c48b0cd2511cb8356bd808e122c25f84730a5a437c316885b12162df488f846b09de0ac40eb86bd0d1a176c2d4907b20f21a8cb5e5707891612fc02388f108e65c1c76092032e1314b424584bf109621348768909289e447c23584ef20f6075c35e85db0b520b4683c86a305a15c1e3349397897e011c22b803b272e40443d9915320ee3e1c7da81a502623f4a9cbc48b09ce011c2348065240a3e1cb839077135e4e5c0eb81e31fa64ee42b09078ae0f08dc8dd5705a55a4e549c9510780560a1c8835703806e125c02b807eaabf065c0c78f88879f0ea41e74475843a11d2a91c4572a45077e11e955e809f077c0274b7980522de29b0c21d26c141062f59040a9b75354a6d570188ae4d0a60ec4d1183954b60de952c9617032c585478f831e1e3a09fd66f027d36d626a8db484eb59bc13a55a184065682090c05302415b86007932ea5ff0474b70411982324bfa68bc0a11a2d524e018882a8b7b15542de52f781124bda93ac31724e94f3e0199492a5e3000c9785325896a4c9299bc773097521d614388308ca7134ca6b803310ea194ca72515b8a4222b24d0d3371342212c9e74ea183ea2932121c55b007a14948ba915b04863a82b7fc1d702e1488602687bb09c21adc35882b10c5a4882b7ec5ff12b9569626790ed118a0024956515589ca02d40ff9154ab071b04ad2496980ae25a28cfc4cd233d50ce22b9582a28b13848a2525da68e214c42685190bae2424a1949e993d250d28e6c051239a4972b5cc9092d72241ab7dc02b050e01b2b7cc28709124d241315447850e511a038c90912160884038866901c6376403455c189e24e1c944430d892a5702185ce0700b20b4c36c830d06155bde484856b294d5836013960ca77f381c05a93bea6230a1c988539b897e122c9cd533fa67e43f2b7ac3eb1859290e26b8a42ade7129488556f194720b62b77c5db02f21602a1cc60928715bb65b686230d0947a615d91e8add7015402980812c46265ab74c70b0df214aab73c6bf2ccd59d624f9674adcb127c4fa529389ae4a4ab71c49f23754cce26893328903163c92a40cf80be033c240811d0f4d510e23f914da88645329efc4d927bd495e02b849724ae1e62b70c5c52299571e25286e12b8d5b7e3c29682a3af475c9405127833a449c75656dd91da519ab6dc6a508221f22b6cc013003201f210dc40f04355b5e2e382daadab1c3c926497791f225da98cc19326315b4e0f490cb21ce447ab68c0412d9f01b487dd0fb25114c2698488589627179c3d58a7d24d22c4ab66c55b035e165ab65c5db28315b26a428197262e249c00096c7a41a4ec289bc565226d5b160c79183235d4c2e01b80cb035e149498583c7878e3a72b61c1b31f695b0631194749d5f0b4c75756bf856e5712a15c1d902fa50aab5ec4e10d695aee2b08089141d5ae643d90ed183d4fa602893e8ad6f136cb5ac0570906193403e544f90b223bc484944ead67128435c518f8a4a463ab58c4a12919513eb0c944ead5f06c43a8514f8386453ab56d3e90412390cb55c05b2a9a4ac2b54c6c3128d542e361950aa91b1354a4656a783f25032b52c6cb23155a8e10485d4ad43003c2304ea58c46) (ReplayFast.packedGroup 6 0x45c420982130432248c08b8174860b0df451342e3805601a2112d1172af902be1718225015e1e343c391530aa22624abc86e5060a0be485c43058b9242f217cc38710fe55ea171c225015e1e344c494f91fe1089605789890aa2454cabc89890aa2089483b42c9a2a24952112c551007253e40578fd30516025c0bc82e50f0a1e0483e86e70b9241e42f081db0a9a139c4ea906b137e115c263893f11920cb47de868112560e2c11285ba8517188c24f914684ef14a4a3a424b8c36096a11dc2210d09079eb888684820357bc4a240eb84b61c2c382861f2bfd039626c84ba815f53e401c913113121544172915301aa021407287a322d21f4437380af020208ec3d2876b01d62c84592876f101a135426c8b0d15be084c53f85ab06ee41e41d08acc81d70b943d187d104761e9437381e705ee03aa11dc72d0e4a0b245708b1706ba0a2a075c7a30ed61d7407583ed07de2aba075c7d109ce08ec08f80eb165108ee11d8225157a195c55c423b9652195c58f41e7882a1e8c37387d105ca0c3c12582c90f4a08ec1f681e706ee09da0f3cacf0ede079c1a0833f05c50b263928731159d092e3d187d106ba092c3d2872d0e4a2b8458b828b926a0e848bf832684970d7415887a30fa208ec49a83a111ce2304193829f225e466a11dc76b0eba1c143e884e715c22b94406876f07e6140c26b951915ba047e345811a820302bc20a89890aa21e8c37387d129f245a417284e701aa02143a58101061e092c11d811f15164cac4ba895b0da61a2412e8adb0e5a27543d28705154e127c339423b81aa45a4125836904760fb41f98ac315ca1cc43b587a484771e8c3e884e7047609dc3d286fb0e261be43a7897512b61b4c344867b0516140425d85fd0acd0a2e34484d509a610a4553934484ef139c382875d0ed61dbc56984d709a6046c553868b1595092e3d187d115be047c566823b8e62079c3d28341067e0b8c3b7411f86d2047a080c0af06d226242a887a30dce1f44a7c916905ca03547e1810115be2b3408fc71b134d04062a88fc3007244c417b80af06d226243d186e70fa253e48b482e509ce035408088010ed6140c3d286590e261d3c4bc883d023e24d455683051595047e557830515b904061b48101023e22fc1d08ae50d222aba08fcaad0d222b4a080c6d312b2255c8c887230e9e4cac3758aad07fa2b4a057c9890aa200e43d186e70fa244c417284e7015e0bdc1808fc315622bc4562810115e60d8c995830512ea2bbc4ad86d30d222bdc40086590a0504063d180eb901a19ac28140af9312154401c87a30dce53e48b4913109ce03ac057835b06da0d7c0f38acf101e2b12075c7a30fa20b945468a911516200c17c8a9515120fe412540af9312154401c87a30dce1f44a7c9169012e0b948a984e7010a03ac5788ad5061e0404579823b12da25d4391895b015e1b4c40084110d1225748d240af95e21f442738af7104e0fe43b385fd02361a2c577827913e2047c57585b314f6084c20780af125a008a08fcb53004611f408f854084774cac3a78ac50e3203cc574410195e21e8c3e884e70ffa203457b895d0a022bb45c384d709b2134c3828213154e29ec577832b0d160402075c9890aa200e43d186e70fa253e48b4913122a6200c17c88150476203c222895d0a02135c26c821301d62c845408b29157a2c3c34885ab1eb63ffc0ec903e81d72574a7c91530a02136410980eb155e29d455b8aad15820cac4ca932a81d70b9427380eb15ca2b7c561869122be4caa075c26712ba53e48a9850109b2084c17284e7062e0fd40758b0d14fe2c94195898f23222a8ca2f8a6522a22c02075c3f5062e099c075824b8ece0896348811b8f5e0406369895b132103ae39d8a8515a64cac4b689751186228c0808105051629a4032814a81cb00e4a7c913113121544172915304ee2c9c3728b2301d603943e887db0fe61fc45958af5162232f420382f906022b8c2278abf15260c5c1fa834304ce0c52075c36906da2bd41808a9281cb1b9459189d504ee2c9c39d8039012e53e4898855105ca454c273835712da25d44ad86d30d12039457a82f906022afc54982c9060a1a441338ae3163a2cac18b83f5080e230c080841f1506046c08587cf0a862c22072c2e509ce1b945918039012e09dc593835712ea256c3698979107a228c4b6873b226215440728b1d0d1a1a2c55f8b2b05ee32f45498ae304d20c5c49a83ed11860a2c568842b0252092a072c2e509ce1b945918039012e09dc593835712ea256c369868912f220f44ea94f9226215441b78abf05ee2a9c16486f915c624d41f68ad1084a10ac075917314ce0cfc11280e486df10543448b2305ca0ac4348830f16560a3c14a8cbd0c8a2b8c37c89352e250d5e3a7932b0e322b440798b02860b09b43468304862b107c541811b0c1d0c1636989590ff2464431886ed0e9d03960728a8285934594204962e84ef09dc57f855106ee2b4418a803929f244c44c482e522a6139c37289d5164613fc28184d509b2084c54182c91632198c3248a93163a0d7c1348305157e0be457a83f10c1e1f444028b2b0d161cfc369863512b211b44328b0902021502182c2b10e4e0c3a164c4d909aa084c54186e516460c54172825d15260bdc1808657157e2bd458e83ef06ba1cfc136868d077a24f445988cd0592))) (q (q (ReplayFast.packedGroup 6 0x3154a678d468187030c14ec31d06360e8c5ad881906560a741d483ab16ad0a7618e831b175e0ecc5ac40c38fa20c7418d829d01862eec5d78b5910122064409881d17862efc5e08bbd0ebe1c6c995857512dd030e14e80a105b21af41b483ed078a030c1fa88a705dd0f163e886bd0efe204c3ff880b0d0627fc5e48bc5127e0f44995941d0fe1030e14e82d901420da41f687d1063a0c6c21380c3265625b41e28ba307ca0a9a1e2c7d105b21af422088091aba0f141538baa878b0ff4882925905dd030e3e882d90d7a2f1450183c5179e1104404897f0ec635745e8872307fa0e3c06182ef260e22d2213c31d0636206454843ed8fa20c7418d88d311ae46444c3932b078a20644058a90878b2f1440987d1178a2d745e7881d079e15d45e5436986362ec422083c51ab90a76050821d063a0c6c20a829d175e0da454843c586920d1c18d82b905b62eb21b4c3ed0fa2202c5da8369084e0f14473429d882a028410e87d10d7a0d7425383ed084e239c47188e5118246444678723123a4cac14e877f0ffe202c3418a0317a224fc1e8941d13e10a763e882d906920d1c19e834b063a0c6c1f28d5d09860a744b083cf0d4e28145af8cf702aa550a14ec56d0ec60a74153838f030e2d522b6ca0516be2f3caa188170ada2f32253c415063a0c6c050821d094e2a461f28d4c894f0d743e887ff10162f0c5df8b9527cd0e8e18e831b15220e8c2534a91863a0c6c5ab83a116b10e9e40c880b178d0cae1cf87d1068e0cf418e831b1012204c40e844b17a62f045db8bcf179a0e9c9958b5f12da08f4391832b171d2a3618e831b17620ea45dd4a8b863a0c6c94c831d06360e941d78bae950b0b6437443eb8d020faca5d4a81a2a614aa53fc493228d29ee3339153134129a601f91d294cf1bf438786670a5529568729458946f188c8814a27856e286e340952b05e1120693b9239094212024d0c6fd0e1e553a369c4570996513230bc1bd1f6911ce24986d285b31af436c86d705b211cc4d0861693df188c4d349e7898a25ec27849a780560a1c9c549a181421b6449bcfb512f2026230bc6d71b0111ce23989371a5a324462e8617197d26560e08254926f325c6998995126e009c901884d12124f74b5f8cba926f311c62b804d126d265647f803f126e26542628cc4932b480c42590ed14a924de9f08c468c2f009cb5f44738d120a4c6c08313132a323461e8c4508ae12fc023848b130a11ac484890713ce088488b88c911da4f1c30b86830ec211cc49b871d0a0e0ee24cac99518c6480c426890927ba35924cacd2b12ae31424c8c0272965255e245802728950b6636a86d70db21af44ab966f05b125e60de82a692b7115c341893f137e231469f854d29d233d216cc2d920c232cc69684c50142199c69c87850bd21e0c27942d9a7e20b624accad107422b8a16cc349068e0b644ac80a10cce256c6688cbb199612fc4bac5e91ff24b0ca1a495b8e121bf405086670f3e24d46bc82b71ada1e1455f495992b2357a4abd3f10db200dc4ab4959926a32fa4abc95712b2021c50d4959a7a2214c41b8cc51fa234ca4abcc85191a59bc63d8935856e44648b6492d91fe003c24a90730cf21184231850d11591c6602084c5011e583438c91f49257445c464882d02ba0a8a3fcd00b0ff24022490cfcd03063e02461c4070f9522fe381852a90cf43b443348b3880a100c3fe48a38c4a20fa420c4c52b8112e625c8022901f133caf6480586aa2482401d6451ee120067458a371dbd17ce02d80b28b571d7c2d583ff0be51ff602880b08ff317842ee90048fe326544f847e3a6c240c23edd04703420634749476b880a08523aed67121b51d4e37385008e9f003470e474ba19a19d239ed66d20e91ceea4e816e8e5b1e3440d4727880247ca2c2c05b28c109ce799906b0b0a38e2137c27304dd0ff63b3872305720ff238cc84f0cd2212c876802721f51c4ea0588408df35584a7746edad6e5af2375c493290e163c27e46d38cd609ea352c6a505b51aae25a85d90d461aac20885fd0f911abe33c84ba8d435b1c49346918f0a4a022cbc555010a071472985250b2e55a42fc876f08311a36496928a8d17133c4d0466b80ba134c35093ea8cc313649f7463583c64eaa30fd0ef2559031606292748b93132ca3392210a5a12d486745bf8a4a55d22d9d3b3032e4afa2a1c4c512f650d223ec4c503b24b94053800b26c62162214c1e326650dfe2728051016a01ec03e85c72cee0dfa1dec3bd085110b62518e38877b0ef4215c4c3097e131483d906b05263cca1dec5eb2022214489188530bae212c2f4907d0bba41e42b483bd0d0635446a685db0d7a13ac36086cf20f6411c3dd830d26da11244128b8720d63ccc3b692208853062c048441fa02238e47c395df208d0ef69d487810f1617742f4818b000a115c22d8459011a214c42588bd21d2107c74a9141077a41ec6a788e111fa263c49d89f10d2e1a4c15f8632883f153436088c508ae41ec1dec5dd20f241ac9f88469031638e474384951096530c8768f330a9a0ef402080a703ae41ac2b4863b20223e8483e85e917f254521ded0e921da1314a15426f84de008a1c5c7730f8d0dce2498e4086df127c885436d8bd64df49c64363a55602421abc7bf081e1752196ca4d016601642a04327a2f23eec4f78f0e862b) (ReplayFast.packedGroup 6 0x315c721950908ae276c637429d869250841a382db067a0d2c18e920310962a5c03a82b91a1a390c6ba89bf27fd09061a48347067a0d2c10081f51a12342c6258c831a0e33ec266854708ae48ca11ec28b068e0b641a482db01865084a6587090e1a19ec0b68087067a0d2c07285450ab608f46858c4b190633ec1d19202847b05b4145834705b20d2416d80c309b24ac4384870d0cf6021c072823d0ab60d2c2aa82150a8a075c550800f2842532c18d8321053a090407a8c9712be339a14ec29d0552579a14ec31d06360aac5ed8c55191241e46a392032a46212a11ec3470ab60d2c2aa821503ae0c7418d81c10b1606ec11e82ab28ba322483c8cf71b42337a0b6c0c30516136404382d90e1a1c241a4834706960b6c33d8aa125620394007809702da0f14905829c878b0a2c06184d9068e0b641a482db25622a84007809702da1c2438785670b820f121b4cc7506d2315a1e2c0c305160eae24f941886d3115c2649350853b155410a428b81860b6414e8d4519660eac628836905164e846424369853a32cc1d58c5100820b646a284d10d7a0f441b443ab85b20f4416c829d1a8a32cc06186bd075634aca6b864722050eae02684d12206188c1b4d3791fa90a761b4829c874f480c87090fc86d3331406186472206030c16c86e10c8e194435e836918ea31dc15d85ab228e31121b4c3470e120b6406186e10f921af41708dc906d2328c901884b21da214c2eb83d11ab6109ca2843698c8e19448a3429d81861b84061849f05390b86020828707550a761b4829d05b21af437e833d074e0ff462382e118f6009c04788530bae1a04311875b0ce10b861a4834705c20f442538cd10e121bf41a3833d089a1e841e28cb687fb0b6465783a706d20d241a382d905c21af41fe8c7518ee15d42d58c45094f185c38f43fd85b2030c35e84a72a010e9e1b483a707f916ae01791df27a2214c8e388bd05e61f6460e457598ee1c2437e8347067a315422687a107890e9e061834705b20d2417086bd07a20e9c63a8c7726ca24fc45a95f305e6468c6348415083a313c62a860523ed0e9e16c86bd094e0bc41d38ab28adb0b646d744a780820d1c38487c9116e22d411090ed1f6651440548dc9084f075c2678ff91b8a53ec6df43fd85b20d1c14e834905c20f446238ab315120e9e0338a5886d3030ca6b82d906d20b641e880c30dc2535c1a4834705c21af41fe8cd119761324882912f222e440c49f894d0c46196caf98697114a1a1c6658ccd0bee0e9a1fec2d907a2030c37094d70d7a13441fe8d79220a4d9488b893f116a440c4a682f30c461a5c3ec868687fb0b641e8834701860d2417084a529ae1c3c1a58ab3157249342368ab487db49dc4bc949e87a332bc6a282c519650f1620e8787181d0eae15d84d129e90e9e3e987d718210da66a28ccf126a35d2061c0c3053b0d2419e865f285a0a6a061c2d90d7a030c699829d1b020da41d3966f01aa333c26283ab09e20f14651802d2d7d0f16244832b01410eae4bd8cce874f02841d3966f0946273c484884d222e0eaa1d3d66f091202841a4834705c20e9c49f8949225e48341d543b3898624fc48d95b712921eb487682bb183a445405582f32a0e0fcc94185b113ca1d94a5143ab81aa0cac9b590e318f50e9eae6862307560e9c8e2936a875729ec05043a7863631ec15d8dd905522f521b4cd3301860a1c631436388ae550a195ca6724a90a766c08d3301860b6435e80a10dd20a745c89599065605e40dd81bf19de337c6698c7f1aee0d8c426862312125294244828716da3122195c0a105b21ba435e80c31a660a745c8832b1312028419b82d90dd234cc061831d06360abc1b48bdb10262f5a195c0a119be0e9c341877f17ae0cac15543a7814256646698949241a35dc63f832b8cce0a1c624429d853a339a177c93f225e441214ec0a106920d1c19e834b053a0bbc19581790372068c6ae8961191233dc1de80911386309a195c2ef053a028419b832b1b950cde18d832122350cae0508369066e1dfc19595ce86d30a1c62a4337863a0c6c22083e48657252490693d1192d0bbe8a980a0853b028414e82ef2b3a04ec6e542ef9b7e4774651429d873e028418d829d05de3274195817906c60abc54c432b8e121bf41cf87a5055e2f5a177d59d02760a1c634429d8e121bf41cf87a501421e344a3893f23ba0a745eb9153055d0a7605081b703463204ab082af1431030e16c86bd06920d1c18e831b150a1f440618d451a5a130c050829d208e2e442208d3905de0f943bf95cf127e44bc16d90e312b632cc9f58d2a85df411c050821d187e0c4c0bc81bd034e06e46428cf519b615347569187005a2f6442591d12ac21c743b1845b08b227fc1dc88e5066d0a760618a850e121bf41cf829d06d20bbc69c87a50f1a0caa177cd2d014206fc15540c3950a1f4416c86bd0e121bf418d8d810142087406182ef073e0da415781bf036e1e94545832b151a1e34404881d047a33a41928bb9176616ac5c6432b95160e9c1958bc686d30c7418d8ba1173e0e841d48ba3074e0caa177c0a105de0da422081b9037a0c7418d82b9194633bc154802d2bf6477a1d1d43310950da615c8d5c85df02841a4834705de06f416d82a917390bbe89a80a11aba322426181b719be00c401d8137007e53d465b966f063e)) (q (ReplayFast.packedGroup 6 0xcf41a5831d06364bec706814319ca41d417ec12b05f70c9452d42f780820c7419089a502ee36242b093b30c3e364214ec0a1197e345c1a3834b26b233fc108817d03b229aa145c31d0642580a081c103192e1bf4387803b026e0a2c14e80af012e0b6417b858f0a550bde03a83490696140c28084a109b2018a16cc49f08c10a7601d87090dfa0c7418d829d2a5a149c8a9809720ea36243d28ce5034a1e341928cff070e305214ec28b1abe00ec68b829d2cb202640068c5d012e0a946cc817920ea363c01581d705b233fc1c382a3115222ac943887d10ae3b1467289891b110b6683a8c5d1a2e1c2437e833d06960c6c80794f91b121e9467281430f1a04ac1928b4c853b0a2c6af8457197e132c04c82a520ea0a7480794f91b1233944d0878d00620c9431189a2853b32fc68b834706960c7418d8cff04220764aa983871b122e6c4c4832519c90a2e03a828b01320a944ea8d8920ea26248078ce51dd633fa145c03b22620a9438485690dfa1e9403a831d0636275483a878d15a22b8c192838719ca53e467f41038dfa1c3c0508103192e00eca96852722a6025c0d2829d051632ec6b68d4719f61314b35429d814200ec04b81a522a654b418f956482a720e4495882f10b222a4053815b0545040ea8d84bf08ae028418e829d010e59648e9803f05b231142458103193a054c6408e4303ea327c6c785dd0a8e328c360953882a75964622802b014212fc22b831b064215340988839120a23147de8c7f115e247c15882a3269e0e1c0a98c9f191217740dc92cd0af5040e14e82d9010e474c01f80a106920d1c19e834b06360c84a2d959918fe320c05f9659188a00ac25f8457020620e216cc08723a600fc0509659097e115c1a48347067a0d2c04c8a0d2416454ca9682d905fe0bf413f82f7269e0bec4b08d072ac636ea17dc0a12a5a283401582fb19ee334c6848325137e224412f42ff8e121bf43d2807506360bfc17d8cf719a60c943c68c1885ff01d41a48347067a0d2c18e831b12c233a4b318d0685fb028436086cb05fa0bec6e18eaf1b7d0bf66858eaf1a1d0bee2a684bf08ae04c4a508cde85b33124625813118d10a7623480a106920d2c64b813722a6018c251832a8207021c050870d0e1215142a78c9f26da138cb00407580ea040cb2c856d0d7a1b8c17e829d06d20f4416c82fb18ae0f1464642fb80ea1b8c37e870905b20e7c3d08103063a0c6c9f582ff05f651721e2c02b23be1e1c6db42d987a215b414e84c305fa122408186bd05b2351c9f595db056218b4a7342d987a201d42b6810305fa0a741b484c301420d1c38482d90dc61f2421e94d3078a0bec9f5934f1af2323467d8d710f56153c9e889d124610f4603a810305fa0a74b2c848b18c50da626180a12cb204dca968a0d22a60f4401f8457091638e46248c4b05bf00c4b48429d80ea1b94081856d053a003416f93891abd0a7603a81032cb21b9462e802b0dc6367c16c86bd06d241d421e952d29a60f146488cff05f64fac9a78d5f03de364422b829c86d3596462e802b06360c841b4842719210da6b2c8c5d005604dc50691530a4e00fc67f8ce51b120594b4842fd80ea15b408186e5068e1c2416c86e30f92596435e82fd06d231746af804708ae003401583fd192254b4506915320ea33fcb488ce487fb01d408196590dca1af42b686e3068e1c2416c87c905fa0da462e802b1abe00346cf831b06420ff483a8427abba52bc672945b1b110ff603a81032cb21b9435e856d0dc60d1c38482d90f920bf41b48c5d0056357c00684c908ae10f4a698cff078a0bec9a78d91053b501c49f884b05390f1638486fd063a0c6c1f183e103821e7a1b4d6590142130c1e283d106d10bf603a8103063612549f595db05fa0bec3238ba517be09745fa43d1807604dca968a0d22a6149c18f803f1a8e33ec6708d6d02ca04c21e2c0a12cb2115c1e28c77008e14240158ca72a5a28348a9907d1a1e5a4467843c588ae0284b2c8349068e0cf41a592f5078a31a401580470a123274a968a0d22a62584683969119d10f1626180a12cb20d241a3833d06960c6c19085272b32516c1d183c50a12327c641854f0bc654e21e2cc45189231bcada8c4a8747138c2fd820124690da6646850918ad0b7e06e8d16820701d437281031b010a76045831d0636024c34182ad02f2567a0b6d0e321ca4562081c56d02064f444268909294e1af401791df00ea0b6438486fd068e0cf437187c90eb636dc3f487d71651040e0b6856d0d7a040c64b80a122a6149c37e870f051712549e4410386920c4c1a58063026e311463d8c3d191a20cc015943f08d6261422b94cf0916189c312890904d20a249ed884104424d0c41682c70206573c3b0850b05bd05b62b6816d192e3314120c02f2b9108f693f93ea82db00cc0508a7b22a6197453384608187188c9ba407585160d1c16c834905b605b46999421047a090414e80c300ea2a5a061c54d0516030c1a382d906920b6ca658d3306d234cc06182d90d7a009c90191df10a61e1441b91050dc2372214ec0c305b234cc6518c8d193a132422b854d2a861e141d1424185b20a2c699816d01860d1c1a482db2996508426c92b1047a0904384831d053a328c64082b91c861f3c64f8ac10f560e8e3708ca6853b0d24a10831d053a31d46258c69189e) (ReplayFast.packedGroup 6 0x41f488a896720f516ae82386cf22da2164876884d120e52d483b866727a23b022d1d43d28c5162e96394348b13518c0f4854f017e160eaea88588aeb06d4822456d8b8e0852030c0610c86120a276d2c709d9159e272842689d3515c04744bda7aa4412259c041288a3f2c88a44a78a8e41fc3c285df274a2512226c6c329e5051e15d86cf127e25242eb83b312361eb44878c1d05e61f94a53410f821e051a213c58f0b12164c95d430b89ca0c2a211c09926fe3ed21fec7210dca0a5cb758a1e87f3148c2c143d1898a5b421e2c49f08c50e362a694a71212213446480052ca90d1e1868f24867b101c491432b889e278c2008172863b103caaa43138e52288a145c03704de1e6211fc16b072d05d62868be482ab130c362918a82971464b604143813255647da411f823e01540299592823f01ec03e829121d503f6264890480cf134448240639a6601d408180632cb200dc03380e10942275427f91bb08c2135428c80fd1b4a047c65d8d712d92344a08fd65901c2019c03a84a1237613fc26a8103006e118428c80fd1b4a0c8418e95e506960d1c10c81770a06176c68f8143123e43b408f8ccd2242342208fd6c9198903f603a85030bb60cdc0bc8dab1b4a151c9a3406780ce03866c0810301160284a02829700ea5762033c03700ea12844ea846100ea1bf41a4833d0e1e0a5c515852a80c7318c0338d33093e0384081807506920d2c18e832101fa140c4ea96fd09fe579430280630966474c01e811f02ea08fc0bb411f851636ac6628d6519ce5b4c68140fd8e3e347c699810300ce038424f815506960d1c07e8219023e052a0aac179032e1e3c0be93591a0e46ec669411f869634cc03380e1068e040c07e8219093e01d418e83210bb613ec25e84af02ee047c9d985e11096333468490ed2141047e03a80671a66127c2ed84fb096603841a4834b09a6018c8e9803d06420c741a3810301fa086425781770e1227d43e7870d0c8a139c0aa828b06262cd459c8b3716760fe43b387e1023d0a2e6dd8ccb19d2439c683414b805e052c1458da50627127c8dd91fa851746040aac15503c6076c66589a5195505566668dbb03b22694684414ba766212c8768dab13f233120a1c197063a0c84a42857b0a8a15340bb8d0881fb127c03a833d06961354b8384fb0bfa052c37e833d0eb6176c18d83211a3e33146d28db7032e4ecc07e885123f6448c01e80fb0a324cb207ec04100ea0c7419081972766213c4288669111a0b8c119827f03ae076433a862310361e1471b8d0e81c301d406dc49f2221019e699810300ce360401780a101c2036c0478853106e050c11e80fc828702840818853106e57e44298837109612fc22b82a3283a2314637815d02aa011c8dc40fd9a66028410e807506260c6c620808f10a6212c41b829f05460ac41fa8387071a4d3c6a38d71087a507418789b708b611644d8827f06ba108c41888e70c4e2382070c31d06420a2c0fa84af02de4ac40bc82b12c71036e0508c4b011e214c425883711da0a7c158934f27d6342467d84c108ae122c46293f90b4627f2052c31d06421584a3d40679a660294081806701b6317465f94e91b22009cacc8d8901161c2437e831d06360c84047884b21da260c0eb816f2846068c83a87a519ca1e3419540dba9d256640818075063a0c844e6802f01b6023442590ed01fa122c0a18ccb1ada03842628d5b03ae0ac40bb84b51b9a45646df4143811a214c2eb9599063a0c6c19083c502ea15140a1843d07ca1dfc17f9138828701d438486fd0f4a050c5c284eb22710f16a74959901161c2437e831b0346069c3d28143053a41e4675832b864a0ab45f1429d8a8e177489c40fd811a214489194e92b320c7418d8c6918de151c2ee8691227231dc3bf878d089231540d383e481b7022418e832102f205bc0eb80db188e31a426293d1033a212c62490ed007a29a405340db998a036c6d540e1999636ec06dd3d121de260a033cd33014a040c6c0806701b605e418d83211a06062c0c18ce9007a4b2407e40db86360c84a2d8d030306339a033cd33020600bc4e6831b06420cac14e8da528b6318c046884f250e214c44c84891a06353467380bf064a038406d851900ce117c31182608657040c017808d10a6175c19583c5087a0c7418d8c691722070463b83e50d961ec21e2c32b087a040c017808d109643b419e834b06360c846818cc51b4a30a4262804128b607046d580a70292075c51f432b820600bc046832b18c6040c4e6848b1aca040c4e6831d063610f43bf83e5109a24241e284e909d615ac2b8884b00ea1bf438788c5146228d21e2c103139a1224a538d030a9a4d1c28c8daf06d35a8487c432b820600bc04688512246214c2eb89cd1a06040ca8a82ff89d61a0a14ec103005e040c4e6829d1a050bde3dd8b86853b153438485690dfa1e9403a8143227213ac59141438f1a3532052c1030142345c62e8cbf053a01040bc814319fe029417b884b1d0d0bde87690e922424adc6af8de719c9029668b80a119fe07640bc8041004e01d46c493b30a9a4a9442588511abe43b46149123014a42846c882b109a256e46cc95c31b3d050e0508cbf18ba010468b8075068e0d2c17b81d70432050c6c493b3109643b4052911f014e0ac46af84d1092a3664839863b14c1050e0508c5d1a2e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4432168c2d11e660f4637280da85a305b41b7907a84eb134458242738a3226ea0e9d0fd127e2524876920d222a000404740b7a0ea01c471c81d3016e3ccc1399047052e13140cb85eb085a020404881231096214442690ed111a24245be823909e60ac48894273898a1b3c51040b7a0ea01c471c9659208e074c2f59509109a2424a1a8c27016e08b69f8907a83a741d480880711c7235446a6842d006e047c0e98f332cb209d49e681ff24c23e1c494904920f21774a5b41d380e210b48088e39011608b47c38ead10962134139906b00ae4fc450f904903a509ce48488ed21da13140388e39006e10b488f81d70b163f4c2e0944f28ce51942788a0920f614b42ed86bd05a108b6262901100e20354116841f0c8a3f4a11ec2b724a508b64da907900e238e409d81a3006a032c07a92670946495caef85ab20d5074e234904700e238e476084c5005a4daca598853109a175c8e388bd121213cc24793f111f641ec41e82bb183a50bc11682f32a0e1f5c9f340c7806e1bb2038c02b03a641dc1da90110bd608f47c3812b00e25c2c8354071876a404411e8f870256074c83b8193005617ac0638ec1092a451c92a87330a3214ac286907328de41ec79994a7008201c211ec273092a08f426284c31e66530c83d423d87a2411c13981d320ee0ed480885eb1aa2353411e84f3294e1b2c83d830d20f908f60638ec104e612548a383b52022074c83b8d511a9a2424483911721da08f47998041278a029c7e981d70aca4ee2139c1d320ee0ed480885eb018e3b04032906b04e612fc24584ef1212241c22b88c9137e153483c89ed1fa50f4636782870056074c83b83b5202217ac0638ec11aa23534a67906b092a451c311952f2ca641f483d86d5125a37341588a1a876b0ed40638a151d810ed60638ec122a63e1c7da81a51fa602fc0bc81d3010a019427382e51372451c92a87330c520534295850f0a1a0ed479982730b4641cc83c867b141d0ed60638ec1228e188c6a88d4d241e51bc83d883320d5074e0638ec103a6149c808438d850e11320e9c1d3018e3b040428d51092a49548a387331a9a14743148167266a41ec36086231bce3e1c032821d025605141c68f330082221cb828fd320f206ccb5d93250bb6594a1c6d5db0c8e29920e9c0c71d8200ec03284e720d609cc023848b2416074c83d800d208e00ac143806d23ca210a0e9c0c71d8200ec9059011010a01942738d511a9a13940e982e51f6a26e41b4c42724a9074e24580c71d82411c36783b51f0e0a9c94240c783a6404406383691bce3e1c0958065028a022c1568a5686d3074c80880c700ca139c83583692d260b947c389b92375074e01380651aa235340e9906b04e6122c1b4920f252a41ea1b4d06b208e0bae24591fe83a7074c82386cf050e4f4489a88531096213c42682b1238e43b43348909247610549f58f33098a010405384f304af095c17141d3892a35446a693d110a6212c45e90ed06d23ccc262804101520ac41e8915920f5031e6a88d4d20ee031c244848b20d6074c90188531096213445e90ed12120bac1b48f33098a010405380a903ae0ac41c6907b07a31b641dec92d1b990e361b48f33098a35446a686c1294e0554a5a85db077a41f483c8fd30dc6136c2b0940925a6175429c8537219a1ea43dc8693115a1fea175d07705d63e1c0ce808b00ca40440ea814525210bae83b80c7091641ac0e99203109a24242738d511a9a0bac80885eb294e41ec36c830d20fa0dae30a86cb16190bae063848b20d6480c42988bd09120bac7998369abb6530c316907b2e1e4faa175c0c7091641ac83b920310a2448c42590ed091235446a684c50082029c0eb82eb1fa6062c2a683bd071a15ec83d851906d10bae01e8f5d0aca118a0e9d077004e411c36781d320f24dc4a5a41d3818e122c83590470d9e41dc01381d31e6613140208b3320220bac425884d21da242488a80a709e641ec0eb85e90c763e8483e42ebacaa3ab47e989b51f0d074e063848b20d6411c367848920ee009caed94c327d618b483d82b103a60234b2a8ead02f23f4c2cc8f8683a7130c42988bd0d29031e2159077004e022c9da90110a5e176c2f4907d0a62411c0638fd31862212c1b590e91f0e074c86581d707a1031e9da9011018e41e429785e920fa0bac1e98ea120f605b479945318d9e52ca175c06505d609ca1e8c44904a90dae4278669109643b40639079276a40440138d4f1a9603541e88f3304022934175d3b52022031c83c820109c614bc2ed82eb06d61742297c0c720f24ed48088027138e13bc7c38909136a2134b2a8fd286d741ac013852d02324fe4477884d011a59540bc81711fa50bae8358457018e41e42a285611fa648c461840c7a76a40440138d4f1a96177450489c71212241c485884d21da23b4334965507a23f4c7998ea120d6115c023939b27f20bac1b5852f0a6204cc43980c71059190e42685db10a9162e25f854d0ad2075c6a88d4d03d241e432190470c8a3b048a392551f6a454c399851902f214ac2c5850d0bb617a42e9907d0f7e047a322c18b077a27a2321c065043a0b94369841e8b831224032821d1aa23534aab8ec10b820b9414b8a1f083e21a47568853106e0ab4aeb829e8b83555c760804d098a411c2d586cf20f226d42b08f871d5a52dc42585e921da) (q (ReplayFast.packedGroup 6 0x25b23e5c923266e1f2a4e8c48b220d27360be91bd2241255e86f960b2405051e0a38680900f065c4ab444fa0b61b3c8524407880e0df4403844e938f0d0c95e47b58f6a41d24e1c5a920b926ee2b588c48eaf1d5c38849b980622912352c4110d491c260e0870881fb115c07e475389b21d4a1b9c4a106e525e63e88978936f00b4af049b1acfa4b5a4d2c4d524d5268e26c94028d8b02dc823453589421b12289c5130a69018626e80609343574c4e940d7a1ba035a4cdc4cb2441265e26e95f6849f04f412748cb8632232a4c6c6c12a75261e01695dc92ff00b4ad5497b8e86265a4bcc4e72d1125be2fc91b492db130cb4a40dd843a037242bc02b10ad24ceacc893292c307a47dd495b899601344abc1e32541254626587ae92531534a19491da1da23b4b0c491b8e6e0cd21b2c5eb06c9245613f812300f1243614391d8920b0aec92948fb89c6021c357c55f0d5d22ee9b088ba88a70d0c22948e59d323a240c38ed6875b0eb453648d796c2590c5b248d58336266a37dc6fb2cb9234e0fe909c919f069c0fc93f2918317a4b1648a7858a02b244eccbd06f5207672f8deb1c0e38c21f7c81d07de06540cc81911d1922162678d2290e749548a385190c4647542bf48558d8628b230fc61f235d212624a9072905f08847fc426b84d620ba41ec0ed21a520e636183b32b9d20767b683ef1d02067c75548198ee21e9240bce8303263ae21f7c8172abe0fbc76148179eda3a8a409c08900a6556a1bdc56109c65a8a08ac37b08060c741ac81150bb1202e20284032561202608e96489003164c8b147ff848e4a32180c3790602112a3fdc5550b351fc61438041098a53da3f4d33727c91bbe400821b0ddd1f8697480b88fb32634a9043ef832606647424365898a5ae4279426787de099c1b2889c8f9f1b3cb3347af856e5afc0008cd68ebf0ea45b046c5806e1182359c0bf0d651a9e36286a68ab315643b7859c8e531314b2043ab8c0e1b8c414421b8756060c10d8e108e13181c4fd421b8e52086cb32439387260f9210dc19b0ebe02dc0c18d050ebe0b94031821b0e1205e401b84a30ece1634230421b82f2066c0c1818f1f761c243af87cf0f5e181c12a96512cb2290410d96048f5f060c3d78ff68f9f10f405b47af82f2060c0c78fbb0e121d7cb2c802d0f5d1ec6251842a8f5f3c3c365808f098a213452089090f5e13ca3afc75f005a50b431187b08f9350049e847b18d9e4dca3d7cff70bc63fca3c7c08f138650d23b3c037094650b423086290c5614740b387950b351d9601b84a32a1d1d7e0c18fc88e53060c0ce8ff10756063c0c18fbb005a1ca470891971fba128430294190b6a3c3c26b808f23d23fd2394c18f03063eec1d58e111f9218141edc4a112950ed687688c5001244521d5c18f03063eec38483db076a18141d58f0e876b0ed4b3243db876a060c7f38709031e060c7dd802d0e5201040b68ff507b648247e44729891216d426b816d1fe91c8e0b395248e3f1d243a3847e8c43023c8779114876b1c240c781831f76066c1da8723031e060c7dd802d02f2188438f86070d963fda310c18302f200b40c78fbb0e46188424a89571fb91c7e6818d050d961b043678ff71fea3f2421f920f0e3e3c3a310d3d1109e213433489090e5218847ee82eb008e3f24035843d290118866818d050aae1882394c5db0bf613bc2608ff28e47063c0c18fbb005a05e4244848b1a0a340c7ee85570c42176c2fd86071fe63fdc26093d1109a242436584f28c43166c3bf879b1fee1b2c8ef45578aae1564456845f0a4612bc25a81670c72188400d84828e3f023c42590ed098a01044a8871ba9be029a386c16725711c260c1819d1fe11bbe7d2818b1ec91bb61a1833f04311b163628bf10fa62fba362c7df0fb23022353cc0d17e61fac60543c7807a14941e346518aaa17e48da85948c8b134c24d96b486470c8c130461d8a8e1e1493e45cb8d9e279a2e0c8a705e10cc6398833089670a1c01584b28b5712fc245938c8b171dbc91145358b9652221fbc3f7071e07b444288d48a5f101410c449d8e4624543d786ef0a69123eac681f5003202c2216c56102e1107e01882d1817e054a089c5dd0a8e243205bc2d120ea01c471c96591e6602dc760811320f6107c8a3862322d6438a20fc2d120ea01c4216411385a241d40388e39016e3b040198d511a9a044c808842d0855044e168907500e210b405b8ec105a241d40388e39002a0a5c040803300fa044c10e849d20d61b6404296591e6635446a68fb5228e0b247c3810f21a600c41c0830f0c3a19cc3548fd30d5a5c2205bc2d120ea01c471c96591e6635446a6842d006e107c83d93f120d602dc83b8b6d08c218ac017851d27a222e442590ed0856404495296251fa6410c83c442b8db20a5c424811e883f0b4483a80711c72596479983fd858a57140008a55053d0b461688e392cb23ccc25091030e4200dc23080c720d6013422b907b1aa2107c76080af1f0e00c487188a9105e02fc7e9955707f9107e1688e390e4241ec2509103006e1184063906b08ae596479984d10a32107cb5995d120f241f44a585db0c0a41dc5fc93a6883f0b4471c80370942118428c96591e66404420f86e709fe140c26a860320f25b2483b441f85a238e42509103006e11840638d510dca0ff427f85032376) (ReplayFast.packedGroup 6 0xb1a431c335158d1b4ea1e91f0858f1c743698099054a218c8188897058e1e34a7c942d0c461a144a190dd13cd0b1e36982c70131225e2628fbb2cd602da3b2c3251f6a05e414b84a3285a020492a8623024614649d1889701bd1b4e7da8863098a1b4c801901f0eca06c47dd82b70a9a3ef40048d228ecb1b4c80186cf0ec91b4e7da8863142a453c0d88fbb116240243698f6a8c5f18bc4e74a058366034494d4a038a4618aca3a49eda6ee251a4b1d329272a273a480c9351e3d22c6262804d1a4520b6018882c8ecb1d94431901d0b9612248a3862320221e3434391ed127d218e1cc8f1e8ecb0e6480f89351e411d8e8628ec48733043427383992cb21d3c70e8e0708ae003c01f87631c462624a0a932f1be6386c16f8fba8ec704341cc965909ce1d3c703800f1b1e38743b18b931c351d8e25f84572aa61e347dd82091c4a151c2ee89bf123e15f437cc179012d0e660a183990e3a4fdc15891eb03ae139499c80511f6a28548a781b11f761be42a687631ede432c54d829e8ec7115c25f8fbc8df3028469287648733408c38e901d0286115c7da81790ec6403480486f91f764fa40d8900b0732411a3b1cfb501321d8ca9984571f760a9c8a788630df317c437c486388ae4d44251854f279e138c81c47638d9e115c7da8179007640ec3b18fbb27d240fc2a385dd120226fc24492368ec715342f893408e3b04347104589852a54d21b4d547274508de16986d90c5218ac33291f90aee059c45c830f0cf2145c9df85cd118503f62a683872bc603f2086c02b10c6407425f848b021a162436c82371d524f44a5989fd1096213436590ed11da24249fc83691e3e40dc88f83510b5240ca1b4c48b20623c7c81b8a0913fe1eec8194237a03a218c2c4868900560b9402384bf0916115c04f823727a2255c8fa88531096213c39f828105a30a2441b88ed063208fe33493f900d6041c19c42379d520436431823f007620cc086823f203a08dc4c4803b0056011c25f84571e3e0da438e82d1265e3eea010c7912662147401088b90e2222b46c942d185a24c147bb471d897e122c1a89037080b1b2c3c3878308d50da605b886286a3011c2aa88eb0bf21c748674237847e218c08686d9010a0b9480e84bf091601940508d8f1c0e0b4c2729415001e0164b7080971f7608dc1b484ef0bb61d1c10a8351080a104c213830f0aee1934a3a47479c0e003c04b8059282a13941698d8f0db202142aa88fb041e47f495d8427219a51d4187862b277e1e821b4c225121108de04280a109ce344411b8368847f218c08686d9203a011c25f8457047e1d8c152967d01363eec0e189630056011c25f848b08ae27b44588a090e8e04c47bb48b18056011c22b88b093db0b447ba49639e4204c477a47638db23c7c3b180b69163241c18c8907143223b439f90de8ec71a2425f848b20621d8c2778a090e8e473a3b1c02b008e115c483831912c51d1e2708047097e122c3b184ef0bb640dc4cd87bb096a17542e7871d83ae14b405391ad27f108fe431810d0db24074169823f0a16154e3a395e88a170b4c272896b014205641528e0700b202d46c786d909ce142a11fc2e50d121b6404f82d31b1e05641528fb5047e0fd4365903687eb00ac02384bf0916115c23594cf130a2aec56f890712160a04144873f06320fd44768669116258449fc42c7854a02da0acd4cd1c0d0436015901d008e12fc2458457021a15a438e90350d82273c6eb94cf130a2424483890b05020a2439f90ed11da19a49fc806b020e3c7c9ed911f2e020c6441582c70a0e05642d787610aa520ce1528be88e3b00ac431901d008e115c4f68989282a3de480b803b265e3452086c02b10c6407402384bf0916115c50190350d82273c6eb8833299e2614484890712161c74312828105121cfc476866927f201ac0838a0527b65c0418c82c70a0e0432502c6c1097e115c5028f2092c700ac02384bf0916115c4848907121623241dc88ed0cd215242a5862721be258c0364589a03a011c5018f1f13f640d20c2c1850b1128660158047097e122c22b8909120e242c87688ed0cd22df488f90df27f201b413683fb02160a244328883119250942a681ec940b088446489470a9a281478c4a0fa5b21762502d67d1f75280e43189ed206927fe02390ed11da5164ac090de93af4c043f0486390c6401a468c5552779218e36789d720390ce619c829e8587445c110829f05465c044a382c30ed22342420c6cb0f0a48623dec64b08c11d8e36595908a174efc1878295219a4c043de860d170d0ee61108893222e5a1a082c041098a00aca68884109e24f6c14082891212241c110911721da029c08283fb10c60a8c34186810ec61c7431283b908b220b428588c893f70b1452a90e293db139c4f4c00d20391d3eb2c874f1c4d12f615c8287097915ce0d1857286330c6441543dd87ba4d4a4f3d3a31ee507a60f484cf03164a824f2c0711c71278e82d80af1dbd276e3998b8a93a7285ca6b91030a6a19348b39702865f15348f740f5838a4a142ad80f484331464a5841118f0a1b2c08885190d0625142eb9123121e4fb42bc41118d964954a3a84890c46562c27a40f5819600e497c817116160864376811124ce0cbc07a496d9d6e150c73b40e38b42078c58940df81c6000c06f4923831e17949b3447788ee))) (q (ReplayFast.packedGroup 6 0x138433c920113b64b6a466c2c908451c8e0c9913c8de70adc88c40c18bd646340609121262a550203bc4a324aa50b40198051111e01ecb34864d00ee2bec306820d23550e66161810d0732128c0268033126a1bcc35e86c10e46416c14b8a1f002a0b247da808100a6108c0bc81b1024621ec46685e50ded23361648fad0eca41e243dcfb5010a410c08790d3263d1c8e83282c901323ebc152876521011bce050942d0c4624d4315862909464c4c340893f21da44bc890911f0546075c1c286f320b60a5c36c82c92db21d0c90884228de737048328ffb052e5b6490846f1943644821ccc2c30142128c92a942d0de20e6479682c901323bfc15287651e690e66b2c85051a761b041cc90648de350b425192550d9e3d3c282c03300a2223c03d864d0cbe492458d8afd08da2c1a15ac4bf08ae1b3ca1a82b512110ee618c8338858704341dc82c3043e1414285810d0bd612fc4f2878d033218c4244946506da18d648485192d8208ea318c78d0076495423185190c4617d485a450b83623ed2282c04d08fa3842238d625262a526a1fbc4bf08ae151c9ab9624843f16ac48390ed16fa23b486f826d0e7e122c25f93f9121619a4484924b135e07740f0804d272e17ac22b802b288a4a2418c8289043e1412161c10d077217ac25f845705860fdc4c694a71212241c1108a2d08e2378c6ef967d017a3792238d11708ae139c0068e090e565c0471985452d350fde08684bf07ee11c448494f10d9639642858de88c5f0b4c2a9450b9c5e396c633850a88e311c488b85eb097e115c14f82a302224dbca1282b1070a37a4317951318e638cc2858e648c5f3824626850b1c3111c688b84bf08ae37bc151936f284a0e1470b8e431cc50fde25f86cf021a5a2c2f594351212241c47691170442115c34082a30c460c5c8a382b509121cfc3a08470856b445c11086810d060a7c46482a326de18943138781056a152437942c38bd6115c273848b008e16ac48489071216244443d911711da19a443690df240a1cfc1fb802b00da01ac13f8289050204a43188635001a18bc3608cc3058518d631a84f51df919b628c861c89eb13d467683388c6b18d466183388c6b53e42a884f50e4518c624585ab121619a4023802b00d604a4036828105120fdc48388ed21be1cfc484911708ae18c431786c11a620b0a318cd31067114ce36a9060835706ac0658b0b25ed13d67da86d905a6363c0bc94dd061d0ee608683b91caa013425f848b272e113c23584f5139e519435e85db217642e427090bd0f76266c25a90cf0baa14b40eb93f9235a447a283c4e1289247f2227c48b009a4e5c01584bf08ae241c48590ed11da0c643348b7d29c252a486f93f9288a1cfc1368289119a24f448c85330de2141ca198630880f04ac31a43f5985a0aec6ac43b9821a139c22783b918d637ac00680991cbe0a9436c850b1c7639843d187870d962c8a1dccf4f0916139c1dc84f507ea369c28590bc87eb003485d43b989ce0034015804709160b940508909120e242c88b88ed0cd2437c036806b0c5a1cfc13f8289050204a453086d902b20b4c70380b5054a15dc18780590e8a32f4203914b07ea19b439e8623077129866de8338889f113c72a4277a8ea09dc758444f89ce2984334890b089e11aa530c9d120b529661e4830893cf004c9ad49019d6e1da61fb8dd48e9f1b2425e4723a0f63fd4abd8cc109c642fa38ed5b1184d0fde2d5938713a10e66019837e82b72db4230862b0c5214742b383f90e450436086901c82a3138c02880a105320a4480a410d92021d3c38e839902a2043436c965909460a5c3a18037097e115c0508a59005e023c429884b1132056c5b684610c4614744568f1f009a0fdc7b9841f1f7620ac0da8395017641121fbc9e72021056e017808f109643b44298837097e115c78f804d223e40c47b9815b033a107c1cf89bf23720a8c46281090ed20fda52cc4bf08ae498c01793d110963c7c0269031105623142a28a6093c3138425f808f13fa212c2ed89e0858f1b2c52c415b805e023c42590ed10a6237c41b84bf08ae0ab453381d507de2d5436582c7009a447c0eb91b925ba231405d815b0a8a05c47dd42c79e423bd478c829f0f1a0c941634a6181762982533c1d507de595a530c45721da44bc462911f054615340eb838514c11d3e480810d09ce1d3c1cc8f1f07fa40d2530c1771f7529662f49366948b01344fd4901a00e24045229006946b28d44844a458e3a128c01b8399148a139404384bf014200bc3c78a590bb634845b684610c5618a428e84270e45296625f84570f1e023c2ed884b20621f3c2ee903720661eec1bd93a91f752956360802f27a2477c425884d2dee50ca522c399021a3884251903516da28fe31192b2946b0884272808711921a0434185450c461dfc23383f9257528c63dd860c82ab57cc9618154945b12fc22b910526a220dc897890f127e50d42b595ce9437089442c442d8ac258f42164a15a08240f244bd4c529d50e660a88ea885930a5c25182c901010b1e8bd83ba82a30e6408682c7112e407401d932f1f7650544c480a108ae12fc50a8151009a286c982841f19b23ddc511c4a32d31286e02684bf08ae00ec9978fbb13124c4c20f8f7882a33bd478c81510be20a8c50593a2942b12fc22b8de11be6013420f48978286) (q (ReplayFast.packedGroup 6 0x382a089c8630076245448b8fb502f21cec25f878d13da0da435e86c10d96188c2338519022600eca648ff51fee3fcc0a684490c020bda48bc73b1ec9245601d94c9097e115caa980b6920317ac0864883839e49da43dc0312ae5218e0458469126e01da42ec26d1e111e0e10f8e108e6b1cd4a3a426da85a128c192862b10c507b630b82a68217447c5be927328ce0fec136810b03da245c44146d3809a1b4a3b4c1a524811d1e8a782a7293d1cee04584690e750fae93b817907d51abe27086ae8e83041c1dc473ba2a601da2acc4e3291d14163608f52889f1b7486b43eb922221b448791c709ca24521a8c6cf07d50ad6aca814b216908c610485611c865304973415b8d960ab45524077821a01dc036844f0142056c64d8e77009a08c47709625272e5c1442c848909161b2c88b8dd51dca00dca1684610c5218ac28e8167115a22e43db87912c261df2118c04d193612fc22b82311baa00dc2519263285a1184745862b0a3a107c9708e9a846312fc24582b506a208963658ee482b70434050808709ca326c1128ee10462375401b84a302b508c62f284bf08ae122c015970b1352048c09589071d1600f42928d29280e3a6a112cc9b11f608946ea8037094650b41188460844b13942aa8c9b010e12fc24585050bb617bc95d8ee50f36433c3dd80710a5a0dec9fc8e9b044a23ba282c02b008e122c25f84572e1613bc09589091d1624acad68e9a89eb04ac745444f80da043477193131dc61b042738e7701ba3adc10f8dd5285a0bf631182ef0d0101b603b810d05fa113c036804d013e13d42ac85e503c64e5c244925524ee531c2c785048ab300ec49a905d1066531c83c86f11fe513d601d804d09ea58949cb970510b2122424586cf1126451c8dd8e2f0c4637f441993a313c913d601d8e571406122c10f905d131220cc7d3814520f20cd49878301825606441928ff303662cba036c10d089e01b41808f510bca128c92a9277298e163c109832714f901b601d84bf08ae0434050806d1cae37a463385e509ca15646fe95311c220e6471786cf146a50d2036c10d005601b47a885e513125c2c105c12b1df901b6015821f008e122c34484bf0e7617944d4970b1212241c4858911025e04ac094911711da19a443693f900da1d0413f8281131213d4105473ba0ba262404c8d8f07320a947d38145072e3fcc83c812b14b91566501803b010a07142928e53227e156431488ad02ce489a227c10d01421cec0a1803b1066013425f8457016e113c3c184e10b2e02142aa8c671bfa280c20f92cf0e8e3842227c08527a619e42708555097e122c2278351080a51946dc8a030bb61e8495d47478a3a281239dc10d0142050c3a3873b0ed11e0e25186d9052e1d0cb4c47699bd233245114747810a12fc22b80470056280c4c4873b19923bf496792eb02561474421970b1256176c9e08f0e8e773ed41698d8f0076138436c87470bf2163c4de84670c9649522d5d117054514161098a7c87335b8470342fd80ee0bf498982fd0732262436085ab0b7e50b425192550a0a3caca0a87651e6516fe17281428b573bf4a1684a30a0a49521ccc10d05fa0e6427381111c5e441423ec837225e243c49f89cf2b9a0fde244934887331b04273821f1aa60e6477e800d1ef90e666e78e5285fb043425f845705fa01341cc8e5924c60fdc20f8fa887ef498c49a905f298e50547b487651fb10e66026848b089e4e5ca3290bf0bb600ec2aa85bf1f52221c9978ff485fb043417e8e5906023d4a17ec065043e417c5018099054a262403883351f52051417e4301acb2050a10fc02b2621082e023848b13a248147be41119cb200346f440c191660c0203bc10d00ee044406085ab04160fdc770420b809a11f43b48e9b05860ac4270856107321eec04f80a10db2087c01b829709461d0c4b587830aee0ab413c942d08c210fc4098649115a2464410851104160f7c1e5873a873312fc1cc8ee48f070a5c36c83090aee111421a863d04f2204c1ac421f843e37523b4c09f0bd625b22d5c11100ee15ba11dc78d047515be9898ee287331b2c3c2878329e10b0e88c8b7c856b113c235411180ee39dc08880772cb23adc08680c100ee17ac25f968b1932325415a411180ee39dc08680c100ee04443b48dd50d1217ac22b848b008e16ac48489071216445c476866921be1cfc015970b00da04bc0948281077104462f584e712020b940068ddb1942329424580470b5600ac484890712165c2c88b88ed0cd204bc09490df00da09a419c40c19dbe01de08682c3073201dc060810d285a128c92a893d0bd64c4c318811107ee21ecb3e906120be417436a8623009a17ac25f84570ac224643dd81d7223e420c42c885d05620884464888d0aee1a142b782350c921dfc20a882090f7128c019904720f241f414b8a1f05920054371808100a6015443d88cdac4625ea060c8cd127a03047e4407787320b0c08685eb097e115c05084e7094650b403b8623145a26bc08896530c622984b3e8f2a94c3128c0199047197241f479b8297143e0b2400a86e30102014c02a914b10f60c3cb3d9078935f188c4d74a2d8946495428c942d0c4617ac25f8457135e2334783854d2a82286e462891e935f17aca4b493d8bd6150a48ac03300a249e490b82b103ae0bc448a8232923318a405084e72086) (ReplayFast.packedGroup 6 0x176c27986bd29323bc41268082860f075c017808f10a6175c8dd830718ca37f41758e58860f0b94031942d143e188c3a08869132a0c1a3a0d5cd1b650c1e50f829705ca018c43483068b4b075c017808f109643a48dd82e500c6112437186072c0a574c6328dfd05d639644758e57247a38442ad81a9281a55dc2cd801301a21dc478942eb805e023c42689091096214c2eb920d0ad2019ca5385a505d50c463a0807f05ca018c18888630f061af43c782d1808e00bc17284bf08ae4f44b2f895723ea214c425884f1b620b42431d65905ca018c4318c67241d218eb2c965f1cb11e3e1698553241d0c463a0807f0622011c01782e5097e115c66393d12cbe255c8fa88531096213c168c26905a10c466f487830d7a0b94031806d08d20a5c01b84a3143e2db423080830e8610ac02a88690c5618a44bd831102ce0c4c38482ac8f0700bca254741891601fc172806308ae1d04b2c8c6727a2483c429884b109a39642eb94371212573c2a294a70efe176c2cd893302f2070470892dd0ec30e1c05b474189120b940318de919924f4401b8b6d10a610ac31185d72b9a3d4a081c0bf0da501fe036810300fe3ada381d425272101fe081807f20be040c381965f091638ba381c02f011e214c2eb85319a3250b2175d4372b9a573c3b086250c4e232ca49410382064f444298837220a040c03f802f05d64f4442985311cb1087e2f5819726cd040e03f8103043e50b40fdc62302a30bbc87e410380da3b8a03fc10303f601fc0a88d331a6e1c0c3a0840b1c5d1d069e8884f0cd2212c4768853106e34d40178689097e115c245804723ea4fe4035828905021d02381c02f097e115c234905b0e0638bc039810d032e4ec4429884b106e26fc82e92dd053e23141c282b10a9a544c7e44703805e12fc234848b276a043404789fd109617742f488ed20ba1c0c830440b806e128c076415180fe040c795407f83f6102c03f815127a2214c0178531a85a0e0e311954a82a30bac01784e5010e12fc6338c630d9e14c43c784890bb603b400981511cae155412dc3832575054636793d1109a2424425846927260434ac695230f0503b6272808708c2118c29186290e1901fe9e888530bae212c175802f00da12fc234825b00e60434251807300a200dc9e88853005e139c367878f1442176c45d85ef1b4e054485e807f0daa1eec1bd82a913962dacaa581cd0c4603b4a58425b897e115c12d8e548e07569ca48440b83f6040c20593d110a6175ca1686cf0e03188c340440b85d637a212dc6cf042e1e3a0fdc10300da3adc23480770a7e087c039c4e5010e00dc251805108164874b3791cd279a07ec05a807b00fa1c0438180d304b601ca10fc06d043e375229fc06d1ced1016365966086a31fb411c421793761a0a081c53f02060d44251803708c21474a16862b0c46498c2348863080a34cc469810d042e41744b792cf20c23374365964a91a734cc28e846920ba155427085fb23fa22b43e08bed11a6173a431c04d08d210147be93d10c3e49b4429884b021a3f2441b90ed223e075c321d6132aed0d46081942d00da0d4475b453f8c8614fc202905a906b178c39446438c8614fc08188351a66013425f93d11096213487688ed121202a488f82b103ae34dc82e886311df138436a87bb12d615dc27784798c5a11e42ec48b190963ab2431d6a520c121761c280bb2bf920d640e853e8f1306843c4481da7a226fc425473ba0024a8a321c9510a7f01b44588eb68433188c10c44ef8aba22b4a16428393c2395a081c103050638bc0818283080a01b46ea428382f2013425f848b0506009c743853f0a624a84425884d0d7a1b2c47689ff12124184a3384ef0f76270a081c10300da37547178405897e1eba081c4690916040c10e960d00ed040e24584bf08d20434141802702064f42141c06d043e3ada081c64313f901b60368283011611a403b873b10c6040c7d2803b29921d9483b4103811611a4081807710c600eca64826d05ca0a0c245873b080a37fa141c08b08d2040c03b84890e7612fc431914724aa185c399833504da115c40e80b7029a0a0c679481d9f0e554c7b247b18a8e177496294b486a3013431184bf06a10c5eb3e80b68207022c2348077020609b60d28fb482a72864504406d811611a4293806c8227072493b410388d2040c045806c8207149c045846900ee040c7f883170062044c7da81bd02061cec25f8457017e0bdc82d965904da3cd40268152862f044c7da81bd02061cec04284571ece3e2417b8f7f2cb23bfc0268963070e3ebc9828fad0d5e0e6c2518ad685ef0b9449b4127870e013470741138076044c17294c905ee040c2028ff1008e00c425f8457017e24ac20f8e0f23b220d44218909062e0e1c1448281106e01ac4e78d55024e0ce2202c03108ae384c71d80bf070e0a8c707847d007e013440e42f7822600eca6481030e7612fc22b8f671bfe3e2402383870056528449582a3080a15142a788ef08fa3ec47d693f91f5e18049d7411382063fc408182f71caa185c08942f78e763dfc10f8dfe822700a402380bf08ae243441a8bff208d040e39d88630846218c48a811300765324b2c808b02061cec17b885d12c61d9467c87b11fb10bdeb2c84bf19aa3d7c77989ed0586287c14b86bd056257aa089c8630076532448a811300e2)))) (q (q (ReplayFast.packedGroup 6 0x8fc135807f020e041435e848b0c021124172806300da3b8c27087bb13360b0c41384b505621d649698967219e15dc31e932284d7291411fc10700fe11a40278077047e01b429f936d1dc5054e2aa808726da054a11fc107021601fc234804f00ee08fc0158047091601b44e7890912160884334806b02460b940318e77193609ac10084e30c02522a11fc10708d2013c03b806d0aaa1a2473b808702a7138c1068895074612ec92687732731041e083804f00da08fc770810b08d2013c03b821d091601b464a8c9902a63b7a082c02b008e122c22b898508d61cfc4838319020908fe027806d1dc20b44083810b08d2013c03b807f008e122c172806300da115c11f8ee3192a326464d81050d963b9422486070f2e00849828e9a8043181c0d4855b2786166c384802085a32914083c10700fe11a4027807705a20b94031806d1936483c77142d1809e14fa11fc06d0db23b8a083c10b0056011c2458469009e01dc10e807f05ca12fc22b86c1139e2614a67890f120e242c13f88bd11da19a49fc806b020e08fc16887d10dc611241878af106320ac45fe83f30d2d0b4624589cf12120884036826b9dca57cc76f423f80fe013c2348077021609ac023802b0916273c485866900d6048c36094cf121208846ec823f089259443038acd037607043cb833484d71b8c11fc48b139e241c48788bd0d8201b422b8e771dc23b94452941d0562123c74d4157a1d621da085c07f009e01b4537804f00da042c2518dd4821701fc234804f00ee01b473b8dd5085615ba027c04f047e042c03f8157005e4ec442689091332122442590ed16fa0ac425f8197009a4a840f181d7254a277401793b1109a242442588ed097e17ac0cb93670d7a295420282d11c22395c72c8e5b0ac209aa168c02f2762212c4768853106e065c172806308ae0a5c3a182d123720a8c46280bb070a15140bb8ff311de3fda168d0bf1fea46e42b082d1054508660cb878d216a086440d4157805e27741728063009a12fc0478e5510a6212c4268da70bae43b4476890916fa447cb1284050562075c85c90bd11de14c485d410b80fe0c44234810d021600bc047884b21da447c0eb8b7d0562214c41b804d097e115c52a828f067220ac15188c501760e140ab854502ee384219cc4a308565814861431188d204341888e550217122c085431180fe128c2158307805e023c429883721c642ea175c239024650ea168c385253d0a3e2f486cb0e5109ae27087bb08f215da11fc04f00fe0b94031826b047e0a3c234964f021a011c245802f097e47d4a5989fd04fe0b4436585dd1d5e483c9b68dc6851f0b94031848b005e12fc4ab965f296627f43168da721761af436582d3241e42f42bb87bb0fc508fe7a78047091600bc17284bf27a229544ab91f510a6212c427873f04d2330c144883711da08fa135c26b0506596425f845727a22954429884b106e396416989bf1cae2314151854d070a544c7084283acb23952135cf4f05ca018c25f845708d24f4413588531096213436c85d7106e24246f48297006e128c2158743021a10144df8f551ea21eec14f88c5056215342bb8f0f0c7a09e44098b6d2dda452c324877f104109ae52a8f52825b138c147829513ad044636c878e809f0a0c03f802f08d20434047884d1212212c87680a1097e013c4ee9625223e075c088812d1cae23ac2028e5a825b1b645be82b1052e00dc93184a316da11843a1862b0c52147445688b9025a13843e086b6825b589401792a5097e3e9c7f98405031e0224860870d0f221edcb0d8b96822300bc047884b21da447c0eb9625254a2774026884d1212214c2eb84bf08ae11a40888e5918ca38448ba82eb1bf904462518b6d0c461d04088812d080a5734861412d89462db401b84610a3a22b4314862b052e1b8c2fc87910f725a5c2e98445086a4924a1d4111ab9a42fa027c02f08d20434047884d1212213c334884b11da43a442988371132028417284bf08ae04443448307009e04b4245804723ea5244035828905021cfc09483b8825b37a472b84051cb623ac32882090f360a8c3b08e10809f11a425f802f011e214c44c884b21d2213448483070d1221444468837109e0b9422b89a90bca122424591bb18ce31946f48c611bfa139416980ed031e013c00780b903ae5b1411a812d053e0ce4133906904d50c1eb2c803724c6128c5b68cc908c23bf4311862b0c52101428e81671eaa22b445c896f0f221edc3be8f5113e63c3c1ca93a3016d04460178469021a023c426890910a6175c25f84e7060e0c44088848b2d2627f42ed85050aaa16940068fa90a4a421472945a5acbe3d4a282d65f217d0c46b2c84a316da34647a9430788d2043427393931352122c08896590a090a0e188807f060e087401784bf011e27f4a5985a50216212c35e891d21da23b488f94670b520a0c72c40df864a066c06f410b809a00bc25f8457011e27f4a59884b123a43b44768319223e49cca33873f0b521c6408581832d3d169603f8297005e01b425f808f2966212c35e90ed16fa0ac4aec43078912122c8dd804d005e01b425f845708d2023c42590ed16fa447c15881d70b4a0c1c2158dfd1cb61b2c39485e31cae15545f695a10d361f0408c964d083e3842215c6d905ca018c14b80370e8610aa183c5a5005e023c4268909060e) (q (ReplayFast.packedGroup 6 0x644a3845a5a22e20b42d282a2911f409c8a386232b0a00ac1439087008e43fc17147159126098a332ce4b214a258c143860d111e199429085290e2a12242a3908708ae131c02396fb1192210a137c26f05351c5604291470c4618a438b87151e8a42ac6c28d8121520a8427288b90f6e1dbc3588649103d1996a3a92550cca2a3a447c145204e258cac28a628eab1c5c816474daa96231a38bc6c3134d035e76a80d7092a051c3a687550e2e480c331c84b21da214c45e91c70cc51d569018853117a1254aed82930c5a42a402e84df25fa467a3a6c2991c951c5e47f89d72d4119463bf91a681af0a640a380d70ca21c5c8438ed52406212c4df90a48ca3374c71f93d1005e212c4df8e4d0706394a06bc2991c963b548439203109e19a422b80471f360a1c06b82e287074f441c1885284c315fc32882608e47084c3f68a7c8e2f46ec2448ed51c9647fc843435bab0a392a14cc0c706b624dc1ad814705220a647a28715899e151c44280090e2d0a661ad82910532498c38a908885330d6c0a382990522128c8a386231e8a133c49a88ef1f1e00c40f182b705d2217c0554717856e3ef2248cefb092200c4aa589248533128c1ad81470e461834852829112c628ec2a391470c461c5c26793408523128c8a38085006e0144447966900f60a4414c824b021d1c8e0a1835a8e2f151c8a386231e72115c26393408e2b24d47a344919e3a1c8c77d435b86b63b521bfc9351ce90d6e0a3835b2b0e128c01b84912cde36141bf46639afe360c7a282692151174e4ab87ae86b73b540a3835b09233d1426787ae87bb062c2e9435b806e128c032805100fa2db43318afd154a2c8424889770e2e1d543a68e9f0e2a2c541ad8acd07ba2c8a4b1c963204d277e26287ae93bb00dc02b849721aa4c34a418d94828f051c82e49db856237324ddc2b1050e17024d7c495055e2a7a0a3c1471376149c4d749d197221c2422095d308b9051e4d789bb214e27444ca8495228e188c92a89d70d9e3d446d48147217d275e24a863b09ba453442449d1a2a6265418fc03b092a0c7c8a3925528de272e314814d12c1270e178951d2b0526ee82e89c3028626ea4e1c695214d26f626f849500ba120c31c803b0d1d26ee82e89af931a429a02fc49511fe41cc007805f26aa11824cac04f2125263636782448d2b1b3c19cc60d0fc62c32134c6c3057613440e98855222a307461693332a0e1a5413494ab00920ffc438406180c20ce24c2c86100cd25b64a389490f5a4082063d143018e26ca497c6c70842559a3e3c4d121411dd60cb91b087170e2c3e38775097523b625491388d2f0ae434b91048fef0a1ca7b47f5808227ea3f2c2c521c61a5ea6c86968f134f4489287888fbf518c49794168fbb010416294588ec7013c3b1477b8fee1f7c3bd87f50fca30ea3bdc7df0fee30bc3ee8c2a82e7069c0b944b78ef6459404484ba808755fc021448f8ad223b20c0c181091d0cf625a833c85a312dc16844ef8abe13ba4b1c5a1117508c627182308857128c21549618e92276a1a9c34906a5246633c8918900b1b74adf473f897e1cfa38cc0270e31035e01880d684cf0b9c1334567810e159a2abc4c31319117624a8556875711241d5428b80aa0a2a063c45d018d0d4e1a988048d5712c43554959a84e2f724abc73f2116133c79c493d849202021b6c36d02191d8683c90750ec241b2477c10d20351fce10095968d331a6449e89572c8e40aa3f6c5832c663c723f5c20908591f4e61987d318691f9e3f587e70fda1fcc59347e795e61f9c57a469991de1a6481749578bce177c814493d8bde41042f190388d1714b434547f98ff21794831486990d22c42495cbdb20e920a64148a3110411f4e3e98c36924f4b2c01147eb96462c843f58af0874b2b6457683a51621010e65e804322c92476383853c9233157cab543a1982630641d08c1a875f387c4ac83a5075e2b0a48bc413081e1ada48ac9151dae067c74449158342066c7ce475f96de1d7c5b147df8fee457461987df184124365f08c01075e2faa477d0c714291dee3bd91f291db17ac71448d38256010498c47e3a39e17743f148d18bd655ba465c41327b1226e15b9156911746ec7444877a8c62d2442c4869961a1f9c58748638bd63aa2413c4892366566a409d4471e751e3e02088068adb15b40594783911628223bec007254103ae19389de803f007c07547718682112a090c035283604823b1c5e321251d862ee8547258e52d23a0c08f109a242450490928e7f13042628f3e8da7153478646b584365a7a328c89b124d123e265804d091d049e01880bf024d174e3698c29000646c22d2c0bb2759160e0f18960867b12bc19e86b685433614150457383ea15ca2b7c9b51f8d14fe24493828a632d3c42c45058c4626e2247c1d90ec511e64b8846688d71f043db860e8863022406580228773224c43d4339ade21ad218cd14f00722e02188c7bb0bfa1752168cdf7034237fa166c18b1c21086690a884d1212214489185eb271a122410c4283838210c4129426badae44ea11fc525078e4a5a112c4e10aaa23442fc879b0e924aea085c97108c1041ead084492ba62344475955d03fa1d6416693230c7a113a082d395296901fe2a6958e80ef0a0c7a7406d8b06447a027c23f0216013c0368105044a013c23480770216) (ReplayFast.packedGroup 6 0x3adc9308f2b088e4fc41fe905e80070ec406b8003110a136c3ea400381ae0ec400189df24c20cdc9f884db23c618b43678efd1ea6130c01684e8866f013c9308f3a84d335bc134422daba64092001c0d7045a463c82d83b101ae08b483083370276180422081b904a6080c0fe81d72ba634cc4da92610efa013c7938fc51d6613140014337845a035c1d889b50fb63adc02790470f1a024442985d72b9e2614826422d8762035c11683371dca49844ef8f54889b013c84b4337889a013c09d860103721104129820303fa574c8c783370efa498476689df1e79113609d860103721104129820303fa075cae98337136a4984226877d89b625a2226c04f1d96013c79d804f098a1134001c18b1466000c3be43a5898a4a82116c22d0762013c06b918f0276498436783a51cf23b3426d91e32e064fc4316827f1dd20aec4e143a5845a035c1d2918f02765c0c13f92611e9e21549f890ba874b035c1d8804f045a1b3c8c792611e7a02743d7422d8762035c1168ec10f1a22149308e77192a4fc441c8ee2845b0ec406b813b12ee0e94b81827f24c23ccc42a822c92ef1b3c8ee426984d2426a226cf0b13be3a5a1d8c3b101ae185c83a80c72aae199c93090871e8a132c22647578c721d5a2b7c19d031615bc7bd43b18762414a4b1d08508cd254e220860103f10ec61d88ed48fab00dc24b96b516d90ec606b92611e8a0ec40ef90a883f307e40d382548f1f4984207d0750342103c048472397fe214a1d8c0d727e20ec44a89086876349847a2425982760962179c2bb0d86216442f8221238e50bc1d882f2881f103c84689511e951a36b7a96a8881f214c2eb96a8874b013c8354339809e4242198c04f21290986262963083bf0aec8f295c510b21e3a0b5c04f1da5051e9ae809081af0ce401d808501ae051c829844700ba12548a3861904c1051e19c840f01ae051c0b58f2b20a600ec80381e3131a4cbc4c48213028a265c529416b81ae3cac207860d028e035c19c868d200e1fe40f18fb5013229f410986ed03be142ca7c816b208e2cc419883a48d1b103c19c80d7028e401482a8f290bc21a2c83a860d0a161c8a345c5472936569448f440f926e0ce606b8eb712a6051c4b1897701ae1f544ed8447200e1a2c9f58a4d081e075c19c868d028a265cb628a650d820a4c7c1468d838e1a3219cc3390d820a4c82f468b8d1638bc6f38f2b0082187c7be468b89820ce4360868b20b6044c795468b9c62378c71a8197092a1374345884893b71794803495381ae3adc4a9897701ae41844ed860713a1276e4a987d512c6051c06b905b13b61774149905f1b46529a495c92b011d276e0318e2f004e17747958d370082480c394884b0d8243b482f9459135f24b44ed495392c6035c22347d592c6035c4c6428b809e3aca0abc1c10c0e1d9a092c1b902760224065812507224aa414587d512a6055a4c2d3f120bd09660dc825892ef035c830814712ee414c4c2898d088e379c157814514ae265e8038e2f02563df24c6c0c7088d26164bb90530c0e26bc223c04f209909463038243035207d4ac6825104aa111c8b749779d6e414c823895720b5258e06b905292af151c2ee912a917f122431695da9167471c45e90ed04d11ffea3b884b1aed172e24485ca86973f74a3b906a86930d2c1a494408f1f000488a469580aa25ea2d8c4dd2ad914be09d8f9a87d7261461642f18b620ed208bc1b3072a54a482283e5022e14ba030c63b00c1044e013878e81af035c0a388b305e21ffc34a811307d6199c086804f0bca255a1f5c667021a1b3c9c9891110da013c2f29277298e0fac586858f28ea188cb2990711bf23f8a34ac0d712c61a5237ac6f5117d22ce06382f18ffe035c0a382f112ee149c0278e41021a179426088b3021a1b3c9c9890b0cd2013c8a38e53091251fc7c8497785e2035c0a38963009e424408686cf0bca18343814963926e1ffa4abc5431e751c0e51d87029257001438148b38c46525a276d14728ea146424484ec8f5b013c2ee909085e31ffc0a182f08b6330742d8933285e322cc3ff80d70d9e051c2608495228e495431189d7292e177434782870d0225243d682f1144e0ae47ab48b3937a1ffa447cf9121223f741e3906a910b013c76547ff931a035a3f6c5e51c411d5649689968e2f12f484a468f8bba3952332c547110a0024afa45c1856e1702092c54106860492226d0a52cd63f9a1dcc9b91f350a8622b84c70a8e4d0214cc8b30ffd07b62a381970bc24d1a0dbc3e11255035e0a3829901ae06dc24a925503da275c2938495228e188c226849107720a82248d153063d11360a88e5085431c5c7a541ed892a451c314803b1c9607b46f3814504c24cbc10987ed2c0e294a130c4950d1d07b624a925513ae392c30681ed12c609844de94f90e45098624a92550a32451c311831f09223ed40208179262e1d520f6d0af050e26f42268f46836f035c14c81470542392c2938261036e07b404d4261a14a098484343b980822212130c547008e0a1c7cd861720ea1e341dc819f064a210cb7d8489228e4954311851904c10a8606b8299028e19945018e4b0076223c7298525038a18a489f8e45215636140b39569244e1e44150488f80560a1c8139585111e1224037884311263f5ca3a8519210e3e6c22b804716f23f9c0d985a4918f))) (q (q (ReplayFast.packedGroup 6 0x1b5406b40038d860fd2000c00300ea0004251809d024a2db431586290cb607bc3748073088e000c000809d024a01d42518b6d0c5618a432d81ef0dd2414c039c07509462db4314803708c2147410180730c56196c0f781c10c2e1af40fe873f009e09143e485431ce5091602785db0ec635f43b342038382155452085fb09c247f43ca41fd80e6185c0fe83b31d9107f6039861706fe128c0178b6d0c461af49b941ef88821e6c384860710461d140b34125813a000430b81ef024a0a2c75a412583de02740008617110a07bc0008617013a3b24092926106fd07be0f781fd013a111a0fec1ef024a498404e800100061af482590551e5200bc22b856f0126214c90685d70d061e1483086d512a641647e3854d00cd07be092809d066e07bc04e908683df04949308001000607f44a881ee83fb04949308f45024a093400081b90276128c01b800300ea1ba412284410c02094c0fe820309f250ec4f392a8849b000c09284e1000206e409d84a3006e01d46c284ef285a18ac32f879913ce005c07b85211c9107be7a383b11df61b544a98ead1e963c34494884a824b0274000861704d207bc14581ef0002185c134809d024a000c12686bd009e0ed20f7c09d00061af409281ef04d2013c3e487ad212509a604e812500060934000861704d23ad47648ed71db239d476d84570a8e0faa134c003049a0274134904b20aa207482b424d894600dc028824c84d3049433193d0848b1ce46ce8c4311650496000861704d23adc134812500061b5404e84a30002185c122426980e60274092873f00061b543ae86bd0f91049600186d500e6027400086170d7a103400186d500e60274251800120a604941d889510771049603a8125210e09a485341259b0a04921dacecf1d9a39cc1da8ed0881b3b747648ed71db239d43c2845709961f6a1dcd0891072423a1d8cefb1e8e0ec47a6433793be0cda1d9c5d31e710bce46291b084d342947a283dd1fcd000601b800300020144251824d80fa197ca1642478bba151c2764175809e3b3209cc1690045000604e8001088e0004829409d80060274b81813902ea191c8a14175892e015c24281751365027632f91428003031c00186bd09460274374824d0002091c333926316da188c4ed804f1df239cc0cd9186848f000c04e86e9049a000449b89e080031f4425186bd009e0004333926316da188c13481d3048e41c2134c04f1da2322c1d995cc848f074c4dc8f968003013c35e84a3006e01d40008fb522a6451c92a889702f2197c315865b0a321bd40a68081127a047c3d2824710461efc20683af0ec10006027906b009e3b2c02789771116426c134800101220bcc88a424d894641d412683b91e8e199c9318b6d1cea141477d43b9a0ea093425180030d7a1e341dc8fb52aae05e436943b9849a41d404e8f4b2d5224fc79c84571cea1e3c7a4424da0ea182c12684a316da188c33383b91da9093630590750006027437484a3006e01d435e8915049a3ed4aab914724aa197c315865b0dea0534040893d023e1e9412388230f7e103c84490af1f3a3fa435990ac881f1e347f58872849b0274126840e8c1702748a992630c16103e844840f1d91182e9319153049b027483a824d1db61a3476b424da0ea103c6c58d87215e30b430582f30121027600184a30daa25b404e824d0cce2db44ed862300061b5435e804f1ce626347a1424d8f46276c25189691f6a451c32f844d1282020449e824d083a091c61249e193b625a673b804f12ee3cf204ec96d00061b5435e84a3009e278404e906b16da188c3338885009e25a44c6c7870d0e252490693d092d326e47cc409d80061af404e86d5009e25a400186d5131a128c49b824493c3128c931915313be09124c6c04f12ee42424b6c96d1e891b4e369887292db128c001896d131a199c5b686231daa41d436a86bd005e023c42985d70d0e1e1c4dc8fa2931b278400186d5126e263476b496d93da41d48a980030daa3b7420e92631dae1af44b649eda4c6278683a80030d7a477485249db809e3cc248ac1791f6a24524e1c8612c39091602782451da5263683a87a3055e1e3455449758c164daa4b4d06d12ea41f2130c4c104c122ce30593d0876b1314a5a8547076a241a445c08f04d3212c8768853117a471c6b5826890ab023c305c8531166212a297c78520b50e4e7a789df1dbd000e49b8002849b17a419c400380063adc12680030726450c31193f127a2214c2eb95cd20bd0e4e1268003088d09360019052848b00dc0278ecd191a323c0aa824d239a3b42001c24500050e0e26284c11cf509360278975098a39ca001c4a300063b52065c1c1006e118428e8b6d0c521d9c4568795049a0e4c08f400380062db4311802d0195000e001838311163b5a1c1c02f07062db2065d5b3011d000e06580031daa0ec6366897e819714bc00186cd0ad2182c7cd87850ad21b3401b87d101961e1436687d10ad23b547f3818b076120e63c286cd0da300bc8ef460b8fa241d43c382af0c15091600186d10489182e3d18c06819706e44da80cb226e1d7430592670f3e30d23edc54727950ec65398b2303721e8a001c0030762035c93080c70ef91f56787966b1e65000e1d88003018e013c26295570cce424402786171fba59ac835477d809e3cea274c04f1e79000e00183b101ae) (ReplayFast.packedGroup 6 0x7e060812d0266079400f8063206a4ecc0ad93b310a2448c4468853106e009c0cb810b0bd607a47d490f703ae49fc6ab41e9807a1254aed863f28de065c2f594d5217e430c29c86e3229607a419b89e483d31254a3785370a7200f4aed86390c7e5354a608793045a3fd42e181e92a81056e42689091096240c0ad41e990421464324846483cb12547718139abb60174043803b24aa025c13c8139149904ce198812d8182538c06084e7003e15a40318901009e04cc0f48885016a363c04c82d30db2154c0f2820f260204b418793bf06fa0f5c30a8869212d07a6086804f120215a4273888502e726c4306817283cb0b4c2a984e51b1e381c2118059042a1dac2098917061e15dc33c86770c9a09da0b9d4f9028a298c0b7c12b1f2104ce060801f021a24041698133021a4ecc1698901004e065c42891230216013c0b790931fba425c03f95412a2a1b7422787bb00e214643bf843f10421954324845e82df4ecc429883709ca424c0b4c2090ac25432099d3b3004e065c428888d109a2424891884b1206042c27284c10a8e52144d4829d0a3212243c588c508b204cc0eb96a1017104ce2a384c1009e43dc1198235026a16ec28d812907e61274489401f8ad204cc0b781731dc64fac1658ea1149a509c26f805d010e00ec8a98fb5003e008c28a816928de121c325947482e73b8c30b915304da425422b84bf008e3fd4b3581311f1905be19893eb0562455c901415b898217742a38782826b13042ee85b88267018c08840c1849a03040ad816f1b5a3b8c013804f0082131410e8063212a36c46d993d110a6212c4278851051e175c87686692246430c6ad80a708921b8c0eb81330c0204d40b98ff503ca07a402790951b66430c0b98ff50a9a11249e8884b092a36c410e81eb076623120f5c04f212a36cc0b98ff5017e0674300844927a2213c94388530bae009c27586830ae23f020f4c54d27a2214489188531132212ca5b95150cfa2314514916104c505ce30084db0dc612542b0940925a6175429c8537219a1ee445686750eae19ba09ac027051e430c30081d71b6201047d48719136a3fd40c581e5026a06e483d878d05fe01fa09ac21d04a6048c034916116fe13ac5bd4133898a01049e8884b21da029c6ad83fb0562009c14790c3089236c410e90bf03d60af48519203109e19a44298899004e01a412f8361067620ec09981351ddd05be1b68027009e010426280c100c60c341d8920310a6212c41b90ed1ab6029c15881d71ad20d1c849874103d2255c2448fdd20d6069c151838502e605bc2b2801308c50c361b5830c876728948b091f48763009c027828f212d0db6126836d00c62214186c4dd092a1c7c186437f8bba1c0a1b6c04f049a018c765836b8db2138424a88490c761c7c29c8537125a1ac451c87c1219a22b433743478dba1cea0adc0c1049a3d4c02780631cee056c79d8cc9061b1b6424a830d0ea9056e0ad8027009e3bf479d8cc9061a26d47aa8f0f0316042a0adc027009e067408583b11e75042e2f4878511da0b1a060c24d02b6042c81a93c50bd601042628ee3004e030408993b52766065c24488512542448c0eb8ff51f5242fc01e85611d1e0cdc83d410b82b61314126804f00c60d1c1b5810d120222140138113276a4ecc0cb848910960b1c9b390ed0d7a356c15885531f22424c84b803d09c2113c4b5863702150dae031824d06d6137436c84950e3e480c69383bc86d73aa42b480630bd60dac27387d10d96185436c8b0c86d7326c1b54347809e0d1c08680c11d950d1e01484c5068e067475680c1058e212c8768d5b05621b642a9830d206d0d1e75484dd005213142f5812b032651cc244871f068e10141b5c30d1dc90d1e020890712162444876866910da51640348239056209fc20a86d9061d056e126804f00c6056c1a3836b1cfa3c8c7818f41186217ac01e88512246550428c849508c10dae0278f3b00c609341da836a868f3d4c3be806306d9056e1bf815b1ea50cde3c690b52292206a0adc77d02b639ac656830d10823c520adc337076a0e7c1d986d902b50cde19b836b032e32c4420834686d715a42738c7d1cda17ac1d986d9061a0daa19bc337076b21041d8ccc907610cde2b484e718fa39b47348e710bd606b419b8a70876731f41868e7e87630c347aa437f9ea6013c79d836d89ce03542b48f1f199205142f5812b14c60cde1868614849b018c126803b299209b419b804f06da13141bf436d9fea0a2c7ee43379ea60a2c79d84bf0fa90936126806306da0cda1bfd66b13c90db69e29035278a0a2c08643379ea6013c79d831780c60a2e24a91470c524954042884913ae1abc4b0424d849a3eec2f5804f051618c424a8fdc85173eec145804f1fba04ac01480d50bd615a4787804128e64c64244914724aa1ccc7fa8ff30a5614dc424428b80e215447b2424d8516093418b42998ac206aa126c4c5097e3cec1268f1e8517018c18b878d0516043448081990c6212241b6863527190a2e8bb878d049a12548a392550c46146434289452246230481b90351a420c32134c495269109362f584950c6109162ed86308407151cad241fd8d824772092c6c1295d03062f5812b0b661054756884d1212213c334884b21da00b402084c52b5e01a4a7882b1216d01e602880c1053201e204ec7d100e7)) (q (ReplayFast.packedGroup 6 0x480a09ac155026a066c7a88f530356009c13086c10a1212248dd8f1f12463bf20d5cf5304c21b040f981ab1eaa4f442f1940083e71b040138509091246ec7998efd136e477c7aa83250efe181c22486e3075620941bb917d0742305a0cdc155026a066c1fe90be8337066c1fe80411bce3ea430f90348337018c1fe819b03e61b2c0d590c283e70ff401381ab106a430a0cdc26103e61b2c6f390c30d7a181c2248797066a07e427580b71f521ffc192819b16ee3fd20fcc4490c0e009c05b87ff24063fd40d4812c83e701040138991091246ec05b8db31f521ffc22e819b0e523fd495085db0bc606a49e181f30b52430c28e853d0dc62e0a0d5c6070dc627420adc65123bd055673b87f51dc504d676f8f4f02670ff485d412d909e19a442590ed00821c6c94441058a4a5b32030c40903c9007e00f80611c5d025686c812c80c3007c223801f00c20a4c24a95db0c7e18e4a3784df00ba021c2b48063020a04cc09a803b228e495418f86490c8e25843b789bd0abe12ec13c87790ee6008c07380e9012a0a9c1f281552b12355a0aac063041e4c8c97f843b20c21b2c3e94135820a1254aed862d28de15a49f58a4d056204740aa81ab03f204d41f781fc82ab2934099946f041217144e090071f92155c82f413582b607e40bc81fc820b1254a37852d2bb618b402e85690922055410f905f020a566c1588eb70dde3a1ca079582820b417c08282b103f2243c45e9582820b355c0eb81f91212241c4268903020a04d44908eba843f01749cf8faa83fb2424487884d117a3a1cac18ebc82ab15a424884952bb618fca3784df00ba07d490981fd208e069c0aa954d119d07f682f81fd1d6d07e612694b520b9055699381548357139c2b487f903f218340a2899714c505565a9853d0ac605c2082ce871d6d018600f8105062e0182099c5eb200d041600f81051e55042e524919d148d041600f8061092a451c311905f2b9a04cc49f406189ce018c030815509ba3adc0138105196a3c5c0cb810b20c218ec49686d50d621eec06b41058082131401384dd00c6401c9da93b3043e122442586bd0e3e43b44d780a880c301840aa81051d6e3cac01384c5008206ac31d8fc903160e9416381d71f4241820d5c4c5004e139c7e6818b058e09da082c1ab0b4239bc7499463049a0412030c06302aa13741298eb7004e3cac14e8d43125a1254030828f0a650a7601383d3051e418213bc07320c1094e12981ab8b4209340d542538a8e177426085a109ba018c6438e6f00820934a5a8907109218ec496852d21da240c05485b705621aea126c4e70d7a1b2c06b421782da417a0aad05f02da3caa00fc01f02aa067e0278e4082ab007c0aa8215003e0554a71801f02aa018c72c819f03d7139c06e8e20833f509c52694db068607ac26f80870a7a144c383870b2c0105560318155033d06aea5a8909109a24aa0cfc30d1cb1055610b81550c2e142c3608e211bd20d94708415582aa130c4f2966b1c21055610b819f0ad2136c2b081ab0d1212548a392550c5205520cfc19f049a37946f68ddf0f1a063436087b0849b067c26182530bba1b041264253a0f259ac70a424d8986092e2798909048f445c871419f84da130ca7c849524aa146436088d10ad213cc484924b048e067c70d8e91032646220cfc19f2cf1091e6fb8e01293637ca10bcdd507fa37a2092c5dd1cad03061628fbd0012420a05ec1d9065d007e00f80bd024a030410ac4950271030600f84e700c602f4092821508d203740608ea883f3137c02e8a4d03f215b408e81ea83f306b410281f8842b509ca6d83430d1207ac29e870b0e0e293428984df010e58020fcc59902b607ae24a946e83d304acb6241e5a3e61de425b40f781ee0dd4b6e898a82b700f489f85210a79049605e81250fea056c30b850b1e3e1b0426194f11212492c2f58f0f2a82146424a925482b704943fa84c302b61b0478f85eb29e224249258221056a3cca0adc4c304da1f520aad31b2d7501c68a98071066a05344b086f50a561e941cd92710a220ebc12584330886249a098c6e3092a14e429b90cd115a19bc187863f2295049605e846901821fd473b40c18d82130c013808f23be0554429884b109a1e2c3c085d7117a20dc48495b7243613cca5a821708b6116414f82a311c223f415f898f127627c43198692817b139c060815b08ae0034245812504da185c36084c3169604c49a782b1053e48fc05e4131a0f259ac7f9412582b6122c06081250262139c00684570d82130c5a58ee1269e0ac4167812d03c904c60ad80c1024a139c00684570d82130c098820129724d3c00c82b121b207967de854d1d3504c622b848b0261056e27380c10d8204942618ecb01320a940ad810d1202594ca568fb882b703040928ecb01320a9413680bd127e44bc01d809702f257e40ad40bd8d82139c34080bd1f71056e2618fe10d82130c2ee970d048d04c65a58ee0825b0804a5c8019041a138c2b08e432c9a32f438387f2824b009c09289e509ce022c06e810d087a1b0402784c31c7a176c2f485dd2126425c100939d297207e437181b9007e3f744e481311f2102c614f82a305620e1405892b1003241ba060c0c1009e3cec36084c3025a0434a788907026743b43ee412d8986013c3fa8e7304da185c785966b1e61030602783fd1e75) (ReplayFast.packedGroup 6 0x138400f40b38166003c12741abaae238e20b9ce29091e589a0b0c12b2069057e3a7801682631b646fd4125898a04c2038c12500e104c62608dec80430e1c0ec85ab10b24e3c003815f0545007e3dd86d50d61005e0108e2f0262005c010801f088e034e01d8f950076017404384951bce4954aed946f0a3a09e429c80232d86034a098c1310042005c149844682ab021c2aa934f08f60e8a098c0170042013c82693eb0562417c75b813127a1005e010801f02aa111c03188ff1092125400780170e92118492d89d682ab00847958021042d04b60e09194803f008400f905a80430084096819e82731c8c6bb412d80c60c3409680210271054e0ec8a3c8273125409c8e591bd211f4871412d80c60c34031801f0042395409681531bd207ac72c415382aa37a2096c0211cb209046ea40cd8fda395a038c68f1cb9008600f802100e204b40318153019a058402780631e761b6401d808509ca0b4c7038d8f0aa600647da80ed084e51d4325823682c313a42738111021a108c4d8804f0fc605ca066c1530672149c086803b1066013c0a280cd03660584116812b118e41aa0a9c989067104b60a98070820f4edc41640f7a23202a2038c021003e01c407b8099054a04b4293898902c200ec9978989020e0434095804f028a296c192906a82c30cd42918734820f013c7cb8f85020e3d82096cfb502f202641528161021a013c84d86c108fa04b44d894f9016242647c981d70bca4e4c09587ee82c309b404c82a5025b013c84d906d1fbe041e23e957c81ef008410a807180e206aa066c22d009e221c7ee40718042007c03840a790ae2ffc4374071814e01c401d88330f6612545018de7066a051406680f7007620cc05b81071f5206cc09588c681ef451c3118a03007620cc19a86c101ee52547a840f78d820104b8290791f4e221c1804071814e018c03890bb1e9e4d84a53890721da27e485c407180e240c2053c06309b600ec0428495228e495438f8623014e03dc41985970aaa147425d88ad0eda1dccb6181070986087426d95cd2ca624fc2ed85ef21da51e491a853903ae08446cd834d03963d52083cff51f52221c7a940f7a1761fd47a740a7814e033601d87b3206a1fd478f40a7814e01c61368070814f3c843fa903a80e312548a3862b0c52495401d80850c2e01c2010c0a70042087c00f80630222041c16980cd01ee0434169804f067206bc09681d7212607a47c8412d8ab606bc0278aab0032003c01f81711ad23e442b3934d270103de086804f212624c47ee40cd809e033410482252121033609684a9021a021c02783390d5e089406681d7009e3a1c429884b1ad23f7441b90e924b6257cabe81611f2241ac05d803d038e03da112c555010e1abc2728aab24020064007925b08c2119c901864b0cba22b442985770a2e175c2e18962825b04342728087009e009c11282090ac22aac900800f212204b492d934c844b0434043804f0672093424491bb1f6e0892126c0870d5e04340278027025a0894066c17902fa3edc67e803d0a4a394c07b80cd115908960278e8710a621347ee8837121255f4202906b044a425a096c04f11d658d44fe4107814e0a4c010c21f009e029c00f81530042043419c8f3b009e041c7439215235e05f44474107809e1314425884d21da24244fc8d9b080a424c0eb88eb212d00860538153009e3cec053801f043e054c19c8063009e010426280272406214c425883721da366c0eb8021091246ec7c881072126518c3218fdc820f013c6b484c50db213842aa85fb020e1a6c84b81190d965a9c8ef8fdd0efe107c4ce92ba80431314901884b21da366c0eb804f1ad21b64013922913fa1b2c2ed9097089223ac3cb812d212600840e0834a843f087c05341af8a4a156c0d783c72539087e442815380c60c3209ac1c1087a17ec9ce40a7803e029c09a8339110a054c10f422d809e3e4210fc10d0662139c06e4153809e425410f8153009e2654901884d121235a47c886c1294e176c3b18933212e3f7437189c92b69087e8dd81fd8912597a0fcd307127d07ce0fa80b0826b029c00f813483971b8c2fc914b134104d60e5813483d317940f441cb80c6072c24a95db0c72137c04394d508ba12eca37867b0e0e21120e5c06302aa137c04394d508ba12ec24a95db0c7218fc316946f1bce168429c85370cf61dbc3b981f3004e072c9018853109e20dc94390351f5204ac14f82b11aae1714b04947d0b29072e01384e70986037436091df2406214c42688bd12121a4ca5385db0fae0dec3fd903703961b8c21f822c83e73b8c27380dd1d51055624a95db0c72137c04394d508ba12eca37942729b60d0c48e867a826b42ec76f8133804e4fac158808f0263214c42688bd1212560c45f89ce814f06ac09a801f02aa029c7a78f5302621b040138de7028a3c7c77e812b031e299423b86e31ea904c62fd86c1004e4f448ef88530efe20dc52091a703823c3cabe8f32814f0554031813303e60ff42aa8041098a136c24a871f2406212c42690ed121256bc05382b103ae40d4202801d218612ec2fc922b0f721efc09886a283e70ff42aa84db0bf647f402084c5092a480c42590ed014e075c91a85d10a6e007425d8773115a19ec231863927ad04ce0998154826b04d40d5c04f1e76013c0b69094826b007c09a419ba556))))) (q (q (q (ReplayFast.packedGroup 6 0x188c0cf802f0a461474047885310a2213414b86d90c521d0c44c888d12121c4420280f302e641ac08793a31f31043e3c8819502bd03ce92d896f140e284c39e83251f3101c62518016802b005c06980151726139c070830d110900861c280bb1c1d00560cd802100e2005c27380e101a649dc042803709460a5c16486d9285a287c00a92550102108c3a1856500a6043c1c0883d0ce60c3c35686a9097501c60cd802100e2139c06982ad002e038401b830d09460a5c36c810d02ea06bc3a1878d02d603cc0f386230cea0ddc4068ba683cf1e340cc823b0d0a222449f80ed225e49fc18440f38f1a066400b8b6f175207540f3862304ba52c40798be283cf1e340cc801709ce038406980370476079c444838501da51741bb882882d705d448084e70f46185461a86cb02d506be0278ebe8337034c21580168043034c00b93f1002e00dc01088331109008600b9659033604340278ecb24ee531c0bc906b1e763f7426280208337013c0cd40d3818e0cc402780d2833f491419a852328d105ce2f2909281a705cc0698143018e005ca16862325663b2a0cdc0170cce3b2a0b9c0c7002e59640b98ecb08fa438c79d4173947e005c0fe8b6c82bf03b4486858f11ad034e02780c72122013c069815e82df1b3c03740d3809e031c069801702de596436084c309ce0004510810c82df031c06984e7002e5964000829109ce005c00089010e3a3aca069c0c701a60ce20afc0c72129034e0638331009e031c069810d002e057caab861708fa438c1518f0b070e3cc20afc04f018e3cec02780c707fa3b2a09bd3d11d7d034e06985eb018e013c09b90510a863d0209bc5eb002e5c34a1640d381a6031c19840d38d82034a076c415086a111417540d3818e034c04c82a5098617ac02784f31212492c11080ed056a3cc2076c4c30bd6092a069c0c7098617ac2798909222e013c51090e31ce5031e0638016819b188c5b6406faa12213448485eb09e612a4037407190c63b7a037c017006e54240cb925c802f01bc0278e41002e13140f480d2802f033400b8070819b013c03781e91c81030e6388ded18da25d47004017802e1ebc06940738a9e3842038c07100de067a038c06f00e603346ea807100be01c400b82e509ce03b406181bf013604dc06b80750dd2125450191470c52066a09bc06f0bc6395a092d0ed05e101c60378071002e150c0378125002e37b46f585dd04d2525a099c2b72aa21a02066c06f00e6375400b85bf049a0332076c0170a86034e0378de8819b136c03781ea818701bc0664073892a0a4caed862d00de005c3678073137a376c77691e680e701bc6ea946f00ba04dc8a3803b010e186492a896109be157c25d87790ee61dbc311939f0a6e576c03780170d9e0b94069863f0c8e192418f8279097203a4073809b054e1a041f285d72b12243c6ab8809103e05cca538e5880df030c0af806f01da01cc02f888480e7030c037804f1d96005c0af80c300de05bc1c180ed00e650d448482210d9e04ca0b7c04f018601bc07682931d9503b6061822d00df01bc0af816f0e7e005c02786cf01da1224278890b0cd2204a0cdc65b03de0a9a0b7c49501db451c311823680df066c149801705ca24dc0d780a1009e139c477803b02be1b3c6b4909301da13042f29393050e525c244890b0c4619a4729816f00dd06be273815f0c1a057c03981af1212005c02786cf21264244417837f0daa425a0cdc15f137a087a0afc21102be093c47f803f002e08a406186cf033639da127c2110452030c00b86cf1dc60b8473b422d802e1b3c25e8ee28453057c1168016842308440af8229049b00ec145849508c21c3c37e8a81014108de00b86cf134d08a60af801700761254231862b0c52118404284db05ca0c64112c14d0a5619ec28784ba843f005c027821e82bf005c027815f043f1b3c38b42178a323a920afc0c3009e3b2c0af82118b7e005a0afc15f002e013c36787f11e75066e26287f682bf00ac0cd804f02be4244480804f09ce23bc27080170d9e08444a185d721ba243cb7c91988423005c02786cf0d02188c8a39475091214648cc89092496445caa081691fb9066e0af82f7002d057e44280c382be009c04580c3009e005cb5f8f3a82bf057c00b8027011e2134484808b0186013c17284e7035e1d8c06b844d0daa425415c819a835f005c02791cb286901ce00b82e509ce25e4039875c82bf022c0af84e30186005c9018853238e013c36781af0142043484a8d69016a53f491d82b1082a1084958909726021eec368877f0b0d06be043801704020cc40d785550746225423d959b044a0164b6a41af8402009c02786cf29fa0ac484887cf212e1b5439d415f8186057a0cdc6cf29f9057e00b9203109a2424613819b0c46138c427866910a6471c367828729fa48ec1588211042e0432099c9d70e023e2a061c0170266057c901884f0cd2212c8768853238e1b3c0d788ff001e12540618462835f009c7a984c50e52366c143923b0452105410f9034826704cc00b93eb05620a4c36781ae845b4fac36789ba843f00ac26280411b36095c3944217a27608bc01f82e284231b2426194fd0562209c4c841eb9cb2005c6f486c9098a479c4fd95b10c5a00fc894946a83d3017447f801705ca125413d41cba64e02e20b0c1611f5106bea7e8ee2803f) (q (ReplayFast.packedGroup 6 0x49dca638053291a05e4193821302060aec1b2410393123df482e904d02063f221bbd4c706ed0dd60c8832508362dd41ba8b7286fb075c51e437782a60b0207ad28501ea4be458585f70ff60f2c2de4107947a02a44ec81d7020e21621bad1a108061dc21b6c41b05ba0db2199c02b00820a1c9164117866a1cc439b9536802f06cc807849f24aa147401d83c50c525b8c50188ad0f2a0e5400b95270bee1bb4199811686db0e7c10e81d914ea1f64558436b8476221c160436585ba29d21b0c2bb050e3ecc20d90c8819f033c76f435f89a6120ca21800f290d0d6e31183c4863f075ca7d43158c061e72067c0c706720d6c73b80cf1baa3adc020831f1f660a1c1b04247848e2162067ce77043a1a241af831509a61b9424c84fb1fca176c6ea8ee11dca1f7c35f87ab1d360224067838b028a3a2c0958b5086c3216c2448669237613d4171431586be375477081e30dca374410e849f2dc60514745812b06c23b942f386bf0f561bdc59c8b5102f20c521b0c6e50c06140a1afc6e51b690d6e063835b1cee3adc0a089351d950d6e063927b018e0ce410e8689094a06dc3728297010258ec1a5c97b070228aa19cc0a12062028419c80ed06963d3c8a9849f00763ed41e284610d722e240bc862b0a5614341a6905b1f4a424485c86b31fe10d3626989d50c8e11fa1a5c0a1067203b437296fd22a63e9485c861704da41dc92f8ff0868f1b9493b84a5052e24f4281433981423b7a198c4a52bbd02860508ea906720cc219dc5f7082e162c3fd43399e3e034c19bc653066e401c1c68e20866f585406943319d520cc478f80d3066e52344c4803b1f6a4cbc0bc8fbb200e40747b986b320650cde24484a51c4212cc80343319d52034c18ec6e5093e140c170d2550b1e3ed2029c6e5015e00cc14b8053220106de37291b68283127c88189d329ae17dc32396da81b3127c14b86e5143e014e040805500a62332050c5270141032e8f28858814339dc05080c70196031c30284891baa140c35e86e505c23ada065c4890c0a140c3728075291a465cae3868924f614d4881803711d2197c03e808100aa0504a2a8c9b1d163adc77080cb05760abc76080d9064a0c745ea40d9908e03642d340a18a4e031c05081b71cee375418fc4b31d6d06de30286e5093e140a00ac015036d0c5e00a835a860700543da4301802a239217fc0151005046e00a811a85e30054ac242eb802a264a167c01518b50b2e00a8d00859300546c642c7802a41d2160c0151fcd0afe00a902c857b00546c042b5802a3a9a14ec0151b390a3e00a8d8484f700542464277802a34ba134c0151dad099e00a90b084cb005476c4261802a40aa12ec015214d095e00a8e4e84a700547ce424f802a3a22126c0151f45092e00a8f70847700547cd4237802a42a2116c015216508a600a8e50844700548174221802a42aa10fc0151afd086600a8d82842300547b14203802a3fb20fec0151fd107be00a8fee83d700547ed41e9802a422a0f3c0151c7d06be00a8ec8833f0054843419b802a35820bac015211d05ce00a8e4a82df0054716416b802a317a0afc015192504de00a8f44815b00547a340a18cce028473b91970cce3b2c25286050a061b9435e948d2b8e199c75b8ee11dca0aec452894d129e2554b8088f110c2519c2d780ac8247149c063410fad66274a086c033293e46dc18194e481e7134c01d86eb1f6903b600a90a481c3005482940d3802a409a063c0151da9028600a8ed50cce409a038c897155901be47c833a802f156c00b404f8d2241f200bc1b30b35005606384e7002e005400080a101a60434070804f00e21b3c0b7806f2122128c205926316da338c311964a81c3139c00b801500022214148806f809e01bc79d40cd89ca0824507937a80df027c2738017002a0004069806f019a022c07089dd01da05bc1c940ed81c2005c00a80d30d122612070c0cd009e131400a87af20990336063806f110a03342f5854300e10336066801500de013c826804f02e6150a066c015009e4134848804f09ce005c00a80010142034c6b485cb2d3101c60278015209901be2738017002a0004063810c802b005c06993f1002e59643be801701a64fc400a8071009e066c086806f0d96425c038819b021a005427380d3009e542442689091332122403786bd002e214c41b884b032e21448918203052e1d0c90d84c521da43a460f94e1111a2264480856901da0e7c070803700ca10fc066862310361dfc41487590c922014a1d812304720a7c41882b104ce113c6b940cd85ca0194a5885190af616042a5867d005e0a7c41892dd04ca0b0415e835f113e0e3a038c01701a64fc400a819b021a01c406686cb05ca005c0328b6d005e188c04795c510a60af42eb8899106e1a1441882a304ca0d7c45083ce819b005c07980cd0d0103ce26289490bae483448793fb0122088c27940ed802e034c9f88015002e596406980f3009e03b4798842b021a240410c84a9225503b600a804f01e6022c00b84e701c2034c01b82ad021e1af40af8d49026e1cf421584a3052e00bc428810d12025714446819701da572a0afc015098a034c00b821908560432087c56901160ab455286dd0f465b7c55440f38672013c00b96591e76131400b801503360434027808b09ce03840698037055a01c45b691bb08c2) (ReplayFast.packedGroup 6 0xb04b3580fd099a07ca058c1652cb205cc01580ed046e031c06e80d302f60b1c10982c11d4207d40d3819f01621d4422b84c9115e3b9c12e4213831615340498853109620dca19829f2a92067a0f9c19f284e09720bdd5050272214c160883703e503fe0e291bb0a4a122407f416581c208dc3619105225e24fc87e8623285a12f40b9415d804e4714047412797f25a0c85e40b7816e401a02fc05f024e0dbc070889b27a1049e1b7812705ca018c02f8173005e480c0208853109620dc87682a3061a067c22b84cb223e20ac46281d702ba111c160412780be1c849f8819f024e10ac0694127809a132c22b802f27a22734429884b058220dc87692d5088d02fe00084d7248502de82d96c920b9017e1b7805f018e02dc0708001042605ca05bc52701da00ec136915329920f3c160823b058e05cc0b2804105bd017e093805f016e02fcb798299005605ec05f8d37200e018c14c82fb008200ec24f96e505160f1492a85db209a18ac318845709960b0c362810d05623f24202856503623df44cb852b03260dd428896fe85f700ac82d8935050e4244224840a853339547108e2f015630e41dc8e56842700ac0bdc28713560fdc20540b78286135c01d809f0dbe02bcb6188331f6a36d42808043016e0df419382130b222a0c53c83a914ed017e0938ea900be3b7c0bd8935015630e47658ee11dca124c878417b82f6049a0f3c2b1080905ee75b80bf893e271202fc12700be3adc49a83ef1d95017e0938ea90e421b7c6ea96e31d160514095805f1d820ab41928b3d248a0cd43988b4080bf1c846ea86df00be3a6c0bd930f017e12242d197071dc1017e3908dd500821b7c64b81b5074a017c7708ecb13f2115c2d28858824f031c09380ed03ce4fc41e7819f126a03820f3c0d3057a05cc020836b058e0a2c0cf81e708ae132c12e810d05820a6411d8145062e0df417d436b82e6034c285914f06d50f3e5c993f1058e067c265966b058253e43b2823a824f050c01d80d310660b1c093817306ca0b0444382f904760f3c12e436581a6262411d8145062e0d92093c03b10660b1c9f8932f1312067c160812704750ee672d90f109120ee41b944498c4629fa223c8c51056217415144458ac25882221c45709960bca220c1b124ed079ea4d891f21da27e423881e6887f1e1440d443d8e2658fa036c0bf02f6076403643f3849228421a6c03b14fe521c315931d06990926019927707e6092493740d78d7a1b3406b442b88560002219c00104ad109e0878000883f18ec18f437fa36e01d401b963706fe285a207c4030cee0bb2206c1b927f9102e1318a0b1fa10ee636d83b8880b127c4fa84d7007a0ed41e2867908d64b7a1dcc4d70f7617f41dc43d38d3a0f4c2e786fb0a1a4bca201c0890ab612ea089c4cf1c8e044c84d43fda13e5b2484d43fba50e27aa1fac5190a690fce24d90d081570adc0f184cf0de602aa1f2c04107c90fbe36b89d487d714ecb2d851e87cb0a1c4be82e2877f0efc39343ab89ae275424983aa869301d41a484932e0d0f4e2fb8555254e53ea101c22d058e0be410143cf89c2165a093c457024d0f2e4a291232d0906061c38180877b19e433b847886db02bc390836c8773266c2e484b511e6270c2ea43b5807a127c1e2915b08c10ece04280af0076025c89882a5039e0e3c1d083b1893e495214cc4e1053103d6b7980f4875713f436d860e86a30d4434243a5811206d42fb84170a0e496a1d1d18301210e86b74931a82e302ec0b88177085a29621cdd1252a110e562b48197102d050601b8a1702820dfa1c9c2dd152d0e3e26a910e87171b84b0f4383832a1e1c8e84381858a4da208bc18f05fd03d608b80f486ff124ca4389cb08c50df692283350e6e51d21bbc5611a3646a21bad2d11b3504369b78859271d014e08684a500a50db608680d886c306f4a094101ad521e3408040ff805603fa19dc4d5067501e61ea8078818313440604095a0260252071c7d101c50d7e01796e6869b12641a6435380ca265a1a5c4d10fc90cce4f180ec863f124c1af431386820d4a176c5230e19038e34480e2859f1dbc3cf41b7800a4e2a041c10f094214d401b95d101064404372829706261a520b5c16f02d60b3c42a41258946577a08bc6e5006a440414b84a5036e01541a58080820f075c8ba85828187023c429884b117a43b42688c1d024a4ccc3d4831f0185037e46a8853109e226494380df04e64e8a081c6050a0503d614b84a50dca06dc040850306961814b1d40cba32e000200bc339019e08740818377019606cc2ad80f506ee0c7410e868905ba041c1c6821d06ee0c7408b8c67002d041e0a281b309a2265c7be8e2f00820b14083411783661a2408b836105760db41438fb30666217c09591c71f0e106c176436d86c2087471c83751bf90d8610e8145132e3df446386c48197040c1bb80cb06c20e340a98e1086c302bc0a98fc881970ddc1b081c9282a032c6fe838d1ef9032e1b6837f1c220764065933286db38bc7e480bf02f64abc2d18519082e41721b0c31d06da37f47c383611ef90db61be836d06ff04ac199436d86fa0aec3448e3906da38421bece2f1f921b1442b88670f8d0dde0a982c1131206cc0b9821d028a0c5c11d833301c20d94419801306fa1e9a1b2c1b3058e045c4634103843a1a241bb8653094a))) (q (ReplayFast.packedGroup 6 0x1c8400e83311f51020602a801d010208ec092808101a6020400e823b058a28f49b481d901da4c2c1604081810200d48818623094200bc87188a921ba098c13f807d007e09d2040c01d006e440c32293131f21015602a8081018602dcb59805f217d02de02a80810152007406a80d924f6017c85d90bf2696051a054c05f20bd020600e808103be03847be900724f60e0482d408180aa00040f981e880ab00742d080cb01023df425091030a6a49ec311851920b602dc2a3842714964134474812100aa017c82f801d1efa34dc0319433127e19fc88490610d8a182421b82588103032c05480bd03be020406a40d980be3ea2040c01d084e440c311803709425bcc7d4909527a204ec1ee885301023fd444c827f064658aa06ac05f206902f605480cb003a440c31181d3017a49ec05fc05f217502f67d48fa5017e3dca054c0cb2386017c041c01d1f5214d493d85192d9242ea037c0270082007442188592d9d0136120813900be009c020801d046e3ea485f84cf009a12bc0378ff50106044c81a8f5d03ae14c40914083a37613dc082406f846e42fc00e8fa9004e464cb7190ba809b42fc02688771fe9013600e8fa9009a08fc85d404da17e133c6d78db3003a3ea411b80270082201c81a9265076a430c89b878920f5007600e80cb0926134c27e85db01520134041812b0082063c00e8469005a3a1c425884f10a243b43349287111a4564b1f8069230a08cc6d8827b05020a240ee81e100dd020e05480831cb2032c00e8493009a02f48e18e56817b02a40418e590196523487a8e548153032c1f7801c810700749f88241019600746d780d50281013604182412069007602f8083003a40d40b68083003a388400e80cb0106035402680a9200e1c8406c40a9805a08f2026c01d0106407200ec0cb0106035408f801d0d1202a405e804d01b2390205ec275003902a600e84d1008202f498480a8817b0b1400ec02d029e007405e84cb009a017c089d0bb100e42fa05ec01d029e032c02f8112803b053c08f816500be032c01680d5217602f400e93b1071e212c427866902ae39641d0853482af43b45be82b1005a063c265804d2542075c2b08457019604ac9c18069091209fc37280df292605c483d414f823e032c0a7815709aa15542fb816500be396421e84890dca5c1a0b2c05f2129055e0a7818f00be055c84f8e47099e078c115415780be013430f90be829f047c0c780cb005a5ac439090bf12b64252089d09f07fa0fd408940bda17602f47fa411f80be047c0ab802d029e359c6b1885482af047c84a814f831e46fa08fd05f26264132065c05f048208da041c0cb0106030a027c04f20f1020e0418041005a047c02f814f02ae42ec310905a82af0904756814f00be226c82f414f80be047c24f95d1029e067475688512246090486186910d7242fa0a7c05f060d05263e68b25082a46749fa87e6828f269486141239b36260c26890be823f181408f91a70efe127c01681030d7a477a08fc05f026a048c24f8083008200b408f8621034e3f2209ac49f0d71048e0168183011a212c0c18083008243a487692b503ae053c8ac8605093e27d4041806501aa007408f84d52e0e1554a7d8fe50d7a430c3f4834f067e261c0a4828320f5047e85f90e71fe9032e0b68083805a022c04180cb0d12048c0b9811f04423e7c147813505ca018c0ab411f851e0b9403186bf136e0b1c08f897f01da07040a3858d0ecd051e4db82c70d7e0704520825d0f560d2a08fc9b7058e1afc08f877f0f0a03b4a348e9d0c4608b208fc9b7058e1afc01b828f05ca018c01682970946047cb6c839104364742065c0830187017c11b408380be020c0b58e5909425acc29a810f03ee42fc28c88e9212a032c85d819d0a8e2be49a385a9028d020e0418c6118ca25d4717849f01860592041c02d01061284065821282d712240b58229042908b610d9186845307dc041c689010507de172806300be36cc88180370c460a34114860502061af48c3817903ee086a114c05f021e4254b5990bf005a42ec0ce8547088508560b58489005a032c10a805f2176417c04796b31096199485f4215891205ac065802d042707cc82d81e9033a0dfc2a38443209907ce51b81d283d35acc82e40cb805a032c302948d0b6a140c26b86bd03d207cc82e8905212507cea4685b509ae181428186bd03d2032c01681f30436084c15d862108de01347ee4213a09a3f2422b880e83e71af4302802d02b507a6302802d217e023c881885324da188c2eb8ff50ca21a1a0b5c48902d604e4061c02d01aa027c0618e2f034f18144a5416b8912059409c8e2f18c231944ba41659caa574409c8e5b0d7e25fa09cc05f1cb104d687a80ec824700040b5822881fb27a415f40f984c208b423a81e881bb06740c5821081631b0c25e40a789c65ab2010c137046e0594b2c81730162008406980dd282a26241638365014d008607e82c7282a031cb2c8173004e04d412e80f9033e115c0238123047656d4160958d004252fa091c4cd0486394c29282c10c46167c2a793410d7e088207cd415018e04d412e82bd29b63a8452682c103ae368411d8329027a149407c40fd8246596409c82c111ba094411d89b70441029e16080a7047502c60b28237016203f40068215033d03f607680fd02f7185c16340fd941a) (q (ReplayFast.packedGroup 6 0x2f422081531fe1000e00b80a900be001c85d82bb0d86134402090b901da02f400189390156424445a81d703b243b47f88d5b27760fcc72a4017800e007404f80170082017c11b90bf0bee012482f86e512b90126172805f046e02f403381c5037e06cc0e490351fea41ec02483f30de24252033c05f046e010485f80bd082e49dc72c852500761ecc0b083e48083133c020806d00ce02f48a98071020e366c42c885b112619a407f407180da019c02f8007071a42ea033c041000e007404f8333017e02f4020801d000e0ccc02f80af00ce417a036c041000e00740368333017a071403880af24ee38ba036c041099e017c00380bd22a601b472a90bb206249dc0f181c3015641da036c06d00be49ec0338e5880db001c076926302e50106020806d2d8602f2036c041000e007404f80170082020405e805f1fea01b4079909480db153c02080bd016e01b429380d4808302a405e8081000e0874060804106da3952020c0c10102030c37380bd016e00a404d80408187020405e80c1016e030c014809b0dca010204dc2e502f2064404d82a50d89030e04080bd0182078c10e805f000e030c37280531cc21eac35f967f01c5030e10e805f000e014c72f40c180be001c85d800720b60e3406080071c62091c21440c1810202f41f9824703c6001c21488a7209d02ae20d80aa817f005c06140bd80be001c00e809f019e3b8a05bc0071f4a017c0338fa881570aeca8540a9800e02fc04f8007003a0ce2040c00701da01c602f823700cf001c04f801d002d012681a8e5920f63ea47fa898120bd0106020840702561224b0786f6801717343bb93f2800f002c003804900ce01c402f80811cb2194ca7c914f212a3fd40c0907a8103017c0338007009201c4057905f050e00ac49a840b08924252038c05f001601c40338e591f5204ac04083e520bd0206033800b00e239647d488d3217e087402480ab000d01c6005821d0092001c1b6804900ce001c93b8081016e027c05480bd1f5241ec19282dd056e129403840bdade6001a05bc1b100be3fd2040c049000e0fcc033800b0a9a0364036816480cf002c0a980670102012405b80bd0d8a110406540bd816e02f400384d50016012406080cb82da38ba060c4a1048a48e205ec00b20ba151c0f180c0816f002c024967d0d8a02dc3458007009202bc2b4834d2626424a05bc00b000e0124344821d015715a41d9408180ce002c10e8049000e15a47e4806f815e108a033c38d0016001c03380ab1872395c4d28e5a80cf0b940038049293e49dc153914f03620fcc49a8fdc809b157c99b400b8092017c005806700de15342a38ff5009a42fa037c049000e017c037905f06c2585483d909508ae132c13694a11fe901be024805f00de396430b8049000e454c06c805f20f600ec24f8b890d723fd40c290be80df0124003805f0ad249dcae384a502f206f486181270d9a21ca033c0490016185c0058067010201bc05b84d10092001c2b48e390492571c835812706c502de15d82e509a2017c04f8fb310b2232416e89ac80df019c0248007001615342a3838d00dd02060338049000e002cb54893f21da3ecc040854d0a8e01be0379557009a395a040d6a9127e43b47d98049000e50cc040851922ee0402040c5351c8200eca43406f9c225acc7f940678092002c02a800b09a2012400391530ad20e7c3c6806700de14640a68fb506fa20040bc8081095a15342a381351fe5020622b8a1d064a3df4b0a8f9080df01241d8800680cf09b4024400b81aa0124003800b066e4072005c0672066151c06a84570015019e0248007093e495428c803b078a188c06a805f0ad213544d283b3206e401c3c2867f071a2514710912324ee5bbc91c40558c2e1b12025c91f127e19fc139861c809300740248ea900963b840f1854700be0304771404b800e007402f8ee321c644bc49f95f3134a3b92024c01d00be3b8c00380491baa5acc4e991031dc23b2c31189bf127e19fcae38ee48093001c00e805f1dc60124770854700aa127c0254055803a3b8477186091dca1afc3d580551d6e00747708ee31dca1eac35f86e50291012e00e850309fa134c765970110b21b947d98eb68093001c35c849f000f001c00e80c68017019c45790e2800f001c0bd800704da030c268966b0581001e0058007009215a4211400b80160b1c0038049018608ec26882c50eca05cc02080f6801759f4024400781a653e406182c1000e0024268800b000f1534268810d00ce001c44096288093038406184d10d86086410f91e704ea4c4c34b81330b8228f4a55804b00920ffc14288708017002c972405580820aec68e404d834a50443b4401d848200741b780c2803b007484a80c3009a585482f404d803a425403780c300aa01344ea84990dc25234861934b2175007602a804d00de020401392a51fea158400e8fa90996010406184d5016e146429290bb2766065c42892a12246075c9968e8f017a0dda05bc0c3003a3ea4041c03d05b1020602a8e5880df015472c8dad00aa013406184d5003a009c7d48db1206a26d42ff918f1fea42ecb2a884d09fa1224249806f0996425202ac08100aa030c39080b7010640d205ec5fd2185020e040801d00aa030c3908fa92206128493d80830c4642ec85f950909aa214c27f85d71ff902de02a80810186) (ReplayFast.packedGroup 6 0x13626c8087096a1aac02685d88227472472c410d89b216d2083c3cb1ff103a610794ec81cf1fac4e340e3836a0792030c4d90412390cb5780612561032626c856104120c42058d14f007202bc5c040ab8a8e50cc025405382ba030a000c0530001028e01084e5013d026e219805304ad022e26c85852562562412a407980ca0512037c34104d5007600e8e5e80ab0214043810080a7596404f4017802e012624f934902a2017c024821d009e15a434480af00aa0ecc029814702761784a9e86310926048a02ac049043a013c2b480530d8a028c0274053815e59f421140498092014c01d8b89021a0154b3e80b1020d0156029803b1712013c071878d00aa041c057809b027d0156029803b1712038c02782ef2d51014e0278053015615a4037807900a901be037810680f3013c0c6878d0a9a00ec24f83c50116495431186bd0a32583c03c40ab82663eec0558361026e028e3c6803b01370d6c1b440538d86013c029809b0f1a028c055854d031a022a055cfbb22a60502051c04f00a6026cb54894321ba01240518127050e21ea04dc6c30092044c143803b093e0f1431181b70135028e02781870a9a1b0c3c6808b893e21ca029c6c30092185c086803b13de0f12027c04f0092030c058805e809f0c7400340498d12027c029809f0092022c361809f0942451c31190fd128a448c027810480a70d1c029408b813e128404581fb228d022e10e809f06da017a027c09f24ee05e404586170d72555c19c95c7009e1e34439854d0a8e049204dc0e317121ae487e813703f241e2040c089081d01e62fa8578804707b4082401f8d42521200ac173013e021c0558015003e0084272966f004601e4147840e80f303b410e8117013621448918853106e02ac0118519290a027c272816904b9008e0558519051e008c076823b05823ab42a6832f005a0582011c09f2cde021c055925b0476097497782c0803f05cc10e80c70522027a00ac079058e00548a780c6802b00542ed8173013e0144043803523a602ac28c965900f20b1c29285210a52008407680e111760a3c0cb95092696530445c884b10a2088416090e922461eec2a6857f0efe008c0eb8163070a24644b88637003d008e147809f0042139427785d4802b00840b9809f0156146403c82c70a4a0204a60801505920b2c2a693e2802b02040b980ab013e0144043803523a6005447d8970802b05cc055809f0a520144043803523a601e41638081298254fc292808b0e0a053401180e901ce0324051801526024c0c32084f904f9005603c82c702e6027c0288087006a022c05585250a520204a608705029a008c07480e72a7e5964154839d02ca0052051d6591846028c98182a907c205961f4843b0f3d05360b9861b285902060b980ab0a32149404080ec81df53540cd409b81265424016825280f30e7c10e807902e6008404f80ab2cb20144272809b029a246c8b182a70b8e02648f9816503aa1d7a04dc0ef013e05ac0558519013505aeb2c831881df087404f9659073e03bc18c816a81df008410e80ef0c2a1eec04f8037010e1394028965901560e7c0b282af02e205b4397881122c620640a686792d1a1ac40e8827917b603a4011416d813e59641cf82af0f760144a9f821d006e02ac0b6817b03a20eb42c3924682f70144218968d0ab247cc382933c82e30144a9f84e52cb20e7c4e3844b251a20541b883792e0642740f2875f03aa08c40e840ef8042027c028953f043a00dcb2c839f01de112c94683d881df087404f80212cb202ac1cf81710f461cbc8b187b7103205341bd874706060abc0e88b6916ca03bc5ed4171843a027cb2c80ab073e05b40bd8319073e087418182af03a205c20bdc89d2d1905c61d68b6516d203be077822f165905b604f965901560e7c48d816b03aa0abc1d6416b813e4c844414079843a05cc04f80ab2cb205ac4c494c724ee00cc2c9913100f20e7c055891b013e0ebc1cb864f0ff905ae0638195005e024c42985d7113220dc2f8802f2d0d05960ca819904d10586a14884f044e0fea001c0030415055e00187d482a7000c787414f800637ba0a4c0031bc5051e0018f008283000c779413f80063bd209dc0031ded04e60018f40826f000c784413380063c1a093c0031bbd04960018f108247000c77c412180063cea08fc0031bd5044e0018de4821b000c6f0410780063c5a082c0031e3d04060018e7681ff000c77e40f780063d4a079c0031e65038e0018f1881b3000c6f640d580063c6a067c0031bb9032e0018df08187000c6f440c18006331a05fc003199102f60018cc4816f000c66140ad833a0bfa010c003004102ae01b84a308c102a615585a6813f000c09b409b81da031c040c1ed04b901de05a84e305a61b749df92b1061e0a54980407180063d42033c01d00921af4033850280db000c7aa406780061b1c3018f548093012402fc0031e55012669b813e803b007482d800300ed007672a80030d860b943448049015a007416e83ed293e49dc15c8f21054e0f5455d8ab10dc210847ac404980a2005c26c8041894a00dc8818a2f00f9007600180ad1cf24f4442985d7146e43f200bc0030d120082003cf4f0007010402f8007017a005c07680a92172087400183b320b5000e003801700be42ec001838d1ca9000e0038017000641dc054805f2176)))) (q (q (ReplayFast.packedGroup 6 0x65c2f081ed109644e428c94330e561e2c3c0808308b6002422c883f002e03fa00ec7ab0f0a1f442d0849f0dca012c085872a802f4e0447a827a8017005c07b40058186002c002801d035a0182005c01d02e60014005808b024a01fc0398e21032e036c02d407389b20524add81f5034602cc8aa400b803a0494045800502e6002c03f87490dfe1d14a6a8c7318a631644df893f10963fe4a848c791c4218240fa8573034609541df85a6803b0074030c07300c100760458125059a007400281b901b601fc02dc2a914d900760898e211c22022c00594bd024a0b34002808700fe036c2f081db0552051ca84814110a62144519877f106e223405d82a3046a0e1420a83e307ce0ca4078826f053e0b9c543400580e604940028dff003a214c9b5401d824a01cc0028dff005a01fc00e8e30800b0494039807f0126016c0028df52392380a002c09300e6049402d8173000a00b475688531096175c06589bf06e6117c311918705d2051a049cdfd024a3ab4429802d0126002c03f8e33003b05cc002801d2a95024e0928ead109605cc00589bf083e3902045ce5500e701cc6fe96e302e501ce0678173001601fc06d811301b2047471081170116075c092821b005a024c42590e900e647048e28e168117198430284d9256217cc045832d0d4a07040544117824a01fc71a81172b6a382208ec12525de384206cc07f1c5e0494016817327be38840c7809310a6471c2eb80cf1cb2036436183150355033e0b980cf25263882067c147019e0494016818f0126214c2eb811325de384406cc125000a396c36683830d065a7471c40cf82e613643018f2e819705cc002800b00fe38cc73190fd003b188c24f845e800b05cc24f800b1cae00140a380cb003a1af436186cd029e399c3018b98803b032c72c8125000a149400e845701b23884302810d019e00b4ada815b024d03660a382fd028e049400e84630026009404788531096471ca9194331c2206ac0a3812500160074234800511d21494065807f01b606d418a87a7025a0aa4934818f16e216b45b3401d9c8205cc26980cb001601fc00e80d900ba124ca37850d023900760a8801d0c5a13340a386c323cd047629e811d03950076005831e800b036c6ea80cb003a05cc0028197059a388402d80c300fe052202dc01d032e3884166817902e601fc0a682d109b2268c0fa801900b6540a002c0cb003a05cc28c80050126212c42891230226151c4df857b06e65b2c061400582a2032c00e800b000a395c0a38547099a4d420a8c0cb1cb1053606d8101033a033a0a4c4d90ae6268c0fa96aa823f0d141aa829b0e85044e0058e5681970dbc0b940918d9a547a005c0db1baa006c7108015093e006c71080150716006c710801500fe002c0a480cb291a4d2c08f400b829a021c00d8e21002a17dc0a886d70d7a051c00588530bae1a0c3bf87fb02f2044a005c01b1c420054a0f80911c2205e4005833a82a3006c71080152e0e053600d8e2100fe396c72a934b1c5d051e03f8e2e8017006c710801526d65424048801d02f20f1c2fb8315019e4dec005837a8283065c1cd857c826b1dbc88e40e5810e0392096ce05125e380a092c0db1ba9045e0a4816f08ae11cc71540dd83ca081c20492b081b7036c06e8099054a018206ec0c30a4e388400a849f01b9036e06d8e2e820f02141fc925480c339540308e3881bb149c1708e212832005206dc5bf1caa0bdc71090191f6a06c470880db020e396a06dc17301b6127c370911081b705cc1b7811680c305cc061806107a238ba030c0db1bfa01846ea80dd03421e34061817309b2021c01e84bb0a8a049428c857f124a175c1ad8684824b05cc06d80831bf9036e0308dd503421e34061817309b200b475691d110a6214436686c3106e448c72d8e592afa38440648e572936499471040618f1a018449285d701b61a0a03fc17307a2030a030c1730186136403f85db0a0201843728e2e80c305cc06184d900fe176c28086bd0f1a021c0308683127e3304708838f141a395ca4d8e2080ff030c03f81251c2206645068e2080c305cc06180dd1baa3ed406d8179128e251489181250bb601841b9941880c324fc0b980c3025a395c00d8e2100c217b47088e5b0a9a21aca198e58825b2514891893f0186526ca918e21141a3842092c17301861e3403f857d1c22151c0308e5681b705cc06186bd01b5037601781a10f1a05cc061809323a2214c42886cd0d8620dc8918e5b1cb219e4abe8e11024a032471089f71cad006e09a801a812b155426a91fd082e1434992401b813e03744ac801b0042080430084e3284e08349a7809506ae10449284095840216149a7801b012a0b6a06ec01b00410256300801b0ea6008200dd36d126e05549cf801926da006c096895901ba07fc04a412da73e016402e820112ce493c0a3401ba4c2050400d8965025a05ca00dc55d096a23ec9cf801b001e0a3c15e88ad08ce364c4b841478c024e120a0c86b12b104fe06380ed03160b0206ec0dd0277088407086cd018e03b43c291da81bb0c0410d80dd04a504b69b68087051e088406380e1057a1b34143920310a6175c8e382f5083a0b1c09d80ed24b604b209dc6830f0a088209bc40107820792099d12d206d049625a84b1134607d400c92b102ee1024b2641178092053a058c0b10449) (q (ReplayFast.packedGroup 6 0xcaa026c00305ca018c16986d90aa60154461804d0872000c16986d90aa60ab4185406d8006019c02a82e50016018c02d84e505a61b642a98e0702b202d4027880b001e0a941eb95a3058e000c27286990c22025c09b8ac880cf002c035800300160124172806300421394169804f00cd007e013801e809b000c3b982e500c6139443c87c30c7a0132035c6d90041019e6c782070261018600184e50f6e19e435b405f8526067a02ac00305ca002c03180210dba0b4c2a984e5009e381c6c78055040e433202dc00b0041015e0018711117218dc43c4055ad02000a027c00306860d3c10287e0809b000c0f887e08093000c077800d0c5e0a7201cd1d50b0100c600d81cd003a0024018403587be073a018c0a70005002600180230072002402482d7006250c4064801d09c61584104801b01ca013408c968f02ee079474781b10792051452b800502560d4c099803509e90126001803900461584024848901ca1a7c8884049800600e416b80232862032400e85610412138c00d80e50d3e013408c968f02ee079474783c9093e05140028b3f17ee0d4c36690368073000c10484e3256100d69a58fa48063001c0018561014a082427185f729f64f4c9bd87c508f619dca8980e30129008e00184e30046390c3a881b501b9008e001801b0ac2082427180cd006200ec14981192d1e05dc0d881e5197a0d3c16b8445213a185492a86d5004500c6001801d003608246bd8561019a138c90080a505260464b478179006204ec0018759041a4c0a018c003003600741048d7b0ac2033414981192d1e05dc01a82d505ae138c90080a500620dec30a86d510420454216844b06e2039c0ea909d007a03ea01ac3cd240d00c6001801b0ac2033400e829302325a3c0bc87bb0275008e2bb864b08cd0076001800b0042138c1048d9680170f440014009a026000a003c0870007000c04f80092dc6001a004c0090202000c04f9153015e017c02480f72de6001405f80bd007215a401582870016098c448912f03ce0a7a005c35b013d0026005800900460482004c003013e00c400e800880630fbc04f40238006027c01887d1006a002426b80832dca499428c802300b500d63e88457013e1b9405f80bd00060f6c14b84a500b64b8c2a384c7086a0e2418740318ad2000c04f8031000a0cc41ed860f09aa59d2018c09f00ca0dbc004401d806a015c880400b813e002c001810500be006c0388547003a58dc25085352206048428c862308ae131c253933f00da50e407b401d803601c402f8003000a480c42988510bae448c00e806d20fe085c30e401d813e25cc004400b80be4d2c0368003013e020c4d2851903da01c2001c0030016001a008d33b0d05002e07f800b020200b404f8031003a004426a804f134a14d488196750a32188c756885310a2448c996954b20c1002e018809f2de6002a027c07f002100c604f801106de018200ec179033a49dc080401180e2000c003801d0022027c018800913a604e402780490201013e06a8123013e002429a85191e0900c604f801d00060eac0088120803b00440908011003a00c420f809e8063027c004810f024100760018006802300740088519098e115c001800701fe151c027806d0bbe00c40829429020200ec30b8b8902ad013e04f86db09ae1464018928f020900c600180070a8e03fc0c985e1143615ea00ec4570006001c07b80ff013e0124080872b1161004604f80030a6a00741b7809e8007027c035800309ae107cb72849f0bb6181407f8011017a01c409080bf009e041422b84c7020e14d40188101000a063c9e8804702560e8c429884b03ae0c9c41b8446802303fc04f80032dca181424f806b0022022402a8be708c2086c2c780ea809f027c26b80bd017e0fe2001c073020a019c07b807501fe013c04f8101000a00a424f800300d601c406f80f3020201cc002800301ee3b1c0a981b52581013e2b4804e80eb15a407f818f009e0402033c09f2206188c250806501ee15a407a806700920404017c02f26e501ce07b807300ea048402f809f0c0a124c26984fb0d7a109c25e800480eb03dc22b807300d603fc02f8071043a0284016809f0c0a1b0cada91df0ca2054a039c09f0dca027c24f8102809f013c04f406b80d601cc04f80850942006c0a2807f000a000c0028027013e17dc2aa84d523fa36d44cf86bd00ea096a042d48d013d01ce04f96b100c101ae04f84d5020201ac240806080d7027c08080730aaa027c26a8055097619dc2fb810123fa00ec1a4969905da124c035841680ff006c0824073810a0fcc93b806b839236d42fb855509aa290c1e94061813e007424f948c803b001c004c0f7001604041af80610042002400e805b00d61b84372906080b7016c038406badb601c2030c49f0041016e2fe806c80a7009c9d88851111a213c33488531132175c425819700b60114034806b0512109447388e311ee2194030823302124ec442588f700a612ac415406184f650cc2a585490ad61a1431388a2808b0114144835d04bd0116022842480b70d9c094845480a750cc13d401d801603dc17282b90725005e09494fe801303dc004800b00a60402004c0f700160404002805f004200240108547004e127c00e961500da0484ae894330eea0412004c0c1016e151c01386bf00da127cae881052762) (ReplayFast.packedGroup 6 0x2c04e405980160c6202bc00b0285000e149800280ab576c0014053ab1a000a028cd570005013e005845080972934001404989ca000a022c00b01c1010e00582768073002c14d402f80a2000a015c1f50005009600f80070072006424f800d00820014311802b050e54bc77286e1134a3b842a380251d96115c263874c804b000c31182932bb63b8c32686c3099a280499f401f803e00e476f8003001a001c0208005050e00643118039004a024424f84d91fca3b92012c02b0e2a22da00fc0070082001400c800f8c4621d2003c00b000600e400c849f001a010426c802520c23f943708f2f134a176c017905b0016000c10e8145000a0d4c08f83950086009c9d885b310a2223411981d707e2011400f851908c2003c05c800b20ba002c003802727622144891884b072a08741a98d3313ee1e04025804905522cb45a181cd0236159423d8b468097002c2a3943320990126005905e808b000c00585b3004e4ec4428888d04660fc40eb91231096240c20a86230e5a4184699862b0c520a4caed946f0c9214b45a980450a8e27dc0ed877f10421ea48be85b7242213347e740458016009c9d8884f0cd2214c44c8d3d1a82419c022805305020b8a017c0030016009483089a509b2127c7f28039001a010400280830a3200bc75b801f8016007c82e402f8016416a012c025005e1f4401c8019001a087431180492dca183c00380030016127c02080190c46003401c802f004a012436b811f0c5613643e882cf1a66087400288fb076a0aa41a981450a5e2d12024c00b1d7a41940cb843e804b002c017849f004a5c1c36b905e804b002c017849f237600e400c800d0082001431180251d7a419c7c193d10bce063c095885310a2175c44683510d010096001800b000e127c3e88d33007200643158629001a0874020862309b21b5ca61811f02ce0bb425d846111720aa400980251d6e023c28b88530a82175c1a1834f08a61a143ad87cb0efe1a9a017c00b00723adc35f80190c4600ba01cc003000e3ed424f801909b2506431592550b1e0dbc31480b0801b00e401f80030072006c0208005001a0064311849f2222043435e80490cd63b2c77082a11dbd012600180390036127ca0c8609003244440868041000a003432395db1d963b847728ee301563b7a01cc041000a00347548003093e50642ed84d909fe1b8400c86bd0c4649541708fb50a3205e481b90310f0a00e2020c00309b20144020400d8006002c26c804908ae127c006900700364994086905d06de418482d905f0e56012a006c0030032127c31184d906de13fc370800d021a480c1d388532186551485d40498006002c00c849f0c4644441b786472bb641341d390948033000c26c849f08be13fc37083c5001e2a841b780490006002c2e3922f00310126001800b00de585a021c00b1d6d00fe005893680330064338401d80160aa200cc5c723c100361d390348017002c00c800d00360972006c00b0042000c005805f00160074160800b01a6000c005800d2cb20014013817d011a21448918853106e2264147801904ba0084023845705ca018c01f91b9054608ec1c3803d058e010c110968501da394c29281c70c464bc2021c003007a1b641698061089e451431b83bd12e21ef200cc00300160034b2c8005004e01242a780190086115c26380d302fa0bca021c0550016067a00cc00b0042000c024854f05ca002c031800d1c0e363c00c800f03ae010c6d082c7051e08ec8aa813d08190126005801d0581010e0c4838710fe058a01fc00d003a1ad2006c00307a201ac00180c7001a0b94027400d8006010c0018057007e007402480fd01320a941638203001a016a024c003007e01241728063003a016202dc8ef05f207aa02bc003007e01241728063003a015c07c805985a6363c70380b500b601641ac876b08260c3c2bb864d0cb2451a02bc0030087538c010403f8042000c271831300920b9403180e9041a0d641698589058e0074a7180771b1e075c703803f00ba1e1c00786f90262568ca36841500860064b2c800500ce0e1c7dd802b00da1e8c0fe891900e20eec192821101f614a4290805680e3236446d88df244a44bc86e8925128a4cb40a5968680db000c00e8fbb058e5964002898911f60844095832514061e845a64067876e56f446c405d84460bac0ba81ef02fe115c16f82a3049a22ac4c4887d1d8a099a02dc34325d9015600194e300b50076001801d05ca002c027c06302220082026c0070269007600580210006015416986d9003a017431d8d570b622b9c2bb401d80060b94005806305a61b642a984e5009e01341cc855b00aa5964002801d00da01c42bb86b70c7a19e4039807f25f6019c10381f100ea10e420c874b01a6067c11d853f018d01fe00180730db20b4c02a804d0ab60074036807100160f0c03ac6130ef60882039c0030db20b4c2728055009a156c00e806d00e21adc33c85770aa60b9403187250cae22e43d080d1036a15d41828a4f061101c68b888cb00cd01b600186d905a6015400e804d0016154c3098003000e13942ad82e500c64aea033d5110005013600e800b0042000c03680670016015434c861105ca018c27282d30db2154c027833d009a15dc31e8071067e10e41b887a3058e0794564407180060154172806303e20d6421784012a2e))) (q (q (ReplayFast.packedGroup 4 0x9c4013875906f23ed404c80351041012632c864d08c5011e00380208087001c022804308420882021c21d01323ed40278015043a000c03c802f14bd00e600380c6804f019401c4005804e0012012c025000901062518004806f00dc002403380660012000c0010089004eacc8012807b15a4056402f80060bc2013c02f00f50096017807c8017002c02240238036026a00fc003049d0066001824a802f000c11d40138092014c0d4855b0102100c00980d108ce167433b804c801b001c0224003801a067c0018020801f0054069400d80b2031c00780450032034c00a8027008e115c14393d110a6213c41b8669002e01a4097802101da086400681970442016c01182c12a960a7c8dc92dd0c4a189c15980c4801f011400c80d3002a003c729400180020014013801b0016477a00cc01922a60004002804708d246ec2448041004a00f40dd801b07d6007a020c00502be487c021402586420c6ca2d401f9ca618ac31485250376059c2ce92270146013200cd153018e008401e801b00b6006431180ed00020014023801b27a221448918045243e1224110825d0cda119200cc001000a0064143804480334f444298899000200140138262801b480c8998090800f00340208005004a009c00f93b110a6226400390f30031002e00580d680b7) (ReplayFast.packedGroup 3 0x64c2f68015084204ac0088238801700143c280450d9a009c00d800d0bbe151c893800b0d0604fc49f802b137e012c0d7400d8036008c132802923bd002e02282650d9a475a002c007001600140018079001a295c013801c801b00bc069400b800a003400d80070a4e002c010801704ba0a3c01c801324060a1c89a82c110960ac46d081d700a2548c0cf4005806e01042308463004a0014024865f0082003c00d851d153a001c019800b00aa00745fb8bfb180a11b40cf400f800e003a019c0330f65009e0038027007e034a013c0070086011c00b805b002a0874022800300f232a402b86d50f76002401d80490aee)) (q (ReplayFast.packedGroup 2 0x140008007002a000c10e8021005e01e40058031001204fc528400b800a000410e80070006005403c802f0c1a22ec5314001800e0004005801b0042016c110400b800e034a000c007000a03b401380450f0a002c00f934b00020062005c0450d9a009c001800b001a0ad4016803d2b5100363c280450d9a) (ReplayFast.packedGroup 0 0x4e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43459 : (runProg 6 (evenMask 217) (s43459,get4 s43459 0) p43459).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3895 := (m.poolC true [7] [4, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4607 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [24, 58] 1 0 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [58] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h18 h21 h22 h38 h44 h54 h72 h82 h85 h98 h102 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u53 := (R u54 (R u37 (R u21 Z2710 21) 37) 54)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s43459 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3293,Z7391,(R u1 Z3 1)⟩,⟨Z759,Z4299,Z759,Z759⟩,⟨(R u91 Z1580 91),(R Z5492 u22 22),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2471,Z6759,Z2471,Z2471⟩⟩,⟨⟨(R Z192 u72 72),Z3449,Z7721,(R Z192 u72 72)⟩,⟨(R u18 Z992 18),(R (R Z4781 u8 8) u72 72),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R Z1813 u97 97),Z6038,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u54 (R (R (R Z2776 u22 22) u38 38) u53 53) 54),Z6902,(R u54 (R (R (R Z2776 u22 22) u38 38) u53 53) 54),(R u54 (R (R (R Z2776 u22 22) u38 38) u53 53) 54)⟩⟩,⟨⟨Z512,Z3666,Z512,Z512⟩,⟨Z1238,(R (R Z4872 u8 8) u72 72),Z1238,Z1238⟩,⟨(R (R Z2061 u72 72) u102 102),Z6264,(R (R Z2061 u72 72) u102 102),(R (R Z2061 u72 72) u102 102)⟩,⟨(R u121 Z2936 121),Z7048,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z675,Z3874,Z675,Z675⟩,⟨(R u91 Z1430 91),Z5146,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2355 u38 38),(R (R Z6602 u44 44) u108 108),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u54 Z3166 54),Z7233,(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3312,Z7456,(R u65 Z31 65)⟩,⟨Z780,Z4502,Z780,Z780⟩,⟨Z1626,Z5734,Z1626,Z1626⟩,⟨(R Z2537 u97 97),(R (R Z6786 u44 44) u108 108),(R Z2537 u97 97),(R Z2537 u97 97)⟩⟩,⟨⟨Z317,Z3510,Z7790,Z317⟩,⟨(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R (R (R Z4804 u8 8) u22 22) u72 72),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53)⟩,⟨(R u98 Z1857 98),Z6093,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2839,Z6930,Z2839,Z2839⟩⟩,⟨⟨Z560,Z3743,Z560,Z560⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4898 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u98 Z2152 98),(R (R Z6324 u44 44) u108 108),(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R u57 Z2955 57),Z7076,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z691,(R (R Z3978 u8 8) u72 72),Z691,Z691⟩,⟨Z1501,(R Z5315 u22 22),Z1501,Z1501⟩,⟨Z2382,Z6628,Z2382,Z2382⟩,⟨(R Z3206 u118 118),Z7270,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3351,Z7482,(R u1 Z89 1)⟩,⟨Z809,Z4670,Z809,Z809⟩,⟨Z1648,Z5919,Z1648,Z1648⟩,⟨Z2633,(R (R Z6849 u44 44) u108 108),Z2633,Z2633⟩⟩,⟨⟨(R u1 Z415 1),Z3566,(R (R Z7826 u44 44) u108 108),(R u1 Z415 1)⟩,⟨(R u21 Z1162 21),(R (R Z4825 u8 8) u72 72),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u37 Z1960 37),Z6140,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u54 Z2862 54),(R (R Z6985 u44 44) u108 108),(R u54 Z2862 54),(R u54 Z2862 54)⟩⟩,⟨⟨Z608,Z3811,Z608,Z608⟩,⟨(R u91 Z1380 91),(R Z4960 u22 22),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2221 u108 108),Z6475,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7143,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z713,(R (R Z4023 u8 8) u72 72),Z713,Z713⟩,⟨Z1529,Z5361,Z1529,Z1529⟩,⟨Z2412,Z6668,Z2412,Z2412⟩,⟨Z3251,Z7305,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3390,(R (R Z7672 u44 44) u108 108),(R u65 Z130 65)⟩,⟨(R (R u18 (R Z905 u17 17) 18) u22 22),(R (R Z4741 u8 8) u72 72),(R (R u18 (R Z905 u17 17) 18) u22 22),(R (R u18 (R Z905 u17 17) 18) u22 22)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R Z6001 u44 44) u108 108),(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R u116 Z2687 116),Z6873,(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨Z484,Z3613,Z484,Z484⟩,⟨Z1199,(R (R Z4846 u8 8) u72 72),Z1199,Z1199⟩,⟨(R u101 Z1998 101),Z6198,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u116 Z2902 116),(R (R Z7017 u44 44) u108 108),(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R Z640 u5 5),Z3835,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1397 27),(R Z5089 u22 22),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2317 101),Z6572,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3111 57),Z7179,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z732,(R Z4130 u22 22),Z732,Z732⟩,⟨Z1547,(R Z5436 u22 22),Z1547,Z1547⟩,⟨Z2439,Z6733,Z2439,Z2439⟩,⟨Z3272,Z7365,Z3272,Z3272⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3299,Z7428,(R u1 Z11 1)⟩,⟨Z765,(R Z4322 u22 22),Z765,Z765⟩,⟨(R u91 Z1590 91),(R Z5506 u22 22),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2481,Z6767,Z2481,Z2481⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3470,Z7770,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u18 Z1003 18),(R (R Z4785 u8 8) u72 72),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨Z1818,Z6058,Z1818,Z1818⟩,⟨Z2806,Z6909,Z2806,Z2806⟩⟩,⟨⟨(R u27 Z524 27),Z3690,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1249,(R (R Z4881 u8 8) u72 72),Z1249,Z1249⟩,⟨(R u57 Z2080 57),Z6274,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u121 Z2941 121),Z7057,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z679,Z3880,Z679,Z679⟩,⟨(R u21 Z1456 21),Z5191,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2362,Z6606,Z2362,Z2362⟩,⟨Z3174,Z7242,Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3316,Z7462,(R u1 Z37 1)⟩,⟨Z787,Z4527,Z787,Z787⟩,⟨Z1630,Z5745,Z1630,Z1630⟩,⟨(R u116 (R u98 Z2570 98) 116),Z6792,(R u116 (R u98 Z2570 98) 116),(R u116 (R u98 Z2570 98) 116)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3521,(R (R Z7801 u44 44) u108 108),(R (R Z323 u5 5) u8 8)⟩,⟨(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z4811 u8 8) u22 22) u72 72),(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R u37 Z1879 37),Z6102,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2845,(R (R Z6939 u44 44) u108 108),Z2845,Z2845⟩⟩,⟨⟨Z570,Z3750,Z570,Z570⟩,⟨Z1345,(R (R Z4902 u8 8) u72 72),Z1345,Z1345⟩,⟨(R u98 Z2163 98),Z6348,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u121 Z2975 121),Z7110,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z701,(R (R (R Z3990 u8 8) u22 22) u72 72),Z701,Z701⟩,⟨Z1507,(R Z5325 u22 22),Z1507,Z1507⟩,⟨Z2389,(R (R Z6633 u44 44) u108 108),Z2389,Z2389⟩,⟨Z3211,(R (R Z7276 u44 44) u108 108),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3359,Z7641,(R u1 Z99 1)⟩,⟨Z816,Z4719,Z816,Z816⟩,⟨Z1652,Z5962,Z1652,Z1652⟩,⟨(R u116 Z2675 116),Z6855,(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R u65 Z434 65),Z3577,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1173,(R (R Z4831 u8 8) u72 72),Z1173,Z1173⟩,⟨(R u37 Z1970 37),(R (R Z6144 u44 44) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2869,Z7001,Z2869,Z2869⟩⟩,⟨⟨(R Z615 u108 108),Z3817,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1384 91),Z4986,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2281 37),Z6500,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7147,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z717,(R (R Z4035 u8 8) u72 72),Z717,Z717⟩,⟨Z1534,Z5372,Z1534,Z1534⟩,⟨Z2418,Z6710,Z2418,Z2418⟩,⟨Z3259,(R (R Z7336 u44 44) u108 108),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3413,Z7697,(R Z162 u8 8)⟩,⟨(R u27 Z945 27),(R (R Z4750 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1765,Z6006,Z1765,Z1765⟩,⟨(R u116 Z2691 116),Z6884,(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨Z495,Z3619,Z495,Z495⟩,⟨Z1208,(R (R Z4850 u8 8) u72 72),Z1208,Z1208⟩,⟨Z2016,Z6210,Z2016,Z2016⟩,⟨(R Z2909 u118 118),Z7025,(R Z2909 u118 118),(R Z2909 u118 118)⟩⟩,⟨⟨Z645,Z3841,Z645,Z645⟩,⟨(R u27 Z1401 27),(R Z5095 u22 22),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2329,(R (R Z6576 u44 44) u108 108),Z2329,Z2329⟩,⟨(R u57 Z3124 57),Z7186,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z739,Z4154,Z739,Z739⟩,⟨Z1551,(R Z5452 u22 22),Z1551,Z1551⟩,⟨Z2449,(R (R Z6741 u44 44) u108 108),Z2449,Z2449⟩,⟨Z3276,Z7371,Z3276,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3304,(R (R Z7437 u44 44) u108 108),(R u65 Z20 65)⟩,⟨Z771,(R Z4342 u22 22),Z771,Z771⟩,⟨(R u91 Z1597 91),Z5569,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2485,(R (R Z6772 u44 44) u108 108),Z2485,Z2485⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3488,(R (R Z7776 u44 44) u108 108),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u116 Z1025 116),(R (R Z4795 u8 8) u72 72),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R (R Z1844 u34 34) u44 44) u52 52),Z6070,(R (R (R Z1844 u34 34) u44 44) u52 52),(R (R (R Z1844 u34 34) u44 44) u52 52)⟩,⟨Z2815,Z6917,Z2815,Z2815⟩⟩,⟨⟨(R u91 Z544 91),Z3696,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1253 u72 72),(R (R Z4887 u8 8) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u121 Z2100 121),Z6308,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2945 121),Z7063,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z683,Z3884,Z683,Z683⟩,⟨Z1476,(R Z5208 u22 22),Z1476,Z1476⟩,⟨Z2371,Z6610,Z2371,Z2371⟩,⟨Z3187,(R (R Z7258 u44 44) u108 108),Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3322,(R (R Z7468 u44 44) u108 108),(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z798 u8 8),Z4550,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1635,Z5751,Z1635,Z1635⟩,⟨(R Z2616 u52 52),Z6823,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R Z347 u72 72),Z3539,Z7807,(R Z347 u72 72)⟩,⟨Z1148,(R (R Z4815 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u101 Z1896 101),Z6112,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2853,Z6945,Z2853,Z2853⟩⟩,⟨⟨(R Z587 u44 44),Z3758,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1356,Z4917,Z1356,Z1356⟩,⟨Z2188,(R (R Z6465 u44 44) u108 108),Z2188,Z2188⟩,⟨(R u121 Z2979 121),Z7119,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z705,(R (R Z3999 u8 8) u72 72),Z705,Z705⟩,⟨Z1516,Z5341,Z1516,Z1516⟩,⟨Z2398,(R (R Z6647 u44 44) u108 108),Z2398,Z2398⟩,⟨Z3234,Z7282,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3376,Z7658,(R u65 Z115 65)⟩,⟨(R Z825 u72 72),(R (R Z4733 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1656,Z5982,Z1656,Z1656⟩,⟨(R u116 Z2679 116),Z6861,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3591,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1183,(R (R Z4836 u8 8) u72 72),Z1183,Z1183⟩,⟨(R u37 Z1974 37),Z6166,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2879,Z7007,Z2879,Z2879⟩⟩,⟨⟨Z621,Z3823,Z621,Z621⟩,⟨(R u91 Z1389 91),Z5053,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2294 37),(R (R Z6508 u44 44) u108 108),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R Z3075 u44 44),(R (R Z7153 u44 44) u108 108),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z721,(R (R Z4047 u8 8) u72 72),Z721,Z721⟩,⟨Z1538,Z5416,Z1538,Z1538⟩,⟨Z2430,Z6722,Z2430,Z2430⟩,⟨Z3264,Z7344,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3425,Z7703,(R Z167 u8 8)⟩,⟨(R u91 Z967 91),(R (R Z4761 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1786,Z6011,Z1786,Z1786⟩,⟨(R u116 Z2697 116),Z6890,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z502,Z3645,Z502,Z502⟩,⟨(R (R Z1224 u8 8) u22 22),(R (R Z4855 u8 8) u72 72),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R (R Z2034 u8 8) u38 38),Z6230,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u57 Z2926 57),Z7036,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z666,Z3860,Z666,Z666⟩,⟨(R u91 Z1421 91),(R Z5101 u22 22),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2341,Z6582,Z2341,Z2341⟩,⟨(R u121 Z3138 121),Z7194,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z750,Z4182,Z750,Z750⟩,⟨(R u27 Z1559 27),(R Z5462 u22 22),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2456 u44 44),Z6747,(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3281,(R (R Z7377 u44 44) u108 108),Z3281,Z3281⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3308,Z7443,(R u65 Z25 65)⟩,⟨Z775,(R Z4363 u22 22),Z775,Z775⟩,⟨Z1617,Z5648,Z1617,Z1617⟩,⟨(R u121 Z2516 121),Z6778,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3495,Z7782,(R (R Z296 u72 72) u102 102)⟩,⟨(R u116 Z1035 116),(R (R (R Z4800 u8 8) u22 22) u72 72),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u116 Z1850 116),(R (R Z6075 u44 44) u108 108),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R Z2832 u53 53),Z6924,(R Z2832 u53 53),(R Z2832 u53 53)⟩⟩,⟨⟨(R u91 Z554 91),Z3724,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4892 u8 8) u72 72),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2117,Z6319,Z2117,Z2117⟩,⟨(R u57 Z2949 57),Z7071,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z687,(R (R Z3895 u8 8) u72 72),Z687,Z687⟩,⟨(R Z1495 u85 85),(R Z5221 u22 22),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2378,Z6622,Z2378,Z2378⟩,⟨Z3197,Z7264,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3327,Z7474,(R u65 Z66 65)⟩,⟨(R Z803 u8 8),Z4658,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1643,Z5851,Z1643,Z1643⟩,⟨(R u116 Z2623 116),(R (R Z6832 u44 44) u108 108),(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨Z352,Z3547,(R (R Z7818 u44 44) u108 108),Z352⟩,⟨(R u21 Z1152 21),(R (R Z4821 u8 8) u72 72),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1903 101),Z6128,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2857,Z6976,Z2857,Z2857⟩⟩,⟨⟨Z596,Z3787,Z596,Z596⟩,⟨(R u27 Z1365 27),Z4933,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2214,Z6470,Z2214,Z2214⟩,⟨Z2999,Z7137,Z2999,Z2999⟩⟩,⟨⟨Z709,(R (R Z4010 u8 8) u72 72),Z709,Z709⟩,⟨(R Z1525 u22 22),Z5351,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2404,(R (R Z6652 u44 44) u108 108),Z2404,Z2404⟩,⟨Z3240,Z7299,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3384,Z7665,(R u65 Z125 65)⟩,⟨(R Z829 u72 72),(R (R Z4737 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5996,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u116 Z2683 116),(R (R Z6867 u44 44) u108 108),(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨Z475,Z3598,Z475,Z475⟩,⟨(R Z1195 u85 85),(R (R Z4842 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1988 101),Z6176,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u116 Z2892 116),Z7011,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z631,Z3828,Z631,Z631⟩,⟨(R u91 Z1393 91),Z5076,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2310 101),Z6514,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u116 Z3096 116),Z7162,(R u116 Z3096 116),(R u116 Z3096 116)⟩⟩,⟨⟨Z726,Z4067,Z726,Z726⟩,⟨Z1542,(R Z5424 u22 22),Z1542,Z1542⟩,⟨Z2434,Z6726,Z2434,Z2434⟩,⟨Z3268,Z7351,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3441,(R (R Z7713 u44 44) u108 108),(R Z188 u72 72)⟩,⟨(R u91 Z977 91),(R (R Z4772 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1791,Z6028,Z1791,Z1791⟩,⟨(R u101 Z2740 101),Z6895,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z508,Z3658,Z508,Z508⟩,⟨Z1229,(R (R Z4860 u8 8) u72 72),Z1229,Z1229⟩,⟨Z2054,Z6252,Z2054,Z2054⟩,⟨(R u121 Z2932 121),Z7044,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z671,Z3864,Z671,Z671⟩,⟨(R u91 Z1425 91),Z5140,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2350 u38 38),Z6598,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3149 121),Z7200,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z754,Z4242,Z754,Z754⟩,⟨(R u27 Z1566 27),(R Z5481 u22 22),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2464,Z6755,Z2464,Z2464⟩,⟨Z3286,Z7383,Z3286,Z3286⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3294,Z7425,(R u1 Z5 1)⟩,⟨Z760,Z4303,Z760,Z760⟩,⟨(R u91 Z1584 91),(R Z5493 u22 22),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2475,Z6762,Z2475,Z2475⟩⟩,⟨⟨(R Z193 u72 72),Z3463,Z7725,(R Z193 u72 72)⟩,⟨Z995,(R (R Z4782 u8 8) u72 72),Z995,Z995⟩,⟨(R Z1814 u97 97),Z6040,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u54 (R (R (R Z2777 u22 22) u38 38) u53 53) 54),Z6905,(R u54 (R (R (R Z2777 u22 22) u38 38) u53 53) 54),(R u54 (R (R (R Z2777 u22 22) u38 38) u53 53) 54)⟩⟩,⟨⟨(R u27 Z515 27),Z3668,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1240,(R (R Z4874 u8 8) u72 72),Z1240,Z1240⟩,⟨(R (R Z2063 u72 72) u102 102),(R (R Z6266 u44 44) u108 108),(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,⟨(R u121 Z2937 121),Z7051,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z676,Z3875,Z676,Z676⟩,⟨Z1446,Z5168,Z1446,Z1446⟩,⟨Z2356,(R (R Z6603 u44 44) u108 108),Z2356,Z2356⟩,⟨Z3170,Z7236,Z3170,Z3170⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3313,Z7459,(R (R u65 Z34 65) u97 97)⟩,⟨Z781,Z4506,Z781,Z781⟩,⟨Z1627,Z5735,Z1627,Z1627⟩,⟨Z2541,Z6787,Z2541,Z2541⟩⟩,⟨⟨Z319,Z3512,Z7796,Z319⟩,⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22) u53 53),(R (R (R Z4806 u8 8) u22 22) u72 72),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22) u53 53),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22) u53 53)⟩,⟨(R u116 (R u98 Z1860 98) 116),Z6094,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨Z2840,Z6935,Z2840,Z2840⟩⟩,⟨⟨Z565,Z3746,Z565,Z565⟩,⟨Z1307,(R (R Z4899 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u98 Z2160 98),Z6326,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u57 Z2956 57),Z7080,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z698,(R (R Z3982 u8 8) u72 72),Z698,Z698⟩,⟨Z1503,(R Z5316 u22 22),Z1503,Z1503⟩,⟨Z2383,(R (R Z6629 u44 44) u108 108),Z2383,Z2383⟩,⟨(R Z3208 u118 118),Z7271,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3352,Z7488,(R u1 Z90 1)⟩,⟨Z810,Z4710,Z810,Z810⟩,⟨Z1649,Z5922,Z1649,Z1649⟩,⟨Z2639,Z6850,Z2639,Z2639⟩⟩,⟨⟨(R u1 Z417 1),Z3572,(R (R Z7832 u44 44) u108 108),(R u1 Z417 1)⟩,⟨(R u21 Z1163 21),(R (R Z4826 u8 8) u72 72),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u37 Z1961 37),(R (R Z6141 u44 44) u108 108),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u54 Z2863 54),Z6986,(R u54 Z2863 54),(R u54 Z2863 54)⟩⟩,⟨⟨Z612,Z3813,Z612,Z612⟩,⟨(R u91 Z1381 91),(R Z4962 u22 22),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2222,Z6476,Z2222,Z2222⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7144,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z714,(R (R Z4026 u8 8) u72 72),Z714,Z714⟩,⟨Z1530,Z5362,Z1530,Z1530⟩,⟨Z2414,Z6670,Z2414,Z2414⟩,⟨Z3252,Z7306,Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z139,Z3401,Z7673,Z139⟩,⟨(R (R u18 (R Z906 u17 17) 18) u22 22),(R (R Z4744 u8 8) u72 72),(R (R u18 (R Z906 u17 17) 18) u22 22),(R (R u18 (R Z906 u17 17) 18) u22 22)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R Z6002 u44 44) u108 108),(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R u116 Z2688 116),Z6876,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z485,Z3614,Z485,Z485⟩,⟨(R Z1200 u85 85),(R (R Z4847 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1999 101),Z6200,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u116 Z2903 116),(R (R Z7020 u44 44) u108 108),(R u116 Z2903 116),(R u116 Z2903 116)⟩⟩,⟨⟨(R Z642 u5 5),Z3837,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1398 27),(R Z5090 u22 22),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2320 101),(R (R Z6573 u44 44) u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3112 57),Z7180,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z733,Z4134,Z733,Z733⟩,⟨Z1548,(R Z5441 u22 22),Z1548,Z1548⟩,⟨Z2443,Z6736,Z2443,Z2443⟩,⟨Z3273,Z7368,Z3273,Z3273⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3301,Z7429,(R u1 Z16 1)⟩,⟨Z766,(R Z4326 u22 22),Z766,Z766⟩,⟨(R u91 Z1591 91),(R Z5507 u22 22),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2482 u108 108),Z6768,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z247,Z3471,Z7771,Z247⟩,⟨(R Z1014 u52 52),(R (R Z4787 u8 8) u72 72),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1825,Z6065,Z1825,Z1825⟩,⟨Z2811,(R (R Z6910 u44 44) u108 108),Z2811,Z2811⟩⟩,⟨⟨(R u27 Z531 27),Z3691,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1250 u72 72),(R (R Z4884 u8 8) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u57 Z2083 57),Z6286,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u121 Z2942 121),Z7059,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z680,Z3881,Z680,Z680⟩,⟨(R u21 Z1461 21),Z5192,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2365,Z6607,Z2365,Z2365⟩,⟨(R u54 Z3175 54),Z7243,(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3317,Z7463,(R u18 (R u1 Z38 1) 18)⟩,⟨Z789,Z4538,Z789,Z789⟩,⟨Z1631,Z5747,Z1631,Z1631⟩,⟨(R u116 (R u98 Z2581 98) 116),Z6820,(R u116 (R u98 Z2581 98) 116),(R u116 (R u98 Z2581 98) 116)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3522,(R (R Z7802 u44 44) u108 108),(R (R Z324 u5 5) u8 8)⟩,⟨(R (R Z1145 u85 85) u118 118),(R (R (R Z4812 u8 8) u22 22) u72 72),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u37 Z1882 37),Z6106,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2847,Z6940,Z2847,Z2847⟩⟩,⟨⟨Z576,Z3752,Z576,Z576⟩,⟨Z1352,(R (R Z4903 u8 8) u72 72),Z1352,Z1352⟩,⟨(R Z2166 u108 108),Z6458,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2976 121),(R (R Z7111 u44 44) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z702,(R (R Z3994 u8 8) u72 72),Z702,Z702⟩,⟨Z1510,(R Z5326 u22 22),Z1510,Z1510⟩,⟨Z2392,(R (R Z6634 u44 44) u108 108),Z2392,Z2392⟩,⟨Z3219,(R (R Z7277 u44 44) u108 108),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3372,Z7652,(R u1 Z100 1)⟩,⟨Z819,Z4722,Z819,Z819⟩,⟨Z1653,Z5966,Z1653,Z1653⟩,⟨(R u116 Z2676 116),(R (R Z6856 u44 44) u108 108),(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨(R u65 Z437 65),Z3578,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1180,(R (R Z4833 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u37 Z1971 37),Z6146,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u54 Z2873 54),(R (R Z7002 u44 44) u108 108),(R u54 Z2873 54),(R u54 Z2873 54)⟩⟩,⟨⟨(R Z616 u108 108),Z3818,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1385 91),Z4987,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2284 37),(R (R Z6505 u44 44) u108 108),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3052,Z7150,Z3052,Z3052⟩⟩,⟨⟨Z718,(R (R Z4038 u8 8) u72 72),Z718,Z718⟩,⟨Z1535,Z5400,Z1535,Z1535⟩,⟨Z2421,Z6715,Z2421,Z2421⟩,⟨Z3260,Z7337,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3415,(R (R Z7698 u44 44) u108 108),(R Z163 u8 8)⟩,⟨(R u27 Z953 27),(R (R Z4751 u8 8) u72 72),(R u27 Z953 27),(R u27 Z953 27)⟩,⟨Z1770,Z6008,Z1770,Z1770⟩,⟨(R u116 Z2693 116),Z6885,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z497,Z3620,Z497,Z497⟩,⟨Z1210,(R (R Z4851 u8 8) u72 72),Z1210,Z1210⟩,⟨Z2028,Z6214,Z2028,Z2028⟩,⟨(R u57 Z2915 57),Z7026,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z647,Z3854,Z647,Z647⟩,⟨(R u27 Z1402 27),(R Z5098 u22 22),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2332,Z6577,Z2332,Z2332⟩,⟨(R u121 Z3132 121),Z7190,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z742,Z4162,Z742,Z742⟩,⟨Z1553,(R Z5457 u22 22),Z1553,Z1553⟩,⟨Z2450,Z6742,Z2450,Z2450⟩,⟨Z3277,Z7372,Z3277,Z3277⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3305,Z7438,(R u65 Z21 65)⟩,⟨Z772,(R Z4354 u22 22),Z772,Z772⟩,⟨(R u91 Z1598 91),Z5594,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2486 u108 108),Z6773,(R Z2486 u108 108),(R Z2486 u108 108)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3489,(R (R Z7777 u44 44) u108 108),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1032,(R (R Z4797 u8 8) u72 72),Z1032,Z1032⟩,⟨(R u98 Z1845 98),Z6072,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R Z2827 u53 53),Z6920,(R Z2827 u53 53),(R Z2827 u53 53)⟩⟩,⟨⟨(R u91 Z546 91),Z3707,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1254,(R (R Z4888 u8 8) u72 72),Z1254,Z1254⟩,⟨(R u121 Z2102 121),Z6314,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2946,Z7066,Z2946,Z2946⟩⟩,⟨⟨Z684,Z3885,Z684,Z684⟩,⟨Z1477,(R Z5211 u22 22),Z1477,Z1477⟩,⟨Z2374,Z6611,Z2374,Z2374⟩,⟨Z3188,Z7259,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3323,(R (R Z7469 u44 44) u108 108),(R u65 Z62 65)⟩,⟨(R Z799 u8 8),Z4594,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1640,Z5847,Z1640,Z1640⟩,⟨(R Z2618 u52 52),Z6824,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R Z348 u72 72),Z3543,Z7810,(R Z348 u72 72)⟩,⟨(R u21 Z1149 21),(R (R Z4816 u8 8) u72 72),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u101 Z1897 101),Z6122,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2854,Z6973,Z2854,Z2854⟩⟩,⟨⟨(R Z588 u44 44),Z3760,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1357 u82 82),Z4920,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R Z2193 u44 44),(R (R Z6466 u44 44) u108 108),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2980 121),(R (R Z7121 u44 44) u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z706,(R (R Z4002 u8 8) u72 72),Z706,Z706⟩,⟨Z1519,Z5345,Z1519,Z1519⟩,⟨Z2401,(R (R Z6648 u44 44) u108 108),Z2401,Z2401⟩,⟨Z3236,Z7285,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3378,(R (R Z7660 u44 44) u108 108),(R u65 Z116 65)⟩,⟨Z826,(R (R Z4734 u8 8) u72 72),Z826,Z826⟩,⟨Z1657,Z5984,Z1657,Z1657⟩,⟨(R u116 Z2680 116),Z6862,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z455,Z3593,Z455,Z455⟩,⟨Z1184,(R (R Z4837 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u101 Z1985 101),Z6170,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R Z2884 u52 52),Z7008,(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨Z624,Z3824,Z624,Z624⟩,⟨(R u91 Z1390 91),(R Z5058 u22 22),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2299,Z6510,Z2299,Z2299⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R Z7156 u44 44) u108 108),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z722,Z4051,Z722,Z722⟩,⟨Z1539,Z5417,Z1539,Z1539⟩,⟨Z2431,Z6723,Z2431,Z2431⟩,⟨Z3265,(R (R Z7346 u44 44) u108 108),Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z175,Z3432,Z7704,Z175⟩,⟨(R u91 Z970 91),(R (R Z4764 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1787,Z6012,Z1787,Z1787⟩,⟨(R u116 Z2698 116),Z6892,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z504,Z3651,Z504,Z504⟩,⟨(R (R Z1225 u8 8) u22 22),(R (R Z4856 u8 8) u72 72),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6234,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u57 Z2929 57),Z7037,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z668,Z3861,Z668,Z668⟩,⟨(R u91 Z1422 91),Z5102,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2342,Z6583,Z2342,Z2342⟩,⟨(R u121 Z3142 121),(R (R Z7195 u44 44) u108 108),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z751,(R Z4194 u22 22),Z751,Z751⟩,⟨(R u27 Z1560 27),(R Z5463 u22 22),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2458 u44 44),Z6749,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3282,(R (R Z7378 u44 44) u108 108),Z3282,Z3282⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3309,Z7453,(R u65 Z26 65)⟩,⟨Z776,(R Z4366 u22 22),Z776,Z776⟩,⟨Z1620,Z5703,Z1620,Z1620⟩,⟨(R u121 Z2523 121),Z6782,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3496,Z7785,(R (R Z297 u72 72) u102 102)⟩,⟨(R Z1036 u82 82),(R (R (R Z4801 u8 8) u22 22) u72 72),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1851,(R (R Z6076 u44 44) u108 108),Z1851,Z1851⟩,⟨Z2833,(R (R Z6925 u44 44) u108 108),Z2833,Z2833⟩⟩,⟨⟨(R u91 Z555 91),Z3739,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4894 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2141 u34 34) u44 44),Z6320,(R (R Z2141 u34 34) u44 44),(R (R Z2141 u34 34) u44 44)⟩,⟨(R u57 Z2950 57),Z7073,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z688,Z3903,Z688,Z688⟩,⟨(R Z1498 u85 85),Z5235,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2379 u102 102),Z6623,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3200,(R (R Z7265 u44 44) u108 108),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3337,Z7477,(R u98 (R u65 Z68 65) 98)⟩,⟨Z804,Z4659,Z804,Z804⟩,⟨Z1645,Z5870,Z1645,Z1645⟩,⟨(R u116 Z2626 116),Z6833,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨Z406,Z3550,(R (R Z7821 u44 44) u108 108),Z406⟩,⟨Z1158,(R (R Z4822 u8 8) u72 72),Z1158,Z1158⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),Z6134,(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨Z2858,Z6977,Z2858,Z2858⟩⟩,⟨⟨Z602,Z3789,Z602,Z602⟩,⟨(R u27 Z1377 27),Z4936,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2217 u108 108),Z6472,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7138 u44 44) u108 108),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z710,(R (R Z4014 u8 8) u72 72),Z710,Z710⟩,⟨(R Z1526 u22 22),Z5352,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2406,Z6654,Z2406,Z2406⟩,⟨Z3245,(R (R Z7300 u44 44) u108 108),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3385,(R (R Z7667 u44 44) u108 108),(R u65 Z126 65)⟩,⟨(R (R Z878 u82 82) u85 85),(R (R Z4738 u8 8) u72 72),(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5997,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u116 Z2684 116),(R (R Z6868 u44 44) u108 108),(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨Z480,Z3601,Z480,Z480⟩,⟨(R Z1196 u85 85),(R (R Z4843 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1995 101),Z6186,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2893,Z7014,Z2893,Z2893⟩⟩,⟨⟨Z634,Z3829,Z634,Z634⟩,⟨Z1394,Z5077,Z1394,Z1394⟩,⟨(R u101 Z2311 101),Z6516,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3101 u108 108),Z7165,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z728,Z4107,Z728,Z728⟩,⟨Z1543,(R Z5431 u22 22),Z1543,Z1543⟩,⟨Z2435,Z6729,Z2435,Z2435⟩,⟨Z3269,Z7362,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3443,(R (R Z7716 u44 44) u108 108),(R Z189 u72 72)⟩,⟨(R u91 Z980 91),(R (R Z4773 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1799,Z6030,Z1799,Z1799⟩,⟨(R (R Z2748 u85 85) u118 118),Z6896,(R (R Z2748 u85 85) u118 118),(R (R Z2748 u85 85) u118 118)⟩⟩,⟨⟨Z509,Z3660,Z509,Z509⟩,⟨Z1231,(R (R Z4861 u8 8) u72 72),Z1231,Z1231⟩,⟨(R Z2058 u102 102),Z6258,(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨(R u121 Z2933 121),Z7045,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z672,Z3866,Z672,Z672⟩,⟨(R u91 Z1426 91),Z5141,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2351 u38 38),Z6599,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3150 121),Z7230,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z755,Z4246,Z755,Z755⟩,⟨(R u27 Z1570 27),(R Z5484 u22 22),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2465,Z6756,Z2465,Z2465⟩,⟨Z3288,Z7386,Z3288,Z3288⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3296,Z7426,(R u1 Z7 1)⟩,⟨Z761,Z4307,Z761,Z761⟩,⟨(R u91 Z1585 91),(R Z5499 u22 22),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2476,Z6763,Z2476,Z2476⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3465,Z7726,(R u101 (R u65 Z227 65) 101)⟩,⟨(R u18 Z1000 18),(R (R Z4783 u8 8) u72 72),(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨(R Z1815 u97 97),Z6054,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u54 (R (R (R Z2778 u22 22) u38 38) u53 53) 54),Z6906,(R u54 (R (R (R Z2778 u22 22) u38 38) u53 53) 54),(R u54 (R (R (R Z2778 u22 22) u38 38) u53 53) 54)⟩⟩,⟨⟨(R u27 Z518 27),Z3670,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1242,(R (R Z4876 u8 8) u72 72),Z1242,Z1242⟩,⟨(R u57 Z2067 57),(R (R Z6268 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2939 121),Z7053,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z677,Z3876,Z677,Z677⟩,⟨Z1447,Z5188,Z1447,Z1447⟩,⟨Z2359,(R (R Z6604 u44 44) u108 108),Z2359,Z2359⟩,⟨(R u54 Z3172 54),Z7239,(R u54 Z3172 54),(R u54 Z3172 54)⟩⟩⟩,⟨⟨⟨Z35,Z3314,Z7460,Z35⟩,⟨Z783,Z4515,Z783,Z783⟩,⟨Z1628,Z5736,Z1628,Z1628⟩,⟨(R u54 (R u18 Z2548 18) 54),Z6788,(R u54 (R u18 Z2548 18) 54),(R u54 (R u18 Z2548 18) 54)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3517,(R (R Z7797 u44 44) u108 108),(R (R Z321 u5 5) u8 8)⟩,⟨Z1135,(R (R (R Z4809 u8 8) u22 22) u72 72),Z1135,Z1135⟩,⟨(R u116 Z1863 116),Z6095,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2841,Z6937,Z2841,Z2841⟩⟩,⟨⟨Z566,Z3747,Z566,Z566⟩,⟨(R u18 Z1324 18),(R (R Z4900 u8 8) u72 72),(R u18 Z1324 18),(R u18 Z1324 18)⟩,⟨(R u98 Z2161 98),Z6328,(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨(R u121 Z2973 121),Z7081,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z699,(R (R Z3983 u8 8) u72 72),Z699,Z699⟩,⟨Z1504,(R Z5317 u22 22),Z1504,Z1504⟩,⟨Z2386,(R (R Z6630 u44 44) u108 108),Z2386,Z2386⟩,⟨(R Z3209 u118 118),(R (R Z7272 u44 44) u108 108),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3353,Z7634,(R u1 Z91 1)⟩,⟨Z813,Z4714,Z813,Z813⟩,⟨Z1650,Z5954,Z1650,Z1650⟩,⟨Z2646,Z6851,Z2646,Z2646⟩⟩,⟨⟨(R u1 Z424 1),Z3574,Z7835,(R u1 Z424 1)⟩,⟨(R u21 Z1164 21),(R (R Z4827 u8 8) u72 72),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z1962 37),(R (R Z6142 u44 44) u108 108),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2867,Z6987,Z2867,Z2867⟩⟩,⟨⟨(R Z613 u108 108),Z3814,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u91 Z1382 91),(R Z4964 u22 22),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2276,Z6486,Z2276,Z2276⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7145 u44 44) u108 108),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z715,(R (R Z4030 u8 8) u72 72),Z715,Z715⟩,⟨Z1531,Z5370,Z1531,Z1531⟩,⟨Z2415,Z6682,Z2415,Z2415⟩,⟨Z3257,Z7334,Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z141,Z3403,Z7676,Z141⟩,⟨(R (R u18 (R Z908 u17 17) 18) u22 22),(R (R Z4747 u8 8) u72 72),(R (R u18 (R Z908 u17 17) 18) u22 22),(R (R u18 (R Z908 u17 17) 18) u22 22)⟩,⟨(R u98 (R Z1762 u97 97) 98),(R (R Z6003 u44 44) u108 108),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u116 Z2689 116),Z6877,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨Z491,Z3615,Z491,Z491⟩,⟨Z1201,(R (R Z4848 u8 8) u72 72),Z1201,Z1201⟩,⟨(R u101 Z2000 101),Z6202,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u116 Z2904 116),(R (R Z7021 u44 44) u108 108),(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R Z643 u5 5),Z3839,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1399 27),(R Z5091 u22 22),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2322 101),(R (R Z6574 u44 44) u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3117 57),(R (R Z7181 u44 44) u108 108),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z735,Z4142,Z735,Z735⟩,⟨Z1549,(R Z5443 u22 22),Z1549,Z1549⟩,⟨Z2444,Z6737,Z2444,Z2444⟩,⟨Z3274,Z7369,Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3302,Z7432,(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨Z768,(R Z4334 u22 22),Z768,Z768⟩,⟨(R u91 Z1592 91),(R Z5508 u22 22),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2483 u108 108),Z6770,(R Z2483 u108 108),(R Z2483 u108 108)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3472,Z7774,(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1021,(R (R Z4788 u8 8) u72 72),Z1021,Z1021⟩,⟨(R (R (R Z1839 u34 34) u44 44) u52 52),Z6066,(R (R (R Z1839 u34 34) u44 44) u52 52),(R (R (R Z1839 u34 34) u44 44) u52 52)⟩,⟨Z2813,Z6911,Z2813,Z2813⟩⟩,⟨⟨Z534,Z3692,Z534,Z534⟩,⟨(R Z1251 u72 72),(R (R Z4885 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u121 Z2093 121),Z6288,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2943 121),Z7060,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z681,Z3882,Z681,Z681⟩,⟨(R u21 Z1467 21),Z5195,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2367,Z6608,Z2367,Z2367⟩,⟨(R u54 Z3178 54),Z7246,(R u54 Z3178 54),(R u54 Z3178 54)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3319,Z7466,(R u1 Z40 1)⟩,⟨Z793,Z4542,Z793,Z793⟩,⟨Z1632,Z5748,Z1632,Z1632⟩,⟨Z2594,Z6821,Z2594,Z2594⟩⟩,⟨⟨(R Z326 u5 5),Z3524,Z7803,(R Z326 u5 5)⟩,⟨(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R Z4813 u8 8) u72 72),(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),Z6108,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53)⟩,⟨Z2851,Z6941,Z2851,Z2851⟩⟩,⟨⟨Z577,Z3756,Z577,Z577⟩,⟨(R Z1354 u82 82),(R Z4906 u22 22),(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨Z2170,Z6462,Z2170,Z2170⟩,⟨(R u121 Z2977 121),Z7112,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z703,(R (R Z3995 u8 8) u72 72),Z703,Z703⟩,⟨Z1512,Z5327,Z1512,Z1512⟩,⟨Z2394,(R (R Z6645 u44 44) u108 108),Z2394,Z2394⟩,⟨Z3232,Z7278,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3373,(R (R Z7653 u44 44) u108 108),(R u1 Z101 1)⟩,⟨Z822,Z4726,Z822,Z822⟩,⟨Z1654,Z5968,Z1654,Z1654⟩,⟨(R u116 Z2677 116),Z6857,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R u65 Z441 65),Z3579,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1181,(R (R Z4834 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u37 Z1972 37),Z6150,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u54 Z2874 54),Z7003,(R u54 Z2874 54),(R u54 Z2874 54)⟩⟩,⟨⟨(R Z617 u108 108),Z3820,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1387 91),Z4989,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2285 37),(R (R Z6506 u44 44) u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7151,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z719,(R (R Z4042 u8 8) u72 72),Z719,Z719⟩,⟨Z1536,Z5401,Z1536,Z1536⟩,⟨Z2427,Z6716,Z2427,Z2427⟩,⟨Z3262,Z7338,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3417,Z7699,(R Z164 u8 8)⟩,⟨(R u27 Z954 27),(R (R (R Z4753 u8 8) u22 22) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1773,Z6009,Z1773,Z1773⟩,⟨(R u116 Z2695 116),Z6886,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z498,Z3642,Z498,Z498⟩,⟨(R (R Z1222 u8 8) u22 22),(R (R Z4852 u8 8) u72 72),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R Z2032 u38 38),Z6225,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u57 Z2916 57),Z7029,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z648,Z3858,Z648,Z648⟩,⟨(R u27 Z1403 27),(R Z5099 u22 22),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2333,Z6578,Z2333,Z2333⟩,⟨(R u121 Z3136 121),Z7191,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z747,Z4174,Z747,Z747⟩,⟨(R u27 Z1554 27),(R Z5460 u22 22),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2451,Z6743,Z2451,Z2451⟩,⟨Z3279,Z7375,Z3279,Z3279⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3306,Z7439,(R u65 Z22 65)⟩,⟨Z773,(R Z4358 u22 22),Z773,Z773⟩,⟨Z1606,Z5596,Z1606,Z1606⟩,⟨(R Z2487 u108 108),Z6774,(R Z2487 u108 108),(R Z2487 u108 108)⟩⟩,⟨⟨(R Z294 u72 72),Z3491,(R (R Z7780 u44 44) u108 108),(R Z294 u72 72)⟩,⟨(R u116 Z1033 116),(R (R Z4798 u8 8) u72 72),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u116 (R u98 Z1847 98) 116),(R (R Z6073 u44 44) u108 108),(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R Z2829 u53 53),Z6921,(R Z2829 u53 53),(R Z2829 u53 53)⟩⟩,⟨⟨(R u91 Z548 91),Z3716,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4890 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u121 Z2106 121),Z6317,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2947 57),Z7067,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z685,Z3886,Z685,Z685⟩,⟨Z1483,(R Z5214 u22 22),Z1483,Z1483⟩,⟨(R Z2376 u102 102),Z6612,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3194,Z7260,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3325,(R (R Z7472 u44 44) u108 108),(R u65 Z63 65)⟩,⟨(R Z801 u8 8),Z4607,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1641,Z5848,Z1641,Z1641⟩,⟨(R Z2619 u52 52),Z6827,(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨(R Z349 u72 72),Z3545,Z7811,(R Z349 u72 72)⟩,⟨(R u21 Z1150 21),(R (R Z4818 u8 8) u72 72),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u101 Z1901 101),Z6124,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2855,Z6974,Z2855,Z2855⟩⟩,⟨⟨(R Z591 u44 44),Z3763,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1358 u82 82),Z4925,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨(R Z2194 u44 44),(R (R Z6467 u44 44) u108 108),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2981 121),Z7122,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z707,(R (R Z4006 u8 8) u72 72),Z707,Z707⟩,⟨(R Z1521 u22 22),Z5349,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2402,(R (R Z6649 u44 44) u108 108),Z2402,Z2402⟩,⟨Z3237,Z7296,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3380,Z7661,(R u65 Z117 65)⟩,⟨(R Z827 u72 72),(R (R Z4735 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1658,Z5986,Z1658,Z1658⟩,⟨(R u116 Z2681 116),(R (R Z6863 u44 44) u108 108),(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨Z459,Z3595,Z459,Z459⟩,⟨Z1193,(R (R Z4838 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u101 Z1986 101),Z6172,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u116 Z2890 116),(R (R Z7009 u44 44) u108 108),(R u116 Z2890 116),(R u116 Z2890 116)⟩⟩,⟨⟨Z628,Z3825,Z628,Z628⟩,⟨(R u91 Z1391 91),(R Z5073 u22 22),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2304 101),Z6511,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R (R Z3077 u44 44) u52 52),(R (R Z7157 u44 44) u108 108),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z723,Z4054,Z723,Z723⟩,⟨Z1540,(R Z5418 u22 22),Z1540,Z1540⟩,⟨Z2432,(R (R Z6724 u44 44) u108 108),Z2432,Z2432⟩,⟨Z3266,Z7347,Z3266,Z3266⟩⟩⟩,⟨⟨⟨Z181,Z3434,(R (R Z7705 u44 44) u108 108),Z181⟩,⟨(R u91 Z971 91),(R (R Z4770 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1788,Z6022,Z1788,Z1788⟩,⟨(R u116 Z2699 116),Z6893,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨Z506,Z3652,Z506,Z506⟩,⟨(R (R Z1227 u8 8) u22 22),(R (R Z4857 u8 8) u72 72),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R (R Z2037 u8 8) u38 38),Z6246,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u121 Z2930 121),Z7038,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z669,Z3862,Z669,Z669⟩,⟨(R u91 Z1423 91),Z5116,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2345,Z6594,Z2345,Z2345⟩,⟨(R u121 Z3143 121),Z7196,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z752,Z4206,Z752,Z752⟩,⟨(R u27 Z1564 27),(R Z5467 u22 22),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2460 u44 44),Z6752,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3283,(R (R Z7381 u44 44) u108 108),Z3283,Z3283⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3310,(R (R Z7454 u44 44) u108 108),(R u65 Z28 65)⟩,⟨Z777,Z4463,Z777,Z777⟩,⟨Z1621,Z5715,Z1621,Z1621⟩,⟨(R u121 Z2529 121),Z6784,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R Z298 u102 102),Z3508,Z7786,(R Z298 u102 102)⟩,⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),(R (R (R Z4802 u8 8) u22 22) u72 72),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22)⟩,⟨(R u116 Z1854 116),Z6078,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2834,Z6926,Z2834,Z2834⟩⟩,⟨⟨(R u91 Z557 91),Z3741,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4896 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u98 Z2148 98),(R (R Z6321 u44 44) u108 108),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u57 Z2951 57),Z7074,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z689,Z3959,Z689,Z689⟩,⟨(R Z1499 u85 85),(R Z5313 u22 22),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2380 u102 102),Z6624,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3203,Z7266,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3339,Z7478,(R u98 (R u65 Z70 65) 98)⟩,⟨Z806,Z4662,Z806,Z806⟩,⟨Z1646,Z5879,Z1646,Z1646⟩,⟨(R u116 Z2627 116),Z6834,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R u1 Z408 1),Z3551,(R (R Z7822 u44 44) u108 108),(R u1 Z408 1)⟩,⟨(R u21 Z1160 21),(R (R Z4823 u8 8) u72 72),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1958,Z6136,Z1958,Z1958⟩,⟨Z2859,Z6980,Z2859,Z2859⟩⟩,⟨⟨Z603,Z3792,Z603,Z603⟩,⟨(R u91 Z1378 91),(R Z4953 u22 22),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2219 u108 108),Z6473,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7139,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z711,(R (R Z4018 u8 8) u72 72),Z711,Z711⟩,⟨Z1527,Z5356,Z1527,Z1527⟩,⟨Z2409,Z6665,Z2409,Z2409⟩,⟨Z3246,Z7301,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3386,(R (R Z7668 u44 44) u108 108),(R u65 Z127 65)⟩,⟨(R u18 Z898 18),(R (R Z4739 u8 8) u72 72),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u98 Z1752 98),Z5998,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u116 Z2685 116),Z6869,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨Z481,Z3602,Z481,Z481⟩,⟨(R Z1197 u85 85),(R (R Z4844 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1996 101),Z6188,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2894,Z7015,Z2894,Z2894⟩⟩,⟨⟨Z637,Z3830,Z637,Z637⟩,⟨(R u27 Z1395 27),Z5085,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2313 101),Z6526,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3105,Z7172,Z3105,Z3105⟩⟩,⟨⟨Z729,Z4115,Z729,Z729⟩,⟨Z1544,(R Z5432 u22 22),Z1544,Z1544⟩,⟨Z2437,Z6731,Z2437,Z2437⟩,⟨Z3270,(R (R Z7363 u44 44) u108 108),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3446,(R (R Z7717 u44 44) u108 108),(R Z190 u72 72)⟩,⟨Z985,(R (R Z4777 u8 8) u72 72),Z985,Z985⟩,⟨Z1811,Z6032,Z1811,Z1811⟩,⟨(R u54 Z2764 54),Z6899,(R u54 Z2764 54),(R u54 Z2764 54)⟩⟩,⟨⟨Z510,Z3661,Z510,Z510⟩,⟨Z1234,(R (R Z4864 u8 8) u72 72),Z1234,Z1234⟩,⟨(R (R Z2059 u72 72) u102 102),Z6260,(R (R Z2059 u72 72) u102 102),(R (R Z2059 u72 72) u102 102)⟩,⟨(R u121 Z2934 121),(R (R Z7046 u44 44) u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z673,Z3868,Z673,Z673⟩,⟨(R u91 Z1427 91),Z5143,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2353 u38 38),Z6600,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3155,(R (R Z7231 u44 44) u108 108),Z3155,Z3155⟩⟩,⟨⟨Z757,Z4250,Z757,Z757⟩,⟨(R u27 Z1571 27),(R Z5487 u22 22),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2469,(R (R Z6757 u44 44) u108 108),Z2469,Z2469⟩,⟨Z3291,Z7387,Z3291,Z3291⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3297,(R (R Z7427 u44 44) u108 108),(R u1 Z9 1)⟩,⟨Z764,(R Z4318 u22 22),Z764,Z764⟩,⟨(R u91 Z1586 91),(R Z5504 u22 22),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2477,Z6764,Z2477,Z2477⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3469,(R (R Z7769 u44 44) u108 108),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u18 Z1001 18),(R (R (R Z4784 u8 8) u22 22) u72 72),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R Z1817 u97 97),Z6056,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u54 (R (R Z2779 u22 22) u38 38) 54),Z6908,(R u54 (R (R Z2779 u22 22) u38 38) 54),(R u54 (R (R Z2779 u22 22) u38 38) 54)⟩⟩,⟨⟨(R u27 Z522 27),Z3689,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1248 u72 72),(R (R Z4879 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u57 Z2076 57),Z6270,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2940 121),Z7056,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z678,Z3879,Z678,Z678⟩,⟨(R u21 Z1455 21),Z5189,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2361,Z6605,Z2361,Z2361⟩,⟨(R u54 Z3173 54),(R (R Z7241 u44 44) u108 108),(R u54 Z3173 54),(R u54 Z3173 54)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3315,(R (R Z7461 u44 44) u108 108),(R u1 Z36 1)⟩,⟨Z784,Z4526,Z784,Z784⟩,⟨Z1629,Z5737,Z1629,Z1629⟩,⟨(R u54 (R u18 Z2559 18) 54),Z6791,(R u54 (R u18 Z2559 18) 54),(R u54 (R u18 Z2559 18) 54)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3519,(R (R Z7798 u44 44) u108 108),(R (R Z322 u5 5) u8 8)⟩,⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z4810 u8 8) u22 22) u72 72),(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R u37 Z1878 37),Z6098,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2843,Z6938,Z2843,Z2843⟩⟩,⟨⟨Z567,Z3749,Z567,Z567⟩,⟨Z1330,(R (R Z4901 u8 8) u72 72),Z1330,Z1330⟩,⟨Z2162,Z6346,Z2162,Z2162⟩,⟨(R u121 Z2974 121),Z7109,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z700,(R (R Z3986 u8 8) u72 72),Z700,Z700⟩,⟨Z1506,(R Z5320 u22 22),Z1506,Z1506⟩,⟨Z2388,(R (R Z6632 u44 44) u108 108),Z2388,Z2388⟩,⟨(R Z3210 u118 118),(R (R Z7273 u44 44) u108 108),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3355,(R (R Z7636 u44 44) u108 108),(R u1 Z92 1)⟩,⟨Z815,Z4715,Z815,Z815⟩,⟨Z1651,Z5958,Z1651,Z1651⟩,⟨(R u116 Z2674 116),Z6854,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z429,Z3575,Z7836,Z429⟩,⟨Z1168,(R (R Z4828 u8 8) u72 72),Z1168,Z1168⟩,⟨(R u37 Z1969 37),(R (R Z6143 u44 44) u108 108),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2868,Z6990,Z2868,Z2868⟩⟩,⟨⟨(R Z614 u108 108),Z3816,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1383 91),(R Z4965 u22 22),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2278 37),Z6498,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7146,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z716,(R (R Z4034 u8 8) u72 72),Z716,Z716⟩,⟨Z1533,Z5371,Z1533,Z1533⟩,⟨Z2416,Z6688,Z2416,Z2416⟩,⟨Z3258,Z7335,Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z161,Z3412,Z7680,Z161⟩,⟨(R u27 Z941 27),(R (R Z4749 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R Z6004 u44 44) u108 108),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R u116 Z2690 116),Z6883,(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨Z492,Z3616,Z492,Z492⟩,⟨Z1206,(R (R Z4849 u8 8) u72 72),Z1206,Z1206⟩,⟨Z2011,(R (R Z6206 u44 44) u108 108),Z2011,Z2011⟩,⟨Z2905,Z7022,Z2905,Z2905⟩⟩,⟨⟨(R Z644 u5 5),Z3840,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u27 Z1400 27),(R Z5094 u22 22),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2325,(R (R Z6575 u44 44) u108 108),Z2325,Z2325⟩,⟨(R u57 Z3118 57),Z7182,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z738,Z4146,Z738,Z738⟩,⟨Z1550,(R Z5450 u22 22),Z1550,Z1550⟩,⟨Z2445,Z6739,Z2445,Z2445⟩,⟨Z3275,(R (R Z7370 u44 44) u108 108),Z3275,Z3275⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3303,Z7435,(R u65 Z19 65)⟩,⟨Z770,(R Z4338 u22 22),Z770,Z770⟩,⟨(R u91 Z1596 91),Z5540,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2484 u108 108),Z6771,(R Z2484 u108 108),(R Z2484 u108 108)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3475,Z7775,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u116 Z1022 116),(R (R Z4792 u8 8) u72 72),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R (R Z1842 u34 34) u44 44) u52 52),Z6068,(R (R (R Z1842 u34 34) u44 44) u52 52),(R (R (R Z1842 u34 34) u44 44) u52 52)⟩,⟨Z2814,Z6915,Z2814,Z2814⟩⟩,⟨⟨(R u91 Z541 91),Z3694,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1252 u72 72),(R (R Z4886 u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u121 Z2096 121),Z6290,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2944 121),(R (R Z7061 u44 44) u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z682,Z3883,Z682,Z682⟩,⟨Z1470,Z5206,Z1470,Z1470⟩,⟨Z2368,Z6609,Z2368,Z2368⟩,⟨Z3181,Z7257,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3321,Z7467,(R u18 (R u1 Z41 1) 18)⟩,⟨Z796,Z4546,Z796,Z796⟩,⟨Z1634,Z5749,Z1634,Z1634⟩,⟨Z2613,(R (R Z6822 u44 44) u108 108),Z2613,Z2613⟩⟩,⟨⟨Z343,Z3525,Z7806,Z343⟩,⟨(R (R Z1147 u82 82) u118 118),(R (R Z4814 u8 8) u72 72),(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨(R u101 Z1895 101),Z6110,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2852,Z6944,Z2852,Z2852⟩⟩,⟨⟨Z582,Z3757,Z582,Z582⟩,⟨(R Z1355 u82 82),Z4908,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2181,Z6464,Z2181,Z2181⟩,⟨(R u121 Z2978 121),Z7113,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z704,(R (R Z3998 u8 8) u72 72),Z704,Z704⟩,⟨Z1513,Z5340,Z1513,Z1513⟩,⟨Z2395,(R (R Z6646 u44 44) u108 108),Z2395,Z2395⟩,⟨Z3233,Z7281,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3375,Z7654,(R u1 Z103 1)⟩,⟨(R Z824 u72 72),Z4730,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1655,Z5970,Z1655,Z1655⟩,⟨(R u116 Z2678 116),Z6858,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3589,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1182,(R (R Z4835 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u37 Z1973 37),Z6162,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u54 Z2875 54),Z7004,(R u54 Z2875 54),(R u54 Z2875 54)⟩⟩,⟨⟨Z618,Z3821,Z618,Z618⟩,⟨(R u91 Z1388 91),Z5008,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2291 37),(R (R Z6507 u44 44) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3074 u52 52),(R (R Z7152 u44 44) u108 108),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z720,(R (R Z4046 u8 8) u72 72),Z720,Z720⟩,⟨Z1537,Z5415,Z1537,Z1537⟩,⟨Z2429,Z6720,Z2429,Z2429⟩,⟨Z3263,Z7341,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3418,Z7700,(R Z166 u8 8)⟩,⟨(R u91 Z964 91),(R (R Z4757 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1782,Z6010,Z1782,Z1782⟩,⟨(R u116 Z2696 116),Z6889,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z501,Z3644,Z501,Z501⟩,⟨(R Z1223 u22 22),(R (R Z4854 u8 8) u72 72),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6226,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 Z2924 57),Z7030,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z665,Z3859,Z665,Z665⟩,⟨(R u27 Z1404 27),(R Z5100 u22 22),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2339,Z6579,Z2339,Z2339⟩,⟨(R u121 Z3137 121),Z7193,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z749,Z4178,Z749,Z749⟩,⟨(R u27 Z1558 27),(R Z5461 u22 22),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2455,Z6746,Z2455,Z2455⟩,⟨Z3280,Z7376,Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3307,Z7442,(R u65 Z24 65)⟩,⟨Z774,(R Z4362 u22 22),Z774,Z774⟩,⟨Z1608,Z5604,Z1608,Z1608⟩,⟨(R u57 Z2490 57),Z6777,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3493,(R (R Z7781 u44 44) u108 108),(R (R Z295 u72 72) u102 102)⟩,⟨(R u116 Z1034 116),(R (R (R Z4799 u8 8) u22 22) u72 72),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u98 Z1848 98),(R (R Z6074 u44 44) u108 108),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R Z2830 u53 53),Z6923,(R Z2830 u53 53),(R Z2830 u53 53)⟩⟩,⟨⟨(R u91 Z550 91),Z3719,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4891 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2112 u97 97),Z6318,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u57 Z2948 57),Z7070,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z686,Z3888,Z686,Z686⟩,⟨(R Z1494 u85 85),(R Z5215 u22 22),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2377 u102 102),Z6621,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3196,Z7263,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3326,(R (R Z7473 u44 44) u108 108),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z802 u8 8),Z4614,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1642,Z5849,Z1642,Z1642⟩,⟨(R u116 Z2621 116),Z6830,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R Z350 u72 72),Z3546,Z7817,(R Z350 u72 72)⟩,⟨(R u21 Z1151 21),(R (R Z4819 u8 8) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1902 101),Z6126,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2856,(R (R Z6975 u44 44) u108 108),Z2856,Z2856⟩⟩,⟨⟨Z593,Z3786,Z593,Z593⟩,⟨(R u27 Z1363 27),Z4932,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2207,(R (R Z6468 u44 44) u108 108),Z2207,Z2207⟩,⟨(R u121 Z2982 121),Z7126,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z708,(R (R Z4007 u8 8) u72 72),Z708,Z708⟩,⟨(R Z1524 u22 22),Z5350,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2403,(R (R Z6650 u44 44) u108 108),Z2403,Z2403⟩,⟨Z3239,Z7298,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3382,Z7662,(R u65 Z118 65)⟩,⟨(R Z828 u72 72),(R (R (R Z4736 u8 8) u22 22) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5994,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2682 116),(R (R Z6864 u44 44) u108 108),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨Z462,Z3596,Z462,Z462⟩,⟨Z1194,(R (R Z4839 u8 8) u72 72),Z1194,Z1194⟩,⟨(R u101 Z1987 101),Z6174,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u116 Z2891 116),Z7010,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨Z630,Z3826,Z630,Z630⟩,⟨(R u91 Z1392 91),Z5075,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2307 101),Z6512,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u116 Z3089 116),Z7161,(R u116 Z3089 116),(R u116 Z3089 116)⟩⟩,⟨⟨Z724,(R Z4062 u22 22),Z724,Z724⟩,⟨Z1541,(R Z5423 u22 22),Z1541,Z1541⟩,⟨Z2433,Z6725,Z2433,Z2433⟩,⟨Z3267,Z7348,Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z187,Z3437,(R (R Z7712 u44 44) u108 108),Z187⟩,⟨(R u91 Z973 91),(R (R Z4771 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1789,Z6026,Z1789,Z1789⟩,⟨(R u101 Z2738 101),(R (R Z6894 u44 44) u108 108),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z507,Z3654,Z507,Z507⟩,⟨Z1228,(R (R Z4858 u8 8) u72 72),Z1228,Z1228⟩,⟨Z2042,Z6250,Z2042,Z2042⟩,⟨(R u121 Z2931 121),Z7042,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z670,Z3863,Z670,Z670⟩,⟨(R u91 Z1424 91),Z5120,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2348,Z6596,Z2348,Z2348⟩,⟨(R u121 Z3144 121),Z7197,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z753,Z4210,Z753,Z753⟩,⟨(R u27 Z1565 27),(R Z5469 u22 22),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2463,Z6753,Z2463,Z2463⟩,⟨Z3284,(R (R Z7382 u44 44) u108 108),Z3284,Z3284⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3311,Z7455,(R u65 Z29 65)⟩,⟨Z778,Z4498,Z778,Z778⟩,⟨Z1622,Z5730,Z1622,Z1622⟩,⟨(R u121 Z2532 121),Z6785,(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨Z300,Z3509,Z7789,Z300⟩,⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22) u53 53),(R (R (R Z4803 u8 8) u22 22) u72 72),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22) u53 53),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22) u53 53)⟩,⟨(R u116 (R u98 Z1856 98) 116),Z6082,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨Z2836,Z6927,Z2836,Z2836⟩⟩,⟨⟨(R u91 Z558 91),Z3742,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4897 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2150,(R (R Z6322 u44 44) u108 108),Z2150,Z2150⟩,⟨(R u57 Z2953 57),(R (R Z7075 u44 44) u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z690,(R (R Z3974 u8 8) u72 72),Z690,Z690⟩,⟨Z1500,(R Z5314 u22 22),Z1500,Z1500⟩,⟨(R Z2381 u102 102),Z6626,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R Z3205 u118 118),Z7267,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩⟩,⟨⟨⟨Z88,Z3341,Z7481,Z88⟩,⟨Z807,Z4666,Z807,Z807⟩,⟨Z1647,Z5907,Z1647,Z1647⟩,⟨(R u116 Z2630 116),Z6848,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R u1 Z411 1),Z3564,(R (R Z7825 u44 44) u108 108),(R u1 Z411 1)⟩,⟨(R u21 Z1161 21),(R (R Z4824 u8 8) u72 72),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u37 Z1959 37),Z6138,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u54 Z2861 54),Z6983,(R u54 Z2861 54),(R u54 Z2861 54)⟩⟩,⟨⟨Z605,Z3810,Z605,Z605⟩,⟨(R u91 Z1379 91),(R Z4956 u22 22),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2220 u108 108),Z6474,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7140,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z712,(R (R Z4022 u8 8) u72 72),Z712,Z712⟩,⟨Z1528,Z5360,Z1528,Z1528⟩,⟨Z2411,Z6666,Z2411,Z2411⟩,⟨Z3247,Z7302,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3388,(R (R Z7671 u44 44) u108 108),(R u65 Z129 65)⟩,⟨(R (R u18 (R Z904 u17 17) 18) u22 22),(R (R Z4740 u8 8) u72 72),(R (R u18 (R Z904 u17 17) 18) u22 22),(R (R u18 (R Z904 u17 17) 18) u22 22)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z5999,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨(R u116 Z2686 116),Z6872,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z482,Z3603,Z482,Z482⟩,⟨(R Z1198 u85 85),(R (R Z4845 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1997 101),Z6190,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2895,(R (R Z7016 u44 44) u108 108),Z2895,Z2895⟩⟩,⟨⟨(R Z639 u5 5),Z3833,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1396 27),Z5086,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2316 101),Z6570,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3106 57),Z7177,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z731,Z4122,Z731,Z731⟩,⟨Z1546,(R Z5433 u22 22),Z1546,Z1546⟩,⟨Z2438,Z6732,Z2438,Z2438⟩,⟨Z3271,Z7364,Z3271,Z3271⟩⟩⟩,⟨⟨⟨Z191,Z3447,Z7718,Z191⟩,⟨Z989,(R (R Z4780 u8 8) u72 72),Z989,Z989⟩,⟨(R Z1812 u97 97),Z6034,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u54 (R (R Z2774 u38 38) u53 53) 54),Z6900,(R u54 (R (R Z2774 u38 38) u53 53) 54),(R u54 (R (R Z2774 u38 38) u53 53) 54)⟩⟩,⟨⟨Z511,Z3663,Z511,Z511⟩,⟨Z1236,(R (R Z4866 u8 8) u72 72),Z1236,Z1236⟩,⟨(R (R Z2060 u72 72) u102 102),Z6262,(R (R Z2060 u72 72) u102 102),(R (R Z2060 u72 72) u102 102)⟩,⟨(R u121 Z2935 121),Z7047,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z674,Z3873,Z674,Z674⟩,⟨(R u91 Z1428 91),Z5144,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2354 u38 38),(R (R Z6601 u44 44) u108 108),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3158,Z7232,Z3158,Z3158⟩⟩,⟨⟨Z758,Z4271,Z758,Z758⟩,⟨(R u27 Z1572 27),(R Z5488 u22 22),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2470,Z6758,Z2470,Z2470⟩,⟨Z3292,Z7390,Z3292,Z3292⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43459 ok43459)
