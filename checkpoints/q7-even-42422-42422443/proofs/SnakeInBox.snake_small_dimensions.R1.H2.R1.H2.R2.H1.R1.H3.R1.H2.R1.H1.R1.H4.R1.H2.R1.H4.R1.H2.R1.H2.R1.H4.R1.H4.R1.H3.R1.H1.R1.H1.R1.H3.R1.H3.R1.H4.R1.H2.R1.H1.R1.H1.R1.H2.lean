import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s25592 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7896044218846057807900) (lf 57349) (lf 57349)) (node (lf 11745419399) (lf 8560172030501967134728) (lf 11745419399) (lf 11745419399)) (lf 6510272537) (lf 16980599019)) (node (node (lf 94568470126724) (lf 109962437984296) (lf 94568470126724) (lf 94568470126724)) (node (lf 1466515) (lf 129751902421006) (lf 1466515) (lf 1466515)) (lf 70925010329693) (lf 70926889525345)) (node (node (lf 828750302635278472) (lf 1144030867007455316) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 35738221977645) (lf 122056797306916) (lf 35738221977645) (lf 35738221977645)) (lf 1908841) (lf 3359035)) (node (node (lf 8191210140627843072142) (lf 12013797408) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 11953940565910645915652) (lf 131407411994799) (lf 6198808653873847435288))) (node (node (node (lf 89070240841860) (lf 1008892085954936860) (lf 89070240841860) (lf 89070240841860)) (node (lf 1044936279962468516) (lf 6936696424625011425292) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 14832853203) (lf 114852565098911132447113276)) (node (node (lf 87970460827784) (lf 6862999537914772619308) (lf 87970460827784) (lf 87970460827784)) (node (lf 1515687) (lf 8560009910810986151962) (lf 1515687) (lf 1515687)) (lf 15101304993) (lf 1157564759124213952)) (node (node (lf 33537319477275) (lf 1144050658216755320) (lf 33537319477275) (lf 33537319477275)) (node (lf 139101174472877) (lf 130855037943876) (lf 139101174472877) (lf 139101174472877)) (lf 128108608659625) (lf 3260747)) (node (node (lf 10625756967207516225560) (lf 13154803780) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 15638012101) (lf 2056437) (lf 8264916047727113371672))) (node (node (node (lf 13221798021) (lf 8265006123018195828766) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 140746884644876) (lf 1417261) (lf 1417261)) (lf 123709890978005) (lf 139104127525053)) (node (node (lf 12147957893) (lf 7084387492795500675124) (lf 12147957893) (lf 12147957893)) (node (lf 8120705081) (lf 8560280126788628873242) (lf 8120705081) (lf 8120705081)) (lf 64328745918501) (lf 3244301)) (node (node (lf 121506572230797) (lf 9150621013826612281444) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953575583) (lf 140753461313646) (lf 12953575583) (lf 12953575583)) (lf 16040960235) (lf 3514795)) (node (node (lf 1351843) (lf 16577822828) (lf 1351843) (lf 1351843)) (lf 7449731087) (lf 8121131061) (lf 7896161310237346398232))) (node (node (node (lf 1188972292462395396) (lf 6862999535715749363752) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1433647) (lf 8559982882616152113166) (lf 1433647) (lf 1433647)) (lf 105785658228184424664121374) (lf 9445881518900173848766)) (node (node (lf 10268893319) (lf 1008916280579457088) (lf 10268893319) (lf 10268893319)) (node (lf 105016045559963) (lf 130852622024736) (lf 105016045559963) (lf 105016045559963)) (lf 134705543946405) (lf 3244321)) (node (node (lf 52228882915343) (lf 12013633548) (lf 52228882915343) (lf 52228882915343)) (lf 141300197744801) (lf 13429788191944845590572) (lf 3252619)) (node (node (lf 125905692565637) (lf 8781343808202534502408) (lf 125905692565637) (lf 125905692565637)) (lf 14832804051) (lf 2089207) (lf 6862945485923151052828)))) (node (node (node (node (lf 286727) (lf 9297996768450533867548) (lf 286727) (lf 286727)) (node (lf 57727112241161) (lf 8707863076682223829000) (lf 57727112241161) (lf 57727112241161)) (lf 8120868889) (lf 17114816731)) (node (node (lf 9961593105864873598986) (lf 8265096200508301541416) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 103916265447589) (lf 8560136005003482988558) (lf 103916265447589) (lf 103916265447589)) (lf 70925010329633) (lf 70926621089857)) (node (node (lf 85232590831888008332066826) (lf 1135030264822464608) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 68723839311901) (lf 140748495257636) (lf 68723839311901) (lf 68723839311901)) (lf 66528037642343) (lf 3375425)) (node (node (lf 35736342749213) (lf 1112516662047604768) (lf 35736342749213) (lf 35736342749213)) (lf 125357748953220) (lf 131407344877742) (lf 8264843990133075312664))) (node (node (node (lf 4630585349) (lf 1116978477548830748) (lf 4630585349) (lf 4630585349)) (node (lf 11745468579) (lf 8707583855704349605900) (lf 11745468579) (lf 11745468579)) (lf 16846151899) (lf 139105067180253)) (node (node (lf 1728659) (lf 7822257251347178405932) (lf 1728659) (lf 1728659)) (node (lf 1466535) (lf 107762474844186) (lf 1466535) (lf 1466535)) (lf 7181459491) (lf 3252619)) (node (node (lf 51131384569883) (lf 9150593983432754987092) (lf 51131384569883) (lf 51131384569883)) (node (lf 139100905906333) (lf 129757136912476) (lf 139100905906333) (lf 139100905906333)) (lf 136904835899561) (lf 3277145)) (node (node (lf 12953329823) (lf 14765416540) (lf 12953329823) (lf 12953329823)) (lf 15638012041) (lf 2056439) (lf 7822257240352062128152))) (node (node (node (lf 2617319431) (lf 1135017067864358942) (lf 2617319431) (lf 2617319431)) (node (lf 59927477723149) (lf 8560172032700990390284) (lf 59927477723149) (lf 59927477723149)) (lf 139103053766813) (lf 9445872513899808129212)) (node (node (lf 14295670941) (lf 1144024268595511348) (lf 14295670941) (lf 14295670941)) (node (lf 12416622745) (lf 8781650062872800903194) (lf 12416622745) (lf 12416622745)) (lf 128108474425509) (lf 3162383)) (node (node (lf 121508719763613) (lf 1135043453861691504) (lf 121508719763613) (lf 121508719763613)) (node (lf 17114325179) (lf 8707854102468317904964) (lf 17114325179) (lf 17114325179)) (lf 16040943843) (lf 3260781)) (node (node (lf 1351717) (lf 17181335680) (lf 1351717) (lf 1351717)) (lf 14698586323) (lf 16712114389) (lf 9150548914451132366872))) (node (node (node (lf 11342651529) (lf 9150395800859894513704) (lf 11342651529) (lf 11342651529)) (node (lf 12819226767) (lf 7231844330904412749838) (lf 12819226767) (lf 12819226767)) (lf 123710025162911) (lf 70927023841393)) (node (node (lf 10671546503) (lf 1144024269400817728) (lf 10671546503) (lf 10671546503)) (node (lf 12819325083) (lf 8707709967489032486944) (lf 12819325083) (lf 12819325083)) (lf 9003056068993060733092) (lf 3227941)) (node (node (lf 122606352326811) (lf 1071955127001006092) (lf 122606352326811) (lf 122606352326811)) (lf 869299194305118368) (lf 139104127590573) (lf 3187075)) (node (node (lf 8412490009117514285188) (lf 8560009900915381501960) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 16443482325) (lf 8658034793) (lf 8486258964412544385052)))) (node (node (node (node (lf 548899) (lf 9371810766343270563868) (lf 548899) (lf 548899)) (node (lf 10920940896786378440740) (lf 84671790792716) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 1549304248956272664) (lf 2072701)) (node (node (lf 11745353871) (lf 1026913081534218280) (lf 11745353871) (lf 11745353871)) (node (lf 12685058213) (lf 8191345238716696985614) (lf 12685058213) (lf 12685058213)) (lf 8657838113) (lf 141304359002361)) (node (node (lf 120409073901723) (lf 1144039663100477540) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115557187757) (lf 127555966140476) (lf 106115557187757) (lf 106115557187757)) (lf 62129454227497) (lf 3195205)) (node (node (lf 53330676293663) (lf 12013830180) (lf 53330676293663) (lf 53330676293663)) (lf 15503794311) (lf 62129856946281) (lf 711652311524687896))) (node (node (node (lf 1122437) (lf 9372062967922403770396) (lf 1122437) (lf 1122437)) (node (lf 15772115117) (lf 8707601870102859120652) (lf 15772115117) (lf 15772115117)) (lf 9224371956933029675162) (lf 141304224719069)) (node (node (lf 12147957907) (lf 7822284272944942678060) (lf 12147957907) (lf 12147957907)) (node (lf 2023615) (lf 129752707727386) (lf 2023615) (lf 2023615)) (lf 15772475619) (lf 3178761)) (node (node (lf 51131384569869) (lf 1035951067114553440) (lf 51131384569869) (lf 51131384569869)) (node (lf 9298010295745849426076) (lf 129757271130206) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1117020816129425576) (lf 3277149)) (node (node (lf 12953329821) (lf 14899634270) (lf 12953329821) (lf 12953329821)) (lf 15638012041) (lf 2056419) (lf 9150422813661565763608))) (node (node (node (lf 1122439) (lf 9150593953745941037086) (lf 1122439) (lf 1122439)) (node (lf 12684992653) (lf 9445723834631716569100) (lf 12684992653) (lf 12684992653)) (lf 1008927827197329564) (lf 115457138711704186634747966)) (node (node (lf 954862087519273106) (lf 1135006070466281524) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 16711688377) (lf 8117306070738196004896) (lf 16711688377) (lf 16711688377)) (lf 134706081112293) (lf 3326223)) (node (node (lf 121508719730829) (lf 12013600776) (lf 121508719730829) (lf 121508719730829)) (node (lf 9371810785588751483038) (lf 9445804930211334963268) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 2056427) (lf 3285391)) (node (node (lf 88255274414894044026257412) (lf 1153057307447263300) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 981902380739747986) (lf 16980549813) (lf 9298167903037351002136))) (node (node (node (lf 221195) (lf 8486340035802906968104) (lf 221195) (lf 221195)) (node (lf 1071961176664227982) (lf 6936714440123032567822) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 140202699612319) (lf 70927023808609)) (node (node (lf 1253401) (lf 9371954901322555981888) (lf 1253401) (lf 1253401)) (node (lf 35738222026805) (lf 8560280130087163756576) (lf 35738222026805) (lf 35738222026805)) (lf 131407277777123) (lf 3391797)) (node (node (lf 122606218076303) (lf 16577052686) (lf 122606218076303) (lf 122606218076303)) (lf 1153027620096901280) (lf 1135037413930598572) (lf 3416479)) (node (node (lf 3154452519) (lf 107761266884616) (lf 3154452519) (lf 3154452519)) (lf 14967038163) (lf 1153058410315284712) (lf 8412490002516081475612)))) (node (node (node (node (lf 1335429) (lf 1117002669220626460) (lf 1335429) (lf 1335429)) (node (lf 128105521160357) (lf 8559982881516640485388) (lf 128105521160357) (lf 128105521160357)) (lf 6241869851) (lf 70926889361469)) (node (node (lf 1319055) (lf 9150620980841263448104) (lf 1319055) (lf 1319055)) (node (lf 516153) (lf 87971265249306) (lf 516153) (lf 516153)) (lf 17248821471) (lf 141304224751841)) (node (node (lf 981886983818403986) (lf 136352864600176) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 139100906021037) (lf 120959433146436) (lf 139100906021037) (lf 139100906021037)) (lf 13282196226605860044840) (lf 3342661)) (node (node (lf 53330676293657) (lf 12617932860) (lf 53330676293657) (lf 53330676293657)) (lf 15436677254) (lf 13577380161132323242088) (lf 8412471985918548705304))) (node (node (node (lf 11074117765) (lf 756691606333358110) (lf 11074117765) (lf 11074117765)) (node (lf 128654538801314) (lf 122055186694156) (lf 128654538801314) (lf 128654538801314)) (lf 12839366271999406669852) (lf 141304224522429)) (node (node (lf 14295670931) (lf 8265096202707324796972) (lf 14295670931) (lf 14295670931)) (node (lf 9076653869361316282518) (lf 8117414153830718210074) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 55531981545509) (lf 3293449)) (node (node (lf 10537361549) (lf 9298276029010826690656) (lf 10537361549) (lf 10537361549)) (node (lf 8523341883) (lf 130857453863016) (lf 8523341883) (lf 8523341883)) (lf 1925227) (lf 3211615)) (node (node (lf 15101075617) (lf 15570722920) (lf 15101075617) (lf 15101075617)) (lf 1925339) (lf 1859763) (lf 1008916277895102488))) (node (node (node (lf 1237127) (lf 9150620975343705309214) (lf 1237127) (lf 1237127)) (node (lf 130304812884133) (lf 9445804899425009385484) (lf 130304812884133) (lf 130304812884133)) (lf 1826911) (lf 140203773386943)) (node (node (lf 1237015) (lf 9150620990736868098106) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 120957017227296) (lf 1531963) (lf 1531963)) (lf 128108474179749) (lf 3440927)) (node (node (lf 52229017165851) (lf 1112510063367127048) (lf 52229017165851) (lf 52229017165851)) (lf 70922862567457) (lf 68727060930661) (lf 3457393)) (node (node (lf 125905692598437) (lf 5903597689503081414664) (lf 125905692598437) (lf 125905692598437)) (lf 6241820741) (lf 991351) (lf 6862900449926877265948))) (node (node (node (lf 1206988891270258698) (lf 8412580081105698816040) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 417811) (lf 107761669537806) (lf 417811) (lf 417811)) (lf 1144037465621446814) (lf 70927023611969)) (node (node (lf 10268893321) (lf 9298276011418640646208) (lf 10268893321) (lf 10268893321)) (node (lf 33539064504349) (lf 8560289137286418513952) (lf 33539064504349) (lf 33539064504349)) (lf 16040911075) (lf 3424567)) (node (node (lf 7010483411371519295630) (lf 16577151002) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1613893) (lf 69826438324271) (lf 3277185)) (node (node (lf 11342766215) (lf 129751499767816) (lf 11342766215) (lf 11342766215)) (lf 6510272597) (lf 1153058410315186360) (lf 9150395794262824747036))))) (node (node (node (node (node (lf 155653) (lf 8264979100320919928860) (lf 155653) (lf 155653)) (node (lf 15503581351) (lf 8781532959386884407304) (lf 15503581351) (lf 15503581351)) (lf 8120885273) (lf 16980599003)) (node (node (lf 1171471) (lf 1117002670025932840) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 130851414065166) (lf 1482805) (lf 1482805)) (lf 53332690051105) (lf 70926889525313)) (node (node (lf 17044376608787) (lf 1026938376207237206) (lf 17044376608787) (lf 17044376608787)) (node (lf 35738221977629) (lf 127554355527716) (lf 35738221977629) (lf 35738221977629)) (lf 62129454243941) (lf 3522875)) (node (node (lf 8191210140077751713934) (lf 10738393120) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 125908377215173) (lf 140203773485231) (lf 6346382606463792283672))) (node (node (node (lf 1089541) (lf 9150593952646429409308) (lf 1089541) (lf 1089541)) (node (lf 1044928033423917192) (lf 7231844329804901122060) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 16846135515) (lf 114852675792886373586534460)) (node (node (lf 1204243) (lf 7084360466799689891884) (lf 1204243) (lf 1204243)) (node (lf 1515671) (lf 8707583863400931000346) (lf 1515671) (lf 1515671)) (lf 141302345474209) (lf 1157564758855778496)) (node (node (lf 51129505521691) (lf 1144052857240010876) (lf 51129505521691) (lf 51129505521691)) (node (lf 139101174472861) (lf 140750642741316) (lf 139101174472861) (lf 139101174472861)) (lf 136904835915977) (lf 3342667)) (node (node (lf 10625756967207516209176) (lf 13154312260) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 13490495625) (lf 2007267) (lf 9150359763266782461976))) (node (node (node (lf 1105927) (lf 1026930676807270430) (lf 1105927) (lf 1105927)) (node (lf 33538124849165) (lf 8117414146134136815628) (lf 33538124849165) (lf 33538124849165)) (lf 139103322218715) (lf 9445872513900345131228)) (node (node (lf 14295441541) (lf 9150422829054728552500) (lf 14295441541) (lf 14295441541)) (node (lf 3825541145) (lf 8707854079378573721626) (lf 3825541145) (lf 3825541145)) (lf 59930162274341) (lf 3260685)) (node (node (lf 121508719730843) (lf 1117018059967430756) (lf 121508719730843) (lf 121508719730843)) (node (lf 17114341567) (lf 8781532987974186729532) (lf 17114341567) (lf 17114341567)) (lf 15906726115) (lf 3309929)) (node (node (lf 15235063971) (lf 15973376110) (lf 15235063971) (lf 15235063971)) (lf 1843401) (lf 8389566517) (lf 8265096191712208519192))) (node (node (node (lf 9740061028098481635332) (lf 900818892795314216) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 61026049777679) (lf 6051252710184853962766) (lf 61026049777679) (lf 61026049777679)) (lf 123710025195735) (lf 9408965512754617893054)) (node (node (lf 14429659287) (lf 109964048597056) (lf 14429659287) (lf 14429659287)) (node (lf 12685107355) (lf 140748226822176) (lf 12685107355) (lf 12685107355)) (lf 9003074085041039229124) (lf 3277089)) (node (node (lf 86441664369572064459407374) (lf 9396215820) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 141300197728441) (lf 13429788193594314358828) (lf 3424633)) (node (node (lf 125906229436549) (lf 6051252706886319079432) (lf 125906229436549) (lf 125906229436549)) (lf 14295916741) (lf 2023655) (lf 900812294920142876)))) (node (node (node (node (lf 548871) (lf 900825489059872796) (lf 548871) (lf 548871)) (node (lf 31338833158153) (lf 8781650052977196253192) (lf 31338833158153) (lf 31338833158153)) (lf 8120967193) (lf 17114816699)) (node (node (lf 81605370723245044522893318) (lf 8412724196293774934056) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12685090997) (lf 8191237152325639897102) (lf 12685090997) (lf 12685090997)) (lf 8657838173) (lf 70926620958785)) (node (node (lf 85232590957989897477251082) (lf 1144037464077221984) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 68723570810925) (lf 107764756545596) (lf 68723570810925) (lf 68723570810925)) (lf 62129454243881) (lf 3408193)) (node (node (lf 53328528793629) (lf 1112518861070893088) (lf 53328528793629) (lf 53328528793629)) (lf 1026937276696404100) (lf 139654017663150) (lf 702645112269930520))) (node (node (node (lf 2483134469) (lf 1134992876326748188) (lf 2483134469) (lf 2483134469)) (node (lf 12550791341) (lf 9445453618654073847820) (lf 12550791341) (lf 12550791341)) (lf 14967070875) (lf 139105067180221)) (node (node (lf 10403111059) (lf 8264979109117012951084) (lf 10403111059) (lf 10403111059)) (node (lf 1466519) (lf 120956614574106) (lf 1466519) (lf 1466519)) (lf 15504023779) (lf 3318163)) (node (node (lf 33537319477261) (lf 9150593984532266614870) (lf 33537319477261) (lf 33537319477261)) (node (lf 7084401006900703232156) (lf 130856648556636) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 128108474212521) (lf 3178845)) (node (node (lf 15100813471) (lf 14764925020) (lf 15100813471) (lf 15100813471)) (lf 15638012101) (lf 2023651) (lf 7896044216647034552344))) (node (node (node (lf 9597689991) (lf 1144024267119116318) (lf 9597689991) (lf 9597689991)) (node (lf 12684992677) (lf 8781532961585907662860) (lf 12684992677) (lf 12684992677)) (lf 139103322218709) (lf 9445872510601273245884)) (node (node (lf 14295670917) (lf 9298167918430513791028) (lf 14295670917) (lf 14295670917)) (node (lf 16711622837) (lf 9445804907121590779930) (lf 16711622837) (lf 16711622837)) (lf 130307497681093) (lf 3211535)) (node (node (lf 12684861581) (lf 1144050653250650224) (lf 12684861581) (lf 12684861581)) (node (lf 12819226783) (lf 8781641078763290329156) (lf 12819226783) (lf 12819226783)) (lf 16846282987) (lf 3309933)) (node (node (lf 24741763391523) (lf 17180917879) (lf 24741763391523) (lf 24741763391523)) (lf 14698602707) (lf 16712114357) (lf 8412724187497681911832))) (node (node (node (lf 7379454317793297612932) (lf 9297969753449839362088) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16040583343) (lf 8117288046444081840142) (lf 16040583343) (lf 16040583343)) (lf 140202833862815) (lf 70927023841377)) (node (node (lf 14429708439) (lf 1008911877164236864) (lf 14429708439) (lf 14429708439)) (node (lf 16845856923) (lf 8781496943784004911136) (lf 16845856923) (lf 16845856923)) (lf 9003074083391570215076) (lf 3309861)) (node (node (lf 122608365609119) (lf 1153057303689166860) (lf 122608365609119) (lf 122608365609119)) (lf 1153027620231151800) (lf 138554371817700) (lf 3219847)) (node (node (lf 8412526037914533249156) (lf 90169080578056) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 16443416773) (lf 113643749955258445950943288) (lf 756690506821730332)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026930676673052700) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 92919941079177) (lf 6936669403027247153164) (lf 92919941079177) (lf 92919941079177)) (lf 1549304248956256280) (lf 68727732019293)) (node (node (lf 95668115988614) (lf 9150611973642008690728) (lf 95668115988614) (lf 95668115988614)) (node (lf 16443220149) (lf 8560280120191559106574) (lf 16443220149) (lf 16443220149)) (lf 15101321437) (lf 141304359002305)) (node (node (lf 837756402579759250) (lf 126457259884646) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 139101174472891) (lf 129754989428796) (lf 139101174472891) (lf 139101174472891)) (lf 66527500738601) (lf 3227973)) (node (node (lf 35736342732825) (lf 11006828580) (lf 35736342732825) (lf 35736342732825)) (lf 15503908999) (lf 70926084202605) (lf 9150296712871999160344))) (node (node (node (lf 11074084997) (lf 9372080982320913285148) (lf 11074084997) (lf 11074084997)) (node (lf 15772115119) (lf 103363488743436) (lf 15772115119) (lf 15772115119)) (lf 1810525) (lf 141304224719037)) (node (node (lf 14295441555) (lf 8265006130714777223212) (lf 14295441555) (lf 14295441555)) (node (lf 1368215) (lf 130852219371546) (lf 1368215) (lf 1368215)) (lf 15504007331) (lf 3211529)) (node (node (lf 10805813403) (lf 1117015860944175200) (lf 10805813403) (lf 10805813403)) (node (lf 9298023808193998979228) (lf 130856782774366) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1049465172316979368) (lf 3293533)) (node (node (lf 15100813469) (lf 14899142750) (lf 15100813469) (lf 15100813469)) (lf 745551) (lf 2056403) (lf 900825488791437336))) (node (node (node (lf 10134610055) (lf 9371954882630858309662) (lf 10134610055) (lf 10134610055)) (node (lf 15906349229) (lf 8781650055176219508748) (lf 15906349229) (lf 15906349229)) (lf 1135030266232520860) (lf 141304358887647)) (node (node (lf 954862087250788484) (lf 9298023806540972556346) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 12416524441) (lf 8191093047033168429088) (lf 12416524441) (lf 12416524441)) (lf 130307766132933) (lf 3162395)) (node (node (lf 8117414157133615939724) (lf 16577003528) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1581121) (lf 8781650099156684619868) (lf 1581121) (lf 1581121)) (lf 1941613) (lf 3309935)) (node (node (lf 125905424130211) (lf 1071978769118249054) (lf 125905424130211) (lf 125905424130211)) (lf 1744981) (lf 16443547861) (lf 1116976278525575192))) (node (node (node (lf 1155085) (lf 837761897184313384) (lf 1155085) (lf 1155085)) (node (lf 434227) (lf 7231862345302922264590) (lf 434227) (lf 434227)) (lf 1144037465621479638) (lf 70927023808577)) (node (node (lf 1677910025) (lf 1116998268758130752) (lf 1677910025) (lf 1677910025)) (node (lf 35738222026797) (lf 8707854082677108604960) (lf 35738222026797) (lf 35738222026797)) (lf 15638257891) (lf 3522869)) (node (node (lf 122608365592731) (lf 882803942785318926) (lf 122608365592731) (lf 122608365592731)) (lf 565315) (lf 138554371768492) (lf 3539325)) (node (node (lf 6912548903) (lf 120955406614536) (lf 6912548903) (lf 6912548903)) (lf 14430134423) (lf 9445854497302812360888) (lf 9150359765465805717532)))) (node (node (node (node (lf 1204359) (lf 1135017067730141212) (lf 1204359) (lf 1204359)) (node (lf 128104447385737) (lf 8781343810401557757964) (lf 128104447385737) (lf 128104447385737)) (lf 8255168603) (lf 68727329366109)) (node (node (lf 1155209) (lf 1116985074618597416) (lf 1155209) (lf 1155209)) (node (lf 93696104730989123072213014) (lf 6936696432321592819738) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 15101321377) (lf 141304224751809)) (node (node (lf 981886983952621714) (lf 138551887888496) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 106115557138605) (lf 122058944790596) (lf 106115557138605) (lf 106115557138605)) (lf 13282196226605860028456) (lf 3162443)) (node (node (lf 10625612834976808796184) (lf 12617441340) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 126458200129670) (lf 1657395039200723052) (lf 8486258962213521129496))) (node (node (node (lf 13221601413) (lf 9150341752166807830558) (lf 13221601413) (lf 13221601413)) (node (lf 128655344124076) (lf 127552744914956) (lf 128655344124076) (lf 128655344124076)) (lf 12839492374438441861148) (lf 139104664527069)) (node (node (lf 10537345157) (lf 9150539918246993887276) (lf 10537345157) (lf 10537345157)) (node (lf 3825639465) (lf 8560136011600552755226) (lf 3825639465) (lf 3825639465)) (lf 59930430971973) (lf 3326217)) (node (node (lf 12684861595) (lf 9372063005305799114848) (lf 12684861595) (lf 12684861595)) (node (lf 4228243487) (lf 140753058660456) (lf 4228243487) (lf 4228243487)) (lf 7449976939) (lf 3277151)) (node (node (lf 8265006124671624773784) (lf 15570231400) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 1917146) (lf 1728691) (lf 109961364242456))) (node (node (node (lf 1368199) (lf 1116979577060458526) (lf 1368199) (lf 1368199)) (node (lf 130303739076749) (lf 84671925010446) (lf 130303739076749) (lf 130303739076749)) (lf 69825364451415) (lf 9445881521099734106334)) (node (node (lf 2080579607) (lf 1116994970223247418) (lf 2080579607) (lf 2080579607)) (node (lf 11585104751533025091634) (lf 122056528871456) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 134706081079493) (lf 3490079)) (node (node (lf 52229017165847) (lf 1044933528968298504) (lf 52229017165847) (lf 52229017165847)) (lf 11806492703664705601592) (lf 13429788193594314408036) (lf 3482023)) (node (node (lf 125905424130181) (lf 78074452492296) (lf 125905424130181) (lf 125905424130181)) (lf 7852499029) (lf 1040503) (lf 7084261378811794538524))) (node (node (node (lf 9887652997285959254020) (lf 1008916278968844328) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1482931) (lf 120955809267726) (lf 1482931) (lf 1482931)) (lf 1144036915530088606) (lf 70926889590897)) (node (node (lf 10805780617) (lf 9372062987713613070400) (lf 10805780617) (lf 10805780617)) (node (lf 68723570860085) (lf 103365099356196) (lf 68723570860085) (lf 68723570860085)) (lf 15504007335) (lf 3473719)) (node (node (lf 8191075032088930599054) (lf 846761400327438362) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1459221260487139394) (lf 110621361578709332567834702) (lf 109962437615656)) (node (node (lf 15503532199) (lf 130851011411976) (lf 15503532199) (lf 15503532199)) (lf 8120885333) (lf 8389615675) (lf 9297969746852769595420))))) (node (node (node (node (node (lf 548869) (lf 837755300114546716) (lf 548869) (lf 548869)) (node (lf 15503515783) (lf 9445615746041636225032) (lf 15503515783) (lf 15503515783)) (lf 8120967253) (lf 16980598971)) (node (node (lf 9961593097067773902854) (lf 1135017068535447592) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11363716799950966136882) (lf 140747018862606) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 8657838175) (lf 70926889394241)) (node (node (lf 32437673631771) (lf 123158725001312) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723839311925) (lf 129753378816036) (lf 68723839311925) (lf 68723839311925)) (lf 66527500755045) (lf 3309885)) (node (node (lf 1318945) (lf 16577200160) (lf 1318945) (lf 1318945)) (lf 125907571875973) (lf 140203773452463) (lf 6862891440528599253016))) (node (node (node (lf 872488965) (lf 1035913683719208988) (lf 872488965) (lf 872488965)) (node (lf 1044936279962468488) (lf 8117288045344570212364) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 14832853147) (lf 141304224768237)) (node (node (lf 1237139) (lf 9297969755648862617644) (lf 1237139) (lf 1237139)) (node (lf 2023609) (lf 90170288537626) (lf 2023609) (lf 2023609)) (lf 17248821409) (lf 1157563659344150720)) (node (node (lf 33537051025421) (lf 8265105231896812109908) (lf 33537051025421) (lf 33537051025421)) (node (lf 103915996946589) (lf 122060555403356) (lf 103915996946589) (lf 103915996946589)) (lf 136904835915945) (lf 3211609)) (node (node (lf 106113677910173) (lf 16577495108) (lf 106113677910173) (lf 106113677910173)) (lf 1908937) (lf 2007251) (lf 9150395792063801491480))) (node (node (node (lf 1006706695) (lf 109961766895646) (lf 1006706695) (lf 1006706695)) (node (lf 59927477723173) (lf 8560136003903971360780) (lf 59927477723173) (lf 59927477723173)) (lf 123709890977949) (lf 9445872513900345131196)) (node (node (lf 14295670937) (lf 9297996781644673400884) (lf 14295670937) (lf 14295670937)) (node (lf 8120639529) (lf 8781641055673546145818) (lf 8120639529) (lf 8120639529)) (lf 130307766132963) (lf 3293453)) (node (node (lf 12684894365) (lf 1117019159479058534) (lf 12684894365) (lf 12684894365)) (node (lf 12819325103) (lf 8191345264005464424508) (lf 12819325103) (lf 12819325103)) (lf 16846266603) (lf 3195245)) (node (node (lf 1368227) (lf 16577839214) (lf 1368227) (lf 1368227)) (lf 1835208) (lf 16980582645) (lf 9150539907251877609496))) (node (node (node (lf 1188972293469052934) (lf 8412526037910170271784) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 11745419407) (lf 87970459942926) (lf 11745419407) (lf 11745419407)) (lf 140202833862875) (lf 2105473)) (node (node (lf 10671546515) (lf 1117002671636545600) (lf 10671546515) (lf 10671546515)) (node (lf 16845873339) (lf 8117414157129253093408) (lf 16845873339) (lf 16845873339)) (lf 9003074085041039229092) (lf 3326241)) (node (node (lf 88521357615255) (lf 16577036300) (lf 88521357615255) (lf 88521357615255)) (lf 141300197728417) (lf 139104127639781) (lf 3449251)) (node (node (lf 6641602578041397330052) (lf 87970057289736) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 134705007206597) (lf 2023639) (lf 8264898035527627112476)))) (node (node (node (node (lf 286739) (lf 8265006121918684200988) (lf 286739) (lf 286739)) (node (lf 57727112224777) (lf 78074720927756) (lf 57727112224777) (lf 57727112224777)) (lf 1549291054145634328) (lf 16846250171)) (node (node (lf 10671480967) (lf 8486511172588747358248) (lf 10671480967) (lf 10671480967)) (node (lf 12416622757) (lf 8560172033800502018062) (lf 12416622757) (lf 12416622757)) (lf 6510321697) (lf 70926084087873)) (node (node (lf 120409073885339) (lf 125357748256868) (lf 120409073885339) (lf 120409073885339)) (node (lf 68723570810909) (lf 120958896275516) (lf 68723570810909) (lf 68723570810909)) (lf 66527500754985) (lf 3547567)) (node (node (lf 35736342749209) (lf 1153057305031344160) (lf 35736342749209) (lf 35736342749209)) (lf 125358554259588) (lf 139654017630382) (lf 7084261376612771282968))) (node (node (node (lf 4630618117) (lf 1144000075715706908) (lf 4630618117) (lf 4630618117)) (node (lf 12550774947) (lf 90169349013516) (lf 12550774947) (lf 12550774947)) (lf 14698569883) (lf 139105067049149)) (node (node (lf 14161240211) (lf 9150422824656682041388) (lf 14161240211) (lf 14161240211)) (node (lf 1564839) (lf 122056126218266) (lf 1564839) (lf 1564839)) (lf 15772459235) (lf 3547567)) (node (node (lf 51129505521677) (lf 8486529217773582450784) (lf 51129505521677) (lf 51129505521677)) (node (lf 9298023808194401697948) (lf 140752253354076) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 136904835670185) (lf 3195229)) (node (node (lf 123708011454623) (lf 16577691740) (lf 123708011454623) (lf 123708011454623)) (lf 13490495625) (lf 2023635) (lf 8264979098121896673304))) (node (node (node (lf 10134560903) (lf 8412724190796216795166) (lf 10134560903) (lf 10134560903)) (node (lf 11611185293) (lf 8560280119092047478796) (lf 11611185293) (lf 11611185293)) (lf 139103053717661) (lf 2089087)) (node (node (lf 810733705035399300) (lf 9150620987438333214772) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 12953526441) (lf 90170691190816) (lf 12953526441) (lf 12953526441)) (lf 130307497681061) (lf 3244303)) (node (node (lf 14832345229) (lf 1144052852273938544) (lf 14832345229) (lf 14832345229)) (node (lf 17114325167) (lf 8560289157077627813956) (lf 17114325167) (lf 17114325167)) (lf 1958123) (lf 3211631)) (node (node (lf 55528357437477) (lf 17181892736) (lf 55528357437477) (lf 55528357437477)) (lf 14430134419) (lf 16980549861) (lf 1008889886931681304))) (node (node (node (lf 106507) (lf 900822191330246696) (lf 106507) (lf 106507)) (node (lf 16040452239) (lf 8560009904213916385294) (lf 16040452239) (lf 16040452239)) (lf 140202699612375) (lf 70927023841345)) (node (node (lf 14429642887) (lf 9150593972437638709312) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150620029082) (lf 8707745996286051516448) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 9003074085041038983332) (lf 3375401)) (node (node (lf 87421577519247) (lf 806234502782550030) (lf 87421577519247) (lf 87421577519247)) (lf 1153027620231151776) (lf 130307833233580) (lf 3375485)) (node (node (lf 8412526040113556504708) (lf 8191093033839028895752) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1098999269653364932) (lf 141303956283625) (lf 9150341751067296202780)))) (node (node (node (node (lf 1106053) (lf 1035937875927810076) (lf 1106053) (lf 1106053)) (node (lf 128104447402149) (lf 8117261023746805940236) (lf 128104447402149) (lf 128104447402149)) (lf 1794139) (lf 70926889492573)) (node (node (lf 1171597) (lf 9371972902526925963304) (lf 1171597) (lf 1171597)) (node (lf 16443154597) (lf 8781695092272004923406) (lf 16443154597) (lf 16443154597)) (lf 141302345490653) (lf 141304358969569)) (node (node (lf 981871590655615122) (lf 1117019164847833190) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 139100906021045) (lf 130854501072956) (lf 139100906021045) (lf 139100906021045)) (lf 66528037642281) (lf 3260741)) (node (node (lf 53328528777241) (lf 16577232932) (lf 53328528777241) (lf 53328528777241)) (lf 15436792008) (lf 70926084202601) (lf 900812294651707416))) (node (node (node (lf 13221568645) (lf 8412471989217083588638) (lf 13221568645) (lf 13221568645)) (node (lf 15772115107) (lf 107761535320076) (lf 15772115107) (lf 15772115107)) (lf 68725718605853) (lf 141304224653533)) (node (node (lf 12147990675) (lf 9150449846254446313516) (lf 12147990675) (lf 12147990675)) (node (lf 2023591) (lf 140747824168986) (lf 2023591) (lf 2023591)) (lf 1053968771944571042) (lf 3227913)) (node (node (lf 103914654638235) (lf 1135030259722092640) (lf 103914654638235) (lf 103914654638235)) (node (lf 4362592287) (lf 140752387571806) (lf 4362592287) (lf 4362592287)) (lf 1117020816129196200) (lf 3342685)) (node (node (lf 12953329817) (lf 16577708126) (lf 12953329817) (lf 12953329817)) (lf 876635) (lf 2056371) (lf 8265006119719660945432))) (node (node (node (lf 11208351879) (lf 1026907583976079390) (lf 11208351879) (lf 11208351879)) (node (lf 15906218125) (lf 8707908114877520871436) (lf 15906218125) (lf 15906218125)) (lf 1135028616763703452) (lf 141304358887615)) (node (node (lf 954862087519223940) (lf 1008908578629353530) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 16711622825) (lf 103364830920736) (lf 16711622825) (lf 16711622825)) (lf 134705812644037) (lf 3195163)) (node (node (lf 1302559) (lf 882803942382665736) (lf 1302559) (lf 1302559)) (node (lf 35738356260897) (lf 9445777921807710224476) (lf 35738356260897) (lf 35738356260897)) (lf 68727060930667) (lf 3408241)) (node (node (lf 99517413499043) (lf 76974940848136) (lf 99517413499043) (lf 99517413499043)) (lf 6241820755) (lf 16443547829) (lf 1134990677303492632))) (node (node (node (lf 1206980094170578948) (lf 9150422822457658785832) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 483379) (lf 8781388847497343172622) (lf 483379) (lf 483379)) (lf 1008928926708973726) (lf 70927023743073)) (node (node (lf 2214797321) (lf 1135012667536048192) (lf 2214797321) (lf 2214797321)) (node (lf 68723839311931) (lf 8781641058972081029152) (lf 68723839311931) (lf 68723839311931)) (lf 16040927463) (lf 3359031)) (node (node (lf 122606218043535) (lf 12013748250) (lf 122606218043535) (lf 122606218043535)) (lf 680003) (lf 1957999) (lf 3383707)) (node (node (lf 11342766243) (lf 122054918258696) (lf 11342766243) (lf 11342766243)) (lf 14967038103) (lf 1153058410315284664) (lf 6862999529118679597084)))) (node (node (node (node (lf 1335431) (lf 1144024266984898588) (lf 1335431) (lf 1335431)) (node (lf 128105521160329) (lf 9445426597056309575692) (lf 128105521160329) (lf 128105521160329)) (lf 6376087579) (lf 68726792364093)) (node (node (lf 1319053) (lf 1134999473396514856) (lf 1319053) (lf 1319053)) (node (lf 1515699) (lf 7231844337501482516506) (lf 1515699) (lf 1515699)) (lf 141302345490593) (lf 1157564759124410592)) (node (node (lf 1286173) (lf 139651399532656) (lf 1286173) (lf 1286173)) (node (lf 139101174472885) (lf 127556503011396) (lf 139101174472885) (lf 139101174472885)) (lf 136904835916005) (lf 3195211)) (node (node (lf 10625756950164884652056) (lf 16577429564) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 15436791942) (lf 111830139851395718072385586) (lf 6862963498122637312024))) (node (node (node (lf 1351813) (lf 9150395795362336374814) (lf 1351813) (lf 1351813)) (node (lf 128655344107682) (lf 129751768203276) (lf 128655344107682) (lf 128655344107682)) (lf 12839492372788973043740) (lf 139104664527037)) (node (node (lf 12147990681) (lf 1008900882047959084) (lf 12147990681) (lf 12147990681)) (node (lf 8120639541) (lf 8707709964190497603610) (lf 8120639541) (lf 8120639541)) (lf 59930430971941) (lf 3178765)) (node (node (lf 14832345243) (lf 9372081019704308629600) (lf 14832345243) (lf 14832345243)) (node (lf 12953575611) (lf 130857722298476) (lf 12953575611) (lf 12953575611)) (lf 7449960547) (lf 3318163)) (node (node (lf 10699552943005363372067) (lf 16577790056) (lf 10699552943005363372067) (lf 10699552943005363372067)) (lf 7449862223) (lf 9224480056518695862450) (lf 1135017067461705752))) (node (node (node (lf 1122313) (lf 9298275992726942973982) (lf 1122313) (lf 1122313)) (node (lf 130304812884109) (lf 6936669404126758780942) (lf 130304812884109) (lf 130304812884109)) (lf 105785658228184424664186958) (lf 9445881521099734106302)) (node (node (lf 10268893331) (lf 9298276008120105762874) (lf 10268893331) (lf 10268893331)) (node (lf 11585104750433446281242) (lf 127554087092256) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 134706081079461) (lf 3178785)) (node (node (lf 52229017165839) (lf 1071955126732570632) (lf 52229017165839) (lf 52229017165839)) (lf 11806492703664705601568) (lf 13429734148749317144620) (lf 3391859)) (node (node (lf 99517413499013) (lf 84671522357256) (lf 99517413499013) (lf 99517413499013)) (lf 7852433477) (lf 974951) (lf 8264852999531353325596))) (node (node (node (lf 11610988677) (lf 1026930677478359080) (lf 11610988677) (lf 11610988677)) (node (lf 1532083) (lf 122055320911886) (lf 1532083) (lf 1532083)) (lf 1843297) (lf 70926889590881)) (node (node (lf 12416458905) (lf 9372081002112122585152) (lf 12416458905) (lf 12416458905)) (node (lf 68723570860077) (lf 107763145932836) (lf 68723570860077) (lf 68723570860077)) (lf 16040911015) (lf 3506487)) (node (node (lf 8191210140627843104918) (lf 806234503990509600) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1459212463387459588) (lf 110621361578709332567638062) (lf 1144052852273938443)) (node (node (lf 11745419427) (lf 140746616209416) (lf 11745419427) (lf 11745419427)) (lf 5839167513) (lf 8523833403) (lf 7084387479601361141788))))) (node (node (node (node (node (lf 155655) (lf 9150422815860589019164) (lf 155655) (lf 155655)) (node (lf 1384489) (lf 8781641045777941495816) (lf 1384489) (lf 1384489)) (lf 6510256153) (lf 17114816747)) (node (node (lf 9961593105863866925062) (lf 1144024267790204968) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11363716797751741530148) (lf 7231970431693979353102) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 6510338081) (lf 70926621089889)) (node (node (lf 50029859676187) (lf 1117015866312949856) (lf 50029859676187) (lf 50029859676187)) (node (lf 68723839311917) (lf 130852890460196) (lf 68723839311917) (lf 68723839311917)) (lf 57731273498665) (lf 3350935)) (node (node (lf 18144022470681) (lf 1044933530578911264) (lf 18144022470681) (lf 18144022470681)) (lf 116561655931012) (lf 139654017663206) (lf 7084252369413516525592))) (node (node (node (lf 2483101701) (lf 9150620974244193681436) (lf 2483101701) (lf 2483101701)) (node (lf 1044936279962452104) (lf 8560009903114404757516) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 14967070931) (lf 141304224768189)) (node (node (lf 1269907) (lf 7084387488397454164012) (lf 1269907) (lf 1269907)) (node (lf 1564851) (lf 103364428267546) (lf 1564851) (lf 1564851)) (lf 1153045214564941984) (lf 3162371)) (node (node (lf 51129237069837) (lf 9150548947436481200212) (lf 51129237069837) (lf 51129237069837)) (node (lf 139100905971885) (lf 127558113624156) (lf 139100905971885) (lf 139100905971885)) (lf 136904835899593) (lf 3227993)) (node (node (lf 10805829785) (lf 14764703795) (lf 10805829785) (lf 10805829785)) (lf 1646729) (lf 2007219) (lf 9297969744653746339864))) (node (node (node (lf 1543577607) (lf 1117002669354844190) (lf 1543577607) (lf 1543577607)) (node (lf 59926403915789) (lf 8781496932788888633356) (lf 59926403915789) (lf 59926403915789)) (lf 139103053766869) (lf 9445872513900345000124)) (node (node (lf 14295474309) (lf 9298023803242437673012) (lf 14295474309) (lf 14295474309)) (node (lf 12953526453) (lf 9445723842328297963546) (lf 12953526453) (lf 12953526453)) (lf 128108474425541) (lf 3326221)) (node (node (lf 14832378013) (lf 9298276032309361573990) (lf 14832378013) (lf 14832378013)) (node (lf 12819325087) (lf 8781641074365243818044) (lf 12819325087) (lf 12819325087)) (lf 1941739) (lf 3244397)) (node (node (lf 1859747) (lf 17180917811) (lf 1859747) (lf 1859747)) (lf 14430150867) (lf 16712114405) (lf 8265105198911463276568))) (node (node (node (lf 1188972293469052932) (lf 810740299420041256) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 16040452263) (lf 6936696425724523053070) (lf 16040452263) (lf 16040452263)) (lf 140202833862871) (lf 70927023841401)) (node (node (lf 14429642899) (lf 1135017070146060352) (lf 14429642899) (lf 14429642899)) (node (lf 138001394393243) (lf 8560136014899087638560) (lf 138001394393243) (lf 138001394393243)) (lf 8707908163813707907236) (lf 3457315)) (node (node (lf 105014166282395) (lf 1044933529236733964) (lf 105014166282395) (lf 105014166282395)) (lf 141300197695649) (lf 139104127639725) (lf 3473785)) (node (node (lf 8412526040113757855906) (lf 8117288043145546956808) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 14832804037) (lf 2039929) (lf 8412471988117571960860)))) (node (node (node (node (lf 548883) (lf 9298023790048298139676) (lf 548883) (lf 548883)) (node (lf 57728185999369) (lf 5903651734897633214476) (lf 57728185999369) (lf 57728185999369)) (lf 12691900407449786155032) (lf 16846119099)) (node (node (lf 11745222791) (lf 8486529186987256873000) (lf 11745222791) (lf 11745222791)) (node (lf 16443187381) (lf 9445615749340171108366) (lf 16443187381) (lf 16443187381)) (lf 70925010313249) (lf 116061638510497148659695712)) (node (node (lf 102815008776339) (lf 1117018065336205412) (lf 102815008776339) (lf 102815008776339)) (node (lf 95509714830349899919622172) (lf 122058407919676) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 66528037642341) (lf 3178821)) (node (node (lf 53328528793625) (lf 11006271524) (lf 53328528793625) (lf 53328528793625)) (lf 15503909065) (lf 1144045712696983726) (lf 8264852997332330070040))) (node (node (node (lf 4630814725) (lf 9298275991627431346204) (lf 4630814725) (lf 4630814725)) (node (lf 15772000419) (lf 8560027917512914272268) (lf 15772000419) (lf 15772000419)) (lf 16846119067) (lf 141304224719085)) (node (node (lf 10537345171) (lf 9297996777246626889772) (lf 10537345171) (lf 10537345171)) (node (lf 1564823) (lf 127553684439066) (lf 1564823) (lf 1564823)) (lf 15369789603) (lf 3383707)) (node (node (lf 51131384602653) (lf 1026943867859796064) (lf 51131384602653) (lf 51131384602653)) (node (lf 9298023808194401632412) (lf 127558247841886) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1117020816129425608) (lf 3244381)) (node (node (lf 10805813401) (lf 14898937907) (lf 10805813401) (lf 10805813401)) (lf 128106595131529) (lf 2023603) (lf 837753101091291160))) (node (node (node (lf 11208302727) (lf 1008893185466564638) (lf 11208302727) (lf 11208302727)) (node (lf 15906218149) (lf 8781641047976964751372) (lf 15906218149) (lf 15906218149)) (lf 1135030266232520916) (lf 70927023726687)) (node (node (lf 954848893111255172) (lf 1116991671688364084) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 12953526425) (lf 7231862355198526914592) (lf 12953526425) (lf 12953526425)) (lf 125909316706469) (lf 3260687)) (node (node (lf 14832607389) (lf 9372081032898448162936) (lf 14832607389) (lf 14832607389)) (node (lf 17114325151) (lf 8781650085962545086532) (lf 17114325151) (lf 17114325151)) (lf 1925347) (lf 3260783)) (node (node (lf 88255274378863047984037892) (lf 1071964475467087940) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 14698569875) (lf 16980549845) (lf 9150593950447406153752))) (node (node (node (lf 122891) (lf 8412553059507934543912) (lf 122891) (lf 122891)) (node (lf 131404458745999) (lf 90169483231246) (lf 131404458745999) (lf 131404458745999)) (lf 122610245099679) (lf 70927023808625)) (node (node (lf 7895918115861830975622) (lf 9298167925027583557696) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548349) (lf 8191345248612301635616) (lf 1548349) (lf 1548349)) (lf 1892455) (lf 3375413)) (node (node (lf 105014032031887) (lf 12013649934) (lf 105014032031887) (lf 105014032031887)) (lf 1153027620231119008) (lf 138554371817644) (lf 3391869)) (node (node (lf 8412526040113757855876) (lf 103363220307976) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1761367) (lf 141303956185273) (lf 7895981168451274506268)))) (node (node (node (node (lf 1204357) (lf 109961632677916) (lf 1204357) (lf 1204357)) (node (lf 101716168319113) (lf 8191048000041778364428) (lf 101716168319113) (lf 101716168319113)) (lf 6376104027) (lf 70926889492541)) (node (node (lf 1171593) (lf 1035920280788975656) (lf 1171593) (lf 1171593)) (node (lf 9002857885867424759972) (lf 9445777878926756741134) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 123710025212065) (lf 141304358969537)) (node (node (lf 981886983952629915) (lf 1135033563357347942) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103916399599773) (lf 140750105870396) (lf 103916399599773) (lf 103916399599773)) (lf 13282196226605860044900) (lf 3293509)) (node (node (lf 53330676293661) (lf 12616958003) (lf 53330676293661) (lf 53330676293661)) (lf 14362935430) (lf 70926084186217) (lf 8264898033328603856920))) (node (node (node (lf 1155205) (lf 8486258965512056012830) (lf 1155205) (lf 1155205)) (node (lf 102266259734690) (lf 120955675049996) (lf 102266259734690) (lf 102266259734690)) (lf 12839492374438441861204) (lf 141304224653501)) (node (node (lf 14295474323) (lf 9298023798844391161900) (lf 14295474323) (lf 14295474323)) (node (lf 2023575) (lf 7231970438291049119770) (lf 2023575) (lf 2023575)) (lf 1876069) (lf 3260681)) (node (node (lf 121506840682651) (lf 1144037459111051360) (lf 121506840682651) (lf 121506840682651)) (node (lf 4228341791) (lf 129757942218856) (lf 4228341791) (lf 4228341791)) (lf 1117020815994978472) (lf 3162463)) (node (node (lf 15100813465) (lf 15570108467) (lf 15100813465) (lf 15100813465)) (lf 12175328519692063621130) (lf 1859795) (lf 954873082366558232))) (node (node (node (lf 1171591) (lf 1035914783230836766) (lf 1171591) (lf 1171591)) (node (lf 103915460010125) (lf 9445777877827245113356) (lf 103915460010125) (lf 103915460010125)) (lf 1135030266232471708) (lf 141304358756543)) (node (node (lf 954862087519273092) (lf 1035930176393625658) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 16711622809) (lf 107762877497376) (lf 16711622809) (lf 16711622809)) (lf 134705812644005) (lf 3277083)) (node (node (lf 18144022454287) (lf 1112496869227397128) (lf 18144022454287) (lf 18144022454287)) (node (lf 35738222010401) (lf 9445804944504986124382) (lf 35738222010401) (lf 35738222010401)) (lf 68726792478765) (lf 3441009)) (node (node (lf 125906229436579) (lf 8781280757807751200776) (lf 125906229436579) (lf 125906229436579)) (lf 5704933445) (lf 16443416757) (lf 9298275989428408090648))) (node (node (node (lf 1206988890263601156) (lf 8265006128515753967656) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 417827) (lf 103363622961166) (lf 417827) (lf 417827)) (lf 1144037465621479582) (lf 70927023743041)) (node (node (lf 10805780631) (lf 1144019866925006912) (lf 10805780631) (lf 10805780631)) (node (lf 33539064504365) (lf 9445723845626832846880) (lf 33539064504365) (lf 33539064504365)) (lf 15638257831) (lf 3408183)) (node (node (lf 122608365592719) (lf 10335739930) (lf 122608365592719) (lf 122608365592719)) (lf 811075) (lf 62129856929839) (lf 3539327)) (node (node (lf 11745435815) (lf 127552476479496) (lf 11745435815) (lf 11745435815)) (lf 1108007568553951382) (lf 1121531563521933496) (lf 7084360458003596869660)))) (node (node (node (node (lf 1335443) (lf 8412724189696705167388) (lf 1335443) (lf 1335443)) (node (lf 828755251310133384) (lf 87970325725196) (lf 828755251310133384) (lf 828755251310133384)) (lf 14967087323) (lf 114852675792889672658419772)) (node (node (lf 1319049) (lf 9298275998224501112872) (lf 1319049) (lf 1319049)) (node (lf 1564857) (lf 8117288053041151606810) (lf 1564857) (lf 1564857)) (lf 17248821469) (lf 1157564759124410560)) (node (node (lf 18143888236557) (lf 1135043458961997944) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115557073053) (lf 129755526299716) (lf 106115557073053) (lf 106115557073053)) (lf 128108608659657) (lf 3244363)) (node (node (lf 10625756967207516225564) (lf 13153894451) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 1646789) (lf 2023669) (lf 7822194189957278826520))) (node (node (node (lf 1613957) (lf 900825489194090526) (lf 1613957) (lf 1613957)) (node (lf 128655344124066) (lf 130851279847436) (lf 128655344124066) (lf 128655344124066)) (lf 12839492374438441811996) (lf 139104664395965)) (node (node (lf 14295474329) (lf 9150593961442522431532) (lf 14295474329) (lf 14295474329)) (node (lf 4362543129) (lf 8781532969282489057306) (lf 4362543129) (lf 4362543129)) (lf 57731139018789) (lf 3195149)) (node (node (lf 103914386186381) (lf 1035953266137808996) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953575599) (lf 140753327095916) (lf 12953575599) (lf 12953575599)) (lf 8255299691) (lf 3342687)) (node (node (lf 11208532131) (lf 15839158380) (lf 11208532131) (lf 11208532131)) (lf 6375989263) (lf 8389599349) (lf 1144024266716463128))) (node (node (node (lf 1188963496369373188) (lf 8412490009113151242280) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1062952877763625100) (lf 7231817309306648477710) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 105784551419033653416149022) (lf 9445881521099733975230)) (node (node (lf 10671562903) (lf 954873085050912832) (lf 10671562903) (lf 10671562903)) (node (lf 12819341499) (lf 129753110380576) (lf 12819341499) (lf 12819341499)) (lf 130307497435301) (lf 3211553)) (node (node (lf 34636696870927) (lf 9395658764) (lf 34636696870927) (lf 34636696870927)) (lf 11806492703664571351072) (lf 13429788193594314407980) (lf 3539315)) (node (node (lf 125906229502117) (lf 6936669400828223897608) (lf 125906229502117) (lf 125906229502117)) (lf 121510330785989) (lf 2040055) (lf 9371657643955939688476))) (node (node (node (lf 11611119757) (lf 1035937876733116456) (lf 11611119757) (lf 11611119757)) (node (lf 1466531) (lf 127552879132686) (lf 1466531) (lf 1466531)) (lf 6510338141) (lf 70926889590849)) (node (node (lf 12416393353) (lf 116561655234644) (lf 12416393353) (lf 12416393353)) (node (lf 68723570860061) (lf 120957285662756) (lf 68723570860061) (lf 68723570860061)) (lf 9076870068535266394278) (lf 3522871)) (node (node (lf 8191210140627843104910) (lf 10737836064) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1459221259480481796) (lf 140203773485287) (lf 5829873772398985314328)) (node (node (lf 15503515811) (lf 8117450172732132589576) (lf 15503515811) (lf 15503515811)) (lf 8120967255) (lf 17114833147) (lf 7822257242551085383708))))))
set_option maxRecDepth 524288 in
private def p25592 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dc35f876b191132ae02083e509c20e32635c42318d51c4e38987610d9a1c7c0428107076d2fd60198bf4995312bc01047538e7a1d4a653c4c709aa16f22bec64f0af91aa6016824709861aa2652c60504790136026804f05711bce5f7805f05861bca35dc7070d75328e30e843a994303d424681a283df086415c41e783de00640f34c9f879210c264ec16d057131ae21085bc985f00b43544bb197ca158237fc29b0e1a1bfa572c03d18951b563b586d48dc731ac3714ab98a9e30ba396cbb10e5917b62f686a494872a6c5108a130246290a54dca9b023e04b455c4a9b95ca049c54d4c9b8d6632663b586be83b307641114c9780820e2264ac425014e31bc08c41db84fa076a398c7310ea21c52649c41f08a13246203843c991f182432f4c8d8c3a157a645c26905713226359805e98df114c22886050b9e31ba50ac42518250bb613e834705d9283e507812b024204bc50a4a9f84da024a507ca9f026204a45074a9f944a049454f4c87891e10ea642c27d05d9320e136854d0471320630b861d15ed0a0e14180d298ff1afc3b586b318fb03d402f4c7b8aa216f263cc24d18ef070411e4c758a9a08ea639c28d03c931c61e385bc98771694322475d8eba16723a0c26d0a9a30ea36dc7410db531be1f08c6d989216f2635c7510d6d31a601684bb0d51319e246843898cb12440cf4c638786238a630c0f500c9317e0ac8c5d890e316e07a819c80cf05c4600406580ce00040324c5987560f1262bc3d90bf13156157836898a70f9c6274c518d8630740d14c4f807e0e32626c3df1881312e0e081ea9893153c1dd4c478aa2310a622c1c70041310e2a785bc8da71b4c3b486dc987b107c61e4c1784da305a5e7c41f179d1b9638386e498830eec61fc54b0a9216f261ec14d08a530ee11f801d012530e60f58c37851a0ae261ac14d183d30ce2a583ba986310ac08b4c2f838e08fa319c49d0c6530b6329858a983f00e460f4c2b883e304a614c1c103c9309e1678368984b120421d4c23802e0462610c3ad17b9304601c81c118211b1e38386c6983f09340404c1d8ea21b8a60dc54d17db08fc5f6823a98331dac3964c178a9a162a60acb7b0875304e2a683ba982309340f24c0d883e194c6064c0f883e303624a8476981709b42a687a29813173c3224c07825e10ea602c0a70c95300e2a6823e9803029c5ffc42b02292ff6012807697f717942f0847a97f317942f0847297ef05dc1a6809297eb07040104bf3855216e427f4bf1842e01aa5f7c02500c11b5e3a886d697db070412f4beb838208fa319c65308ed189e31386330b792fa65f0807697cf187412481310abe1ba403c4be58e961cca5f1c28104fe00825f0c6e90abd2f7e27a83a10731087610e80ff00d52f7601f83e7070d2f6e374855c8e971cf43a54bd985a604025ebc3b908e92f5607383f6857717841a482ba8cbf178432f46c98d921da43584bd3943e049c56c4bd185460a7c0c14bcf892e114a391c723076d14b62ef852c8d6b1d8435a47458ed61d125b1c5df16c52f3616b8b62979704b4555417985460a7c0bc4bc9883a05840844bc7855e0dba5e2c77500ed2f0e36587118ed61c425e0c8990d7917e61b9802d178201d2296c52d0bf12f061be87758d8e1c1c38c47018eea1c025dfc4c50b792eb62ef8bac977b0d041b74bbb8b66191a5dcc34d0b112d761a1836a8de7084414d8b5d0dd91ab635686f2850b09cc1424bb78bc217fc32d47638eca1d8a0bfc5cd0c8d05ee0bd82af02fd2ed60ce8bb38d7e2ec63b586de975f16c43214af18ba2191a560cac1149a047c57846f58956138a378c5df0b960b2c2f946ef8ee21bc215dc60b0cbd0a1e15d8273041a082437782868d5f1abc37a829a975b17142f947598eb61d625d5c5ff0b790a5e13d829685b709d416d4ba98bfe19725d3c5470f47070411c479f8f4610143cf464b884a0452324c64b0b4219225d2c5e501c60f1c1fb4ba38bbe171c3e247c78b621392276c29b16ba1c22273c5df0f8d12ce2f181ff096613fa1b8c4e70b4613b21b6c371053e0db25d0c8f1126e1a2449d4b9f91e62524336894a973b05a45cdc0a702292e662e984e2972f0b4c1124743820205ac15c46ab8d561d0a5cacb7f17272e045c8c747171f1d843894b8d8e221dac3924b8b80760e225c4c5df0bf30b542fc4227844e0abc33047c981c60402113c5e107ee16cc32d422384460a8411347c585aa17da3e1c7c30f8a1f241fc87ce970f0b5c2fc47c785ae17da3e1c7c10f8e0fec3e147c187fe10143e04b85840612ac27f4b838b8e17c25c0c373097600a41bf46a980ee1b04354871306fd2dfe25d855c96fb1b0c5bdc7510e612de61b984c3005e0dfa5bbc3c90b792dd6013820d00c12dce2a383ba96e315041dd4b6f838e16f25b6c2550ad91bae39e86ea96d7109c2de42e185c2059c0894b698a8215b25b3c42b0775141e015850700ed2d9611a83ba80ef01b403b4b638b8a17d2043c06f010d2d8616a821e96bf0b3c1b746ef85361bbc5aec7750de9251635e889b8ed21b2244cc7690da51ba63a5873d0d89141e0e786c10ec21ba205dc0af017600820edc3490c160bb20e9c1d303b60082281c503128a144444c45038a06141c44d492f83f613fa496cb5d125a14244974b5d8a1e14144984b5b81c60fda5acc0590739) (q (ReplayFast.packedGroup 6 0x321414f834517460a5a6fbc5410add37d62ff865e9be700541cc4c25882e30926d9c06f02c210746d980849be3107c1dd4def805637b612380769bd7000403a4de98c2215ba6f3cbd708e60d3c32e4d919b222e6a6f2c41f08e9378e1dc856c9bc304dc21284509bbf18d43524ddd877211426edc037029a02023bbc3eb0eed37662158dd782722e6a6eac0251ba704b403a4dd1882a1142664ccc90d61373e1e98dcd824e106421c4b9d82662e72697c5730ada18046974d8b997e105c6c54dcb8c6a128c2298dc9877215aa6e3c1570109371631a844e9b8700946e0c55d0dd201da6dfc4ab07312fc607f8bf09b7b13dc15c4dbb885606026dcc1df01a132ce0148cb29b6f1c441be4db58a82162a6d9c6d10e45357e2ea8d5e9a3b153468e4db1814a0ae20e7c37f0e2e1c6437586bb039e36be00480609b5b346c22f4d9987b236626d5c021016a07b26d4c0291b4f0f64633873106f9369635d80609b4712ac2de4d85885236126d0c429084e36326cfc02f09860e026cecb7b18cd357e0ef82969a7703d46af43af875e34ea6cdc45f07de0e5a6ccc37d0e6233a26cbc615091e10fa15ec2bd0bb1365638d872a8c17114c22885cf0c0216f21a4c60b069219726c9c1550ef136461a3811889db13b41ad4d8f885e10b46c6c4cb09b616f26c5cb7b076d36266748d591b0f1b4439a4d858aa20eea6c1c1570ef1357e0228d5e9b031064633c3d918cd2e361be8b8d081932ee20c8d6b0906226465d4d7f883e2dca6bec3bd0df135ee699807a9af30f846984d1583823452645c265191535de1fe819c9aeb05d40bb82b899d3120c6744d73827a35c605381189adf107c2274bc98d6632645e443d181520fc41e841d783ae00826b6c29f02f935ae0ac841d021135a6259839c9acf014c02a82b8993b05bc64e4d659a620eea369c41902ae0424369819c9ac7011463f46d78832055c36b81089ac330fc5b34d5f82ba121c6ac8d5d833a30743674d5b8d62226c6acc3bf02ba02126abc085128a01d26aac63b07d211526a9c54116cd354607a87689a9f00b425d8d4d9a6601d26a5c54d16cd352611c823d03ee351e1a282709a8b120421b4d43806e0202299c4f50a65350612d8039010134fe12a80809a7b071c25a4d178b96345a69dc4d317a934e606685d7019d34de25184529a6b01dc699c77506fd34c62a28d2f8a8616f2696c0cd019e175c14b4d2b8ade0eec3088415087934a60e384e89a4f17a42ca851a9a4b10945b94d238d56146a690c6c70e45347e63585bd0a8a0eea68ec26d047d346e37d873885d710bc17581189a3300fc1c44d03877e340a68bc2cb0be9035e26f8c9681a3035c00b80d09a2b093c0f44d13884610946424d11848201da644c025041a33846448bee9a1f132c26d838318d61154686c5650775342e21685bc9a1315ac683c63b18d60eea682c03d03d2007c0674d0382c20212680c5470ad933fe31785bc99fb18d42b54cfb879611b41fb4cf98cc61a8267bc04500c133d6308856a99e71a9435185ff0cc52efe2688bbe99e312ac27f4cef8d22191a676c3c707ed33ae644837c99d3105c21c4cbf882e32fa673c71919cb1b1c03a4ce38d7a01d2670c4bf06fd337e0e6837e99bb12dc1bf4519868a321228bc519039a145a66dc02919b32e3c6594cd7806e035266ac55d0e8e2e3c1bf4cd38ca611ca668c60f05d9333e15c8ccd81ca332e07480209993226c04246d78dae1b3c0424cc78b6e13aa662c4f50729330e1c38cc18ba6139265fc47f087132f6028802099771cac21c4cb98772161a3b7c1c30edd32de0998b9a996b00b4659c3d906f932b60df80208eef0f8c2de47038e061dda637c3b5087531a600c823898af133c27085bc8c6710ac3194bf58ca61a825f9c03d19592f7e44c84190212003c37c4bc9804a01d23e0c02d06f91de602280848ee303dc07e82b88edf132427884b48ed71d6437b4769808a017a3b2c045010d1d8602b80928ca30584328875f800e02123aec4f507311d6e02b8bde8ea3011435e889b010d1d0e0288bf48de70094379473d84fa31ba39bc0df0e851c360368c568e0f0dcc63445f980da17e2354c3730d510876018821c8ca301c45e442278bc2089a2f5c40b0f810df61b9837c87030dcc1c0437b86e60dea1bfc37306fd17662ec85ea8bb7176c32842dd84ea0b72085c071021504260388108811301bc044408b80de022a042c06f010901d6036807480f301b403c407b80da01ea381c70d0e051b9e3b286e68da31c1c36846fb8ed61bea0dec75b03791ca63b8875c8e4f1dc43b747058e7a1c12390c7510ef11c7e3a887288e3b1d8439346f98ed21be2009c76900251c6e3b487368b3b1d7c2ce43b78e420eda37ec71f076d1bee38e83b68df31c6c1db429b8dfa0a6a37bc6fb05351b9e37c829a8d4f1bdc14d41bd8dce06f2009c6a700252f5601a8388979b177c5e64ba9879a2f525d3c5e117512e1e2ef8b869707177c5c147c58bbe1f125c2c5e31709196e2f0865a8cc71784331465d8bc219722fbc5df0bed17ce2ef85f28be3177c2f846618bc219822fac5df0be924be2f1892e89ff178c27f4b5b8bca2d6a1fbc5e507ed16be2d78bf29747093c5d345298a522e8a658c3d308a11cee3a8873a995f007c1168118995b0ae407e828d0199322638886b28d7f) (ReplayFast.packedGroup 6 0x1d9e020838c8bdb2454441850910fd17660228cc900c10cb613e827b065916fe0658a3c8b3318c42f6432f82920cba070c0e1116e229417888ae81c3038445382fb1145038617a8305114101f607086390c6216fc2cc807d084a38e40da86a30caa076c2ec46bf804a1afa3b1c1db0b151d661b286a48bb3176449340e18b3201f40da86a481bb038406e80208bb3099c3b845bf850209ec2df814707ce00fc06a45bf8b4e09f413f83b9047a16e42df85d90eaf0e941e24651805a01da2dfc2a90b3201f42df80fb172e13d41d2852e8b7f09ec572807d0b3209fc1dc827d047a16fc0da809d0d4a18e412f462384f60a0466b459980fa108420f82d70b3217dc5ad8621874a3312135c26704d60ae22eec63908ad0cb60a483650c720cb22ecc4e3049e13a22dfc6351b91166631885c906c3051c22b407d828e01f219bc89911360efc32842dd896e08b2162c4c518d509ce5e18b80845b00b46a6422981ce00820d4c27f038e31aa0c1c1c1006607aa03ec09900f903a67148a3281b309241238afa81972c4c1218b0480fb0364212841f00fa032c0748347045a0416666818281d3032c03e80d901d218c4082845681d3109420f827303060adc07480e5124e08a4010410581b2111c08240cb80fa0364212841f0772032c668823d047609fc0e3826b03060adc635863108ae04162e481a90d49032e212841f06ca18e4199832f08ae09ec2eb834703060adc07480e5188a31aa03ec42501b20ee400c807d047a33441b2863901960cca03ec10501b2107c2128019050e060c5e8807d06ca18e422b82b705560ee41e286a50b9224ac69e8c6a857b28bc2618a5480fb01f406c841f084a0064143818301d63344601858516b1032e0658456820b107c06c842500320a1c0c182b705560af463580eb020901f620f80d9084a00641438183056e0aac1dc807d057a31ac2558586857b18c42e9845680fb036420f842500320a1c0c182b705660aac5e88dcb057a111c31c807d1b62097a15ec3b90b0e107c2128bd108ae1a742e4892918d50a1e1a58347180509d62e485f684e70ac41a5892683e70a742fb410589f22d6206cc7c308ae0fa43e181bb084a108c1b2833d06c20d9c3b78df704aa093c71c892704ce0f1404f80d9125638b206cc21f077215ac22b83c5070638e414b8df70482154c1e984250cca15d4219892501b20a1c08282dd0b321d5c3aa87630e4e07cc139886110d617ec17f85bf0c3d09ce2e082bc83e7227c43488750b860c342fd861e820b0b140f987d70f261ec43d2830d020a18820f9c2730586233c466883d118616642ee81f3066e036c13a876a84e70b0c13985d91292251c42e88dd0b3217740f9833701b61daa2ecc5c3061a0a1431186ad0ee50b1616287590bb216fc2e088cb08161e9a3acc7670eb216643c0876d0f5e102c46a47818f22102c42742878aa60a1c40287e1100e16643c587630ead0a1e2a982870b321d5c3aa87630e4e1e6c3c587e508161e023cdc7f9105e0bec2fd85c30c3d1e2e16285d90b7e17043fd428790521e2c205882081b3087c1dc856b08ae0e0c14b855307a61094219850109d216e415c80d9050e0b743cd87e90eda20a428688248fd3215c286885a8f37236c28688d68edb041431082ff05f22342310cab71c76284a16ec89d10721fac43388730bf6170c17f810505b90a1e21284330c4214542858859104e23344a388d9020a0cdc18685c312f60a1c4ef462190e220dc31087e90a121fb2310c1050f36227c43485fb0b860bfc16ec62105ba1c043b6479b8a122234205879a906f20ec284883690e321d42848870922b145428589149c7700b45e2837c9c730ee471bc5e30bc2161a718c3b90102006411e4e2f824a01e2714c2451459380602c83988edf06ec7148e2d0f8610942118365067a0d841b383b90d3a16242f082670ede380411e8e2f1c6212d4635828104f638d601e80cc9c6306ec716836706c21a742f08e2f03c2077c71882b91c6702940664e3185020332717c1bb06ca0d9c12f807d073a006c696476f9c5a1a742f08457084a108c1b2833d0842107c1dc876f17520fdc15580ed18d60e640e3823d096a00841c181e106e11dbe210841f07722ea41fb82ab01da31ac0e3876f047a008403e825e9c5b0ee434b85869c5306ec1b387c3084a108c1b2833d0bc6249c49283c51257148c2fb492989e217da493cc03157209fc63549258b0a1a723e1c1bb0772111c318869b0d26161c71485eb8f8617ac492840107fa24a2492c927080e24aa2f5c4090bd6100c4924e01803e007400c80ef1c0136c601e80d1019e09ec6d84e2b809a01aa487ce2b121e24342898918921f144428a890e9c572204441850f10f938a62f18421083e0fdc15584f918d536766ce86c299b333643604e2796fa10e2712c3b9022208fa711c02d1ba538865bd843e9c3f193c2304be197c201ea70ec2551c37151c11e4e198e6210f270bc3d91c2b0df439884389c2700940228765010a2fbc02f833b01b607c43794e1181fe0a2c0664e0f8232383600f823c9c170f6421b4e09824e381e01680749c0b029c17181189c07198432d829f0b4217d2700c02117c607f415c4dff8c02180c1dd4dfd875201443ae4dfb8d461a842e287c49b8300ac25e8dc0985f0dcc617433d867a32126fcc5d10c0a))) (q (ReplayFast.packedGroup 6 0x346c7184ed18006226444645638e2e1d2c2b14ecf84f609fc0f54ecd80062232765c27b04fe169c2dc84e303d5085e01880f9014a033a109c21704260ae2764c3e90b793b1e09d81189d8b037c15c4ec3851a38d2760c1c11d81043e01080a519150396072810e9d83092c46a4ebf829e114275ec24b181536f629d8cd4843b0ea410e8dbd073131ce019821718e53aee00f81e48f87092c3e14c3784de1d820b6c13d180a029c06a816d02de30da75ccba9004110e620c812308713ade0e08eb6842b095c46a41ef842a07ba75bc2e3049608da75ac74b0ac138c60ac841d08bd308e12882e3027e38c461180809b5b105c2418dac9d4701c47514e458856391226bc4d70b793ace30583ba9d630d041b4410f868e043c0be4d73884a35ca757c48f03c70d640cf41d783c6075a756c27b04fe07b2755c419024e10ea5a2c3b90add2bd62f185e500ae0e7254dc11d02562a6c0338b4495d72bac0988af49d530f1c1f6477580f61dd41be4ea7825a33a2752c56b0772113a751c41d0df13a8620e815902150cc613d827d06613a7e140827d02313a7607280df1c693a6e2a3856a97e3124c20f8bf09d33070428c4e978d862dec7304e95884a2952749c0a7027600f414880d49d2310bc6854519847a146411c4e8f82e23012706c5471c191f0e01e82910f85059e0b38bf3995a2fca746c5e908250a5e2ea82969d1716842d884e89a53151c11e889d1a5115f61de857c87e704b411640e781ce0fca492c1331249229e12488a69b670efc6d946d782461b5a369c1230da52f7e0388bde9173049c45c48a5877e22926e0c2471b8132ee0918cba9d1300a463e4be780da2f9a717c2491c5d38460188e1080fb128c03e4ce1805e3382743c02719c106f613b81bc9cd7094c73548bf806222fa461c033118521c612588709bf30c546fc463382d218ca44ec54711393a1601d83869a7b153c69e4ba98bca2ea273dc2530c8239ea741c63508a53a0630884549cff151c73ec6410ae139ee2a3856e9cf3105c22f4e77825a36766ce8e229c1b0b8c70681128aef15dc0434e738902387a48ac03d1ce50fce07183f312292ee65dc8586925f12ac290892e9ceb029c5724497892e114246ac03d11a939ce1488cad0ee238d2433c7c110ce381a738c03b0101301609e8c049cdf0eb45ea4e6d893e0f12170c13505c139ae2a382df047539a6249873c9ccf12fc1164e6585ae17d2731c3bf04c21d92730c3d9197d397e387871911361aec70940b18162008272ec4430775336e66d86c0986f32b461b4e5b87de104272cc0451ab1395e20b843a928f251c3604d5b808a356c63e4e558b9217c2729c3ab09b2325a5cec42b173939461d584d30711393e2a382389c9b0efc43a4e4b87a6392601f88569c8f00d41d1838699a30e7c1e241118222334246cc15d077e120c20b88d89c8b029c08d4e43877e0212720c3d30f8136966d287189c7f0eac5ee4d7d882e35f271ec53b0b2215726d7c6c10d6a36ba71cc03f070d1c0e1d58d188bb70ce42fe82db0e06176a716c0a7022532b602d8cac9487160c1dd4a0f941e290a714c5c30509389e2e882969c0b1a6c1688b629bdb17142f84dcb805a37b43ba8d9e97830d346fa48b9883222e45e080789b9318e42294bc9804a01145e480609b8b144411645cb874a1d72165c5cb059617da6cdc2cb0b960a5a6a6c6370add3396320856e96bb2e3c37e469785a21a5c5ae4cd787722952664c5c909cd32c6101827091b3236422f4c898da21cfa18fc31f06d931160968078851300cc144821703c905460a88038866718e41b2814906652fc60a7845297a318fc2de497b883e25ea5e1c29103cd2d6615c8c8b05be08da572c2e30225295609d8e048fd3011c3f44a2f80ae00824bdc49308ed1e061df8780807300e44bd4a1382a2277e01b8251010125ee12b808085a70b4c10f49478d6a31822c7c54d0b1d24ae0198bf092530d1c15c49279992017a492c0a7196e10b432589159a720fb4067433385220cca46fc67911c9237600e84b30731236e1d380510731236639f86d10109235e45182e3014e0ee408c4109800e04220b2c0ab02ca045246ac29103c9234612587a2919f015c3ae48cd8276019a465c14506ca0cca461c213037e079245fc0a501f2034a45cc127021122de5be8078915f137426685bc914f187429d8be0914b05742ec48a385c608ea450c3a5078a119c662489f8c8212840a4857108a613742668c6a913b093c63b488d8832048c084487f825e120c20b8ca290eb105c38d889b090635640ae80431b3521ce0228c8890e30704171823c90d736142de486998fa1acc64c871100ea0df4433c11d19611cc61be8731086d21860968da890bb0f1c42cc0eb07ed215e1cf8386909f10ec41ecce50e691ede07a87b6907712641e248399c4e01ea41bc1270e19209e5e08074904b107c24a8dc49043389c03c4805866e1af223ac0df08e91fe647288df080a23823f6c125066d1fae01d838c8fd3012435747e5803e006406947e1917e102445c47c3838207b23d7c0291aa11e9e08f8e068f4b015c1cb479b855e0a7c08046bf808a1afa3c9c01f03d51e4601a838c8f1718ec3188b3e8f0305843bc4773848601ea3b7c14f01a1112e22585cf0c85030e156836e8167030c05980208edb0fdc2f5476b98ae) (q (ReplayFast.packedGroup 6 0x3f3601a8bd5070e174c7e04fcb82aa37627e4c3a707893f1e08e8d43806e34fa12ec25d1a853ede6ed814d1f6d3f16016837300da10647e24ebf89263afa7e2c6f90d7a3ea27e1c01500b633c41c44fc18a9e13927dfc17108ed2fd624e8bf49b47109c21483b90ca637dc2b685870c5e368a7deccb31e9f00a40228f4f0e313eee7378cc11c8d3b562368ed49f7336841dd4fb79da6114a09fc13f007131be03c86c50d861d2c5bd879198de158221dc61d049201e436286c30e962dec21d8f75076a0f4c3c88560821f07040874fb59616090c57e4fb389be39ba7d8cfb11f6623b433b893a9f6719d434688fa9f631a24343866f11e13ebe01e829103d93eb62a184b497d3363473745fd8c2a2fa216dc5fd05b53eae23283ba9f53049c03a4fa7808a055c36b8003124d390e0228e429f4b17242fa4fa380ae0e627d0c5a70b7609ec14083ed01a93e2e1068950945f09fc1408a2e826f04dc7c54f9f8a8237c27cec7e90e113e6e154829d044a09fc13d84df03d53e661d083889e67151c7994f9784fe09f468e4f958cc61a727c6c4d30ad53a7e1298e1b84fe09f470d47b5853a0aac13d82811f191e1e126818f85520a9c13f827d046e08f42a68270830f1e1c0c7818710191e1e3da818b0f0d387613f827d1c39188e1f386228663053c1984dbb854e0aac13e8281022636ec74f4f938d7633da7c8c27f05023e3e01f8020866319041984c7f904e047c0038c7e997b09fc1408cbc8c4705343114f8980a23e22407c80f05f61ff20a1c1431f153e3608080cc9f17109474f4f8980622f8a7c3c0cf059203527c2c1110ec13b1e2688d1e9d73015c75c400f823e003a75cc7a511ba3ae26b5c6dd0339003e44c8ea3001e35aa173c0a705ce3b1a7bac12f1ee9195e2c88be68bdf1a9435085ef0cae0ae276bc2491dad396e277850d1cb60e727c1c4b109fd0b1626882c49f0302a406a4f0b9e161b027bfcd8518ad3df664c8dd482370b6408d4f7b82e239127bcc0a71d8d3dde20c8123190d3c8630a8f209eeb187421f4f738b4a0fda7b8c1250ee700ac3b94f6f97be1caa3c8c4b70f21098e2d282629e172e3c1c04a45948a04845134d2d823e2b1206fc0df1a593b4e2b383ba977716945dd4c43805a1c44621837e953704b454d47e589d217542e987e497a318e4785462d8c5a2f42634c54718d1244e1488ed28bdb17b448c89130a1a2202769c03d1da531962e983ed0b6e13a2574c35918c92af65748abd02562a8a288c8170a221f8a7b6c37d1ed70f4c24b4165828e05927b4cdbb02313d9e19280d2911b0f04493475f82ae1d7c4464ed386fe0df425b83d31da53d967ab856c9ec701441d38396988712dc2b94b45815a046216ec573168a0b74229432f884a0524171832f023218b431f801f015a310c11e4f578a8e3d5a7b0c127066d3d7e6528518892f107c0a384969ebb18646124f5b877211527acc3bf124d0b7608e82dc9eaf0b8c2b7863d1a51324e2498c929eab04b43864f5387520e5a7a8c42b14a93d3e35d8c7c9e9b295405382eb1bc610b45df4f4b8c4a16f270fc3c1083a058470f4f498032033a7a3c3430b150d1e1a381809e8b04ec5cd4f438bc6177c29a4f4184f609fc0f24f3f9cda17d429b4c39807a3b3c00e805318713cf61d28e6c9e771ad47444f39884a39a279bc4930ead31fe63f807499bb2e3c66e4f3594aa0ee445146998d32345a799c27d04fe08fa3e2ccf31bf61f142d086629e6314ec25d859119a93b5e30b8ed69e5f130c5c84f2d877e1be2795c6151dad0ede1db8b7b08793ca62d986429e4f0c5411e4f2589e634f22b1c56306fd3c8e3088f1e9e4314ec2c9855a9e3f12842294f1d8a7616442ad4927808a249a772c2911dc93c6e00f801901a93c6635986cb1c250cae13d827d065514ce1d285329dcb3b9446a4cd999b201ea78bc4c30ac62de276bc5931dad36f626185931b79059e2618c2e82cb10940b28147007a109465b80a702cd34d625b8d349863177c2f086a282d305a409a82e31861036e1e080450d7a1b0444d86b5010a021c06d805e886b01b438b870f0e321d2c37c86c70ac210d403d4f15896e0e02453c131114d3c4e13185cd0a6d3c460938bc89b6f0f6471d46f387a636da19dc6550b19098e29b8535095613aa06dc0db0676098c3794f0f99321c444334c878c2a321a786c02d089e114c1e9811d0ee93c2e212814308a531ee11f8ab918f535be2498d6e9e131aa44f54f0783b61d026bbc3f91aed3c1608f819c9caf120c72b4ef59dea0fda574c125023e2ba22eec14f0bb92dfe29d859116fd3c0e00d801501a5209e08f88271e0114fe0e18020883714fc20d86f89e03047c6b54c0b981627aa77fc11f1a9d3bf62a882389df738645bc4ef987b238646594ea3877a3a8a77bc0a907d9045e43882e3026a0ee408b4ef5878e033a779c3ef02aa39e2778c28d01a13bbe37d874c9ddb36542304eeb8c3a04a421d4b9186fe2e442b04ee98a7635f2773c5d307d93b9600f8e349dc7048c20c8da89dc30d0c330416d807a05b2710ce210e293b7e27e839c9dbb1c6435d8c608f932ea406a80cf05921f2276dc1c309693b661208dda9daf14ec2af4ed58b0a0e72769c0d5003e07b26b8c1391ae1335e66b88708b1f17842f1826d0b1d3b0e0388ed281ff03fc7614ed3883a) (ReplayFast.packedGroup 6 0x2454380419f833e2a1404b89fd046a2cb420b809915c602545208dd50d862dec75383d310c23924591419f868e08d459689c9139a0efc0cf89fd006201441d3809f072e2b8c1f7848302ba39e439c873f19321b54368875f156a029c01088dd16e210bc216809b17d229047118b22833f0efc11a8b2d082e0afc520809d15c6120c0ae87790d961b3c60c86d5183a1cec65b8ab50246067c72b4cb7813a2b8c09c825d162e04bc69d42bf868e2cec11a8b2d082e27244e682bf073e2c8c43988610e1a2c24571812702622ad458b889f814e1cf61708914857f01141a38b3b046a2cb44e489cd0e7a2b8c44f889b0f02390c55a8155196e10bc21682bf0d822e3c4968cb3164524b601f8d8d07110afe099802500ea04c415f489f804a27244e686bd0d623ea403a8ab50262029c58b82e1122a2dd4584473d9c9a1af46ea434788b208d41d283c5165a129c2b88b23074a0f140d9809d03560d1c5204571807e39421a3c70d024e04c455a82bf9c1a2c5a11ac2bf167608d457182db89421d5a15fc23515c6027c32589fd16460afc59f8b810e1e026444d8a8505b6390a15fc23515c6027c4fe864b16460afc5208025139227341a383d307c20fa43e08d1f1a621c642d883bb0d8e10942238ab50ae22c5c44f8701961221cc04c8a848ae327244e681251ee201ec5848241115e15c21a3c553046a2b8c04f89fd0c962c8c15f8a41004a12840a389c9139a37841b08451156a1e2c3208dff077231ac58b8ff3024a01ec3608b8f19c22c240e1824f0a310afe11a82be85b705540b082da846b08d45a08347142a2ad21a3c64b16460d1c4fe802902b203d4243835d148202547ac8a84868f192c591818508b201441d38097072e0fbc24380ab0e022ad2055cc051ae604f405583468e03025c54283bf1c621ce464c809b0f4e290219cc11f0e7908d60c2864b16460dcc19c8a41006e053404a809b150a27f469f80451cb21b4411a4339939a272422c8185067218b455a864b1646047c38089fd012e2a1439ec3370d7a1e9a380c9cd139211640c283390c5a2ad43258b23005a1e9c41386c1000e3cea316c13d1d2a183219cc64b16460ef44e489cd074e0e944fe8b3b005203d4243833914820d7455a8c0502aa249c542816f878605ba1aec15906b905be6028d73084a04f47ec816f1e1e0eec22983d307c21cf4392862d082612b4258892c86bb047c5da87a686730e9c4fe80f50c962c8c01483a516760d7404a8ab5150a05644464235967e14ec542806f077a11643918db3082a2ad46c88b9b0776029c6b98181046a332a16dcc0515690afe04e8ae2833f05647508461033a067c19c82f5057e0d6c384870105b5407e726872aa03b124c1e2501b8a9e18b280cc05f1e1e1aca720ce411bc1405e04b8a84a02b308c58b5013848e28c27f9cb170482090c7f98b090c5240462a38e9884df09bc049500f885e10b46534ec7939227347634fe19b0a329a7c9ccf70d661c44743435d86be2c24106835c86bf04e460f435d80520d741af87190d7633dc04a8a8486bf338458481391a810d760148b3f012a2e045428f930e310a661af829906b90c2e33b893c85fb0c2c17e88c0918b0284180c4a107890bce1798307060223125cfcfe3173e3f8447b500d85420acc080500b819628ca1d1c03507460144035500989862c0a7f1c64d1fc53f7e3398fde9f3701047cd4e0d84a638326c8c0a71b210b6e19c82da87a3109c1e845c98b923aa239ecd130e7924560a289149cd3107c734489f84b2227a6d5c03d1b55182e1dc860aa00f181c1dd46b98d561ae2763cec7072936be6d78506a00b12344104ed182ae12341ec841918ce3854768872a99d733ac6a84bb39766381a801cd631ba937ae1f18ca690eb21d446c86bd1bd53b1e255886a8f4730fc3d14e45877e01bc44d86f90016356210ec05104391b5e09383c102ae2f7c35e8dd30002000c36b44a982e60ba472241cb898a3b1a0dec1cb095206f266fc0290d6a2e3c66f8cf6a00316dc272425b84b615b27ffc5871772323a7fec03b1ca13fee00a8ff7070d3fe625283c4989f105441045fd848e164c29d85fc98772e0c72a8c4e8c970f9c724460d884a0eec61d81190c1a192a61dc0ab003602b41fb83968c9702ac21283bb1ff2192c1cc84b1187611441e3860a9877127c61d464b8036015c3254ff981561e941cb801b0c970d1c3254c3b884a2dcc61d40ab80b202ac1cb80eb0c9530ee67683f7187611527fbc3951feb38046764c77849631da7f9c249167d3fc67f18fe511d13fbe58f8b1d0b2e2c8a7f6c5e90b2e24623b9c1310ee533660168cd89fd72aa458d816114f13fa61a6865c81b317345d784ea819703640654fe7868a08f2204c4090f753f967f08b9f129f3f844a74fe39fca2e7c7f08fe29fcb19bc33b866911f1253e341894e9fc31a243398fe09fc719bc33388f49fc319fc4a64fdf8cce19c44774f0b855616ec1fb4a31805a3c2a15eca3105793c2e785807a9fbb091c57e4ce7805a339c1c04a31897612fc5184cb58d822e3c65a4fdb80ba028278ccf0f1e313f66212813d08a116062c082031f053f5e753812d1b121cd40008fd58d8e374a7e9c2511ce10b9e21782e69f7739bc1d180511b7e3eea69bc6351a6d1fae25b87ea83470d640d14fd184aa37da7e7c4f91981)))) (q (q (ReplayFast.packedGroup 6 0x4740918397154e006c175415f8c2a164c3ea4107820e0e7c585410793de040e0798b0d013a025456a8fbd14ed03ce0798a33013a026c56a89ef0c96183458540f381e6308408140f381e6192c58540f393de01cc079816f15a903ce04c80f282072c2c04f809715aa29dc08183a7161e224c58988970d7a2452081c02d133a266420f8493074e236c1dd8051072e12c41f8860b023a381c3608b8f1afe36141bf8b130b7a12dc26184bb15f62c4410d8295030503ce519802901e6272c4fe8aa681e728cc01480770482381c08e8a7701e62c3c08186b10e1e1da467b837d06fe03c410383d3096e07344e3410391361e044e48e4281e7381c014807709420dcc53b80451336265c20f88671e1e40643878b8f0d661b2c67b82c301e62e7455381030782304c58a410380de0214043810302be041c0f880130dfa06f437b49fd94ee1af4360889b171e1e047b68b0e93971b045c789fd0942272a4fec6c1171e39044e549cd808a23624e5ccb3161918b60ae8f588c1b05bc519837913962c3c01480951ab629da0b7c185133a2664039816f16223d541d28b0d1cda03d458b84910c1a18b4553835d203a2c3a316ce8f0c5918360c28fda82df00a44ce89991eaa2c340b786c10d6a2e3c63e8d510f820dfc5c08e87000e29dc1e984b716262bec0b68aa7104e2c3c6b7841f07a218ec7698d2e82df3d54586899d1c0e1e9c08e8aa71ae639a40c2805d00e60284587899d133203d42438f55161a04f40b7860c93972c2c014841f077614e42498fb7029a376c5898453048218443ab8b9109762c424e4c155180a2a9a4e3cd0515f524fe2a3824f113a07042b6856f09ba13347af86050b7a10b41dd48979132226c6ac80071e0234945534893805a0dcc5878893161a225c58884bb1a662c3c4498b0d013e2b541d38097122b02ac3d38aa6912f027c56a8b0f074e01441cb83ef133a26646fe8e6d162a2c5c1de853b09123b0c3168aa69127027c56a802d025a3662447c09b146521d62f88b830b8a15aa434cdd5025a3142430c6051bf2191240dc1f500411f1e303865a8f23130c809478b805a04c46bd474583ee09c22ebcc570ed616f42eb81ec8477151c11d473f8e7e34c431784d10ae51cfe2b6856f09a213147a547098c1e1462372caff164e08344f946e38b421f1a2dbc5b70b6210c2369cc190e8a1e42287cb790a161c541da8c148a1700bc79745098a16224a282c5090a1e224428288968a1f144c286893e8a131454284850f111d0e4e5d48393004109760a5825c868f09546ed429b9b4235920cfc29b033e026c4fe419f8536027457180f5068e2cb42468095150a067c584835f156a000e09186d302ae000c0ce86e31aa1067e14d8095150a027457180271aa21adc38f87090dca2c8c14d809d15c603d41a38b2d091a067c59a8e8517160f4c1f183eb081a0fbc76347098dca0e7c59146e5868e2cb414d809d15c6026c04a89fd1f7a2a121a3c29b013a2b8c0cf8b35029a107c1a38493012a026c5918451150a27f41e9802919d51b6e0a58fd285371b9414d809713f90a6e36d8b2d033e2cd43728e8f156a107c520829b164602641dd8ae3023e1e9c2fc86c107a62e3c6b783d10e122e0479b8b3a8e1327244e68b3f0f1634c2372c6db165a067c59a8493083e290414d8b23005a2a143728ae30e1227f402288688e131b6c596819f166a1c062498fc88dcb1b6c596819f166a125c1f083d3028e2f3c5ce841f14820a6c59189c9139a38ec7f9901b07751b6e520829b164632d452086db0536381c59146db833e2cd40968ae3024e2e7455a429b833e2cd44e489cd007e0a6c1d586cf870e0e241f18fe085370a6c571819f166a152e24d8cd085372cec3678a41033e2cd44e489cd05362cfc2a586af807e0eb473783870ba636841f18d648a9729043678b2d13fa375436086b518c20834584843b873e035a14dcb3b165a067c4e589c7087627f46ea86c316f6307436086b5004a04b424680f51aa231f46308ca1033a0124023820f066a1abc14d87090db60d6c0b1861d1d5510ee2a98b2d025a00fc1d6843b1612091c24683871f9a0f4c62783ba88770eb4596812d007e067c59a89c9139a123404b8e6f070e2a142e984cf07c616f421d8429162e0eec17385390a962ad436b8b408d9f067c59a8347883e314c1f38ebf1ade0eec2e68dff0aca191215fc12318bd08d61df812d10e9067e11a8b2d082e067c57182bf16460f641a389fd01ea00a44308cb314821c6404a86bb0ed22a121a3c09701362a147eb8a40857f08d40cf8ae3165a00fc1cf838707a60afc55a86cf197e0d1c39589fd1c9a405a367c235165a04b4097901514810d1e01f839f070e0f4c0cf8ae3046a2cb465f8d3b0e6a2a1436380951baa290215fc39f046a067c01f838707a62b8c5968cbb0246001c65f8d890e6a2a14372809718be27f20cfc235165a11fc0cf8b3f082e027c04e89fd1482009415f8347164600fc1c383d30d9e2ad40938cbf0e6a1b463638fa88d9f00fc1c48133167e2cb43678b170c9204c430e881a8d9f0fac1f184591392273417385bd09563fda1a3c09f13fa02745208025139227341ec8e15024e04c455a8b17014e0b8448a86a916110afe04f89fd013a290401289c9139a0e7c1d28b2316760f6470a812702622ad458b80a705c2) (q (ReplayFast.packedGroup 6 0x12dc4e342f98a760f0439142ef87b21e42155c247104109ee4a28e4282cf226c3c0410182023e244a841018202264413e8167113a26fa0f9c80500ed059e0808991007a059c2a9805d0202264413d83a500ba154c0f98a2f0b6a169c153829d078a231405084a5093606e40cf85f50c86197c7f8427b85520a741128eca83e704044c880950f0d059e08089911ca63e247cd829d055208945138241137e20644a889b90b6a16ec13e8281049a092c4b081671826306c136839f078a2314050849b036606ac089843082cf270c29d85911b8504067c4810082bf3f8c7f288fc820309ec0f989b912a2059c12085b5054e04044d88f0b0f4a33141cb839512de32c44e18663002a0f140af8e51071226fc25b82ab013a01fc12889811b76266469d812112e90aae29d895112c202846e184a50b26067a0afc9c312de0f040378f3313420dcc0e485b90b4e26fc27584c316f214ec4818911171e116c37e410184f607cc4dc82a903920a7410f815f12a226842d3829d0b760aac1e2901d093626a41f6898102020f643db415f92a216d42d3829d05560f1480e8499093626a40cf85f51302040429b853501ea134c27a89bf0c86057c4e1427b83e60e944dc41f38392059c2dc85a70a023e2c17784e509d215a41cf85010b4e16e4272855305520a7410f827d04f607cc2f685af0aea218c4368881110a220c2e185fb05f619ec2cd861f0e4e1d520f9c5a703e50bbe28082a903920a7410f85a705de12fc4d0839f0bee243a177cf8b0552072414e821f054e09f413d886f10ca0bbc4df8e9f13320bc417c88790fce06c41b442ef8552072414e821f1f16154c44882ef0b22270c2cb827d10de14042d3827f1806176c44a858514650bbe13d886504fa21bc0b381c9054e0a7417782f104be02741b48878946717dc20741679c3609fc13e818f046e059c4d0808f1f21059e5198961137e059c1238961146702540c74a278b72169c13f827b03ca079c02084e28ea31d445fe4a19805a3cc24fec4831cf127be32788e893970e7c7d14819896e0aa414e89b9097a12ec4c889a11cde089440c470b8aba1d1c5c78b7885331c2c14c49c9873e2e2a40cc0411d9d0a6e26d829a902f11b464747e390321f8c28a8816938f00b45e28380933b3d6c67248318cd220c24cdc33f06dd265e1c384e89287020405049418c122daa492ca410c2a28f244bc897038a080411b49159ef20b9c6854897838a0082449cac1112628640968aa091272b040918127144d223e4ea886794760834516483380ba0402417c527059512a62548818905b1094227482b90562c4c0978129154520ae5898af302422b0a40dc0f3026204a4508481580b63b7a3d1c5030cf6199c41647258256049454e46f7838a08da2c1c12314b9143e15e8a488a1314245228a188a13142455d812b15411426092811f15cd14162ef85e10d39140e415882f0cde20ca254c7e30a1a205223dcf690225103e2828503128614244a04297825e091430e850e83af092430e8c6e8183075c14b40b1818202c20fcc1f910350bae30a85e9123d08760ab83371ad507c60129002820f0ee423d8bd70b060d3424c865c82073f5439a40f38206223c0798b0d020e2c2c081809f1eaa2b520e6c3f509520872083c103020e027c56a4107820e29dc081803501e62c344ce899905d628cc0f88e6f075a0e1c1e98fd7039a2c3a175c09b020507c657d810714ee040c01a80f3161a26744cc812d0056374c1d686c3070e2dec1e98fd7161e1abc0798b0d1626365c41d8b16820f025c081c9ef020628cc01280f3161a041c58581f1030a374c09680a10d821b0c35a871d183a2dec1cf87a507de123407a8ca105d62c447258ea7087e103c587867f162e183624c8c5885d70194206820d07a62bec020885683e3041c5858103146603cc5868ad5013229dc0f8803f1ca22c444f7899d13320e7c42b838901ae0fac1f18d8d15f634c41068bc90776049c2178aa683e303cc5868ad5020628cc58981f1024e2a9c5ce8b0f08fe105c04c8a77077e041c585803f13de0114012899d13320e7c42b838907a60fac1f184b705862c5c30a84370e661cac39a874b11361b1c790808700ee2c5413082410f46402a161c39f1ff107c60838b0b007e27bc0818a33004a03cc58680750d862dec0f88b0f197e0f4c42b41f1820628cc4f7802500ea1b0435a8ad5013229dc02281071616126c62c8b1116ea2bec01f899d13320e7c42b8389039b0f8c7bf41bd88323244755416f89161854755410793de040c51980f3161a041c56a809914ee20dc55389cb17fa03cc5868b9d161e105c1df824113de01141bc8373020628cc012806d19660f6423f870f0e2a1c6444d86f916f61aec0428087086e1da40aa82610aae03c44928c691625041e0818a3301e63d54586410393de041c0818b0a820f041c5c58e850ba60f4c4f780f3161a027404a8ad514ee06f41d983bf161e20ec0b78b1706da17c458884910bd203d420988e50e4a306448c8683086d06f60838e8507c603cc586809d15aa27bc04a80f514ee05bc7d38aa7020e2e2c74285d3133a26640c183ef139a2c3c5b3835f05363f020c1c395072e12ac10285bd19e210bc619416f93de027456a809514ee01140838b8b1d0a0f4c0798b0d133a26641f18ca71b0a2c3c4e68d8907de) (ReplayFast.packedGroup 6 0x94c4514ed3896e3142137c34f04dd3b4621183ba999b33340c04e0f9c1e3402767c3d914f53b2e7838c169d8f36e45524ec58c4a1a7a75fcb9d15493ace6158a389d6304c47ae4eaf84d608fa0eec02903b93a86609854d0e1108ee16c823a930307044c04e71983e27aa726c415077536666cc8ab086f712ec1bd4db19de236c2720c42907752f0e12c8bc29c431534438437b87b20dea70cc42b16e512d62a08e370969383e1628b729c1730145084df98a8e094c73e4de7883e2fe46f8814d162a377267ec54119f937861f083e9188d366e6cd8aa49b930db44708dc1833e0d6407949038ace240a369c2450c3a04bc3694db9882a29522afc3b50abd366e6ec8b009b33029c5ff8b309b130f8c1738ca6995f32bc7384d7b8a9a359e6c28d6696ef304c6c28b769763187401d8e8507120f4c25b8bb11ee935ae36d80f2980f18746034b6d8a8e2db26b3ce3716d72dac1dd4583825e160a573cdff086113c60938a98896b15045b88ae7058a168c27881a90969359670c837a9aab095456f4d45884e2efa384c709047907f611e834b03f934fe6558389070e133c52e49818a8e260266fccdf0d99314e6ed83e7029a36e46294d0f97ba05346878c529a6b00940148a22994704c46514ae78a822b9c6844cc38b4a10c213cc0a71f1d09de0998e2c802709dc13c801297ab0c9c713486d877221b23c4ccc317a9150e0b083bf024e355a0c6c5430775061e0c38191031a06243c44d33885e3102638c5d318e134be7b188db1cde391c4978ba50745348e0a68ddb084a32ba406c35902422032657c0a7006e04546c88181195e3332524c3ef1ec5037e52480df03010a662e88298991f19945b1420583fe0814010465f991e401c32f4d1f82fa2cfa5e9c493077631245fc860a97972f4c08f8bca97a72f4c54c4d118d7a37ba238c471191d342e3548b1c9a0b0e7c1cb8fc3072933be5978ceb841a2c02672c24501e52f1e0968bc699c32ca466acb270b222caa62ac2a318a9333e190836c85a701a41694ccb8bfe17146774cbb854a0ac41b44cb7897e130c59b4cb5805a35ea648c2a305660892639c345113931b62de82e501e531a6512861d14412c361dc8de69537061454d4a458a8e291255dc545161925060a48aba84530d0c11443078bc2250217ec30705f931361a98c4c929f19dc4a74c51805a0dfa237c3cb08dd036e01280da8bdf30c42f74c4f84a63d5a061c2a101850cbe09b832e9873015461c4c4d9fc63f92621c1231da11f9625787e482cb04dc0b2441b877a106a619c12f1d5d30560b08a9898130cfc7a34c03862608f25f4c3271e4d2f6e5ce8aa897af0d3c5d34bcf9f6a28d25e3c15d1aad1bb610388d484231bb41084bc58a762c2c66a4b5f8b9a138a0eec20d1f2507560ea81dd0041203e1518bc6901301447a942f1901e0bc4182880895e3107c1f283df1659291617182531c1d041e1f881070ec1032622780c908a50a060688ef7019902b614080ad115d24065b383f6919310a445748bb944e0e22430c0d3148a366a40ec26d167d1e7e1d08cc48ddf01a45ec45c18bfe17143488644834b0d040d28368880f06d461342898382092c14443ed8f3e101c20588ba81ff31cc00f80fe860710ac7df42c187920fb214cc60510c23014578428592420a14464890b16be242c20280c512010a16490890b050a101448042859242242c474868b08161efc18185c1058202fc142881d0dde065c14c43038606207420584050f7e02fc4804b5f88161efa5a0c41f08a52cfe6b38092967706d45af431b858e0c6c1b5417982f23ac2101c5870406162a59ac02b048601da596cd8518d92c8e2a08586962b0f841f48c40962313643e14b0d8c4a15aa585c4bb20112c265ed8dee95f7150471b8c6b16e12b9e1628b7088ab11547ad8ab495c70f643984ad584a615ba2b1c4bb0ac52676320899c9207240c7ad475d8eba331400a87c89587108c6ff8454933b3394481899c95831844465c2910496232a33fc933126a19fc4754abb8946372255ac2c50ad52a9e1298ce4954731ac7594aa18bca178c1ca4a9d9b1a15aa542c2530a8e2dcc1628e7c927b0904621493b927624f433f88f094ef13e476d4a5d98d63132524c2a3053e0602522cf67019d28ce31b8a2f84a637da513cda116e1271e16382cd03d5270e688856e937f09647d749b98b9e0fb24d8c4170c2a35120e7c029039d07160e282651c9d26a66ff8c0890b300b43208ce50ad6090469a446f88de21624d0c1351c1926662a088749323105c2fd47eb8a761faa1d4c051075201aa4c0cf5f0add25d609c8d42912b07dc44a822492df3b04052821285cb15441728c7692c302a401e814f05220f8406a4951884e0eea4a2c2cf01a1187e268861f0add24461f884a692070ee46aa8d78918b052c60f41fd83fa09c244ac29f04e121e602d84fd073121be30e8cb307b23882436c4b719f9219627a8ff690c7091c5fe48198bd2348c38b47eb8b2237023dbc04516e91d5642b8015072d1c9e016812708323852391c03f071a0f4414d46fd8c3a213a30fc62b0b7917ee0378f2c821f00f4087434d869a17fc6fa8ba70c8e3e7c32245db8d2237d22e1c34b199d16d61a58ec484531a4c18e836a81db03b4114459b87a61faa272c0cf01a60a440a9445b876a11fc70542fb8482))) (q (q (ReplayFast.packedGroup 6 0x2e2e2678f6718ad1e7e1d08b8b098e3a143cf89371a9b36144704d37882e3912461c2530a8e353207fc29101fe3d146c888c31d3a0ae2404c61d0986367c77d8717076a3ad20e6c1cd101132b630b8619165110d621a8d9e90e305945544605848e1c1a197cd390582033a0d6c815175232b20a4c4151825045e1258149084a045c171860510e20cbc2a781ad0c15345632482e70c85343e1b280f299ff33fc2b54ccd9e8e28621dbc37307b20eda1d4c0f1006700cc1d44cc3871e161a65ac54d0b0d32be25d8cb48ec715343b18c1a994718d44848d368e8b1d1468a486d8c6a3c344368cb499132cd47ca4b89827a2e22638c20d154930de61180f297a700a46ad48b981e6308c554400d848e003445c439b8bc60e6a55bc591114d1c965938dfd1655050e01e81428a7f047c3928ab68287029c29f814297372e6c60247ed8fda1af47174bcb8292244a5d9c54d1dbd2eae0bd88449743305404240e581ca31ea5cfc63911952e6e212803d027a364466643a984360ea25c4cb9b1b22085c0c0428785660fdc40a4105850e04125a2c3d91fad26061ca8e0113012cd635283430d392bae1e583cd023129761df802514b91bee37d874d0af52b1e3d28ef30ec12ad600d80d4917b092c45e48b782723a4465740cd9752033406a4759826222dc65144a3894618e43ac4aa38b4a400221bc41708fe187421b4a8581ea121c2064507882e3d5a066cba5019900360068506920b121c4824a77987e29da50ec23104563e141dd499d87d20f84551498197523bd249bc3a109ea3fd43cf45218a420ea2477cdfd1665174646e8392862b01f460942df8c9e121433289371dc22edc16f430b8ba20c5216fc2df0cfd0bd617a830b11dd253e2228b728f8f1f1c32d8609077523ae1b68dc111d50cc6120833083c7078c0958bb29297397455a413584a6151c09a8f6484f709ec5fe48df8c32237a48ccb3516fa3ac22bbc3c1113615dc2fd4135826a3d323d0c7811912387a347c68f07f611721f6c3ed0f4119c666183ba85ef3ec417b86710d1619e44a5467185ee3ec447b867111e5181609a8b44862b181418a864692130ee42118421115e15aa483c547049e15ba333c919123a199c48d474597461986639874485bf198432d829f0b4217ca0a1c14305bd23f6127898091f3352c75048f1883e2f4a40ec0731795087608f821c86630cc440e48ed9e022baa1e7c27d079d1fee5c187fa8d1b0ee434646758d0219d217ac68305e9231e2f088c691c31794638470987721c222c7cf970b1d0a6618a829884530b1c114461f898a187a2ebc0410bad139601e84e4903b053c4ce416d95ea05b22c7c58f1039041e2d9810690273a7c54242f980de0be23d1c5e70f451446288881291bf04c44274673854a0ad4112440991fe102448c4285920e238433982848f271e4c71a43cf8c1e0f3c2de47e1850a1f847ef88de8fc3242c4848667120d1e863f087a088eb0fd423a48c9884e23223fdc6f11712079a344c6810d111fde49b89350cda23aa346c60f1d31005e00b8eba8d131a1c34688f886970d2c61b467f8cfe1fdc49c868911dd1fde34186810cf623b233ac68d0cea23f217ac6690d0223c2178c2f10fea1fec17a87f6869f0d3c32f4775805a1dd249dc93b1fbe24e433688ec91f700f468a48d3964e28ec6db8b1c900b3b1467f869e83db070412781ec8b172c9c51d8b1d100a29fa1a5c34f0696162a179c8d305e62942469c131024a2b1a463c5cf175504567488114893b37fc0bf42fd8ca6127435142f79f622e84499867311d50bce0948a1c81c30bcc07082fd118e0bdc469415f9fc6057c5cf894f0cf623ea179c35305e60382311c6231a1d33de1ec8d648d9301141df8cf70d92021a66dc54109ea3ffa0b5c16b0cb211e249ec93d17f930ce1a78df486b3184456a430f99b62ff208dc61918660d640aa811b061d3de6552878114dd078e0ae812b03c53db615d8e2c9ed32e744ee4f678eee0f425e3c9471ba529760228bc693fb1b0c5bd8c1d0d7a1c6c096815d077e27f475343e587ca2972518c0311af10a0e0158a3103a20f4c1414e799aee39e24fecd7713f938262e385f6900b2abc5978127100a382211dc26104753d7e53783a3848603ca110c879174a0e8c11082a307ed38ce01e8291028a03dc7194eab897e32d267accf51d5507e60fc822090731064093883899fb10945b841e38912078a60ac15d18292bee67e84cd09ba2bea0dec1270379291609a8a449ebb3ea46e98a989e2308347884f57825a4012745ce8b1ead3d661e583ba9eaf16dc21885a509d1363e05480a70861330e6ff8c399986191a43bc933078624620c5cd8f077506261068b048173062c0c488768163070c01e8c390a7e07ac05880b5017236c27a0c29d055208947a04da5805236941bf4f538f863d1a7a5c0a900413d1e12480f29e77049c4ee4f3397323c6a797c24104923cb677280f291a323440ed4f2783862352783c2e70eee3a4a780c12d02562d1a764ce21162539f60aa8e0a9af3029c010496f904a170e1f48d7885bf258474982e71d910a2621088ae81df096473e404d852200f40e0854d049631dc14488d111860b7c13585c3009a25bc06e80ed01dd3bae20c8eea9def093c6804793802e1e4a778c5451c81228e2a388a29dbf2ee432f85869147) (ReplayFast.packedGroup 6 0x42e1d0803f0d9d022e44d8899011608ec085438b874200fc79287770715145e5ae8d9e880f16542f4851686d7101c16d8fdb080e0b6c219836b127a2b345538101130a382c4f24aa78d522b7a49ece3f15ad101e219836b0782101c561864b15ba2a9c49e8acc954f192c5618575159a2a9c01889851c252f160188dbc9587192c448cadd159a2b5c56f82471789101e219836b0782051c32588911586101c49e8b1d1afe151c59783bb084a2abc0b0878119be09ea49ec025041a21cc2ec81551afe30147f5440795fa151c1dd8407084a1b2c5528c99127a381c3208ec495872b0c613cc271a162cda613c8730fd62c7a561c3c100de2c0c57e86b9160922463258ac31122027c553c9f713e212fc62887190d8e151c1dd842513ba3dc455380f29587192c0a38891013e0f0403789f713e227e425f8ede9123027c4f5488d804a249a378c6f11caa0342203cd7f16e62c042128f7883cf092403d414192962e9405c81851c7e079c0a084251a4635c42498bf91cd1079e04d83c1030a00dc0a687b503ce101c013888d0f3305340c2897915522f4c3cc8efa911b03d47bf47e79cda067a203c0b90136101c0f34799883e3552385c0ed07ed101e6ed824113e209544fc853b09861c2c2c98f3d033d079e4f580f515fa2a9401481e687bf055c55640b9986a02e20f3c1571119054604d81850aea32ac0a8814d18a62f741f3879b09ce0f0c6498ac3080e198c67982f7033d02e605c8a7f14de0f7c53c8ddb04822f1412a8a8081730f7c04d80b9160627dc58e804517a63a2459786b31afe1c445bc8b3681730f7c1a38d0906e2088c44884bf01723b645e289f9041a079a05cc4bf005e088c1e081851db22f144fc8df5041a0534493887d0f321f9c1e1879b184e02e2448c9f1163e08342c884bd1121342658289eb1a122bf21efc57507bd2f162c8802f17893dfe0ab89268ba30e9c7b185d111b52e965d28a3688bf0fbc20a845e9ed70ebc05043999ff60e627b3c18501413d3e3e3891c9d1b12447464b65884a2e6c5b28d729e670e7c64b80411a0a215c26783c71e630fdc715c2b309fe38025e8c49f17a137260c28dc89c273d8c46d8051074e0f3250bc15d142d0f36259802107260f34249841f096616bc1dd8f8309620a8415681fb0c1602ec7154ba5929606145d280a0942f055c50b4d099e9e2e02031c02700c52e964a58ba51419328e7b188db15423c2c6844ba599462e9408089651c17236c684c4f3058b151c5b982c51a112e9665183b1030a15d451e8ba51cda28d40cf8373203a28e40558d1b142136f67b188db074e23747054ca38aea00c47b188db074e237480e83929253124c5a041bf946230146b981bf1251252e1b58ad9013a28dc1b5cca306d636f450f4903874a2a8448183c512960eea4d4c493192626a45a04dbd81360e946ed82411c7e39b44f2819f15ae00a41a38adf1b7a3cca6aace1319252e961d5901d1a5d0dae04e8ca311e212846aa8a38851b00f40a383e11e6203345d283f7051a0a4415780eb06d606ea798caa1072a13cc4ce4d558aea0e947368d5491e3125c1f08147020223c26aac19f0c9e12143e3890a9947328c56c8ca3013a28da651cca315ba3d9c50f8ddb0c9609044f28ad700523cc46aa43df807634141cf885711ba0f7c076901d07ed3d9e04d8a1e9c1735fc1c94ca3813a28ec04f864b028e0404506896513aa28d403783c10d7228f470581651422328c0cf8f67092e170c6f84e0b93aa00a4022888f145a176403084bf02aa1acc705871102c20e047b58a389ecf28e424287a08d7312ec35c4f65988e0eea68dc3c11a351ae61b9853b0d722e0268dc4851a353d160a38f2399260f844784edf86e614ec5bc86b98e2e1c3c3a586f91e3a1054791451b8b263b7a031c5e9041a12f403186b90a353cce1268acc9e2f3d545954f05956204e46cc4f019d823d1a656c0f3195a067a77ac4251de903fe09d80fe9a37107468d4efb9a462ab21bdc37b14753bd60a084529de7070412688f8985b055c782492f9f5e24bc46a485f91ba28c212bc5d3165909460bb82690ec108560938f6883cf094442f41c384ae08540a5829103863ccc0f3427987d609e40e38e908b1b194c616858d07720e3c6694ed59daa290a70fc46f037532d627a8cb48e7f0f2c39f4d4789ea331470083f680b7095402d423d823e277202dc547003a016c11e8d471c9d344e44e8ba316e60d146894df99bf22dcc17282889a3701bc29d8d1b1c3d3bae3188b2c9dbf185c1228f169c270f84687c3e916592fd60798f4702562b7a4bbca5b12ee384a481c14d1206376a0f6cd0f17e9043e01e8ba303da0a340874ecd8e1a049c5594d459de22db46a28b7292c300f46bc44d785ca1f0c4b084d69d8b04940794ebb91363de275ac57116513a866c28d5b14ed360e0ab8d5d1b0517960908d3a873717941cd4e9d982a390a74cceeb1ad538d67a880f294ef1dac62b83eb14ee1dda717c127156137d607a8ade9ad304bc0948a98975f168c5d74d6594aa03ca522c0f304a626820f4c0411746137c12781c1112a07a236acc990daa3b346e949a185c6151c52289a1047a11bc00e8d689a632a8439bc4db1a611c8e0678f87201a1cda0c6cef10e4606343bb4d5b87c60f42698cd31031513b60248047066a13b23acc2490eb1)) (q (ReplayFast.packedGroup 6 0x3adc079471386e60f0403789f90a761be420c8f6880bf020c0c2877b013e222429583d9005a042c3e0870f0e321aec38980450e1a38ec02f8bef023a04c412080f1040e3cb2389c373078201bc4fc89f70a76286437c8f47083221ea295c083030a1dec24d8435013e040408587130a0207244488f45134e2ca44d580db17fa1d9c7a98ec10a560f12448c09f02022242444c10109360614041810b0ef610d404f87571111135e06d87670993135c26487c29013094c7a645fd830a23aa2d9c02b0bf909161df8ba0826f09144044117826e045a2d4c5b30b511bc65c386f087330e7c1cc461f87723ffa2cfc5a70b3d046e097811a83072a840c145ab8c3e15b2058c5ab016116a62d48d32912b010469f4713911207241e0849b0e2627dc59389bb136e107c78c47138aea22445ce885f173a3d140228373078201bc5558b290a762e043898d4e91233d144f94889878222244f88b1d004a2e7455481271f522f2435e820711361d941308ec1174603cc55b8b1e90bf070442f48899e8a2c6242fcba3049e361433088d520211dee21a836b0202027c39d83c100de28d45d289d519661c3c1b98b9d12ca2e942ba8a1108321be429c853b147a2e8c1278d8512a2225480888af17851dae66b80f28ecf3d1c5fe45a19bfe190a2cfc59f0b4a16841f5876a8d9f39545c187668cb72edc32d8609089d1ac620b847f0eb11a3e29d85910492323221ac36b1ca615d42a58f32880f356c6c2876b18921dda1b5c36b026a042c20385770d1e2b64566843515b6028423f841715ae0f647b18757094e151c46183bb07460f2c410803107ee047407344358aee0dac09a84350d1f04d408585751a5e028228bc373078201bc29d8516880f042c09a836b0aee101c358868f15991ac620385750d622b641d3805111ba00ac56b8adb07b2105c23f8e1514622072358cad115a62b3c23f83d90e4e2a64355c3a700a2217a203c4070d5600ac2c58ad90d6226244c38af913d201142a18a990a8e00fc1cf818b07111ac61118adb13ca105c1cf86b08d5715d4568897d15a6162c4f18045004a150c54c803f073e341442b8389078e34c22c5c5751a5d101e2ba87211121042e09a836b080e042c2bb80a1086a2b641d883c508fa162c56b443587822b3456b8ad9086a2b7a085c407026a3dac1b58135080e15dc3558acd0c1a0404367877b1316042a3bdc101005617f44c6810a8d9f279c5798af70a76091c2c986ce8d5718347378e47075e2b3456c802b0202261456f819f0a76091c2c9861517c2229c40e857b9b1203ca203c1350aee15ec56684070d1f2b744f2887315ad101e1b581350aee15ec566889115ba00ac56b84bf06fe1c5c3558547074e236c5b3883b09de20740cf84071d55162e1ec87271c322a6221ac3d9086915ee09a80a1020226143578fba8aef287c09ac36b0af61a3c2c58501078204043bd8577013e22240158135074a2a84469841708fe235c1e284a5033e237c07983d90a8e094c6f4873091af0f041ec8435127a04cc4fc8cb31c761c3c12083a31136398c46b443586e600ac29d8247098610d2469c3d90e1a38ec354811d024e09041d18aad1e9a2cc209ac02b13e2269458d80450a862aa41d288d3163e0f1409a84a501e624640cf48d3805617f47fc819e91132bf44f58993131e397c65945778aea2c644d68aff164a0dcc04f89f3008a1aa45948547074a1d5c1dd847d094a10540cf87c70c9e1e8448e8aab0aee04d435e83a317f91dee0378ba5147228b44b28a35082e11fc017837307b2027c4ea8cb30e1e38543988d7d0c2214e429d8a3d077615bc2b58253098a1344748881a8b1715d404f8889154e1d4c561877b1612105c23f8a4511a6162c12089a1074529161ec802d0aea21cc3938e1513ba04c45224b09965e21cc4fa4ac387b22c044f5847f19661c343938db70e1e04c45528241113603cc7318f348ea71d4c57f4aa7878227c458e8afd163222040128c27041a04cc2ec8bc902aa04c470680f29113088c5d28a39111e28ec5168a3513aa0f6423f84bf19661c5c3558889094a349c0cf4889911631944444995977e15b2347c73b0d1d24f638686a91c5d1cee24d87568d1f15ec1b5809f0d1e1cec3a98b9d110220dc4ee8873155d22064f88b1d1e222aa243dc16913b91dee61389f713f227c41238a188ea72c64593887313e51cee57f8afd0e071c340938ebe8d1f28ec5168a3503ba27522bdc73b06d6152c3478101013e1dec43d8753110e15c40cf891901e6193c1d58aa108fe1c0c3d0857b156208ee173823b14a91d4e4f98887033e193c75a857b87560f0429d824710c6164c3628dc30ea612dc2bd8f9909de37ca43dc02b164a221c0cf85fd0ae22cc23bdc3ab15fe2c044f58995082e11fc02280250a862a9401f8f99070e39446c48b050e9f1d64079474d8a76091c2c98b088e77152c2ba8721873e23743908d048d63011410687b70ef61ac42bb88808e4300fc1c383c70e151a3e43d8571174a28e423f841710f60eac1e08a3d0a76221c0cf89250b26193c1cc84ef0af61d343a78c190e761c8434789b0910f129462c487b974a027c1118575111e28e423f887b094a067c327839f1a0a089c443487b873e21ea381c02b13f217f40cf46cf9b8612dc38143a1964e1fac594438b97ca3c8211dd00f0715) (ReplayFast.packedGroup 6 0x2e6a0c6c027008a3a243598711193200a41e080f5124e055c0aa86bb17a63ef4009818d05f230146ec8b2485f3020c0138fbd00520f0407a892702ae04041bc879915550636014837301062e947038bfd023a09045fa8d9912262de476382f8804f004c0138ad70ef6009c009818d130a04042ba80ed807639444e4839f10ae341446e83e301da0a6c1fb418d8026009c56f818d159a1dec2ba835f118a394c4c28101049a0edc799418d8026009c3bd803b031a020c3a2894b0a76261408080450db603cc672861d0ac21d1c3a486b516f62dd456e83ab1f320e1c26383d30eee10dc6c28ada831b12dc25e8f9915b902f604180a0804f06340138745010602f458c8141986a050205ec0bd031b009c3a28a34817b009c0c680f5078212341468aa9027e02f20c6c02701ea1d141e08765163212341468aa9184602f6079812f1a760cb47e58b1a804f02f41e78ffd00ba15d404181e9020202f41e78ffd0e8a01741e08765080e2bfc4d686e5004e17644528157164a06342158aaa880f03d41e08fa704ba03cc0978d3b020225d42a38b6d12f23ee455643cf817a1d1402e857501060f3c01180271ca207a451643cf81ea0f043a28083174a3e9c50880bd0c5a054670c8a38817b1dec1e780bd1ca6054446289ad0202093460f81c1023a04e469d8709080e2c9205ec0f507823e9c246805d00262314079812f1a760cb40aa8f051ca6307c09c8aaf0b2209ec8068b97017a30421e7c77b0e8a1d9401d874f079e040402e83c10aea2bfc37280270bb2055c1708aaa879f03d41e08fa71ad6123407a83c1025e34ec19681551b360f3c782474f80763e6426383ab070e174c08080f507c61d3c57f89ad004e16f43168d8516491d3e01d83ab070e0f8c7cc84c70ba6040407a80130782020c7d3874f13822ac443588b68e9f03d41e08fa700760eac1c383e31f32131c2e981010e9e195c552477b80ba1de6041801301411d96041843302811d3e1e78d6a8e8b0174009871381061ba603980a08da715d479946b9873e0fc41a2466181ea1234434465b829e3c8a170c39f1a0a215c55088dd071203b41e385d305c1195e5508e911ec915de7298f330aee0e7c6828d8507e225641a2461780f21ba471e42498256092430b8be08b3704ac5da81e68b3300fc1c48aa11b4206322bbce5300820e7c799885715422bc2295c39f1e6636145c58c9689af10b421788af1bc510d6659870f11361be420a84191532364c6eb43cf8c3a04bc24680271aa21acc60c86d30b3610fa1dbc1c10e12101a1a2cc57192d0cb66ae877885c3311c480428d8246360a13dc7bb07861f32045c8990212022a0f2c13b1011036e09181571ede10e2009c0db030a020c03980128393029c4a9873d01e504d601e89a5155203cc0538e3305c22fca009c135002615d4060410b907a32fa06dc013010615d406d80c1807a151c127889d174607043a283450cc2133426e82711d82079415a82a1040203041e783ba81b70614041809d0aed004e04e81c90026042c0c28083026a036c13d8b3108fe0f642fc872702622ac466b8b1284f7036c51e41c9813e036c0c28083026a042c00983c112962cc408bcb29138227e40a3811702ca2ac208bc045005a058413d8d57111a1764120812501e2081c7728b1281b70614041813502160dcc00983c100de14ec04f80db07b2045c0e48d8b1afa04c43878cb3020203cc4a9889f1e7507261ec853b078238ec7e28f4719ae2ab208bc10b030a020c09a809f01b614ec1b9801300de28e46be870f1966275206dc10b022e0edc2808083030a252c29d81c906e610d40228db3051a26ac4d38aab01b6335c3b3428d8216040429d80130aea12840a384d7065a067c242864f074a0a3432d890a89af0dcc7a387671c761af41e98dd10bf510d60858117076e0dcc4f98953074a059473689dd1a36067a1dbc013010606144a58501039204044fa8b25136626bc4da84d6822f0edc0858083030a252c29d83730aea10d40228db3022e33545938aab172a128e66b8f46822f07241e0806f028e1ae44dd89bd136e036c55781170ecd10d61db810b010606144a5853b06e627cc4fb8953097628646288f470e1e3a8c08b89dc876f042c00983c100de27d45928b2f028e1ae2085c09d030a020c21a8b1f030a020c09a8435013e004c1db810b13e201140128b1b082e11fc2a187590a5603ca085c10b030a020c09a8435013e004c32b871316362c641968185010604d421a89a5033e045c24287a115510cb6252836518620cb44a084a30b3239b41dc85230a4e3b6c635471392aa27fc4ab84c88caf0edc0858501030a020c09a81c9086a027c7a389f117fa268c4cf80da876f061404184351469042e0c28083026a10d404f801302160edc51a89f1008a009458d85430a57335c55443b7946a0edc20b847f0e9d0ede29d8b4d0cae2c3a085c185010610d4009810b163212841db852b1fde067c16fc57505bd14ae0c28083173e04d21dbc185010610d458c8185010610d44a5810b026a269407987ed10e1042e0418185086a004c58d405f878201bc29d861d076d004e04e8013030a020c0858575173a217a009c083030a1dec444805f0a0214ac1ec802d06e6042c0e4809f078201bc3e0870f0e32226c36386bb0e260114386876500263ea4098826112ee))))) (q (q (q (ReplayFast.packedGroup 6 0x2dec6dc8c6681b7002401583d9091a1de41e080f3025e00e406d815102ba39846c3808881b70024246802b0782151c5b38a3902ba105c10d8e610af23bb201cc0f3025e388c67386c3096e2dec21f86111d35002601380090072026c4fc4039801201cc0418141001200ac01383a90012026c0048039006e14ec01383c113e6123406d89dd023304e4053842b0102046411883ba807301cc0418181028204740158027013627d44f9841707b204bc28b80f3007227aa0c0c073010606040a0c43302810606015802703020ea61ec82e0830301bc1e0802b0a760dcc013809b13ea362c4f94009801214fc1d48083001210cc5d287790056004c598833915621094602813d1b2206040758f62875300241d4853f89263f243bc43a9810600242198ba5005614ec3bc803106e6004c1e0806f0752047409580f30a7e0a0c26182471bde372c36286bd07a61d2c37c8561082a3a0229fc031052203347b143a9810600242198ba5005614ec3bc803106e6004c1e0806f1a9e381c36286bd0d861d2c37c8c1d082a1aa4141857707a62e2429f848702ba0ce40ce83a9155d14fe08089b5165e1324079853f1dae067a2bbc02b0012020c21985f9174914fe29f8339086a2aba29fc435165d0a0e080808316020ce406f8aa480131de401583c1010600245d28a3d091a0f6429d80db1422086c51c842b0a7e28b4141812f1ac914fe1e08083174a14ec06d8a1109cb029c3a14283826e359210dc02b01062e941b983c100de05745248dac80131de4018801308f62ca40048b25043604ac71a881c843700c40048b250056353c7038b270d8a0ec43a5828304363b040798ed71076067a141c6a915fd0026015853b0782121c19c8aab001204ac0798a5519ae105457f8e451a21002619c8aab014e05740168e071aae1b1435e86c30012010c3758e45183a35e420a819d038229540788aff1e8e130c141447b9eaa00aa21bc3b1078910d61d88e6c880f16e466043cf9de200dc4e4839f10ae341426f84cb107623841118c3b12b616bc2f643b7873e34145508f0b01d90e8620a8b7283e7118c5b940af807e335c1258ec10f860b947a08c910ce6133c62b8bd90eee02a42724087814e04ec1718dbb122a0adc158847a8057009c0158087015e026c08080270aea254c07640878056021c01381f305c3026c4f941f380e6020c0a040878056009c04380af813627c2043c09b091a009c1e089f90a76021c4ee812302ae2f7c3958e98810f14ec0138953091a00dc08080130aea020c09c894304820b8401b810107563e647428bb10af500ae2ba8083010e03040138087015e020c5d283a113e200c458c89a5002615d47098afd005600c408080830762407458d80df1cf62aa45e7853f03e50e861db81010aea30844d683a0876f009c32589f2815f021c08080270aea02bc4b28a3513aa0e863578d2e815f021c2ba808301820f040578afd0056374c35e8547113622643af8aa907422d9c58d43a18d86307435e871b025a12340ae8e791fad02be2ba803f1ca202bc17cc3ad020234bc55086ae815f040401383c10aea27ac0158dd30d7a226c44c875f05c22772043c027002615d40418087174a0be401e83a113e2269458f8b19065a2aa470989a50202132407987ed163600cc3a180af1e450e8601383a113f2308459443a19ca6040400983a1076e30847378e47135a2c9c40e84b7099e185c3bb82e51e8d0ede08080270aea15da1d0ce53007a040401383c10382335c6bc8f4701e6010c09580790d7a226c04286d302aa36142158c0517f631244f987771c8d0be6080808305f227c458f8afd163200c43f58def163a1b1435e83b10e96037c554811f066e2c6c7918e6d029e067c76b80f281bf3a546028d73014e04f41748f2301bd0be60808575007e0edc1c3838917ba0f8c4d689f315fe0e8465381cd9b0a34ba043c48d0202009c1e08087147a259451a89d50a7639bc72383d307c6036c50881cd0856095a0e6c0270b162752043c101004e15d404381cd05f2167c1e789f913822ac47378e470dae133c1f185390b7a390469743cf8b3e394c080853b0dae27744bc8aaf1cde391c2c884cf07c62f9c63641cd804e021c05381cd0e8627c20e6c12d091a0404013859f039a27e44e08e6f1c8e133c1e983e30b7a3f5c6c28b30839b394c29d81cd1cde27dc2c88cd717ce03ca0e6c4b703ae1daa043c027010e0edc0e682f8876f0eb41d589f913d61fac4fb4087804e021c1db82f9963e0be455443b7820200fc1c4838707a60f8c7eb83b71b0a0f3c4fc89c1194e3eea1e7c1010a761b5c4bc8aa5194e1fac55743b796622ab417cc53b0dad021e2468027010e073608089f1134a2c7c57e853b0fd637bc58e86bd1a6e073458d4087825a040401f8389070e12dc2e983d307c63f5c043842b165a29544e0818d83ae03ca043c4b702022c0459889b50fd6075c2bd8b2e804f0be40c680270026020c3bd8073129632cc387871911361aec4c28101008a0f04043826112ea2e8c74e8acd15b62dd46a28adc85f3009c0228e890d661c4464c8029078203d4493815702aa2f4c7de818d01060edc5d2897505f10ede35f8e0718a2090408e812b096e03cc73f8b2518022aaa0c6c18d004e0dcc00983c100de020c56f853b0ef601cc21a894a865b07046b9813d1e72) (q (ReplayFast.packedGroup 6 0x33046208643033e13e430a85e9072a118c49c41f1820200ec08d848d03e21e6c6c2803b020227241cf8aa110ae356c2e9883b1caa33046208643033e2cec27c839508da118c49d41f1820200ec6c2811b03e227dc4e4839f10ae174c41d8e55033e190c30a85e90fad07c6080803b0236088c24681f104f6000c2cb819f09321e5c6a58c7083e3040401d8d85023626f44e4839f10ae356c2e9883b198231040cf864309f218543e884630729078e67789f4839b04040068009146a28fc0e680bc8303165c4998ded126900ae01f83ab0055046e1d58f99070e174c0c040df891a002452989d7077e34ec4e680f5051a04bc1f78a1b148e01e60198d04801b003406f8b1f00f22ca438983a7203a020c59880ab06722ac206fc00d00f22ca4610871280f3003403c8f55163d01e600689c1020201e472383d31fae2cc46c280df1ec61ae47dd40df80122cf472383d31fae2cc473785d3138204042638b7680f300340f889f880bf040402f402b9f3237ac1c3400d801a1c4c06f802b023e0ce46a780790e022cba03cc00907624074477402b801a1c4c06f80090236078c0158101074e2a8450a8aaf00f21c1a015c101138a2acc59c842500561c1a0f1c0df06f200241b881d716160e9c736819f03c6165c48641e3942a2aba0ebcb070c0a2ce208dc7131bfa046c0048ab3001a1c4c06f83b1203a003438980df01062d9208dc713001a00246fe86a9160d037e00480df023e1e9c6a786c316f6360439240df81be002408d81d71eaa2c9c55587071c423d1a0ebcb0b07e61c943028afe823737f406fc0091e2d02165568bd313b901461ec8dca801b037c0eb811b020202144d2800d00a23f7403cc04d1e8d014608f80790d7a0e9c19b901d163500360eb80df0236040404289a502ae2c642468419004e1d6407883a700a237f4079803100d62c74103800d009a2bf2006c4bd001902160eb80851551046e0eb80851552046c4f841d781be1c4c0e9c101039b06fc72383e3075a39bc01a8f6300a22a847508b5b1752074c03541bf9bfa3eea0c0c4c71af5037e04280091642037c7238e6f020200241f18181138a073462b418181be308472383d300122acc40e8b2b160e123420c82aa81bf192c0048ab313f6037c595411b823e00946b1807481d700245058b531592037e07a848d004d021e5da8078810b020c3898181010e037c4d28085065a2c62042c0df134a00c408080a7091a04b466b80f31e8e1d6462283b3082a105c36286bd0d862c6c382889b183a046c0cf84990ca6334c23b80eb02aa05cc0ce8085042603c402183a700d5037e08080fe810f060438980310202020c04381bf01be2c620dfcafd0062029c246812d1bfa0dc458e84bd03ae03cc09d8e11103e07e41e18510810f00c408080a71cde391c61083eb07c6021c57f89ad1bde358461f86bd164a0eec44d8e911ab2010c65440879c8e0fac1e98e6f096e0eb401880a70106123409681d71fae03cc09d8e11010e1e247e681f90bee12ac5b384a9165d021e1f584c7010d0606389800903022c840808e6f184212dc26789c516563c1c246812d031906063898009164200247378e47184212dc1e98b071656091c246812d03ae3d5c6dc80f281ff167c1cf8e490b522a841f18a7681b715243bb405f807e0e7c7248aa107120fac1f18d611f9e0e62019c3a5154208ea015c24101fe3d1a013c1570daa1b7c616401390c6326c3db40098012020c015894b00e60dac2ba80c1002600ac0048ad9130a020c4a5802700e60dac4f2803d0aea0e9c46d80511ec60f3400980270012020c015894b00e60dac02f89e5074e01444958ad915ae0dcc56f8985020239b4019819f01f206fc54c8d1b0382132456d80bb1351017e4f28c2115b1016e02d8b7304aa1d5c1d28d45072e1cfc25340398d723412015c009004e004c4f2809b0026002450f808306d6009c4f28433078215d403780c115be14ec2728a99103a10640158ad706e60f64016805f0df203cc3878f150f8500ae00980090aea009c4f28985020239bc7238e53099e1ddc6c28f32801300ac0048039004e09546ed82e0805700ac1ec848d0302002401c8027078209546a1811d01b6026c4ee4181801225d401c415184a63a7c2a388db074e01447b1839b16e60f2c2d584b31c9e3f9c65841098276022e2a3825305c6228c0fe8e0c8073002401580830ef200e45d2810902a2002401580130782094c73d8547155620740ab87a70d7a0eec20a808a82a300c41bc80a70276384409d80a70202094c74a82e314aa228c70689ad112e16d41974109810600e45d28779001215d40a880c100560024079812b1c0e1af444c889b078206042a38d7f15560eec0ab8dc7082a04220c0c02b001203cc09580310026060414183a303c6067c24f886c83c704ac70386c3183a078c1ef8ae883032aac19c8b2482a3020c00485750182020c01c8ba50ef2002401580f30256381c35e871b0062040400983c10106151c06f8b67164a121c0ae8f6308be2dca06dc157083210e4045872a807300ac1ec848d00120f0406d803908f628440918157083210e43958253011505060f98f62807300ac1ec848d001200e46218a1081b7036c0a08f510276029c2198779006200ac1bc8a39043614e47b183bb05c62bac5ad832e828300ac711812d0d86) (ReplayFast.packedGroup 6 0xd1c07c8b6904b615ac03f86030862363c1e4807881f3003412c80f9068e1d5c2a083bb04ba000419640f9801a15041dd80f9074a351c1e58cc481f3003412c8b6d000200342a08259077603e4192825d065b04e474543258a820eec01b8e37029a127c72e8421084611041e18d410f6a1f2430f856b177e12ac4cb83970baa2ad2170c4450775096604180a101f3026c08c80f88427094c5b441199ec604647e440f9801a03e41d7815d9f66391c1f181fc81f300340ae80010426054c2a08f63175203e47ac83f6842705740068259075a084c1e24259801a057412c8213086d096600682e102ba15047b188db1f9213e425386370ade15ac192825918ca22fc7b984e885c337f4006815d006215047b188db074e3f245d480cd01f233b427c84a705260a4431b89970ad5057600685411be200340ae8fc9088a2dc20aec00d000239ec041817b074e39b41b68dc1101620fc0ae8a1702562c3a155c009158a2afc7de89e0852f1734146c4ab09d10a0e232846d0bd506660c3877f03321f6a11dc29d1af508c62a085870ad61a8434e851f05a23822110cae70775086e7b1839311b507f672383ad04423d8a000c00d12ea00020fcc00904762d2a000c00d1c3200040fc800d007e15c41cf8e49154234141c483e31e161cda06fc00912d2037c52741f9800200340fe81f91c32002410d823116962d3c52e8a02846300241188fbd04772f4c5a942318012282c5a28a06843700244eb8a4b17a6294a0fec00d1c3207e4000800d001207f410b8b210256002459583a11b39085e0048a3e83fb07e4000800d001207f410b8b43139e086a10bc001001a00240418217023a022c4764217801a000400480830212085a10dc3a70d562a840f24217805a2d1c58783d9021507f600480830212291a0fcc42501132dcc0064001800225d40064001800200342a083bb085a10bc0fe800c800300346a98541077610540fc8217000204bc0448d9d163502260068a39000304bc10d815d091a3f5c4fe80891ba61b740008d7711b1086e0978a3502ba123463380890e55085e0068d530a820eec20a842503f22c94006848702ba28dc09580890d7a381c58c4089877e226c38d808908c209843268db483f300344ba81f8842728cc25341f9801a15041dd842d085e07e40fec39f0a8238dc080892c83f302f4079800d0a820eec212808301cd009e2468027077e3f5c1fe8e3083e7002450d8a53066e1cac6978a1b1b02292a0f1c1e3024604b450d41e39a5a293a0ccc0f10332018a0e6cacb16ae0ce45a8415782ae0574564417986da05e43298499107611e423b838f197106fe7d584670afe0e520b9ce49139224dc2038172827309340e08c1f182604e438441738c961e7c0fc414b8296277a026c54d18ee09f402640e7874e21e45508f63014e04ec6dd8e1101f2039c15c817317fd039e01888db1ec6178c27e80e707ee0ae42168d90832703d400140af962202ba07cc03101f2085c69c8ea880f303547c38e2680c71e3c42081930fb900360048063001a01e404d89fb029a06fc3258b20837f00245e980290f5e2ccc35986f3192502162498de680f301e400680630106348c04281bf142603cc32589f1163617945544085801a06fc0318083039a0534691817b010a055c06d8c1f06f2088c1b88b0b106a210c1e1884d090e078a0e6c9f917a62cc20dfc09b001b020c050800d00c606fc0048c2b147d06fe031800d001228fc51e8083147205740df8a35142a05ec1d38dfd1cda28ec0e6819e837f002451f8965020239bc72383e5099e06fa06dc3a501b61d720e6c5e90976165c42d8b8310a9046e2cb856281b70e9443240799856018e006800900c601e45958a3f1f7a026c4fd407980c6003403c80db05c22ca40228e8917a61acc592871116f207cc57f40db801a018c03c809b00c63ef4006807901b627e208cc4631825036e7de848d1886277409c8e71052e30da03cca37147a12341ec8c431422036c1bd871516f63dd4079813b1c4228dc6218a11014e3ef44ea8031091a0de403c842d08560cbc5ad8f6281b728dc7de8dfd13a901e651e8a2d052e3592031c00d00f228dc04d800d00f228dc58c803b00122cac080808313e603d40318b25090e057472c86cd0d6a1c741cf879f10ae2c9c1e9841300ca1b9428a80ff1755018e03c89f301ea01140068a37163200ec5948009165626b4080811b164e0e7c750883b15fe018c0cf4079839a026c0e6848d00f227c407a80db16360efc69d828d025e22e206dc009164227c458f848d03e62bf406d8b1d06e2088c10684bd11160f0c43e40db80122c844508cb480f31234080800900f22cf44fc80f501b62cc41df828d15621e7c07f81f881b727e407a8009167a270401d848d020236140018ab1014e2d9c09c8dd901b61c8a03cc48d0202002408c81fd13f62ccc07a83bf1a762734146812f07de2acc03c80f283fb04640f881fd118a03cc10d80f50425086e30e812f13ea395c1cf901e84272314079812f091a34ec001835f155907f608081f9807627241cf8aa110ae2a8c2e98cc1188216dc255813903062d6c4c040638b2e018a0f8c1010f3d046601d848d001207c44fd80f50006046455941f183e207ce4628ef283e3040401d8d85023612340f880f512a627dc4e4839f10ae356c2e9883b1caa))) (q (q (ReplayFast.packedGroup 6 0x2c1443980bd166d041602c802906e600043548b01020a2bfc1ec8cb31b6e11fc20b870f0e62155c2fd41058d52020c2508757161631443878a151d750166000810100ba01644e08b31077e045c386812702622ac444f8b1280b30004080810501f21c645c08cb318a22c9c59289ad096e0e942e584f5077e14cc7a98d4700b214bc3a882190b4a07bc130833b0be9041601484a10eae04143658c990e222ff43b382411795041607c871917022cbc4de878102ca2aba07cc029008a1b1c35d8bfd0ece01840e082410dd901be18a8000802f005c01d8045000203e424d875700520af41bf87190d7601ba07cc0170076017407c80bd874a013405e8d4681f3005c01d8029057a0dfc38c86bb008a01be5168b751475005e51e803b002e00041d28301146e32cc387871516f601bc073c49b078901be1ec8cc506e628e46a3899108b60f1c2aa88fe802f00ec00080e700de126c51d8a3717020f6438a8b7b01f2090400b819f0ff6122c2cb85e91265005e24d86330ca603ac5088419087a00f408e881b06ca0a4417e8dfb002e03546648ee481f328ec01480f9033e249408d40f994762e0438a8b7b07b212ec01486330ca6284420c80eb172210f429c881b0b0e232c3e185cd0de903ae308861d03d901be073802906e600040378a3b146e28e45c083d908fe105c1df870f0df21cc430e89250aae155407984a51179039e51d8eb317021c3c44d8e430f0239f201dc003007627e205ec5a5198d01361d2887909ea14cc5b0852e807700ec02680031e1100ee001803b13f101fe0988ec88077000c026803b000215346f889f307b200b403f87c11e8e1c64368887a807700044fa803b13e60f6423f8417020200b4393873113ba18740e4403b93ea070400080830942285418a875713ba067c4fb8161090a17a401e81470de200ea03fc2150ee9013600189d4807704144284003813e0006000800900062b8201ac7771c91000e001804d017a38742a0803b1c6e0e7c4e483c51176062c07c40038002000c2a68c1301be2b72001c04d073e2a8401a80030002140405e89c91d0a174c0758aa30dc6330411181730b72152425784ab10762d9c62083951706190c231846d0db623e41b6807f095220ac07387e102ad03ae026839f017a3a144e48aa10106133c2a68c130f0e09340e08c790792183c2eb40bd817a00d602680350a9a304c0758cbd1c6e3ecc01a8e511c8e0f2435781fc81d7074c02640e7923e245c2868884809b00040268ad681bf13d41d283950b0e380467d404d81be304c20a804d04aa2db46fb84b70c22039c7e38cf6809b020c05080eb01ce0f6406f80030002020c280804d0a9a287c56687c10e2a1c645bd86c70ee603cc1298b691a56313c40e404d849e063c2a68e37009a24fa06fc0df02f2043409c854d000600044f28adf15ba2b3402284c31b4a081c27a83a50eae161c29a81bf0d2a129a09cc8c5027104360bc8c1301be1534000810d13ca0774566410d849a31e460f810d118a1a320bcc0bd01bf026c06f415799022c5a06fc0df01d700046fe8adc81cf000c0008ad881bf020c000800315b20f6450f8adf0f8212ec38c86c701be03ac566879101ce2072075c02d1c423d7206fcf470f1603ca044c4d71a19021630a85970ab5000e004800100062b8203cc14d006e021404d87b4800730ac3258002804f12bc385400380f20174001814d01b600040138adc80f3009c0018001029a026c06d89e8804f000c0008083004e348c1a3804515ae2b6c56f82730489009e001800101362792001c00900022b8405e8c210005003621283ba800737f40018a151f3e0e9c7368999010605ec0008add15b6067c60a85e9108d000e6fe8c2b00022b5c50a808302f6000456f8add15b612ec60a8c13084200c41d38f630436210c5ad81c10fc90006004800d000201e4001808902f2009c06f8ab301d612340c98571079d03ae0048b2a81bf15c41db4027800201e40448179001a000c0138101073e1662013c00903c6055c06f80eb1a76278450386d50e72009a0bcc64b00050226001800d00f20be2001c079000205e404482ab001207cc5018b4b01ea12340014179813605e20f9c0091566310c5954179800201e400480891642002478b8178811300346bf808882f3002450d8c43149d02260bc800d00f2020c044809b001207346a1814d074a2a840f9895d00b50226006800100f205e404483b90106350c0a680c104aa3a2c2b641cd80122c820bcc089082a000403c808302f6002412c80bd076210dc23e817903c607341968abf169e2d2c10e8fd707fa08d2196c0091c0e367435e8b53066e2b120bcc3b1086a05e212cc083014201e40fcc0310ba107ce0048fbd17a607e44e9890282f300240ab8179108a1f1c425866f0cd219dc42388491c0a20fa0e6c00903c607cc5274179839a296203cc32d078a0e7c006807916da096203cc00d065a0f1403c80010106096412e8179074a36142a083bb1f3e0974197817f1fa10cbe1e285411c6e194c2c3832f0d410ce62368cc2865f0a5c1c8803d17c62322196c079001a126424985410002020c12c825d1b0a3eac0bc858709ea2db44cc817f064b057c0cf4079801a000412c807904b7334407cc5411c6e188c25383bb1c920f8c21886251fa101e6006854104b20eec12e80370002) (ReplayFast.packedGroup 6 0x129443a80591f1900d60118cd1006a008c009800100b3129424d84a10a820eec6ff839f037206cc30f85411c6e13e468c84db0ad205fc1958e911b1a327c1e58754806b008c66880130002129424d84a108fa008c2a0856b09963e346fb8e37077610541cf81b9036606ac04f8e4903b20f4c08d80590cbe1824153803480b337dc1208db502be08ac58b8e2d05e61f8c5aa882114ad008e000809d00b2004c2a08001077601f42e28dff01120f140118f9f026a0b0402f807f028a345c5e680d08047004c00080590a820eec03e8dff01120f1404f85c51c6e04a44cc82cb0bee139c34886370c6a0a746da8b23021a24fc1608d8f04c213e45b480d110c23a4408e802301fe03dc386811681ef223c51c86c913a902262e284a109361294732869905820224068407d8a820eec6fb856b0b8e01f416080f7078a149c417813509ce034412781331d1503de2a0849b094a21d428e861e80fb15041dd84a1083e0c041b0812900fa395202cc01300b202f62a080df07750226099814518710166009800100b2126c1e285411c6e0eec6f8808902f203dc19c816b017902262a0895109360f146f883bb0ad602240d78ee701ef0a0c66185ea8113150424d8df71be215ac0c083bb1c6e0224632849b0a8203dc08880d118120c6a07bc5411c6e03dc07e81570cb2205c05ec81502021dc2044c03d1f42232202cc01301122da40b9805902c20f140008541077603e430f838f02f217ac0d7801300b205cc0448b691bfe15041dd8d8f0002058407c83c50c3e0e3c27e8e370bd6069c0c1864702d2169c05e81128307004c0448212822f220457e40f98a820eec317824f058203e409981af0306088207cc62f0c6e37fc2a083bb1b1e38dc08b86550d26044407b80fd17aa3c6c07c822103b616ec75740f9885a0a1c07c41119c3e17aa07cc1a70ee216e407c408982e601640098001013e04442b485411c6e0eec6ff861f1b1e05fc14b8145007a0a447a08089193e0352088c059002605cc0b08001078a027c08686930caa189431b85cd0ad2150471b83bb031e3a2c14b81330b12099c70d8d290ee204440dd418f8a820eec2e68569013e38dc01e84cd035a3d0404485bd0ee2327c0c1c3cb0bd505ce02c80130c5218ec31a85411c6e0eec210861f09f204042de40598026058400085411bee15ac02c8173026615041dd824f1d1505ce02c85410ad60eec0b985411bee15ac02c83bb078a060430f838f0bd603dc07e81a7120e3a2c7b6815683031a941b28367036206d46af80d1077605ce2e982c080b315042b583c5028e0d8478f83e9062a187c02c828c82c3004c2a08001094212940b08133028a05cc338856a82e700040b08133002612840b98e8b16e505ce009800102c204cc0a288fc82c3004c00084a5094215040b08b690ad606dc0d5817301a20eec0bcc5cf058105ce193829904ee05a65dd8ae71825058625284a1036e058463280d11766175427c84e882c300f426e82810522077c24e8df682af150471b8db50b0e13e427485a704d504d61e289990ca608c4591862f09f208ec2fb41298a82148c2938b231772176c2b5411b945e004a08bcff9094a2c8c351838f036a17aa086c5411c6e08c459186370ad20a5c01e8f41127d03fe3a98a3680bf332c02f40f99d2209f4089407f8d22017e2918b2280b337dc2a0856b03c238dc1dd89090c3e0e445f14013800202740094017883204a477c40138002005c2a5801280771694794401380262cc400b8059002e00ec0098a3d0c9600940228b2900be150c558405f8c962ca402f80250082215c1e9807f021500ee0098001013e27e2013c5e90b2e12144994013802e016400b803b004e000404f89f5165e004c1cf8b011ff21b3c075cfed033d01be2378e2c804f03ac23f8417002e01bc61d839f154200ec080819f01f20114012854311be03cc7f68aaf05ce00fc72483e307d600d41c48027030503e6037819f000204040758017013e00ec72483d313621cac39a8f610d8e27746f780ff13d503ae00b806f18760e7c000819f06023fb4593406f802e0b0c000403b802e00ec02cc4f5073100ee01d801700020e7c7fc809f086628ec0cf89250bd20164111888f110a37b444140598d9e325c48f84e10b4100ee00b800100760eac1808a368077005c000839f0c963fe461d8a511fda293200bc017163e016401d873b000100ee07c803b002e000c0008059093603ac037810d0d862dec000819f02de2f6a086c76702d20432075c0f9002e00ec001805913e200043198045021a1b0435a8bef040e03ac7808fdc81d70004319810d0d862dec35f8aa901d606f2086c0251f522aa207cc017163230ac02c406f94022814245806e80b300ec00b800100b203e43ab85cb002a13d41d281b70366260207ccb1d163e000c4f88001008a0094009810116362c642a18afd082e11fc5548759026604d2037c6150bd2060202cc017163e000425087570076005c0378fef0002027c25089f1134a2c6c58e819f0026016424285e915fa09043fd893280b300044f88b1b163a01145fe80130d7a2bf444d81651a062aa201dca35002f016401d8017000203e45ce8ab111e220dc59440f980021aa461580f90e062bfa07cc001093603e438c8b81196604163ab8b26817b0ba43b840598076005c02e8059020a)) (q (ReplayFast.packedGroup 6 0x10f2115c09f01bd07ce016802513e1077e04e81b48377026447881ec8327234411f418b8b8a190a0b9c47f1c2d03be2a38d1316e60b9414480ee827f09b42a68c1705762faa09bc26d1d7a1d8a08dcb7302360e7c4e580df0772346457a84cb09a62e1471584ff0b5e1d84156818b02f9046e2a08b711c6e046c1cf87a5078a0f2c09b84310c12305a09bc39f0f4a0f2c2118e5d1e162a7208dc057026e018408d8f0b0f4904de2a08e37026e0e345f1827916e104de5b8801904da389454f411b80c20e145f140df8132078a040c09913c9016e16e82410ca23c3436083b9171e3b4c2b540378142004e01b85410776016c6f8801280b7020402d834702e5020602d808102fd004e7788012810310cc01b8ef10a820eec009c25d0025016e01b805b0456020422c897504ba077c2a083bb1c6e0d1c49f8b6d01be3a2a040c18512ea116412d405b80b609540404037806e06ba02dc05b08fe02744ba809b037600a412e81931ad2105c70b405b8236016c04d81e2823709744ba81f280b7105c6d44037868e07b402d81d3006e073404e81b903c215d412e80ad01db067c1b68dc10b2a123c63185fc8103376c0f64037806e016e12a8575013a07840808e0f00b500de07681810a8e09540e984bf16e600dc20a8081023a15bc308844919ee07b2076c57503c2040407640b9886601cc08d4039807208ac05c853b026e0604246814b01e633941cf8bb0826f00e411580b9029610cc079812f03fa04da01cc13f0136078c01c822b0172060477181d8827f026c0f18039045602e40e6813f030203cc11ac12f091a21ba01cc14b039a08ac05c853b1ca603cc0e9861d0b2200e40bf887f0e661d2c2ad84b7139100e672981e1020215d46c28038845702740dc40b983da02e461a81cc817301cc1158501129602e40f6422b846a01cc11581ed1c7e060211ac1ed06e614ec5bc870f046a067c24f8ed90a16184477a81d91d4630f40bf42358a3608c60a580f2845706d408d81b0844300a42468042843b10e439682be843737fc22542199bda39546b742178bd22392021ccb307b203d438c8b8d0d760fbc7448043072d08560dc8ce902fd084e7a38a5503b1040e0818ea680d702cc035420188d20e5a000c0011ebd07f60008ece83e700042c141638002058a0f7c001150107b60008a7a83c700044ed41e1800225c20efc00112e507760008a5e83b3000452d41d7800229820e9c00114fd07360008a6e8393000453941bf800225b20dec00114e106ee00089d88373000453241b7800229a20dac001141906c60008a92835f000454141ad80022a220d3c001150d064e0008a66831f0004535418380022a3a0c0c00114f105fe0008a7c82f70004545417380022a420b5c001152905a60008a9682cf00045464165800229b20b0c00114e9055e0008a62811737543618c1d011504d62b582fb0add02ae09480970156000404f8a6502ae04d453f41578b2a1f9a09ac001030a407453e8971020215d409a809b078a10d4506819f0f8e164c3278a81129e115432080f306da37040958810826b00044b88101078a10d4220819f0776164c2e18a808157407405541338c722fc2055c00114fa02ac0cf849f013e241453240ab800229f43278665077a15d4242809b1ec6027c6978a0d07de089c53c8373015600045328a7d02f6296c08f81591d861f7c429853905c104a600089f3012e29ea08dc0b91295045e2d8854f0a31044e1c58d96822310a480340ff97260442056c54717462274127890718e615b431b8625190a00f405680fe81f314ec07c411189763c7203fc39f007e01fc496410d9b2a03f207fcba3038231cc010820104e103f620b8e7281f3164c2be40f785ca0d12074c48702b2381c35e86c30e3630747188d770bf1039e09886fc818310646ce40a780da0dcc5ae8cb28117123462d4089a01a0b4a042c291007e0b943e18ec10496136427084cf1e8219cc2de87771f01020e60980410a9a1e1c63c860f073e2a8442b83c9068901fe1f1838680fb091c4f540618a8238dc0c540138a9a387412a8e371b46004a02fcc87076a021202cc615091e31ba026c12d09e1011607485be806b173468a4023947a2e0451d401396d205fc6fb4003896e013458540018046000c2b8803f002600041cf8e491a0a0e241f184cb1c56039c1fb40098ae200fc1cf8e4907120f8c6c68ef10e41000e00980091642020c004801300460114001870d026204742198059011603ca001c0030026002402280351642004c0048b2b000212843ab801300122c1c4398b38808b004c0008009013a28fa01ac0230026020c0604023808a004c0048b3d000200d424d802318b2017a01ac02300be00d40018e530002221c3258e4907a6004c0048b33160e067c595886316fa26c202fc02300be152c00040038006004c00489fa80bf004c39040238046011604e8000804700d4009800900462c840048013167a002400980010d5204044e2805916562c1c0538db70e7a3d1a011c0350006008c0048013167a00041808001028e0024009802d09420e944fd804500be107c24b8f0f07a61acc71d876900c203c41038f2f03ad017e00980091666004c0008009138a2ce40eb8b8102ca1c3c0b38ab280b33b3459540358026085a011c1cd0027000404e8013006a008c0008cd10a82) (ReplayFast.packedGroup 6 0x338a035c247004a36bc6f7404f809e07fc51881a90356027c03580c1031e013438640c1835206ac0358f5503d9028e039816503ae06c444980c080d7027c0d481ab005a00c402781ff146201ac27b81fb0372074c0ec8205023e028c1168827096e12fc0bf81cd192602d40f541ab813606d20d4c06b1c8e06020bdc5c50bed01ae1d3806a82d3027c0dc406b83f607fc027803100d502060db81bb02f501c62ca825a80670204019807102fd045630d84c10ac103a67ce835a814f04b40454033835e0ef420b8459000214ec04081b5000a009408080a708fe039c07980e91ca607341238e49006604261e9883903b103a60e98f330fd60732056c3d302e500060028081036a00940f781a9000202b40c080e9024e04240ec40a7814e0602056c081036a07bc0d481e703a611641cf8aa11a0a334421d8f0b175202840d984a50356088c61d890f0fc6136c2658127022a0762000c1e70352001404081b5000202b40b38025035a04c407440ad810206d40f38001035a06a40f7843b160624641228168800303cc0028081036a02b40d48025026207a4000807b0d822e3c1248e870301092607481c883d302040f48245873e3fe405040ad83d207bc0f080ac83d3067c0d48081036a06bc002859503d209140de820d0492069c74384bf103109260d481af03ce193c22c85e9073e30ec3e38920848b120420b802511bd07a60f381a903de02040da800503d200942a3824f038235240c080f31d621cbc66e88fa83cf07bc2b881e6840311f41e241e7800a06bc04081b503de06a41de8417004a11fc0c08cb3014e2b8c38c85390c221b1c4e141e39baa06e20d4c17f01bf01c4040c013035e00e40f7407d80e63d9a038c1bb014100160f1820113aa0014094808104ce01c403e80df13e207cc122807b0d862dec0d48e6113d906a613380df05de27c2038c0710f8612dc04080df045a27c2057c0af028a0212040c005010204a20b9c3ab1c7103a620b817280e301c406f89f080e308044ea800501d227cc0368071005a06a40f3808100f5079e1b982450d7a3ba44fa41a9805a01c400289f3048a043c5048b1302620962074c10f040227ec1368c131f0a306a002c099000901c60878f4713f100160d480e901be08044f2800513aa127c0f989fb021e27e4079819f0a76164c1244005835203a406f824513ea00140388fd913b901c64f2841d00e227c41b9810f040227544fc80f313f607cc08f853b077a34840f341a981d2043c100826d142a1d8a078cc8306323472074c0990402275474a80f1048a27d406f89f113ca277408f8267078603a46a783bd13ee233c4fd40f19d2a27944ee800504d6053c06f89f108ae3774228863f04e62bd40d48be90ede03c40cf848906b909ce12289f484d7127c2ee4255884206a46458c7a81bf3924002c0df07a6091408789f513f227ec29d83bd04aa04a40f1820113aa020410089d500da09144fa8d8b000a042a12ac3d3021e27e406f89fb0a7609144fa83e713e20dcc10089d50202254c3e0870f1d4627746f0800c81bf0f4c13580df04aa0f9c4f2827704e509e615282b5043e3d0a12ac26b04ee0f4c12a4273848a09ca13bc10f13f209041238c0b03c509ce4fa850713e50916122826b84022752122c1bb13ca099c12281e31e8e23344ee81010cb627cc20c824713d608040578e7713e1091613583a5048909c60968cd884d720ec0dd8201014206ec4f2901d04d604a462286c50e96067c1338f2b13f509ae467824584ce06ec4f2826b025a311436286c30e962dec122849913ee067c30a85970abe321a122c273107609cc0dd89e504d631143618b7b048a099c4fb870713e206ec4f2848d1b9200fc466827084e706ec4f2826b1eaa0e7c4f8426b84d627ca138c9dd1b9e0e1a122c1bb048909ae2498267078a0e7c4f8870713ed099e08789f884bb0f44775425b892217a443b4081825a020207ec3bd01f9096674b807a84ab38ec4f8424d893e18d402d42458402028211fc3a51f4613cc3d2809907760f2c1fb823d0a3a230c62a8804847b2aec67f41cb8a8e254208dc2531a01043e0f180810a8e0eec08089530402275408d89f1047e27cc0068421047a043c120824f13d63aac4fb81cb1e4a0b12087c1e30402275408d89f10a8e08fc4f9800d00ae08f41dd8423084204044a9899513ee08b425b84bf021e27aa11fc20113aa046c4f885470776105473b411b83c6046c0c28547077610540808953040227546bf8ef116ce27cc40e8d9d00fe27c2100c09503c5058e60b826d1466094c73584711906007454f40478a0237543618b7b0d821ad40128057025a11644d1899f091a022c3308c7d18c2055419a8049008e083c3b086e707861b6410081630b022e1467a4201873a0fbc6ea86c10e3a1ad424680f518c2104472d8515126107f656b870d143d077e1068acc83070f0c10041518376077c0c1815103fa06da0c1c1bb006d05460ef8013086606ec1d38f6310760fc41fa81fd030612342a38b7302a22404231836d034e054c40681dc83fb3d8c1f8850111b616bc1d38aa1053639ba0efc013036a06ec7aa81b8837702642a5818103be004c0da81bb106e2e740ec41df8a9606ec219809903de06045ce81d903fa077c11dc419024e1e440e6802d0eea0df470a8f470e2a122c5bd819f1582)))) (q (q (ReplayFast.packedGroup 6 0x2b6403ece4b02150106000809900222614080802501ce12dc08a8adb073e01ac02084cf112a0e1c56c83d3082e11fc3ac810d01e63c1c40e406b959a01f40354115873e000404c801115ba039c41d8b8301d50046000802501ce12dc1d58e5309a62b3456f806b041600444678ae08023039c2698adf1ca62b346f786c50dd61d2c35e8247075625fc4c1806d096e14ec2ae85610b26067c3068e6d15b62b64774861d022a184c008837706ea16740e886ad1c51043656c810b15b5042664580008207062459b40fb946e03cc0978a1e81ef0adc158817c81cf0e7c68c40df8142067a06dcc830001035e000809115c9032e24881a28183009408f80c0817b1e8c2818831105102c605880008177347c00040b9854635b2055c6630c0e3b42051c6670146248c337891e814719a433d8920814319fc34480a10d0a19f447940a18d1223d43458948813f0094081409d85ea1fda04dc001193a2cfa04bc2f106120c3417f88c0810b12442428aee81070ef40868c248103137c269822280fb077c56e407b8002304c62c8465182d015e0fe8ad8809f03d400240459d1e0002013c027005e00c679b80310202196a01cc057000100de0658044806306ec0184033838200f47568032806b2d7c5cc8d6e806736ac791403195c2287c56f8ccd15b900be04a8000804f009c6158adb005b026400040278002009c04c8aee804f06ec56c4013812e0006000802d03a5000601380bd005e000404f8032800300bc0168027002600043ab80390142236c2798027074a20ec7b18f0b00622a842a38b7307962d6c290823c8003009c2a981b10002236c01b804f006a059a01cc02f004e129c0a080de806f009c00981b50d56028a01accf11cdd00be016802f09421d5c0e9402f804e004c0e98757074a124c65180a0805b00bc016864b030100be01380350a82004c0da802d0a0200bc0dd84a1028e016c12688591bda009c00981b5049a15040068039006e076201cc19f090a05fa01bc027002606d4126819f004e004c0da85e91d8a208a017c037013e00d4013802d0a82140400981b5074e39b44cc885906da06e40cf8dc1042d00b601781af007206040f68027002606d41ec87c10e321b1c03e808100f60f640138013036a00b42a081bb1c9a020c3088ae308fe05fa041c0270a82004c09a81b4810305a4002407d804e004c0da83d90f821c545bd848d025a09c421f82410c2237da03dc0270026078c0da4037806e009a01cc1ed006a140401c807b073e009c01f8501002606d406b8389078a3fe411181b318761f8c0938027020201840ec407b804e00d42808037007304640ae8026806b06bc017c02f007204a402e803480f33a1c1068edc807315d428080270aa600040a881f8806b15d4019c03303d900be325802f094206ec0138013036a05fc01a824d030100d60cf85950a020b7a017c02700263f6c01385750a022f140024027805e07b43258027006a01ec0da809d029a026c0e981ef007206bc03c80da80f7009c017807b03a60ec46fe80aa80f701cc01a802703a60b6c0504051817602cc2284035805e07b2013c02f03da00d40b48181006a06e40f7809d036a06ec0028b810e321b1c0bf8027033e1c1c3b3824106660592013c1470942140433286f1004d00d60178181006a06d40f681ef1dfe07642128a15042628640d74035830200d40c28501005e07b40f7817f1a46026c0ec800501ea2e0438a8719183a1aec62f80650242081c10680f30386073201ac1850a0200bc01a807b036a01440f6407b83de03cc7a3812b195d014605c8079035d00d6080802f0cb607b2017c02f030207bc0288005006a06d404e81b9046a08c2017c035036a026c01a81b5013a06e401a81b50db6001407a848d006600bc0f78035036a03cc03d86b300ca083404181cc80f730640a48c06805f00bc0f74051806a06aa017c035036a02740dc805100f600d40da8039091a06040e981af07b200bc04d800501ea2e341f7862080a300d40da81d303e2014203dc035036a00e403d816b02722c0a03dc03900f6394c0b081bf0f3d01ee04e8051013600140a5807b0272055a03dc0510272072411a81bc80a3026c0194035806a060403e803503de01ec0288005010a0c3a028c09f036e01440ab407b80fa00d40f7808500f636dc0db407b81ce027c03e803503de021400281f300f60f6404086b1034d01ee03d81311c76069a03dc07b0d821b0c5c78b7b196632fc04040e7837600f403e803503de02140a287c30522335c760824b019a14a40738db703b9039e09387ef0fe6100c1fd83ff0f0620e407d81f2810b3d1c0b281810372335c1ec823b03b100d60f780f7000a009437481bb02fe105c23f80e701e6051401a808502c900d601f885701ee00143748025037605fc23f841701ce03cc084803f07a620e40ec8035073e0e2201ac1d308660e0c7fc819f187600d4175410983c2040401f8e5302e63e646c48165021103de0b4807d81ee3d540968185020207bc0f08181039a05946f786c316f601f47238e6f07a60f8c7ab8187042903de24680f6830f105412b40f79eaa04b4039843303de060407b8005006602bc0128c1301e6105407340f783c204041d68e471cde0f8c25b80f70319059612381cc80c706640c38063032a065c3c640ab80ba02ac0d740c1801e) (q (ReplayFast.packedGroup 6 0xe01c85cb00ba000c00040838d3e0c92001c0030105022e5858083996e2c1202cc00115c22cf458384c300b102060cf808301fa185449287391efa2b7a03ac0fb01e604c40958ad880e712b4271406780021aa457f822d185e128c40e40258a8e2b52007c00106f22b6402b811d00ce0132005c24d000300240008b1900162c6c009802f000a28d4012802d15ae003c6928072801f00b456b802f146a004c002802500162c6c007807398fe2aa2007cb1f005a2b5c0008b19005e28d40098005004a002c58d8c0502aa121c07a859b1d2a03ca005c03900022c646f8841f001604644bd810714860454088865d00022c6420f89a50202003c6878d6e801f000458c841f134a0404775400b83762b5c0008b190026001407a841f00722694080815501222aa40178a35004a047c03a86c3183a06740cd849106a6067c09980f31b0a3c8c176800b089a0972005c41f1be2124c6b780c901c202dc063822f00410006039802f005a004c51a8ad7000a375436286c30e962dec000800b0a76022c58e87eb0d1e2bf4079808116363a9c00783d31d262aa2040c00b002600140458b1d005e28d40168ad71baa1b143a580010d1e1b0c60e86c10d6a009409689a3133e32840538c6101020cd463e820f0cca03a2045c001001614ec0178a35005a2b5c00980051baa1b0c5bd80730e360e9409c808b1636120c43f83bd001e03cc0b58aa9175204ec06b408b874a20ec040c02d15ae00bc51a812d002600146ea86c3183a32840008b7b033e37040b78f511551011e1d28112801700e4590802f146a00b456b8013000a029c0aa814c800300bc51a802d15ae004c00280a702aa00e4000814d164100060168ad7005e28d40968013000a37543618c1d1942029c19a848d163e2dec36086b5004a01b4039871b086626944d1899f0202011c58d8417077a3a9c0ad83db07aa000458e8c6118fa0824107800b0dfe35f420d853d0b3900061d287570272129c1f7845d0c9a151c0004047805a2b5c0178a35002600140968dd50d8630746508b1f134a04047788047074a20ec0a381391b8213cc1f882530b7a2efc31e8572808f15d40168ad7005e28d40098005014e055408c8b1f1baa1b0435a8b1d008e318441d88dd028e03b41068b85137e2bf2039c02f146a1af40168ad71baa00aa01fc185103a28dc0918a108057004c0024009820200fc01580e7026a0e7c0178a3b001201cc513883b170603ac51e400980561c84073839f028e00ac5c281190012061400984ab09fe403401f802f0272001423480f50f72192c03fc48d146d013e009804e80e70e7c09c803900563924390885d029900fe01f802b0012004c00280e7020239241e9838307c60f9c01c81351b7e01fc03986e51982027c14d8cea80ff39241f3802b01162c9a039c013001239241f380e709be01cc360871d070604e41f780391b7e0f4c080800500fe2a146a68b2480ff004c0048e4907ce039c26f80730d821c741c1813907de0f4c00280f5091a103201fc009002600140128bc70026039c05780810c9600fc0808009000a26b407a839f10ae01fc09c879507c63bc45ad40af8c9600240098005004a02bc0bb86b31932374c57f8def165102be3258009002600144a38073800a00940398dd3165202bc3b3408b805600fc080800900260014073812d0116055401c839f028e215c6df809307a6174c2c08b85013e359c597416382c6304a0bbc009002631840024001847e00020bac255000104fe09f800082c7058c00040f181e2000209bc1370001011e023800082e709440004171943a00020b6ceb9000105ae563800082d33474000416784de00020b2c34b00010586765800082bb3af40004157860600020a8c58f0001053654f8000820f041c000414b838a00020a4cb3f0001051e7d18000828b3dec00041419aea000209cc7a5000104d657a8000825f05b400041299536000208cc761000104565fb80008227233c000410d96b20002033c0670001042e60b800081831d04000409381260002047c08f0001015602a800080a7014c00040ad84ca000204cc26d0001025613480008097012c000409182e20002046c177000101f60ba800080f70234000404181220002015c00102020eac72980130082067c13c802b1bfe05cc1e983e300f6316423e860d1cda00bc07384d5098e0024002875b1f46147462386570776182434f835300fa2cac51b8b25155614ec060407d8cc228e410e8a1080f701040cf860d075639b401780e709a600240098005147a2ca45988025025a01f2020c00101ce134c1d5804100f6233c59e407b9c7e1994004818518b2129c72980e7096e002401780411c7e01ec02ccb07147e2cac123812d00b1010601780e709a6394c1d584b700822f74030ca3716521d3457f40418cca039c0048013000a12dc2478041004a374c362874b1e4202b400080e709a600240098005004a374c3618b7b025a10cc04f843f1b9a2cc465688cd156101060008009005e039c26984b7147a3c843a48b7b1eee28440b983d3022626c408e8067147100260008099001100462cb8a3a8013000400980050012025450f40098002039c25b810101322614008804100122b7c295806a8013261408080088083000404c898502020094073804115be2dc426584db144e01846358adb103a) (ReplayFast.packedGroup 6 0x35fc018849317f200ac01a82d9019a3cf401c80d70212024c021825f045e107c2498bf91be237846b78631188e00f47a540d7800e259a066cd851be2153424981730cba3cdc06640318166107c2498bf91be200ac01a829d053e35fc2a68d851bc235bc064865d006219142e280cd074a1fe2066c2f7000e295a064cdf1083e124c5fc829d1bc235bc31883f1165902fe03e80e31bc901ce0598df10a9a06ec059802b0926107c23a883305ae00e4028827f17f237c401a8d7f03823c8c1178037017e35bc1e88c470c6200c445988b5080a22c2018cd7f001237040188a34806b00ac0dd8c55016e02cc039810101ae032401a82cd06d206941a1897a819306ec1b68495083e032416382290199035e0dd836d05a21a5c066c1a5181d00d60dd80b31be20db465d896f037602cc62a80b71be20db4066803d189612b479e8034819b06ec1b68495197600dc12f8de107d901ce6f8800903760db424a841f1d06324c5a083e90d261a6c80e8c0f08e60d041d2838f06d201cc16682c70f26103c01b825f0a12143c3f840b7859e20ca059c1bb008a287a053cda90055026e12581c1125d017602e8224812f017410f404b80ba088a002c04b000900d600480348113184404b406980d2022203cccdb182501c60e3811680df111c0bc40138026043a035c09918e9017e01c839c80af030c407810c809b036c1888168808b004c002802f000e28ec51b83a5091a0042021c0410dee0502011c00f000e00bc00080231eaa28ea011c3a50402004600780010052010a007c02d005e00041bc8a1f001e03cc00884330262015a008c02d000e2b7456c8f37005a2b64016800715ba0e94736819f0072172c5708adb0c9e051c279813502023d3c2c982c515bd003e016800715ba04d4008800f10262b62007c02d005e287c2198023001e2b6a011c02d000e2b7400881350202079420b802d0072001c56e85cb15c20ef41d28011078a11f40178a1f000200a454c804d1f8a213c29c8358802300b40038add074a051c27780390b962b84000802f143e01b41bc80111532008c219812700ad008e54c8adf0a7600041b98ad91cda067c2c9802315b610741de864f0df5008e0008459004d0046016800715ba0e9409c800b85c604ec0378a54800f00b401780010a02001c0058011004601d440e804515be12ec66b806a808b00b40058007004620740178075023a383402088a280470044000800b000e00b409a810100462a6409280f3008a2b7c6fc8acd03be12fc19881ce808b001c0058011005a008c54c812501e6047400085010072040425d870700d60904148803d1e4605740e080cd125e0e72011c01100160004280802d1a4a2b7c25d8707094601aa008c023000e002c09580f3000201e408f80f50a0204d401c804507a609ac0cf85e901ae165c00881431a4a2c12008caa500222ac2022c023000e002c09580f3000201e408f80f5023a04d40808e3b0f82090438a87190e3e1aec7468c61033e081c24f8bd104d62a94793899c8047001c005812b01e6000403c812d005e00fc66b8afe8017001c000802d005e04d401c80290202287c07a800b007e01d451b82e71ea212341ec8cb3044228e45c687150786105c1f7871f15c60e7474684130c22067c2f38c89166a1a7435288150b0a0d8c04d400b805a00bc50f80f5000e0004280805d00161b7c37087110d6a008c032888f002300bc09a81011a4a37e405380f2801700b40178a1f001628e424380f50a0204d40808045033e17a406b80110b2a28f451f89991826150467e81650c3e284432f84f902b2341c62681a0808b127c016802f143e002c51c848701ea001c08e8135020201145e885dd0c7228444ce845302b20ee40d08353005a00bc50f80f5000e0474000850100720de446181c7147a02cc25d87cb00c61a841b880410325011608e802f026a04040798c95014d002e016802f143e001c08e8929001618e40798045014d002e003811d1926107c016802f143e140409a8101033e08640388b15147d001e0008501005e02dc003800b147a008c38a8c1d00be28dc0708a3901ce08640cf84910bd2004443b40e7805e001c02f8a37016e00040058a3d0a02008c38a8c1d01c228e420f805d01ea1c6435d8065111e081c38b874b093e039c51f8e6d0b1a010460640e7807a03fc5bf86110482032461440e1805e317c73e8c5c80bf02dc07a8001005e001c280800b00461c6435d8065041e3a2438a8b7b183a1c5c3a58a3d0976257c4b1848d10de017c65084ed0339002e00380b7000200bc014800b146e0e846d3400b800e02dc07a8501005a00bc09a81010016067c2f480d70b2a28fc4cc8c130a823e7c30f816509f2197c68380bd01060c7c6fb400b8c6a241c24f8635000e02dc07a80010a0200bc014805d145a223c25f80650d661adc3888c1d07020f4c412882d1472317c5084007816e03d4000850100f23d546a78e07045a1b0435a8c610a26371406b800715fe002c0814007800202dc1168e070d821ad46308e89000e081c25b85f907a6353c7aa8135005204040708b29007a04bc5588c4b104e0a5459883d1188e37c2070c001045a12dc77b40d7833e124443b8b8704f502de016802f026a00041bc8101143e015c6a78e6715be03bc56640af8962182a053c1210256284204fc12d1651))) (q (q (ReplayFast.packedGroup 6 0x14c015803500be013c332802d007a00ac2a680991a9603040a6815103b6007416b8239062e018c007405f8cca00b4029803d002500d614f80951f4a024c00d8015006900f60b9803c80b70704125810c8027016c0094053801a0f0c0168665094e05cc01e808500be014c3418677124502261fa8138810b013c2a68faa80ff0034015800f008e123c593407182ce11c4049405f80260f0c029891b0cda247201ac2af1a2e00d4069405b8cea0272029c3c318c6239c33488e8809f197c088865c807b0b441b74037801a26e2019c48b001a0212010c2a505620dba009c013013a1a1433c894c8027027447b866b11e90036006814f0056004c000807d001a0474016836d002f3704079802f033e001c07a80cb0dbe32647038017147628e402383a50f8e27bc51f40138056000403e800d023a004c0178021000e00e479e8a3b1c0e08b436086c3096e022435a8c1d027a00f40328aaf040e317c6258b2f016a07540194021809e01f2006c1011e460034016805307c20fa401b8039007a07044b08021012603dc0724037806e003401e81011e460704047805a80a700dc006803d02023c8c0e0802d0056014c02dc021175204e201bc02f005a0f0c006803d02023c8c03f81c1006e00040098039026a0e944b0802100b604dc05280a91752017c0578cf1013613fc1dd8f470b4616c40388e3b02e20f4c5f6817508ae02544e386450f8a02c203fc00d038200dc000802f020200b40098039026a3c8c01e89610042016c0548ba90272017c1e183a5015e04dc1dd8cf1013613fc3848abd02e217e45f683d3012a36c403f80b0801b00341d28037000200ac0098007014d01a62798146801b0f14249800d00d2022c09c4069805a0034034849f006e00040048013170e0dc4055400d893e00dc00080090056004c006837100961bc4055c90f014f2c0c3548b3680b70acc15a82a1055a02b405d400d893e0404009813500b600342a88de11eb60344322828f1c4d0036009802f04be124c09c8ba9077600342208f490e11016e09a810100b6378422083ba80b7051c27984f7001200ac009876f05160a4c04b84eb1e7d00de015802f001e03d406d805b093e0f0c0538037147204e40238227147e022c3df864f1481022e004802d0056004c0348b5b0086098a01bc0a700b6127c06d8101038200f409f87c7006e04d426440378786127c016802b005e003c07a808b006e370406e88e311d220cc520866f05ae2392053c05b0786127c06d802f00020024053803d027e05b202dc05b0789029e0158013057a219c1b8804b10f9016e017802b074a016a045c02d093e0f0c1b68dc10f65014e00d801500a63e1c41980ce8113022c000408386a2052202dc0071475004e73d8d7f00b6004c04480a7010602ac72a85f30b8e3a92055c08300fa0614044836d00b6037a041c0a700fa0224009805b078637040c2836d005602ac41982af010502ae01580f50f65029e03e80890026016c14f80838cbe06141b68e9b1706020a044c07d030a016c24f80890d3a2cd46ef80ab06d233f405c81608113016c009800901123a6c2e38b7309d2108425585f7054602461fb805e8113127c282810115f624241dd80910a8a0222048c505121209d4227407f81ba1bba009c05b1d36004c2ef84c500fd022614f82d119f1016e02d863b0c6a00b41e2836d011202440138039069a024c5eb8f9f1865024602d8635078a04042ef8ded0a460242044c635033d004e009802d078a39b480e836d0a8e040425a87c71cba0c92009c0890202004c24f86350a0a024604882c480270f0c009405b88862dca009c02d06da04040048089005e024400980a1058a274402d896a80270224080809100260a941624091898a34f2009c02d002604042a38df11a0e0eec15b85ad088e20cc3b640898bc613cc03fc101058901f6007802a80e70a74153836e80bb37fc0c540518832048c053404381c600d616b8832806314940fd82d500b9009e1e182f6802f005c0a28017004e08cc5b34027802e024408c40178056009c018804503b600240dd8a0f144a288454c8a231a6a106400b8e170c221864634847d145628a4778833d0d4100c600481bb004e054c5078031006a1e1407a8a251532288c69a841907b2385c3ff8401081620042e48806806b009c00481bb02a6283c01880370ffa010c419807d0fb2014401a81910932200a028c153141e28945108a9914460f6400b87ff018a0222021c0090376054c50782c90fea010c5128a211532288c1828016808706ec01a849900fe200a01bcc55016d00d61b68dc10ff9009e20f84931be22fe401381011bc1009e6f88547006200ac01380f51ade37fc0218df1092600d40398493083e00e40284035838208bc01b803480e735bc6ff84930f5a1ea41fc84050f561ec42e280cd01921912021c2ed03b625ea01ac1bb0f3a22ac45480bf1066101416b88ac804f37c40048433037611645118547004d00c601a83f5006100d6059841f09262fe46f88de5006a010c6b78929018e378403d8be28087107c249847301ae170201ac0b3092601cc01a85eb0086113406dc1011e45035e6f8841f092611cc3038c130c6a2c32021c4931be2107c23986070a9a1a945864031806202cc02180cd819a3e945b18d6e819b3cf40bd82751add010e059841f1be2) (ReplayFast.packedGroup 6 0x440168aec80230034004800b000a19845a44005801a0012005c00d000201f40058f550089002e006807d008a0034009802b002a00041a9807d000e0e941e2847d026a004409c80f5164a0d740058aaa800f00340038b26802b0004006807d002e00ac00a8007002612647aa8104802b003403e802b005e005c7aa837300da03d40c2800701e601d400a8b271356269c592835506ae381c2fc822d0486011c24386bd0d820f5c1ee84b9010e2cac20d86b502b61ca474480490d4d005e0068044802b0034015807d01ea00bc0c28007008a03cc03a8f5506aa0d5c70389ab134e1b0435a8e8900ca01243f4821080230e940a384f7027201a408083f10c4e0042009c003033d0046080849907ea17ba001c665000600446e0807c802300ac011800d002a000c33280130c9200b41b6802b00422c9401c8079074a00444f78b2a802b00343328003005a0db4015801508b2003c094801700010056006802b000b01140074003800a1f0c0014011802619945db8115174d001600680050006004c33285cd05ca190a002c0130c7a18ac3328005005a04d40184005804200aa001c011000a0074006802f0056004c308800700fe000c0238b03166e2c9c51d824718dd004600480050026304c03780050032004400985690c7a150418c83270cca00b46678101002a006c6da82030082003408e802f005a004c3328e2d01a20b4c5e680270a6e243c449401b98260474009866500e22f042c283071e363eb200ac11d0036005406a4019801a004c0088327023a0404002866500760144078810b003e00640124011801a040400280130cca007401d805100d6042c18588c7002100760b180048023047478d80f0800b00ac0098665005a04d4002862b0c7a00c40104005801a00b400e80110026199401d8051000a00cc2d085c5004e030c40784ff012100ce0068665000a0144009803b003a3cc409c4005874a00340028011003a00dc33280090026036401a85a10b8a00b401c803d00660a1201ec02d007900de0068665002600ec15183f7027100d600680130cca0f0c01b401d801a00140098665001200d406c801d074a00de02e8536803b003401a80510cca004c01d8011026a007415084ff0012004c33281471bda00dc0138323063a251201ac011026a040400986650c5618f408d85691a1a159421385bd132a12bc25581470be2300c013403182020e94018401d802619945b18013003a0c6433281bb199e0404008800504a6012c084808300f600fa00ec00d0202002400880050026199401a801d009a0364025804f00a614c402a802711b901560dd803d8cca00f2029c1ff02e60ae2028c00d002619945d7404f991e004a026c035002618ac31e810103962dba01ac1010376004400280130cca00d4407804b16e6151c21385ab175a009c044404b802619945b186650376203c013800d0012004c3328f130b42168c7154035820206ec3328057001a012c01a80130cca0134652818a809b003402586650012004c01a80d9002200140138f13001a009c01780090376004c33282f7121e086c5b383bb1066003c2048893082a33846d48fee8097003401a81010376004400986650c02062c086805702120154049803f83060bda01ac547002618f43158101037619944a885ab0b7a00e401a803d977a266c0494035802619945d681010022009c0a384fb02190086006800700462c9a008c0130cca17fc1a48fe9157200342f080130cca2edc5d382a7022a005400d85ff00220c9c19480210076009646380d4804318f42b38b6a802319940098ba7055a2edc08a85e1055e0a9c14f801d02190016009866500222edc5d38115055a0a7c04b8004802300b401282d5053a0a94015804b0042004c3328027002218ac31e8031878a00340348139122216f2008c02505aa00840068027005e00ac02c82f708fa0044006805f000100960158021012e07d40fd81f7001a0ad415480130cca00c41298319007631ec2e2802480630034009866502963bf40c58025804e051a010c665059a0084061809700550086009831306420b34115809703ea07dc11b4013805a1994012802101860db400982cd101e01cc015805b012d009601580130cca00e4012815f0062059c32f803f014100c63e38115009d0096018852d028d004e016800d002600940af8665006a00fc253403580260284012c025006a199401c8119067e00f476a804e807f0f0c2338138807b00ac0078025000e004c029800d00020f140ab83a5155e01445934025807a1994012836c807b00d4332836d007a053400e804c807b0034009866506da00d4770802b001e046401e811d04c200040178ec10276016401f805f95fe2ca42618060807f00041b98665007e017c51c85b31601017e30a853b0c9e0ef407c84170efa3bba01fc00f15622cc40ac8080807b003401780bd1cea00fa01ac02b006a00f400980538786028a01ec66508d60d3a01ac0130cca2ef4167803501ea003a01ac0350fa21f3c33d87cc806b00d43eb86870fa900d6340867d0fa5004e332802b005a345c01e8013101e0b444cd80b71f4a3c0c04940138cca00d401e805f00a6004a02fc2bb0182380a01ec02d006a014c332803d069e004a01ec2d1177900d6029802d0cca00f401a8013011a19942388c130cca013a01ac665005a)) (q (ReplayFast.packedGroup 2 0x2c2ac8e050f790016017801100021aa4001c0030009003600680668017002c3d94011801a28da004c00d15fd000e00480230002003c01081350006003407a819f074a01a43ab883b08fa2c941ae8aab02022dcc2a38e91085a134411e40098022003400480050e1a2ca2008c00d000a027c00740098012) (ReplayFast.packedGroup 1 0x2b0046001c007802f000200a4016800300220e9409c8005001203d400684b71ea601dc36086b518c2081c29b80430f76))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25592 : (runProg 6 (evenMask 217) (s25592,get4 s25592 0) p25592).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h24 h36 h38 h44 h72 h74 h85 h88 h99 h102 h103 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s25592 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5130,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z979 91),Z6844,(R u91 Z979 91),(R u91 Z979 91)⟩,(R u44 Z2230 44),(R u121 Z3136 121)⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z5378 u36 36) u120 120),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z7115 u24 24) u88 88),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2438,Z3278⟩,⟨⟨(R Z616 u108 108),(R Z5760 u36 36),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1511,(R (R Z7507 u24 24) u88 88),Z1511,Z1511⟩,Z2647,Z3589⟩,⟨⟨Z775,(R (R Z6302 u24 24) u88 88),Z775,Z775⟩,(R Z1737 u38 38),Z2845,Z4905⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z5174 u120 120),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R Z1037 u88 88),Z6935,(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R u101 Z2307 101),Z3183⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z5431,(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨(R u91 Z1380 91),Z7303,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u104 Z2476 104),(R Z3314 u120 120)⟩,⟨⟨Z674,(R Z5787 u36 36),Z674,Z674⟩,⟨Z1541,(R (R Z7650 u24 24) u88 88),Z1541,Z1541⟩,Z2677,Z3666⟩,⟨⟨(R Z802 u8 8),(R (R Z6454 u24 24) u88 88),(R Z802 u8 8),(R Z802 u8 8)⟩,(R u99 Z1847 99),(R u121 Z2931 121),Z4959⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5261,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1095,(R (R Z6981 u24 24) u88 88),Z1095,Z1095⟩,Z2356,Z3204⟩,⟨⟨(R u74 Z499 74),Z5587,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u27 Z1401 27),Z7384,(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2559,Z3375⟩,⟨⟨Z706,Z5854,Z706,Z706⟩,⟨(R u91 Z1585 91),(R (R Z7687 u24 24) u88 88),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u101 Z2729 101),Z3763⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R Z6484 u24 24) u88 88),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u37 Z1974 37),(R u57 Z2950 57),Z5021⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z5340,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1148,Z7064,Z1148,Z1148⟩,Z2406,Z3262⟩,⟨⟨(R u91 Z546 91),(R Z5710 u36 36),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1476,(R (R Z7432 u24 24) u88 88),Z1476,Z1476⟩,Z2587,Z3471⟩,⟨⟨Z739,(R (R Z6054 u24 24) u88 88),Z739,Z739⟩,Z1642,(R Z2778 u38 38),Z3854⟩,⟨⟨Z928,Z6777,Z928,Z928⟩,(R u74 Z2150 74),(R u121 (R u91 Z3038 91) 121),Z5076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5136,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z999,Z6875,Z999,Z999⟩,(R u44 Z2239 44),(R u121 Z3143 121)⟩,⟨⟨(R Z324 u8 8),Z5383,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1344,Z7124,Z1344,Z1344⟩,Z2445,Z3282⟩,⟨⟨Z640,(R Z5772 u36 36),Z640,Z640⟩,⟨Z1516,(R (R Z7511 u24 24) u88 88),Z1516,Z1516⟩,Z2652,Z3614⟩,⟨⟨Z780,Z6336,Z780,Z780⟩,(R (R Z1761 u97 97) u102 102),(R (R Z2855 u103 103) u120 120),Z4914⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5187 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 Z1069 85),Z6943,(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u101 Z2316 101),Z3192⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5445,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1384 91),(R (R Z7333 u24 24) u88 88),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u57 Z2506 57),Z3322⟩,⟨⟨Z681,Z5799,Z681,Z681⟩,⟨Z1546,(R (R Z7675 u24 24) u88 88),Z1546,Z1546⟩,Z2688,Z3729⟩,⟨⟨(R u72 Z811 72),(R (R Z6470 u24 24) u88 88),(R u72 Z811 72),(R u72 Z811 72)⟩,(R u99 Z1854 99),(R u121 Z2935 121),Z4993⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5275 u36 36),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1115,Z6997,Z1115,Z1115⟩,Z2365,Z3208⟩,⟨⟨(R u74 Z504 74),(R Z5616 u36 36),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1423 91),Z7390,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2571,Z3382⟩,⟨⟨Z713,(R Z5869 u120 120),Z713,Z713⟩,⟨(R u91 Z1592 91),Z7756,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u101 Z2738 101),Z3814⟩,⟨⟨Z883,(R (R Z6490 u24 24) u88 88),Z883,Z883⟩,(R u121 Z2096 121),(R u121 Z2975 121),Z5033⟩⟩,⟨⟨⟨(R u72 Z184 72),Z5349,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u85 Z1188 85),Z7072,(R u85 Z1188 85),(R u85 Z1188 85)⟩,Z2415,Z3266⟩,⟨⟨(R u91 Z555 91),(R Z5716 u36 36),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u85 Z1487 85),Z7441,(R u85 Z1487 85),(R u85 Z1487 85)⟩,Z2591,Z3491⟩,⟨⟨Z754,Z6094,Z754,Z754⟩,(R Z1653 u88 88),Z2797,Z3866⟩,⟨⟨Z932,Z6789,Z932,Z932⟩,(R u74 Z2162 74),(R u44 Z3069 44),Z5083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5147,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1011 u24 24),(R (R Z6920 u24 24) u88 88),(R Z1011 u24 24),(R Z1011 u24 24)⟩,(R u44 (R Z2248 u36 36) 44),Z3158⟩,⟨⟨(R u72 Z334 72),(R Z5404 u120 120),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u74 Z1350 74),Z7158,(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u44 Z2454 44),Z3291⟩,⟨⟨Z660,(R Z5778 u36 36),Z660,Z660⟩,⟨Z1528,(R (R Z7639 u24 24) u88 88),Z1528,Z1528⟩,Z2660,Z3633⟩,⟨⟨Z787,(R (R Z6354 u24 24) u88 88),Z787,Z787⟩,(R u99 Z1801 99),Z2860,(R Z4933 u120 120)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z5191,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u85 Z1077 85),Z6956,(R u85 Z1077 85),(R u85 Z1077 85)⟩,Z2325,Z3196⟩,⟨⟨(R u74 Z488 74),Z5455,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1389 91),(R (R Z7340 u24 24) u88 88),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u121 Z2525 121),Z3351⟩,⟨⟨Z691,(R Z5843 u120 120),Z691,Z691⟩,⟨Z1551,(R (R Z7679 u24 24) u88 88),Z1551,Z1551⟩,(R Z2695 u120 120),Z3746⟩,⟨⟨(R u72 Z817 72),(R (R Z6474 u24 24) u88 88),(R u72 Z817 72),(R u72 Z817 72)⟩,(R u104 Z1863 104),(R u121 Z2939 121),Z4999⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z5295,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u85 Z1129 85),Z7026,(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R Z2377 u102 102),Z3233⟩,⟨⟨(R u74 Z508 74),(R Z5648 u120 120),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u91 Z1427 91),Z7405,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2578,Z3390⟩,⟨⟨Z717,(R (R Z5982 u24 24) u88 88),Z717,Z717⟩,⟨Z1603,Z7768,Z1603,Z1603⟩,(R u101 (R u85 Z2746 85) 101),Z3823⟩,⟨⟨Z908,Z6568,Z908,Z908⟩,(R Z2112 u97 97),(R u121 Z2979 121),Z5040⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5358,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1199 u88 88),Z7084,(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2424,Z3270⟩,⟨⟨Z565,Z5737,Z565,Z565⟩,⟨Z1501,Z7475,Z1501,Z1501⟩,Z2621,Z3564⟩,⟨⟨Z765,(R (R Z6124 u24 24) u88 88),Z765,Z765⟩,(R Z1658 u88 88),(R Z2804 u102 102),Z3875⟩,⟨⟨(R u27 Z941 27),(R (R Z6819 u24 24) u88 88),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u99 Z2207 99),(R Z3099 u108 108),Z5096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5154 u36 36),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1030,Z6928,Z1030,Z1030⟩,(R u37 Z2285 37),Z3174⟩,⟨⟨(R u104 (R u72 Z388 72) 104),Z5409,(R u104 (R u72 Z388 72) 104),(R u104 (R u72 Z388 72) 104)⟩,⟨(R u27 Z1363 27),(R (R Z7295 u24 24) u88 88),(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u104 Z2469 104),Z3302⟩,⟨⟨(R Z669 u69 69),(R (R Z5783 u36 36) u120 120),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1535,(R (R Z7646 u24 24) u88 88),Z1535,Z1535⟩,(R Z2672 u36 36),Z3641⟩,⟨⟨Z796,(R (R Z6450 u24 24) u88 88),Z796,Z796⟩,(R (R u99 (R Z1814 u97 97) 99) u103 103),(R Z2880 u40 40),Z4946⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5204 u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R (R Z6977 u24 24) u88 88),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,(R Z2351 u38 38),Z3200⟩,⟨⟨(R u74 Z495 74),Z5474,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u91 Z1393 91),Z7347,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2551,Z3357⟩,⟨⟨(R u74 Z702 74),Z5850,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u27 Z1566 27),(R (R Z7683 u24 24) u88 88),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2700,Z3752⟩,⟨⟨(R u72 Z823 72),(R (R Z6478 u24 24) u88 88),(R u72 Z823 72),(R u72 Z823 72)⟩,(R u101 Z1901 101),(R u121 Z2943 121),(R Z5014 u36 36)⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z5304,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1139,Z7036,Z1139,Z1139⟩,Z2382,Z3257⟩,⟨⟨Z512,Z5699,Z512,Z512⟩,⟨Z1447,(R (R Z7428 u24 24) u88 88),Z1447,Z1447⟩,Z2583,Z3463⟩,⟨⟨Z728,Z6008,Z728,Z728⟩,Z1622,Z2764,Z3829⟩,⟨⟨Z922,Z6733,Z922,Z922⟩,(R u44 Z2128 44),(R u57 (R u27 Z3003 27) 57),Z5061⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z5367,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z7108 u24 24) u88 88),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R Z2433 u103 103),Z3274⟩,⟨⟨(R u74 Z593 74),Z5750,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1506,Z7479,Z1506,Z1506⟩,(R u99 Z2632 99),Z3575⟩,⟨⟨Z771,(R (R Z6248 u24 24) u88 88),Z771,Z771⟩,Z1712,Z2821,Z3890⟩,⟨⟨(R u91 Z970 91),(R (R Z6826 u24 24) u88 88),(R u91 Z970 91),(R u91 Z970 91)⟩,(R u44 Z2224 44),(R Z3103 u108 108),Z5124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5131,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z980 91),Z6846,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u44 Z2233 44),(R u121 Z3137 121)⟩,⟨⟨Z300,(R Z5379 u36 36),Z300,Z300⟩,⟨Z1307,(R (R Z7116 u24 24) u88 88),Z1307,Z1307⟩,Z2439,Z3279⟩,⟨⟨Z619,(R Z5762 u36 36),Z619,Z619⟩,⟨Z1512,(R (R Z7508 u24 24) u88 88),Z1512,Z1512⟩,Z2648,Z3596⟩,⟨⟨Z776,(R (R Z6303 u24 24) u88 88),Z776,Z776⟩,Z1752,Z2847,Z4906⟩⟩,⟨⟨⟨Z35,Z5175,Z35,Z35⟩,⟨(R Z1038 u88 88),Z6936,(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u101 Z2310 101),Z3184⟩,⟨⟨Z406,Z5432,Z406,Z406⟩,⟨(R u91 Z1381 91),Z7304,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2477,(R Z3315 u120 120)⟩,⟨⟨Z675,(R Z5788 u36 36),Z675,Z675⟩,⟨Z1542,(R (R Z7651 u24 24) u88 88),Z1542,Z1542⟩,Z2681,Z3670⟩,⟨⟨(R Z803 u8 8),(R (R Z6455 u24 24) u88 88),(R Z803 u8 8),(R Z803 u8 8)⟩,(R u99 Z1848 99),(R u121 Z2932 121),Z4963⟩⟩,⟨⟨⟨Z88,(R Z5271 u36 36),Z88,Z88⟩,⟨Z1112,Z6986,Z1112,Z1112⟩,Z2358,Z3205⟩,⟨⟨(R u74 Z500 74),Z5595,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u27 Z1402 27),Z7385,(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2560,Z3376⟩,⟨⟨Z707,(R Z5857 u120 120),Z707,Z707⟩,⟨(R u91 Z1586 91),Z7695,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u101 Z2732 101),Z3799⟩,⟨⟨(R u65 Z866 65),(R (R Z6486 u24 24) u88 88),(R u65 Z866 65),(R u65 Z866 65)⟩,(R u104 (R u72 Z2055 72) 104),(R u57 Z2953 57),Z5022⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z5342 u36 36),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1167,Z7068,Z1167,Z1167⟩,Z2409,Z3263⟩,⟨⟨(R u91 Z548 91),(R (R Z5713 u36 36) u120 120),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u85 Z1481 85),(R (R Z7433 u24 24) u88 88),(R u85 Z1481 85),(R u85 Z1481 85)⟩,Z2588,Z3472⟩,⟨⟨Z750,(R (R Z6055 u24 24) u88 88),Z750,Z750⟩,Z1645,(R Z2779 u38 38),Z3860⟩,⟨⟨Z929,Z6779,Z929,Z929⟩,(R u74 Z2152 74),(R u121 (R u91 Z3040 91) 121),(R Z5078 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5138 u36 36),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1003,Z6876,Z1003,Z1003⟩,(R u44 Z2242 44),(R u121 Z3144 121)⟩,⟨⟨Z326,Z5397,Z326,Z326⟩,⟨(R u74 Z1345 74),Z7132,(R u74 Z1345 74),(R u74 Z1345 74)⟩,(R u44 Z2447 44),Z3283⟩,⟨⟨Z642,(R Z5773 u36 36),Z642,Z642⟩,⟨Z1518,(R (R Z7633 u24 24) u88 88),Z1518,Z1518⟩,Z2654,Z3615⟩,⟨⟨Z781,Z6340,Z781,Z781⟩,(R Z1762 u97 97),(R (R Z2856 u103 103) u120 120),(R Z4917 u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5188 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 Z1070 85),Z6945,(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u101 Z2317 101),Z3193⟩,⟨⟨(R u65 Z443 65),Z5447,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1385 91),(R (R Z7337 u24 24) u88 88),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u121 Z2516 121),Z3326⟩,⟨⟨Z685,Z5820,Z685,Z685⟩,⟨Z1547,(R (R Z7676 u24 24) u88 88),Z1547,Z1547⟩,Z2689,Z3742⟩,⟨⟨(R u72 Z812 72),(R (R Z6471 u24 24) u88 88),(R u72 Z812 72),(R u72 Z812 72)⟩,(R u104 Z1856 104),(R u121 Z2936 121),Z4994⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5276 u36 36),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1126 85),Z6999,(R u85 Z1126 85),(R u85 Z1126 85)⟩,Z2367,Z3210⟩,⟨⟨(R u74 Z505 74),Z5636,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u91 Z1424 91),Z7397,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2573,Z3384⟩,⟨⟨(R u74 Z714 74),(R Z5870 u120 120),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u91 Z1596 91),Z7757,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u101 Z2740 101),Z3816⟩,⟨⟨Z884,(R (R Z6491 u24 24) u88 88),Z884,Z884⟩,(R u121 Z2102 121),(R u121 Z2976 121),Z5036⟩⟩,⟨⟨⟨Z191,Z5350,Z191,Z191⟩,⟨(R u85 Z1189 85),Z7076,(R u85 Z1189 85),(R u85 Z1189 85)⟩,Z2418,Z3267⟩,⟨⟨(R u91 Z557 91),(R Z5734 u120 120),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u85 Z1493 85),Z7442,(R u85 Z1493 85),(R u85 Z1493 85)⟩,Z2592,Z3495⟩,⟨⟨Z760,Z6100,Z760,Z760⟩,(R Z1654 u88 88),(R (R Z2800 u102 102) u120 120),Z3868⟩,⟨⟨Z933,(R (R Z6794 u24 24) u88 88),Z933,Z933⟩,(R u74 Z2163 74),Z3074,(R Z5084 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5151 u36 36),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1018,Z6921,Z1018,Z1018⟩,(R u44 (R Z2249 u36 36) 44),Z3166⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z5405,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R u74 Z1352 74),Z7159,(R u74 Z1352 74),(R u74 Z1352 74)⟩,(R u104 Z2463 104),Z3294⟩,⟨⟨(R Z665 u69 69),(R (R Z5779 u36 36) u120 120),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1530,(R (R Z7640 u24 24) u88 88),Z1530,Z1530⟩,Z2662,Z3635⟩,⟨⟨Z789,(R (R Z6355 u24 24) u88 88),Z789,Z789⟩,(R u99 Z1811 99),Z2861,Z4934⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5192,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1083 85),(R (R Z6971 u24 24) u88 88),(R u85 Z1083 85),(R u85 Z1083 85)⟩,Z2329,Z3197⟩,⟨⟨(R u74 Z489 74),Z5457,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u91 Z1390 91),(R (R Z7341 u24 24) u88 88),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u121 Z2529 121),Z3352⟩,⟨⟨(R u74 Z698 74),(R Z5847 u120 120),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1552,(R (R Z7680 u24 24) u88 88),Z1552,Z1552⟩,(R Z2696 u120 120),Z3747⟩,⟨⟨(R u72 Z818 72),(R (R Z6475 u24 24) u88 88),(R u72 Z818 72),(R u72 Z818 72)⟩,(R u37 Z1879 37),(R u121 Z2940 121),(R Z5002 u36 36)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5297,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1130 85),Z7029,(R u85 Z1130 85),(R u85 Z1130 85)⟩,(R Z2379 u102 102),Z3245⟩,⟨⟨(R u74 Z509 74),Z5661,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u91 Z1428 91),Z7406,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2579,Z3441⟩,⟨⟨Z721,(R (R Z5984 u24 24) u88 88),Z721,Z721⟩,⟨Z1606,Z7835,Z1606,Z1606⟩,Z2753,Z3824⟩,⟨⟨Z913,Z6682,Z913,Z913⟩,Z2117,(R u121 Z2980 121),(R Z5051 u120 120)⟩⟩,⟨⟨⟨Z247,(R Z5359 u120 120),Z247,Z247⟩,⟨(R u57 (R u27 Z1258 27) 57),Z7085,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R Z2429 u103 103),Z3271⟩,⟨⟨(R u44 Z574 44),(R Z5747 u120 120),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1502,Z7476,Z1502,Z1502⟩,(R u99 Z2623 99),Z3570⟩,⟨⟨Z766,Z6130,Z766,Z766⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2805 u102 102) u120 120),Z3879⟩,⟨⟨(R u27 Z945 27),(R (R Z6823 u24 24) u88 88),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u99 Z2211 99),Z3100,Z5099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5155 u36 36),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1031,Z6930,Z1031,Z1031⟩,(R u37 Z2290 37),Z3175⟩,⟨⟨(R u104 (R u72 Z392 72) 104),(R Z5412 u120 120),(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨(R u27 Z1377 27),Z7296,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u104 Z2470 104),Z3303⟩,⟨⟨(R Z670 u69 69),(R (R Z5784 u36 36) u120 120),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1537,(R (R Z7647 u24 24) u88 88),Z1537,Z1537⟩,(R Z2673 u36 36),Z3661⟩,⟨⟨(R Z798 u8 8),(R (R Z6451 u24 24) u88 88),(R Z798 u8 8),(R Z798 u8 8)⟩,(R u99 (R Z1815 u97 97) 99),(R (R Z2883 u24 24) u40 40),Z4947⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5205,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z6978 u24 24) u88 88),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,(R Z2353 u38 38),Z3201⟩,⟨⟨(R u74 Z496 74),Z5478,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u27 Z1396 27),Z7349,(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2553,Z3359⟩,⟨⟨(R u74 Z703 74),Z5851,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u27 Z1570 27),(R (R Z7684 u24 24) u88 88),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u37 Z2703 37),Z3754⟩,⟨⟨Z826,(R (R Z6479 u24 24) u88 88),Z826,Z826⟩,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R u121 Z2944 121),(R (R Z5017 u36 36) u120 120)⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R Z5307 u120 120),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1140,(R (R Z7056 u24 24) u88 88),Z1140,Z1140⟩,Z2394,Z3258⟩,⟨⟨(R u27 Z518 27),(R Z5702 u120 120),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1469 u21 21),(R (R Z7429 u24 24) u88 88),(R Z1469 u21 21),(R Z1469 u21 21)⟩,Z2584,Z3465⟩,⟨⟨Z731,Z6014,Z731,Z731⟩,(R Z1628 u24 24),(R Z2774 u38 38),Z3830⟩,⟨⟨Z925,(R (R Z6736 u24 24) u88 88),Z925,Z925⟩,(R u44 Z2129 44),(R u57 (R u27 Z3012 27) 57),Z5062⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z5375 u36 36),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z7112 u24 24) u88 88),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R Z2434 u103 103),Z3275⟩,⟨⟨(R u74 Z602 74),Z5751,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1507,(R (R Z7501 u24 24) u88 88),Z1507,Z1507⟩,(R u99 Z2636 99),Z3577⟩,⟨⟨Z772,Z6251,Z772,Z772⟩,(R (R Z1733 u36 36) u38 38),Z2827,(R Z4275 u36 36)⟩,⟨⟨(R u91 Z971 91),(R (R Z6827 u24 24) u88 88),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u44 Z2226 44),(R u57 Z3112 57),Z5125⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5134 u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z982 91),Z6847,(R u91 Z982 91),(R u91 Z982 91)⟩,(R u44 Z2235 44),(R u121 Z3138 121)⟩,⟨⟨(R Z322 u8 8),(R Z5380 u36 36),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1330 u10 10),(R (R Z7117 u24 24) u88 88),(R Z1330 u10 10),(R Z1330 u10 10)⟩,(R u44 Z2441 44),Z3280⟩,⟨⟨Z621,(R (R Z5770 u36 36) u120 120),Z621,Z621⟩,⟨Z1513,(R (R Z7509 u24 24) u88 88),Z1513,Z1513⟩,Z2649,Z3603⟩,⟨⟨Z777,(R (R Z6304 u24 24) u88 88),Z777,Z777⟩,Z1754,Z2850,Z4909⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5183 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1040 u88 88),Z6940,(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u101 Z2311 101),Z3186⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z5441,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1382 91),(R (R Z7308 u24 24) u88 88),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u104 Z2481 104),(R Z3316 u120 120)⟩,⟨⟨Z679,Z5789,Z679,Z679⟩,⟨Z1543,(R (R Z7673 u24 24) u88 88),Z1543,Z1543⟩,Z2682,Z3726⟩,⟨⟨Z806,(R (R Z6456 u24 24) u88 88),Z806,Z806⟩,(R u104 (R u99 Z1850 99) 104),(R u121 Z2933 121),Z4988⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5273 u36 36) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1113,Z6988,Z1113,Z1113⟩,Z2359,Z3206⟩,⟨⟨(R u74 Z501 74),Z5596,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u27 Z1403 27),Z7386,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2568,Z3378⟩,⟨⟨(R u74 Z709 74),(R Z5863 u120 120),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u91 Z1590 91),Z7718,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u101 Z2734 101),Z3811⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z6488 u24 24) u88 88),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R (R u104 (R (R Z2058 u102 102) u103 103) 104) u120 120),(R u121 Z2973 121),Z5026⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z5346,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u85 Z1186 85),(R (R Z7070 u24 24) u88 88),(R u85 Z1186 85),(R u85 Z1186 85)⟩,Z2411,Z3264⟩,⟨⟨(R u91 Z550 91),(R Z5714 u36 36),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u85 Z1482 85),Z7438,(R u85 Z1482 85),(R u85 Z1482 85)⟩,Z2589,Z3475⟩,⟨⟨Z751,(R (R Z6056 u24 24) u88 88),Z751,Z751⟩,Z1648,Z2784,Z3861⟩,⟨⟨Z930,(R (R Z6781 u24 24) u88 88),Z930,Z930⟩,Z2160,(R u121 (R u91 Z3041 91) 121),Z5081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5141,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1005,(R (R Z6889 u24 24) u88 88),Z1005,Z1005⟩,(R u44 (R Z2245 u36 36) 44),(R u121 Z3149 121)⟩,⟨⟨(R u72 Z331 72),Z5398,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u74 Z1347 74),Z7133,(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R u44 Z2448 44),Z3284⟩,⟨⟨Z654,(R (R Z5775 u36 36) u120 120),Z654,Z654⟩,⟨Z1519,(R (R Z7637 u24 24) u88 88),Z1519,Z1519⟩,Z2656,Z3620⟩,⟨⟨Z783,Z6348,Z783,Z783⟩,(R (R Z1763 u97 97) u102 102),(R (R Z2857 u103 103) u120 120),Z4926⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5189 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 Z1073 85),(R (R Z6947 u24 24) u88 88),(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u101 Z2320 101),Z3194⟩,⟨⟨(R u65 Z450 65),Z5451,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1387 91),(R (R Z7338 u24 24) u88 88),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u121 Z2519 121),Z3339⟩,⟨⟨Z686,Z5838,Z686,Z686⟩,⟨Z1549,(R (R Z7677 u24 24) u88 88),Z1549,Z1549⟩,Z2693,Z3743⟩,⟨⟨Z813,(R (R Z6472 u24 24) u88 88),Z813,Z813⟩,(R u104 Z1857 104),(R u121 Z2937 121),Z4995⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5292,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1127 85),Z7023,(R u85 Z1127 85),(R u85 Z1127 85)⟩,Z2374,Z3211⟩,⟨⟨(R u74 Z506 74),Z5644,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u91 Z1425 91),(R (R Z7399 u24 24) u88 88),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2574,Z3385⟩,⟨⟨(R u74 Z715 74),(R Z5871 u120 120),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u91 Z1597 91),Z7759,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u101 (R u85 Z2742 85) 101),Z3820⟩,⟨⟨Z896,(R (R Z6492 u24 24) u88 88),Z896,Z896⟩,(R u121 Z2106 121),(R u121 Z2977 121),(R Z5038 u120 120)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z5353 u36 36),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1190 85),Z7078,(R u85 Z1190 85),(R u85 Z1190 85)⟩,Z2420,Z3268⟩,⟨⟨(R u91 Z558 91),Z5735,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1496,Z7450,Z1496,Z1496⟩,Z2593,Z3508⟩,⟨⟨Z761,Z6114,Z761,Z761⟩,(R Z1656 u88 88),(R (R Z2802 u102 102) u120 120),Z3873⟩,⟨⟨Z934,Z6801,Z934,Z934⟩,(R Z2164 u108 108),Z3089,Z5085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5152 u36 36),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1019,Z6926,Z1019,Z1019⟩,Z2276,Z3172⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z5407,(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨(R u74 Z1353 74),Z7168,(R u74 Z1353 74),(R u74 Z1353 74)⟩,Z2464,Z3296⟩,⟨⟨(R Z666 u69 69),(R Z5780 u36 36),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1533,(R (R Z7641 u24 24) u88 88),Z1533,Z1533⟩,Z2665,Z3637⟩,⟨⟨Z790,(R (R Z6356 u24 24) u88 88),Z790,Z790⟩,(R (R u99 (R Z1812 u97 97) 99) u103 103),Z2864,(R Z4942 u36 36)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5202,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1086 85),(R (R Z6972 u24 24) u88 88),(R u85 Z1086 85),(R u85 Z1086 85)⟩,Z2339,Z3198⟩,⟨⟨(R u74 Z491 74),Z5461,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u91 Z1391 91),(R (R Z7342 u24 24) u88 88),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R Z2537 u97 97),Z3353⟩,⟨⟨Z700,(R Z5848 u120 120),Z700,Z700⟩,⟨(R u27 Z1559 27),(R (R Z7681 u24 24) u88 88),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R Z2698 u120 120),Z3749⟩,⟨⟨(R u72 Z820 72),(R (R Z6476 u24 24) u88 88),(R u72 Z820 72),(R u72 Z820 72)⟩,(R u37 Z1885 37),(R u121 Z2941 121),Z5005⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5299 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1131 85),Z7031,(R u85 Z1131 85),(R u85 Z1131 85)⟩,(R Z2380 u102 102),Z3246⟩,⟨⟨(R u74 Z510 74),(R Z5689 u120 120),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u91 Z1429 91),(R (R Z7423 u24 24) u88 88),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2581,Z3443⟩,⟨⟨Z724,Z5990,Z724,Z724⟩,⟨Z1609,Z7839,Z1609,Z1609⟩,Z2755,Z3827⟩,⟨⟨Z914,(R (R Z6719 u24 24) u88 88),Z914,Z914⟩,(R u44 Z2118 44),(R u121 Z2981 121),(R Z5052 u120 120)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z5360,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z7093,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R Z2430 u103 103),Z3272⟩,⟨⟨(R u44 Z583 44),(R Z5748 u120 120),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1504,Z7477,Z1504,Z1504⟩,(R u99 Z2626 99),Z3572⟩,⟨⟨Z768,(R (R Z6246 u24 24) u88 88),Z768,Z768⟩,(R u37 (R u1 Z1677 1) 37),Z2806,Z3881⟩,⟨⟨(R u91 Z964 91),(R (R Z6824 u24 24) u88 88),(R u91 Z964 91),(R u91 Z964 91)⟩,(R u99 Z2214 99),(R Z3101 u108 108),Z5115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5156 u36 36),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1035,Z6931,Z1035,Z1035⟩,(R u37 Z2291 37),Z3178⟩,⟨⟨(R u104 (R u72 Z394 72) 104),(R Z5413 u120 120),(R u104 (R u72 Z394 72) 104),(R u104 (R u72 Z394 72) 104)⟩,⟨(R u91 Z1378 91),Z7297,(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2471,(R Z3311 u120 120)⟩,⟨⟨Z671,(R (R Z5785 u36 36) u120 120),Z671,Z671⟩,⟨Z1539,(R (R Z7648 u24 24) u88 88),Z1539,Z1539⟩,Z2675,Z3663⟩,⟨⟨(R Z799 u8 8),(R (R Z6452 u24 24) u88 88),(R Z799 u8 8),(R Z799 u8 8)⟩,(R (R u99 (R Z1817 u97 97) 99) u103 103),(R u57 Z2929 57),Z4954⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z5244,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z6979 u24 24) u88 88),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,(R Z2354 u38 38),Z3202⟩,⟨⟨(R u74 Z497 74),(R Z5490 u120 120),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u27 Z1398 27),Z7350,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2554,Z3372⟩,⟨⟨(R u74 Z704 74),Z5852,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u91 Z1580 91),(R (R Z7685 u24 24) u88 88),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u37 Z2712 37),Z3756⟩,⟨⟨(R Z852 u21 21),(R (R Z6480 u24 24) u88 88),(R Z852 u21 21),(R Z852 u21 21)⟩,(R u37 Z1972 37),(R u121 Z2945 121),(R Z5019 u36 36)⟩⟩,⟨⟨⟨Z141,Z5310,Z141,Z141⟩,⟨Z1141,Z7057,Z1141,Z1141⟩,Z2403,Z3259⟩,⟨⟨(R u91 Z541 91),Z5705,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1472 u21 21),(R (R Z7430 u24 24) u88 88),(R Z1472 u21 21),(R Z1472 u21 21)⟩,Z2585,Z3469⟩,⟨⟨Z733,Z6022,Z733,Z733⟩,(R Z1630 u24 24),(R Z2776 u38 38),Z3835⟩,⟨⟨Z926,(R (R Z6767 u24 24) u88 88),Z926,Z926⟩,(R u44 Z2131 44),(R u57 (R u27 Z3014 27) 57),Z5066⟩⟩,⟨⟨⟨(R u72 Z285 72),(R Z5376 u36 36),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z7113 u24 24) u88 88),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2435,Z3276⟩,⟨⟨(R u74 Z603 74),Z5752,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1509,(R (R Z7502 u24 24) u88 88),Z1509,Z1509⟩,(R u99 Z2639 99),Z3578⟩,⟨⟨Z773,Z6294,Z773,Z773⟩,(R (R Z1734 u36 36) u38 38),Z2830,Z4729⟩,⟨⟨(R u91 Z973 91),(R (R Z6828 u24 24) u88 88),(R u91 Z973 91),(R u91 Z973 91)⟩,(R u44 Z2227 44),(R u57 Z3118 57),Z5127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5135,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z989,Z6872,Z989,Z989⟩,(R u44 Z2236 44),(R u121 Z3142 121)⟩,⟨⟨(R Z323 u8 8),(R Z5381 u36 36),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1331 u10 10),Z7118,(R Z1331 u10 10),(R Z1331 u10 10)⟩,(R u44 Z2442 44),Z3281⟩,⟨⟨Z622,(R Z5771 u36 36),Z622,Z622⟩,⟨Z1515,(R (R Z7510 u24 24) u88 88),Z1515,Z1515⟩,Z2651,Z3613⟩,⟨⟨Z778,Z6334,Z778,Z778⟩,(R (R Z1760 u97 97) u102 102),(R (R Z2853 u103 103) u120 120),Z4910⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5184,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1041 u88 88),Z6942,(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u101 Z2313 101),Z3188⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z5443,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1383 91),(R (R Z7332 u24 24) u88 88),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R Z2484 u108 108),Z3317⟩,⟨⟨Z680,Z5793,Z680,Z680⟩,⟨Z1544,(R (R Z7674 u24 24) u88 88),Z1544,Z1544⟩,Z2687,Z3727⟩,⟨⟨(R u72 Z808 72),(R (R Z6469 u24 24) u88 88),(R u72 Z808 72),(R u72 Z808 72)⟩,(R u104 (R u99 Z1851 99) 104),(R u121 Z2934 121),Z4989⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5274 u36 36),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1114,Z6990,Z1114,Z1114⟩,Z2361,Z3207⟩,⟨⟨(R u74 Z503 74),Z5606,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u91 Z1421 91),Z7387,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2570,Z3380⟩,⟨⟨(R u74 Z710 74),Z5866,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u91 Z1591 91),Z7721,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u101 (R u85 Z2736 85) 101),Z3813⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z6489 u24 24) u88 88),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u121 Z2093 121),(R u121 Z2974 121),Z5029⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z5348 u120 120),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u85 Z1187 85),Z7071,(R u85 Z1187 85),(R u85 Z1187 85)⟩,Z2414,Z3265⟩,⟨⟨(R u91 Z554 91),(R Z5715 u36 36),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1483,Z7440,Z1483,Z1483⟩,Z2590,Z3483⟩,⟨⟨Z753,Z6086,Z753,Z753⟩,Z1651,Z2788,Z3862⟩,⟨⟨Z931,Z6787,Z931,Z931⟩,(R u74 Z2161 74),Z3052,Z5082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5146,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1009,Z6917,Z1009,Z1009⟩,(R u44 Z2246 44),(R u121 Z3150 121)⟩,⟨⟨(R u72 Z332 72),Z5403,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u74 Z1349 74),Z7136,(R u74 Z1349 74),(R u74 Z1349 74)⟩,Z2451,Z3285⟩,⟨⟨Z656,(R Z5776 u36 36),Z656,Z656⟩,⟨Z1524,(R (R Z7638 u24 24) u88 88),Z1524,Z1524⟩,Z2658,Z3632⟩,⟨⟨Z784,(R (R Z6353 u24 24) u88 88),Z784,Z784⟩,(R u99 Z1799 99),(R Z2858 u103 103),Z4930⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5190,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 Z1075 85),Z6955,(R u85 Z1075 85),(R u85 Z1075 85)⟩,(R u101 Z2322 101),Z3195⟩,⟨⟨(R u74 Z486 74),Z5452,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u91 Z1388 91),(R (R Z7339 u24 24) u88 88),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u121 Z2523 121),Z3341⟩,⟨⟨Z687,(R Z5839 u120 120),Z687,Z687⟩,⟨Z1550,(R (R Z7678 u24 24) u88 88),Z1550,Z1550⟩,(R Z2694 u120 120),Z3745⟩,⟨⟨(R u72 Z814 72),(R (R Z6473 u24 24) u88 88),(R u72 Z814 72),(R u72 Z814 72)⟩,Z1860,(R u121 Z2938 121),(R Z4998 u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5294 u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1128 85),Z7025,(R u85 Z1128 85),(R u85 Z1128 85)⟩,(R Z2376 u102 102),Z3219⟩,⟨⟨(R u74 Z507 74),(R Z5647 u120 120),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u91 Z1426 91),Z7401,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2577,Z3386⟩,⟨⟨(R u74 Z716 74),Z5872,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u91 Z1598 91),Z7761,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u101 (R u85 Z2745 85) 101),Z3822⟩,⟨⟨Z906,Z6562,Z906,Z906⟩,(R u121 Z2109 121),(R u121 Z2978 121),Z5039⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5357,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1194,(R (R Z7083 u24 24) u88 88),Z1194,Z1194⟩,Z2421,Z3269⟩,⟨⟨Z560,Z5736,Z560,Z560⟩,⟨Z1500,Z7474,Z1500,Z1500⟩,Z2594,Z3563⟩,⟨⟨Z764,(R (R Z6122 u24 24) u88 88),Z764,Z764⟩,(R Z1657 u88 88),(R (R Z2803 u102 102) u120 120),Z3874⟩,⟨⟨Z935,(R (R Z6818 u24 24) u88 88),Z935,Z935⟩,Z2170,Z3096,Z5094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5153 u36 36) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1029,Z6927,Z1029,Z1029⟩,(R u37 Z2278 37),Z3173⟩,⟨⟨(R u104 (R u72 Z386 72) 104),(R Z5408 u120 120),(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨Z1355,Z7169,Z1355,Z1355⟩,Z2465,Z3297⟩,⟨⟨(R Z668 u69 69),(R Z5781 u36 36),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1534,(R (R Z7642 u24 24) u88 88),Z1534,Z1534⟩,(R Z2668 u36 36),Z3639⟩,⟨⟨Z793,(R (R Z6449 u24 24) u88 88),Z793,Z793⟩,(R (R u99 (R Z1813 u97 97) 99) u103 103),Z2870,Z4945⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z5203,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z6976 u24 24) u88 88),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,(R Z2350 u38 38),Z3199⟩,⟨⟨(R u74 Z492 74),Z5462,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u91 Z1392 91),Z7343,(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2541,Z3355⟩,⟨⟨Z701,(R Z5849 u120 120),Z701,Z701⟩,⟨(R u27 Z1565 27),(R (R Z7682 u24 24) u88 88),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R Z2699 u120 120),Z3750⟩,⟨⟨(R u72 Z821 72),(R (R Z6477 u24 24) u88 88),(R u72 Z821 72),(R u72 Z821 72)⟩,(R (R u37 Z1888 37) u38 38),(R u121 Z2942 121),(R Z5012 u36 36)⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R Z5303 u120 120),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1138,Z7033,Z1138,Z1138⟩,(R Z2381 u102 102),Z3247⟩,⟨⟨(R u74 Z511 74),(R Z5698 u120 120),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u91 Z1430 91),(R (R Z7424 u24 24) u88 88),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2582,Z3446⟩,⟨⟨Z726,Z5992,Z726,Z726⟩,⟨Z1618,Z7848,Z1618,Z1618⟩,Z2762,Z3828⟩,⟨⟨Z918,Z6729,Z918,Z918⟩,(R u44 Z2119 44),(R u121 Z2982 121),Z5054⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z5366,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z7107 u24 24) u88 88),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R Z2432 u103 103),Z3273⟩,⟨⟨(R u74 Z592 74),(R Z5749 u120 120),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1505,Z7478,Z1505,Z1505⟩,(R u99 Z2630 99),Z3574⟩,⟨⟨Z770,(R (R Z6247 u24 24) u88 88),Z770,Z770⟩,(R u37 (R u1 Z1678 1) 37),Z2810,Z3886⟩,⟨⟨(R u91 Z967 91),(R (R Z6825 u24 24) u88 88),(R u91 Z967 91),(R u91 Z967 91)⟩,(R Z2219 u108 108),(R Z3102 u108 108),Z5116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5172,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1036 u88 88),(R (R Z6934 u24 24) u88 88),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u101 Z2304 101),Z3180⟩,⟨⟨(R u104 (R u72 Z397 72) 104),Z5415,(R u104 (R u72 Z397 72) 104),(R u104 (R u72 Z397 72) 104)⟩,⟨(R u91 Z1379 91),Z7301,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u104 Z2475 104),(R Z3312 u120 120)⟩,⟨⟨Z673,(R Z5786 u36 36),Z673,Z673⟩,⟨Z1540,(R (R Z7649 u24 24) u88 88),Z1540,Z1540⟩,Z2676,Z3665⟩,⟨⟨(R Z801 u8 8),(R (R Z6453 u24 24) u88 88),(R Z801 u8 8),(R Z801 u8 8)⟩,(R u104 (R u99 Z1845 99) 104),(R u121 Z2930 121),Z4957⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z5258 u36 36),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z6980 u24 24) u88 88),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,(R Z2355 u38 38),Z3203⟩,⟨⟨(R u74 Z498 74),Z5491,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u27 Z1400 27),Z7360,(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2557,Z3373⟩,⟨⟨Z705,(R Z5853 u120 120),Z705,Z705⟩,⟨(R u91 Z1584 91),(R (R Z7686 u24 24) u88 88),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u37 Z2714 37),Z3757⟩,⟨⟨(R u65 Z859 65),(R (R Z6482 u24 24) u88 88),(R u65 Z859 65),(R u65 Z859 65)⟩,(R u37 Z1973 37),(R u57 Z2947 57),(R Z5020 u36 36)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z5321,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1147 u88 88),Z7058,(R Z1147 u88 88),(R Z1147 u88 88)⟩,Z2404,Z3260⟩,⟨⟨(R u91 Z544 91),(R Z5708 u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u85 Z1475 85),(R (R Z7431 u24 24) u88 88),(R u85 Z1475 85),(R u85 Z1475 85)⟩,Z2586,Z3470⟩,⟨⟨Z738,(R (R Z6053 u24 24) u88 88),Z738,Z738⟩,(R Z1632 u24 24),(R Z2777 u38 38),Z3841⟩,⟨⟨Z927,Z6768,Z927,Z927⟩,Z2148,(R u121 (R u91 Z3029 91) 121),Z5072⟩⟩,⟨⟨⟨(R u72 Z287 72),(R Z5377 u36 36),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z7114 u24 24) u88 88),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u44 Z2436 44),Z3277⟩,⟨⟨(R u74 Z605 74),(R (R Z5757 u36 36) u120 120),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1510,(R (R Z7506 u24 24) u88 88),Z1510,Z1510⟩,Z2642,Z3579⟩,⟨⟨Z774,(R (R Z6301 u24 24) u88 88),Z774,Z774⟩,(R (R Z1735 u36 36) u38 38),Z2843,Z4904⟩,⟨⟨(R u91 Z977 91),Z6842,(R u91 Z977 91),(R u91 Z977 91)⟩,(R u44 Z2229 44),(R u121 Z3132 121),Z5129⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25592 ok25592)
