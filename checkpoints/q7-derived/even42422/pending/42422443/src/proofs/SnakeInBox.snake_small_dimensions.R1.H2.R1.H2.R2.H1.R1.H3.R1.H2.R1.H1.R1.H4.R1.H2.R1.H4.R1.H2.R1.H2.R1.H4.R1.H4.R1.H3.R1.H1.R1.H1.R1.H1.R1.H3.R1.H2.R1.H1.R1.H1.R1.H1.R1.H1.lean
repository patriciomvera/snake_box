import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s27844 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 95668115193886) (lf 57349) (lf 57349)) (node (lf 11342766243) (lf 6493992579054663139336) (lf 11342766243) (lf 11342766243)) (node (lf 6376005711) (lf 127558247841886) (lf 6376005711) (lf 6376005711)) (lf 137455329886418)) (node (node (lf 1216014783430770703) (lf 136354475212896) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1062952877965025420) (lf 122055186694156) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14967070875) (lf 9445777921807710224476) (lf 14967070875) (lf 14967070875)) (lf 9445872510601273245884)) (node (node (lf 1286173) (lf 9150296715071022415900) (lf 1286173) (lf 1286173)) (node (lf 12416622745) (lf 8117288053041151606810) (lf 12416622745) (lf 12416622745)) (lf 53332555735073) (lf 3162395)) (node (node (lf 1318945) (lf 8265006131814288850990) (lf 1318945) (lf 1318945)) (node (lf 4228341791) (lf 8781641058972081029152) (lf 4228341791) (lf 4228341791)) (lf 57731273498665) (lf 3391845))) (node (node (node (lf 2483101701) (lf 1376296) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999397) (lf 8117360100739585015816) (lf 57728185999397) (lf 57728185999397)) (node (lf 1835217) (lf 8560280138883256778800) (lf 1835217) (lf 1835217)) (lf 16443547861)) (node (node (lf 10182836931263069306884) (lf 7084252369413516525592) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1071953480082833550) (lf 127552744914956) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 139103322218715) (lf 2105473)) (node (node (lf 51131384602653) (lf 7822284264148849655836) (lf 51131384602653) (lf 51131384602653)) (node (lf 137451705696443) (lf 8117414153830718210074) (lf 137451705696443) (lf 137451705696443)) (lf 1153045214564942032) (lf 3244337)) (node (node (lf 106113677910173) (lf 9150539925943575281722) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738221944865) (lf 8117360116132747804708) (lf 35738221944865) (lf 35738221944865)) (lf 1117020816129425576) (lf 3342703))) (node (node (node (lf 11208302727) (lf 1425454) (lf 11208302727) (lf 11208302727)) (node (lf 128105521225897) (lf 8781641045777941495816) (lf 128105521225897) (lf 128105521225897)) (node (lf 1761367) (lf 130855172161606) (lf 1761367) (lf 1761367)) (lf 17114833147)) (node (node (lf 14429642887) (lf 9371720692151699734552) (lf 14429642887) (lf 14429642887)) (node (lf 106114751766697) (lf 8707863078881247084556) (lf 106114751766697) (lf 106114751766697)) (lf 69825364418591) (lf 141304359002305)) (node (node (lf 990879889489084556) (lf 136349911810076) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 35738221977629) (lf 9445777885523826507802) (lf 35738221977629) (lf 35738221977629)) (lf 59930430971941) (lf 3211591)) (node (node (lf 15235080355) (lf 139652204838996) (lf 15235080355) (lf 15235080355)) (node (lf 141300197695649) (lf 108863462883376) (lf 141300197695649) (lf 141300197695649)) (lf 13429788191944845590572) (lf 3539327))) (node (node (node (lf 11342520453) (lf 1572928) (lf 11342520453) (lf 11342520453)) (node (lf 59927477723173) (lf 87970325725196) (lf 59927477723173) (lf 59927477723173)) (node (lf 6510256153) (lf 129757942218856) (lf 6510256153) (lf 6510256153)) (lf 139105067180221)) (node (node (lf 50031738724379) (lf 9298113859841822457880) (lf 50031738724379) (lf 50031738724379)) (node (lf 134153036538020) (lf 96766553096206) (lf 134153036538020) (lf 134153036538020)) (lf 1144037465621446814) (lf 3178765)) (node (node (lf 88521357582479) (lf 116559507521576) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115557138589) (lf 8191201133424225517600) (lf 106115557138589) (lf 106115557138589)) (lf 13208364209916567371814) (lf 3342673)) (node (node (lf 95119098552453) (lf 6493893499862860808200) (lf 95119098552453) (lf 95119098552453)) (node (lf 15638077639) (lf 1704016) (lf 15638077639) (lf 15638077639)) (lf 13503584176538181550126) (lf 139648178307096)))) (node (node (node (node (lf 286727) (lf 116558836432926) (lf 286727) (lf 286727)) (node (lf 11745419427) (lf 8117306057544056471560) (lf 11745419427) (lf 11745419427)) (node (lf 7449731143) (lf 129757942218856) (lf 7449731143) (lf 7449731143)) (lf 8121131093)) (node (node (lf 11678236815) (lf 136354743648356) (lf 11678236815) (lf 11678236815)) (node (lf 61026049777679) (lf 96766418878476) (lf 61026049777679) (lf 61026049777679)) (lf 1810525) (lf 14093889002893577273406)) (node (node (lf 51129505521691) (lf 92369446043676) (lf 51129505521691) (lf 51129505521691)) (node (lf 16711688377) (lf 7674584209669826576410) (lf 16711688377) (lf 16711688377)) (lf 8657838113) (lf 3440927)) (node (node (lf 35736342749209) (lf 8265096203806836424750) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575611) (lf 96768029491236) (lf 12953575611) (lf 12953575611)) (lf 1621353597059760168) (lf 3211625))) (node (node (node (lf 9463472261) (lf 98967589650476) (lf 9463472261) (lf 9463472261)) (node (lf 97318121824421) (lf 8117414143935113560072) (lf 97318121824421) (lf 97318121824421)) (node (lf 14698602707) (lf 108864268189756) (lf 14698602707) (lf 14698602707)) (lf 13872528070710125199416)) (node (node (lf 10182981059645553131524) (lf 6641539518842936737816) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 1450033) (lf 8117459182130410602508) (lf 1450033) (lf 1450033)) (lf 123709890928797) (lf 70927023808609)) (node (node (lf 51131384569869) (lf 9298113862040845713436) (lf 51131384569869) (lf 51131384569869)) (node (lf 1548349) (lf 120956614574106) (lf 1548349) (lf 1548349)) (lf 1153045214564843680) (lf 3391797)) (node (node (lf 123708011454623) (lf 9150593972437638709312) (lf 123708011454623) (lf 123708011454623)) (node (lf 96718788228421268288241712) (lf 108862657576996) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 16040960235) (lf 3424633))) (node (node (node (lf 13355835527) (lf 125356405981236) (lf 13355835527) (lf 13355835527)) (node (lf 8560081976655523119240) (lf 84671790792716) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 122609976533143) (lf 127557308317776) (lf 122609976533143) (lf 122609976533143)) (lf 17114816747)) (node (node (lf 270361) (lf 98966247473176) (lf 270361) (lf 270361)) (node (lf 105564995961004) (lf 84671925010446) (lf 105564995961004) (lf 105564995961004)) (lf 105785658228184424395685918) (lf 141303956119745)) (node (node (lf 1302559) (lf 8265006123018195828766) (lf 1302559) (lf 1302559)) (node (lf 33538661785629) (lf 90170691190816) (lf 33538661785629) (lf 33538661785629)) (lf 134706081112293) (lf 3342663)) (node (node (lf 55528894308389) (lf 136354475212896) (lf 55528894308389) (lf 55528894308389)) (node (lf 9445602264933595545760) (lf 127555160834096) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 139104127590573) (lf 85772107743256))) (node (node (node (lf 147336437276676) (lf 117661971955796) (lf 147336437276676) (lf 147336437276676)) (node (lf 97318390243469) (lf 8707583855704349605900) (lf 97318390243469) (lf 97318390243469)) (node (lf 1549304248956272664) (lf 140753327095916) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 141304224653533)) (node (node (lf 102815008792731) (lf 123155503644696) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515671) (lf 114358739402766) (lf 1515671) (lf 1515671)) (lf 53332690051153) (lf 3293453)) (node (node (lf 122608365609119) (lf 9150593959243499175976) (lf 122608365609119) (lf 122608365609119)) (node (lf 139101174472861) (lf 120957017227296) (lf 139101174472861) (lf 139101174472861)) (lf 131407277777095) (lf 3178845)) (node (node (lf 99517413499013) (lf 84671522357256) (lf 99517413499013) (lf 99517413499013)) (node (lf 15570960582) (lf 1933420) (lf 15570960582) (lf 15570960582)) (lf 140203773452463) (lf 95667980976156)))) (node (node (node (node (lf 1335429) (lf 136350046027806) (lf 1335429) (lf 1335429)) (node (lf 15503515783) (lf 1114120) (lf 15503515783) (lf 15503515783)) (node (lf 7449731087) (lf 108863462883376) (lf 7449731087) (lf 7449731087)) (lf 8389566517)) (node (node (lf 10403111059) (lf 2064508) (lf 10403111059) (lf 10403111059)) (node (lf 131403519221927) (lf 103363488743436) (lf 131403519221927) (lf 131403519221927)) (lf 68725987057693) (lf 141304358756543)) (node (node (lf 33537051025421) (lf 7084324429206577840156) (lf 33537051025421) (lf 33537051025421)) (node (lf 9150449853405299277976) (lf 108861986488346) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 123710025212065) (lf 3277089)) (node (node (lf 53328528777241) (lf 9297996781644673400884) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819325103) (lf 114360215797796) (lf 12819325103) (lf 12819325103)) (lf 15638257893) (lf 3260781))) (node (node (node (lf 1105927) (lf 123156845821996) (lf 1105927) (lf 1105927)) (node (lf 128104984289447) (lf 120955406614536) (lf 128104984289447) (lf 128104984289447)) (node (lf 1744981) (lf 130854501072956) (lf 1744981) (lf 1744981)) (lf 1153058410180968632)) (node (node (lf 10268893331) (lf 9297870665461944008728) (lf 10268893331) (lf 10268893331)) (node (lf 35737416605737) (lf 8781541968785162420236) (lf 35737416605737) (lf 35737416605737)) (lf 1135030266232520860) (lf 70926889590849)) (node (node (lf 103914386186381) (lf 9150593952646429409308) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723839311931) (lf 130852219371546) (lf 68723839311931) (lf 68723839311931)) (lf 15504023779) (lf 3522871)) (node (node (lf 123708011454617) (lf 9150548947436481200212) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197744801) (lf 127554355527716) (lf 141300197744801) (lf 141300197744801)) (lf 16846282987) (lf 3375485))) (node (node (node (lf 22541666164743) (lf 116560715481146) (lf 22541666164743) (lf 22541666164743)) (node (lf 1417261) (lf 7305604284502109274124) (lf 1417261) (lf 1417261)) (node (lf 122060220711062) (lf 127558113624156) (lf 122060220711062) (lf 122060220711062)) (lf 16846119099)) (node (node (lf 101715631349897) (lf 7822284261949826400280) (lf 101715631349897) (lf 101715631349897)) (node (lf 3825639461) (lf 96766553096206) (lf 3825639461) (lf 3825639461)) (lf 123710025162911) (lf 1157564758855778496)) (node (node (lf 34636831121423) (lf 7822203205952626606120) (lf 34636831121423) (lf 34636831121423)) (node (lf 106115557187765) (lf 1310752) (lf 106115557187765) (lf 106115557187765)) (lf 1099008067021611234) (lf 3260747)) (node (node (lf 88255274414891845003001860) (lf 136354743648356) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 108864268189756) (lf 1630279) (lf 1630279)) (lf 1135037413930598572) (lf 95667712540696))) (node (node (node (lf 94568470126724) (lf 136353669906516) (lf 94568470126724) (lf 94568470126724)) (node (lf 130304007577741) (lf 7305649320498383061004) (lf 130304007577741) (lf 130304007577741)) (node (lf 6241869851) (lf 8191345275000580702288) (lf 6241869851) (lf 6241869851)) (lf 139104664527037)) (node (node (lf 102815008776339) (lf 126454038577176) (lf 102815008776339) (lf 102815008776339)) (node (lf 104465954029718) (lf 129751902421006) (lf 104465954029718) (lf 104465954029718)) (lf 8657838175) (lf 3244303)) (node (node (lf 122606218043535) (lf 139649252048936) (lf 122606218043535) (lf 122606218043535)) (node (lf 139100905906333) (lf 130852622024736) (lf 139100905906333) (lf 139100905906333)) (lf 131407143297191) (lf 3293533)) (node (node (lf 6641602578041397330052) (lf 8117261021547782684680) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15570960520) (lf 129755660517446) (lf 15570960520) (lf 15570960520)) (lf 139654017630382) (lf 116558702215196)))) (node (node (node (node (lf 89070240841860) (lf 95668786282536) (lf 89070240841860) (lf 89070240841860)) (node (lf 26940786663433) (lf 129751499767816) (lf 26940786663433) (lf 26940786663433)) (node (lf 22549241934) (lf 127555160834096) (lf 22549241934) (lf 22549241934)) (lf 16712114357)) (node (node (lf 3557007385) (lf 139654889193596) (lf 3557007385) (lf 3557007385)) (node (lf 131403384938639) (lf 108861046964236) (lf 131403384938639) (lf 131403384938639)) (lf 12839492374438441861148) (lf 1153061709118554302)) (node (node (lf 4093911069) (lf 98966515908636) (lf 4093911069) (lf 4093911069)) (node (lf 105016045559963) (lf 129752707727386) (lf 105016045559963) (lf 105016045559963)) (lf 141302345474257) (lf 3375401)) (node (node (lf 10625756967207516225564) (lf 9298113875234985246772) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17114325167) (lf 129753378816036) (lf 17114325167) (lf 17114325167)) (lf 16712016101) (lf 3211631))) (node (node (node (lf 2617368583) (lf 139649520484396) (lf 2617368583) (lf 2617368583)) (node (lf 101716168319113) (lf 130851011411976) (lf 101716168319113) (lf 101716168319113)) (node (lf 134155184283858) (lf 120959567364166) (lf 134155184283858) (lf 134155184283858)) (lf 8523849851)) (node (node (lf 10671546515) (lf 92369177608216) (lf 10671546515) (lf 10671546515)) (node (lf 1369129474381430824) (lf 8560280119092047478796) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 69825498701911) (lf 14167680482238421270592)) (node (node (lf 121506840682637) (lf 125354795368476) (lf 121506840682637) (lf 121506840682637)) (node (lf 33539064438813) (lf 8781641055673546145818) (lf 33539064438813) (lf 33539064438813)) (lf 15504007331) (lf 3350935)) (node (node (lf 1008911880453079192) (lf 125358553464916) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197728433) (lf 8707854084876131860516) (lf 141300197728433) (lf 141300197728433)) (lf 68726792429613) (lf 3539325))) (node (node (node (lf 9740061028098481635332) (lf 138550948364346) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 33538393350157) (lf 8707556834106585333772) (lf 33538393350157) (lf 33538393350157)) (node (lf 8120967255) (lf 127558247841886) (lf 8120967255) (lf 8120967255)) (lf 70926889361469)) (node (node (lf 101165338640520) (lf 7896161310237346398232) (lf 101165338640520) (lf 101165338640520)) (node (lf 103366442524836) (lf 120955809267726) (lf 103366442524836) (lf 103366442524836)) (lf 140202699579551) (lf 3211529)) (node (node (lf 88521357615255) (lf 8265006128515753967656) (lf 88521357615255) (lf 88521357615255)) (node (lf 139100906021045) (lf 96767761055776) (lf 139100906021045) (lf 139100906021045)) (lf 1099008067021611172) (lf 3211601)) (node (node (lf 99517413499043) (lf 139654620758136) (lf 99517413499043) (lf 99517413499043)) (node (lf 12027736550504854511622) (lf 127555966140476) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 69826438291503) (lf 123155503644696))) (node (node (node (lf 94568470126724) (lf 136353804124246) (lf 94568470126724) (lf 94568470126724)) (node (lf 130304812884109) (lf 1146892) (lf 130304812884109) (lf 130304812884109)) (node (lf 16846135515) (lf 9445732879214366670928) (lf 16846135515) (lf 16846135515)) (lf 9445872513900345131196)) (node (node (lf 981871590655615122) (lf 7084261378811794538524) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3825541145) (lf 9445732842930482954254) (lf 3825541145) (lf 3825541145)) (lf 6510321745) (lf 3195157)) (node (node (lf 8191210140627843104918) (lf 7084387488397454164012) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9298023808194401632412) (lf 8781541979780278698016) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1071984270166769830) (lf 3244383)) (node (node (lf 8412526040113556504708) (lf 87970057289736) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 181426532859982) (lf 130855843250256) (lf 181426532859982) (lf 181426532859982)) (lf 2007251) (lf 136349911810076))))) (node (node (node (node (node (lf 155653) (lf 98966650126366) (lf 155653) (lf 155653)) (node (lf 11745435815) (lf 6936714436824497684488) (lf 11745435815) (lf 11745435815)) (node (lf 7449747535) (lf 129757271130206) (lf 7449747535) (lf 7449747535)) (lf 2007157)) (node (node (lf 96217938911367) (lf 138553498501216) (lf 96217938911367) (lf 96217938911367)) (node (lf 1062952877763625100) (lf 127552744914956) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14698569883) (lf 9445777922907221852254) (lf 14698569883) (lf 14698569883)) (lf 2089087)) (node (node (lf 2214830107) (lf 9371657643955939688476) (lf 2214830107) (lf 2214830107)) (node (lf 16711622837) (lf 8560009910810986151962) (lf 16711622837) (lf 16711622837)) (lf 70925010313249) (lf 3195163)) (node (node (lf 18144022470681) (lf 105564793733166) (lf 18144022470681) (lf 18144022470681)) (node (lf 8523341883) (lf 8707863089876363362336) (lf 8523341883) (lf 8523341883)) (lf 66527500754985) (lf 3408231))) (node (node (node (lf 106501) (lf 136350717116456) (lf 106501) (lf 106501)) (node (lf 57727112224777) (lf 8191147077034557440008) (lf 57727112224777) (lf 57727112224777)) (node (lf 14430150867) (lf 8707854091473201627184) (lf 14430150867) (lf 14430150867)) (lf 16443547829)) (node (node (lf 10182981046451145162756) (lf 7822122132363240767512) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 1071961176731410574) (lf 129751768203276) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 123709890977949) (lf 70927023841401)) (node (node (lf 4093878285) (lf 8265006121918684200988) (lf 4093878285) (lf 4093878285)) (node (lf 1126004373065261210) (lf 8560136011600552755226) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 1013431976714698912) (lf 3260721)) (node (node (lf 123705863954589) (lf 116561118134336) (lf 123705863954589) (lf 123705863954589)) (node (lf 70922862567473) (lf 8191147092427720228900) (lf 70922862567473) (lf 70922862567473)) (lf 1925227) (lf 3482023))) (node (node (node (lf 13355786375) (lf 102266661453876) (lf 13355786375) (lf 13355786375)) (node (lf 128104984289417) (lf 9445777875628221857800) (lf 128104984289417) (lf 128104984289417)) (node (lf 6376054855) (lf 140750776959046) (lf 6376054855) (lf 6376054855)) (lf 16980599019)) (node (node (lf 1253401) (lf 7084333434206809341976) (lf 1253401) (lf 1253401)) (node (lf 864788446912544936) (lf 8781650055176219508748) (lf 864788446912544936) (lf 864788446912544936)) (lf 105785658228184424664186958) (lf 141304224751841)) (node (node (lf 990895282853224602) (lf 139648446742556) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 68723839311925) (lf 8781713113267584204826) (lf 68723839311925) (lf 68723839311925)) (lf 13134604255219359170596) (lf 3227975)) (node (node (lf 124255955353763) (lf 123159664394326) (lf 124255955353763) (lf 124255955353763)) (node (lf 141300197630113) (lf 114361021104176) (lf 141300197630113) (lf 141300197630113)) (lf 1639378441399468076) (lf 3211649))) (node (node (node (lf 11342651529) (lf 136352327729216) (lf 11342651529) (lf 11342651529)) (node (lf 59926403915789) (lf 7305631306099873546252) (lf 59926403915789) (lf 59926403915789)) (node (lf 8120868889) (lf 130857453863016) (lf 8120868889) (lf 8120868889)) (lf 139105067049149)) (node (node (lf 10404368998033204142098) (lf 8265105198911463276568) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1396149973103722518) (lf 8781442890692871716878) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 1144036915530088606) (lf 3195149)) (node (node (lf 122606352326807) (lf 9298113868637915480104) (lf 122606352326807) (lf 122606352326807)) (node (lf 139101174472885) (lf 8560136014899087638560) (lf 139101174472885) (lf 139101174472885)) (lf 13208337187768711561254) (lf 3211609)) (node (node (lf 125905692598437) (lf 78074452492296) (lf 125905692598437) (lf 125905692598437)) (node (lf 14027382921) (lf 1802332) (lf 14027382921) (lf 14027382921)) (lf 140203773485287) (lf 86871887822876)))) (node (node (node (node (lf 286739) (lf 117658348077086) (lf 286739) (lf 286739)) (node (lf 15503515811) (lf 8191093033839028895752) (lf 15503515811) (lf 15503515811)) (node (lf 5302181903) (lf 140753058660456) (lf 5302181903) (lf 5302181903)) (lf 8121131061)) (node (node (lf 95668115988614) (lf 138553766936676) (lf 95668115988614) (lf 95668115988614)) (node (lf 61027123585039) (lf 7305703363693911605260) (lf 61027123585039) (lf 61027123585039)) (lf 68725987057755) (lf 141304358985967)) (node (node (lf 1946378253) (lf 9150341751067296202780) (lf 1946378253) (lf 1946378253)) (node (lf 12416524441) (lf 8191093043734633545754) (lf 12416524441) (lf 12416524441)) (lf 70925010214945) (lf 3178785)) (node (node (lf 53328528793625) (lf 9150593962542034059310) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953575599) (lf 103365099356196) (lf 12953575599) (lf 12953575599)) (lf 1621361843598311464) (lf 3309929))) (node (node (node (lf 11074084997) (lf 102266124582956) (lf 11074084997) (lf 11074084997)) (node (lf 92919941079177) (lf 8560136001704948105224) (lf 92919941079177) (lf 92919941079177)) (node (lf 14430134419) (lf 120958896275516) (lf 14430134419) (lf 14430134419)) (lf 136905641238713)) (node (node (lf 10182981059645553180676) (lf 7084261376612771282968) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 26941189365801) (lf 8191246158425383026700) (lf 26941189365801) (lf 26941189365801)) (lf 139103322218653) (lf 70927023808577)) (node (node (lf 88521223397517) (lf 8265105201110486532124) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738222026805) (lf 122056126218266) (lf 35738222026805) (lf 35738222026805)) (lf 1153045214430625952) (lf 3359031)) (node (node (lf 106113677893785) (lf 136352327729216) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115691421857) (lf 114360215797796) (lf 106115691421857) (lf 106115691421857)) (lf 15906726115) (lf 3449251))) (node (node (node (lf 13355901063) (lf 1474612) (lf 13355901063) (lf 13355901063)) (node (lf 8560118005452542083208) (lf 6493947545257412608012) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 122060220809414) (lf 129756331606096) (lf 122060220809414) (lf 122060220809414)) (lf 17114816731)) (node (node (lf 204809) (lf 9371756720948718764056) (lf 204809) (lf 204809)) (node (lf 105564995961000) (lf 87970459942926) (lf 105564995961000) (lf 105564995961000)) (lf 123710025195735) (lf 1157564759124410592)) (node (node (lf 18144022454287) (lf 8265096195010743402526) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570810925) (lf 7305649331493499338784) (lf 68723570810925) (lf 68723570810925)) (lf 130307766132901) (lf 3162443)) (node (node (lf 88253503491431971867082756) (lf 138553498501216) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9445602264933595480224) (lf 129754184122416) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 138554371817700) (lf 86871619387416))) (node (node (node (lf 147337511018500) (lf 123159530176596) (lf 147337511018500) (lf 147337511018500)) (node (lf 130304007577765) (lf 8781370831999322030092) (lf 130304007577765) (lf 130304007577765)) (node (lf 1549304248956256280) (lf 140753461313646) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 141304224653501)) (node (node (lf 120407194837147) (lf 9150593950447406153752) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564839) (lf 120955809267726) (lf 1564839) (lf 1564839)) (lf 70925010329693) (lf 3326221)) (node (node (lf 87421577519247) (lf 125355600674856) (lf 87421577519247) (lf 87421577519247)) (node (lf 103915996946589) (lf 122056528871456) (lf 103915996946589) (lf 103915996946589)) (lf 131407277777063) (lf 3195229)) (node (node (lf 125906229502117) (lf 6493947543058389352456) (lf 125906229502117) (lf 125906229502117)) (node (lf 13960265864) (lf 1949806) (lf 13960265864) (lf 13960265864)) (lf 139654017663206) (lf 98966515908636)))) (node (node (node (node (lf 1204359) (lf 138549069316126) (lf 1204359) (lf 1204359)) (node (lf 8486285992611741450374) (lf 114358336749576) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1712209) (lf 114361021104176) (lf 1712209) (lf 1712209)) (lf 16980582645)) (node (node (lf 14161207443) (lf 2080894) (lf 14161207443) (lf 14161207443)) (node (lf 105015240155279) (lf 8117414146134136815628) (lf 105015240155279) (lf 105015240155279)) (lf 68725718556701) (lf 140204578824383)) (node (node (lf 51129237069837) (lf 95667980976156) (lf 51129237069837) (lf 51129237069837)) (node (lf 1531963) (lf 114359544709146) (lf 1531963) (lf 1531963)) (lf 141302345490641) (lf 3326241)) (node (node (lf 53330676293657) (lf 7822284277342989189172) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819325087) (lf 120957285662756) (lf 12819325087) (lf 12819325087)) (lf 128108608659625) (lf 3309933))) (node (node (node (lf 1006706695) (lf 1409068) (lf 1006706695) (lf 1006706695)) (node (lf 101716705222821) (lf 122054918258696) (lf 101716705222821) (lf 101716705222821)) (node (lf 761941) (lf 140750105870396) (lf 761941) (lf 761941)) (lf 140754200461496)) (node (node (lf 10671562903) (lf 6420223625954293252120) (lf 10671562903) (lf 10671562903)) (node (lf 11215908654132681343016) (lf 9445624755439914237964) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 1135028616763703452) (lf 70926889394241)) (node (node (lf 121506572230797) (lf 9298167905236374257692) (lf 121506572230797) (lf 121506572230797)) (node (lf 33539064504365) (lf 140747824168986) (lf 33539064504365) (lf 33539064504365)) (lf 15772459235) (lf 3359035)) (node (node (lf 864779649745649816) (lf 123159530176596) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115557171377) (lf 129753378816036) (lf 106115557171377) (lf 106115557171377)) (lf 1126030764565946594) (lf 3391869))) (node (node (node (lf 9740061028098481635332) (lf 123157785346106) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 33538393350181) (lf 8117261023746805940236) (lf 33538393350181) (lf 33538393350181)) (node (lf 6510272597) (lf 129757136912476) (lf 6510272597) (lf 6510272597)) (lf 2072701)) (node (node (lf 828750302635278472) (lf 8265006119719660945432) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4094074917) (lf 103363622961166) (lf 4094074917) (lf 4094074917)) (lf 140202833862815) (lf 1157563659344150720)) (node (node (lf 52229017165839) (lf 8264952085320225423400) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115557187757) (lf 114359947362336) (lf 106115557187757) (lf 106115557187757)) (lf 9003074085041039229092) (lf 3293515)) (node (node (lf 88255274414894044227608580) (lf 138553766936676) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1468229559387799623) (lf 114361826410556) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 138554371768492) (lf 105563317338136))) (node (node (node (lf 10470137988) (lf 138552693194836) (lf 10470137988) (lf 10470137988)) (node (lf 103915460010125) (lf 8117306059743079727116) (lf 103915460010125) (lf 103915460010125)) (node (lf 6376087579) (lf 8781641085360360095824) (lf 6376087579) (lf 6376087579)) (lf 139104664395965)) (node (node (lf 120407194820755) (lf 136349643374616) (lf 120407194820755) (lf 120407194820755)) (node (lf 4362543157) (lf 130851414065166) (lf 4362543157) (lf 4362543157)) (lf 6510338081) (lf 3260687)) (node (node (lf 122608365592719) (lf 6862999537914772619308) (lf 122608365592719) (lf 122608365592719)) (node (lf 7084401006900703232156) (lf 140748226822176) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1071984270166999238) (lf 3342685)) (node (node (lf 8412526040113757855906) (lf 8191047997842755108872) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 745551) (lf 130855172161606) (lf 745551) (lf 745551)) (lf 1144045712696983726) (lf 117658213859356)))) (node (node (node (node (lf 1089541) (lf 116559507521576) (lf 1089541) (lf 1089541)) (node (lf 26940786647049) (lf 130851011411976) (lf 26940786647049) (lf 26940786647049)) (node (lf 184724396580942) (lf 129754184122416) (lf 184724396580942) (lf 184724396580942)) (lf 16980549861)) (node (node (lf 5704491033) (lf 5829873772398985314328) (lf 5704491033) (lf 5704491033)) (node (lf 131404458745999) (lf 114358605185036) (lf 131404458745999) (lf 131404458745999)) (lf 12839492372788973043740) (lf 1153061709118423230)) (node (node (lf 6241394717) (lf 9297969746852769595420) (lf 6241394717) (lf 6241394717)) (node (lf 138001394393243) (lf 130852219371546) (lf 138001394393243) (lf 138001394393243)) (lf 123709890896033) (lf 3440943)) (node (node (lf 10625756967207516225560) (lf 139650057355316) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 17114325151) (lf 130852890460196) (lf 17114325151) (lf 17114325151)) (lf 136904835899561) (lf 3260783))) (node (node (node (lf 4764852231) (lf 105564793733166) (lf 4764852231) (lf 4764852231)) (node (lf 128105521160357) (lf 140746616209416) (lf 128105521160357) (lf 128105521160357)) (node (lf 16376307922) (lf 122059079008326) (lf 16376307922) (lf 16376307922)) (lf 8389615675)) (node (node (lf 14429642899) (lf 94568200896536) (lf 14429642899) (lf 14429642899)) (node (lf 1369129474381414440) (lf 8707854071681992327180) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 53332690001951) (lf 14167680482238152835136)) (node (node (lf 121508719763613) (lf 9150611967044938924060) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570860077) (lf 8560289133987883630618) (lf 68723570860077) (lf 68723570860077)) (lf 15772442787) (lf 3408193)) (node (node (lf 1008911880453062808) (lf 9298185950421209350228) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 141300197728417) (lf 8781650068370359042084) (lf 141300197728417) (lf 141300197728417)) (lf 1639378441399517284) (lf 3383707))) (node (node (node (lf 1188972293469052932) (lf 116561118134336) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 59927477755949) (lf 8781343810401557757964) (lf 59927477755949) (lf 59927477755949)) (node (lf 6510272537) (lf 129757271130206) (lf 6510272537) (lf 6510272537)) (lf 68726792364093)) (node (node (lf 828750302635278472) (lf 8265096191712208519192) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1098981675520925860) (lf 122055320911886) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 1144037465621479638) (lf 3227913)) (node (node (lf 88521357615247) (lf 105564391079976) (lf 88521357615247) (lf 88521357615247)) (node (lf 103916399599773) (lf 103364830920736) (lf 103916399599773) (lf 103916399599773)) (lf 1892455) (lf 3244369)) (node (node (lf 125905692565667) (lf 6493884492663606050824) (lf 125905692565667) (lf 125905692565667)) (node (lf 15503909063) (lf 129754989428796) (lf 15503909063) (lf 15503909063)) (lf 13503584176538450182222) (lf 1245208))) (node (node (node (lf 1171471) (lf 139652339056726) (lf 1171471) (lf 1171471)) (node (lf 846773498580074636) (lf 108861046964236) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14832853147) (lf 9445777915210640457808) (lf 14832853147) (lf 14832853147)) (lf 9445872513900345000124)) (node (node (lf 981886983952629915) (lf 7822131141761518780444) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8120639529) (lf 9445777878926756741134) (lf 8120639529) (lf 8120639529)) (lf 8657838173) (lf 3227925)) (node (node (lf 8191210140627843104910) (lf 9297996777246626889772) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9298010295745849426076) (lf 9445624766435030515744) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1071983720075411622) (lf 3277151)) (node (node (lf 8412526040113757855876) (lf 8117288043145546956808) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1925339) (lf 122060555403356) (lf 1925339) (lf 1925339)) (lf 2056419) (lf 138548935098396))))) (node (node (node (node (node (lf 286725) (lf 102265185058846) (lf 286725) (lf 286725)) (node (lf 11342766215) (lf 90169080578056) (lf 11342766215) (lf 11342766215)) (node (lf 5436465167) (lf 130856782774366) (lf 5436465167) (lf 5436465167)) (lf 8389599349)) (node (node (lf 10604372102) (lf 139653010145376) (lf 10604372102) (lf 10604372102)) (node (lf 1433647) (lf 129751768203276) (lf 1433647) (lf 1433647)) (node (lf 16846119067) (lf 9445804952201567518828) (lf 16846119067) (lf 16846119067)) (lf 70927023726687)) (node (node (lf 18143888236557) (lf 8412471988117571960860) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526441) (lf 90170288537626) (lf 12953526441) (lf 12953526441)) (lf 8657838161) (lf 3244315)) (node (node (lf 35736342749213) (lf 9298023799943902789678) (lf 35736342749213) (lf 35736342749213)) (node (lf 4228243487) (lf 9445732852826087604256) (lf 4228243487) (lf 4228243487)) (lf 66527500738601) (lf 3457383))) (node (node (node (lf 2483134469) (lf 138549740404776) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128457) (lf 103363220307976) (lf 57727649128457) (lf 57727649128457)) (node (lf 14698586323) (lf 8560289146082511536176) (lf 14698586323) (lf 14698586323)) (lf 16443416757)) (node (node (lf 10182981059645553180690) (lf 8264843990133075312664) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 8781505959783715618958) (lf 130851279847436) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 139103053766869) (lf 70927023841377)) (node (node (lf 6241361933) (lf 9298023790048298139676) (lf 6241361933) (lf 6241361933)) (node (lf 137451571470490) (lf 108861986488346) (lf 137451571470490) (lf 137451571470490)) (lf 1153045214564941984) (lf 3309873)) (node (node (lf 106113677910169) (lf 8265105220901695832128) (lf 106113677910169) (lf 106113677910169)) (node (lf 70922862567457) (lf 103365099356196) (lf 70922862567457) (lf 70922862567457)) (lf 7449976939) (lf 3252619))) (node (node (node (lf 10134610055) (lf 105565196386356) (lf 10134610055) (lf 10134610055)) (node (lf 6789194545579406164104) (lf 78074720927756) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 122609976631495) (lf 120960238452816) (lf 122609976631495) (lf 122609976631495)) (lf 16980599003)) (node (node (lf 2214797321) (lf 7084360455804573614104) (lf 2214797321) (lf 2214797321)) (node (lf 864788446912544936) (lf 9445777877827245113356) (lf 864788446912544936) (lf 864788446912544936)) (lf 105784551419033653416149022) (lf 141304224751809)) (node (node (lf 990895282651873420) (lf 7822176178857304195102) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 35738221912093) (lf 90170691190816) (lf 35738221912093) (lf 35738221912093)) (lf 130307766132963) (lf 3260743)) (node (node (lf 1351717) (lf 9150593984532266614870) (lf 1351717) (lf 1351717)) (node (lf 7121298999747529801888) (lf 120958090969136) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 139104127639781) (lf 3277185))) (node (node (node (lf 756688309476966532) (lf 138551351017536) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 59927477723149) (lf 8117288045344570212364) (lf 59927477723149) (lf 59927477723149)) (node (lf 8120967193) (lf 140753058660456) (lf 8120967193) (lf 8120967193)) (lf 141304224719085)) (node (node (lf 10404369013426366930962) (lf 117657945423896) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1564857) (lf 103363622961166) (lf 1564857) (lf 1564857)) (lf 1843297) (lf 3244301)) (node (node (lf 105014166282383) (lf 8412724196293774934056) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115557073053) (lf 108862389141536) (lf 106115557073053) (lf 106115557073053)) (lf 131407277777123) (lf 3227993)) (node (node (lf 125906229469349) (lf 8559928836122088685576) (lf 125906229469349) (lf 125906229469349)) (node (lf 15637995657) (lf 1818718) (lf 15637995657) (lf 15637995657)) (lf 131407411994799) (lf 92369446043676)))) (node (node (node (node (lf 1106053) (lf 123155906297886) (lf 1106053) (lf 1106053)) (node (lf 11745419399) (lf 96766150443016) (lf 11745419399) (lf 11745419399)) (node (lf 7449862223) (lf 140753327095916) (lf 7449862223) (lf 7449862223)) (lf 8389566565)) (node (node (lf 1204243) (lf 1884262) (lf 1204243) (lf 1204243)) (node (lf 11142328850567662002214) (lf 8117360102938608271372) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 68725987057749) (lf 141304358887647)) (node (node (lf 4093878299) (lf 6641602571436743295004) (lf 4093878299) (lf 4093878299)) (node (lf 16711622825) (lf 103364428267546) (lf 16711622825) (lf 16711622825)) (lf 123710025212113) (lf 3211553)) (node (node (lf 53330676293663) (lf 138550143057966) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953575583) (lf 1343524) (lf 12953575583) (lf 12953575583)) (lf 1621361843598295080) (lf 3178861))) (node (node (node (lf 11074117765) (lf 105564659515436) (lf 11074117765) (lf 11074117765)) (node (lf 128104447402149) (lf 108860778528776) (lf 128104447402149) (lf 128104447402149)) (node (lf 14698569875) (lf 122058407919676) (lf 14698569875) (lf 14698569875)) (lf 141303956185273)) (node (node (lf 2080579607) (lf 7822131139562495524888) (lf 2080579607) (lf 2080579607)) (node (lf 35737416622125) (lf 8560181039900245147660) (lf 35737416622125) (lf 35737416622125)) (lf 1135030266232520916) (lf 70927023611969)) (node (node (lf 103914654638235) (lf 9371909845535072895004) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738222026797) (lf 127553684439066) (lf 35738222026797) (lf 35738222026797)) (lf 6913040483) (lf 3424567)) (node (node (lf 123705863938201) (lf 138551351017536) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115691323553) (lf 120957285662756) (lf 106115691323553) (lf 106115691323553)) (lf 16846266603) (lf 3187075))) (node (node (node (lf 13356032135) (lf 138550545711156) (lf 13356032135) (lf 13356032135)) (node (lf 8560118009301034123400) (lf 6936669403027247153164) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 122060220809366) (lf 140751448047696) (lf 122060220809366) (lf 122060220809366)) (lf 17114816699)) (node (node (lf 2214797321) (lf 102264782405656) (lf 2214797321) (lf 2214797321)) (node (lf 105564995944616) (lf 90169483231246) (lf 105564995944616) (lf 105564995944616)) (lf 140202833862875) (lf 1157564759124410560)) (node (node (lf 52229017165851) (lf 9150539910550412492830) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570745373) (lf 96767761055776) (lf 68723570745373) (lf 68723570745373)) (lf 134705812644005) (lf 3195211)) (node (node (lf 88255274414894044227608610) (lf 139653010145376) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 9445602264933327044768) (lf 140749300564016) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 130307833233580) (lf 92369177608216))) (node (node (node (lf 147337511141389) (lf 125358553464916) (lf 147337511141389) (lf 147337511141389)) (node (lf 103915728511117) (lf 9445453618654073847820) (lf 103915728511117) (lf 103915728511117)) (node (lf 1794139) (lf 8781641079862801956934) (lf 1794139) (lf 1794139)) (lf 141304224522429)) (node (node (lf 102814874558611) (lf 9371954879332323426328) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564823) (lf 122055320911886) (lf 1564823) (lf 1564823)) (lf 53332690051105) (lf 3162383)) (node (node (lf 105014032031887) (lf 126455112319016) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100905971885) (lf 127554087092256) (lf 139100905971885) (lf 139100905971885)) (lf 128108608413863) (lf 3244381)) (node (node (lf 125905692565637) (lf 6936669400828223897608) (lf 125905692565637) (lf 125905692565637)) (node (lf 127557309087880) (lf 2097280) (lf 127557309087880) (lf 127557309087880)) (lf 131407344877742) (lf 102265050841116)))) (node (node (node (node (lf 1335431) (lf 139648580960286) (lf 1335431) (lf 1335431)) (node (lf 1384489) (lf 120955406614536) (lf 1384489) (lf 1384489)) (node (lf 184724396580942) (lf 120958090969136) (lf 184724396580942) (lf 184724396580942)) (lf 16712114405)) (node (node (lf 14161240211) (lf 138555109113976) (lf 14161240211) (lf 14161240211)) (node (lf 131404458762415) (lf 8560136003903971360780) (lf 131404458762415) (lf 131404458762415)) (lf 12839492374438441861204) (lf 140203773386943)) (node (node (lf 51131384569883) (lf 6862999529118679597084) (lf 51131384569883) (lf 51131384569883)) (node (lf 1414197357364871227) (lf 120956614574106) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 123710025113761) (lf 3195173)) (node (node (lf 10625612834976808796184) (lf 9298023803242437673012) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 17114325179) (lf 122056797306916) (lf 17114325179) (lf 17114325179)) (lf 16712016103) (lf 3342701))) (node (node (node (lf 4764803079) (lf 136350985551916) (lf 4764803079) (lf 4764803079)) (node (lf 97318121808009) (lf 127552476479496) (lf 97318121808009) (lf 97318121808009)) (node (lf 134155184283858) (lf 8117459208518689669180) (lf 134155184283858) (lf 134155184283858)) (lf 136905574121656)) (node (node (lf 10268893319) (lf 8264898033328603856920) (lf 10268893319) (lf 10268893319)) (node (lf 1369121227842879528) (lf 9445669791436188024844) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 1135030266232471708) (lf 70926620958785)) (node (node (lf 121508719730843) (lf 9371954881531346681884) (lf 121508719730843) (lf 121508719730843)) (node (lf 33539064504349) (lf 8781587012478017601562) (lf 33539064504349) (lf 33539064504349)) (lf 15369789603) (lf 3522875)) (node (node (lf 1008894837821505688) (lf 9150593983432754987092) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 106115557171361) (lf 130852890460196) (lf 106115557171361) (lf 106115557171361)) (lf 1941613) (lf 3416479))) (node (node (node (lf 1188963496369373188) (lf 1523770) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 26941055082509) (lf 8191048000041778364428) (lf 26941055082509) (lf 26941055082509)) (node (lf 8120885333) (lf 130856648556636) (lf 8120885333) (lf 8120885333)) (lf 70926889492573)) (node (node (lf 87971199107208) (lf 105563317338136) (lf 87971199107208) (lf 87971199107208)) (node (lf 11363716799950966136868) (lf 1163278) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 140202699612375) (lf 3318163)) (node (node (lf 52228882915343) (lf 98967321215016) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557187741) (lf 120957017227296) (lf 106115557187741) (lf 106115557187741)) (lf 1062977070778040484) (lf 3342667)) (node (node (lf 95119098552483) (lf 136354877866086) (lf 95119098552483) (lf 95119098552483)) (node (lf 1468220762757849094) (lf 120958896275516) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 1957999) (lf 116558433779736))) (node (node (node (lf 11543879812) (lf 123159664394326) (lf 11543879812) (lf 11543879812)) (node (lf 130304812884133) (lf 9445471633052583362572) (lf 130304812884133) (lf 130304812884133)) (node (lf 14967087323) (lf 9445723872015111913552) (lf 14967087323) (lf 14967087323)) (lf 139104127525053)) (node (node (lf 120409073901723) (lf 138548666662936) (lf 120409073901723) (lf 120409073901723)) (node (lf 8120639541) (lf 140747018862606) (lf 8120639541) (lf 8120639541)) (lf 70925010329681) (lf 3326223)) (node (node (lf 7010483411371519295630) (lf 7084360466799689891884) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9298023808194401697964) (lf 8191246169420499304480) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1071984270166999206) (lf 3162463)) (node (node (lf 8412490009117514285188) (lf 8559982879317617229832) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 876623) (lf 120960238452816) (lf 876623) (lf 876623)) (lf 2056437) (lf 123155772080156)))) (node (node (node (node (lf 872488965) (lf 123156577386536) (lf 872488965) (lf 872488965)) (node (lf 57727649128485) (lf 140746616209416) (lf 57727649128485) (lf 57727649128485)) (node (lf 184724396580942) (lf 130853695766576) (lf 184724396580942) (lf 184724396580942)) (lf 16980549845)) (node (node (lf 5704687641) (lf 6420169582758764707864) (lf 5704687641) (lf 5704687641)) (node (lf 855780697969049742) (lf 120955675049996) (lf 855780697969049742) (lf 855780697969049742)) (lf 12839492374438441811996) (lf 1153061708313116862)) (node (node (lf 33537319477261) (lf 7084387479601361141788) (lf 33537319477261) (lf 33537319477261)) (node (lf 138001528610971) (lf 96767358402586) (lf 138001528610971) (lf 138001528610971)) (lf 141302345474209) (lf 3178801)) (node (node (lf 10625756967207516209176) (lf 9298023806540972556346) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1581121) (lf 96768029491236) (lf 1581121) (lf 1581121)) (lf 15638241449) (lf 3285391))) (node (node (node (lf 9597689991) (lf 116559910174766) (lf 9597689991) (lf 9597689991)) (node (lf 128104447385737) (lf 8781587002582412951560) (lf 128104447385737) (lf 128104447385737)) (node (lf 134155184283858) (lf 127556637229126) (lf 134155184283858) (lf 134155184283858)) (lf 8523833435)) (node (node (lf 10671546503) (lf 9150359763266782461976) (lf 10671546503) (lf 10671546503)) (node (lf 97318524526761) (lf 8781641047976964751372) (lf 97318524526761) (lf 97318524526761)) (lf 69825498701855) (lf 141304359002361)) (node (node (lf 121508719730829) (lf 126454307012636) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570860061) (lf 8781650062872800903194) (lf 68723570860061) (lf 68723570860061)) (lf 1053968771944571042) (lf 3547567)) (node (node (lf 11208532131) (lf 136353669906516) (lf 11208532131) (lf 11208532131)) (node (lf 106115288670369) (lf 103365904662576) (lf 106115288670369) (lf 106115288670369)) (lf 1639370194860933164) (lf 3408255))) (node (node (node (lf 10268778631) (lf 117660629778496) (lf 10268778631) (lf 10268778631)) (node (lf 59926672416781) (lf 87970325725196) (lf 59926672416781) (lf 59926672416781)) (node (lf 8120885273) (lf 130856782774366) (lf 8120885273) (lf 8120885273)) (lf 114852675792889672658288700)) (node (node (lf 101165808427144) (lf 8412670144302153367576) (lf 101165808427144) (lf 101165808427144)) (node (lf 134153036562613) (lf 127552879132686) (lf 134153036562613) (lf 134153036562613)) (lf 1008928926708973726) (lf 3260681)) (node (node (lf 105014166282395) (lf 8265096200508301541416) (lf 105014166282395) (lf 105014166282395)) (node (lf 139100906021037) (lf 7305757417884556427296) (lf 139100906021037) (lf 139100906021037)) (lf 61029942616135) (lf 3260753)) (node (node (lf 125906229436579) (lf 76974940848136) (lf 125906229436579) (lf 125906229436579)) (node (lf 15503777927) (lf 140750105870396) (lf 15503777927) (lf 15503777927)) (lf 13503516619794991923246) (lf 136349643374616))) (node (node (node (lf 1216014782356905990) (lf 125359358771296) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1062952877965025444) (lf 114358605185036) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14967070931) (lf 8781650099156684619868) (lf 14967070931) (lf 14967070931)) (lf 9445872513899808129212)) (node (node (lf 981886983818403986) (lf 7895918118056491204636) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12953526453) (lf 87971265249306) (lf 12953526453) (lf 12953526453)) (lf 6510321697) (lf 3277077)) (node (node (lf 8191210140627843072142) (lf 9298023798844391161900) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9298023808193998979228) (lf 8191345248612301635616) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1908841) (lf 3318163)) (node (node (lf 6912548903) (lf 9445453616455050592264) (lf 6912548903) (lf 6912548903)) (node (lf 1917146) (lf 127558113624156) (lf 1917146) (lf 1917146)) (lf 2056403) (lf 139648446742556))))) (node (node (node (node (node (lf 155655) (lf 105563719991326) (lf 155655) (lf 155655)) (node (lf 15503532199) (lf 7674584199774221926408) (lf 15503532199) (lf 15503532199)) (node (lf 6375989319) (lf 140752387571806) (lf 6375989319) (lf 6375989319)) (lf 8121131109)) (node (node (lf 11678113926) (lf 1867876) (lf 11678113926) (lf 11678113926)) (node (lf 61026184060943) (lf 130851279847436) (lf 61026184060943) (lf 61026184060943)) (lf 9224371956933029675162) (lf 14093889002893577404478)) (node (node (lf 33537319477275) (lf 8486258964412544385052) (lf 33537319477275) (lf 33537319477275)) (node (lf 12953526425) (lf 90170288537626) (lf 12953526425) (lf 12953526425)) (lf 6510223393) (lf 3277083)) (node (node (lf 53328528793629) (lf 9371810776238875213870) (lf 53328528793629) (lf 53328528793629)) (node (lf 8523341855) (lf 8781713116566119088160) (lf 8523341855) (lf 8523341855)) (lf 1621361843598311524) (lf 3539303))) (node (node (node (lf 303109) (lf 139649252048936) (lf 303109) (lf 303109)) (node (lf 89464347826477860678582308) (lf 7305757404690416893960) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 14295916691) (lf 8781650074967428808752) (lf 14295916691) (lf 14295916691)) (lf 8658034793)) (node (node (lf 10182981059645284696068) (lf 6346391613663047041048) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 1071961176664227982) (lf 140746884644876) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 139103322218709) (lf 70927023841345)) (node (node (lf 6241624093) (lf 8265096193911231774748) (lf 6241624093) (lf 6241624093)) (node (lf 137451705688218) (lf 114359544709146) (lf 137451705688218) (lf 137451705688218)) (lf 9445746397716005126304) (lf 3326257)) (node (node (lf 123705863954585) (lf 123158187999296) (lf 123705863954585) (lf 123705863954585)) (node (lf 70922862469153) (lf 7305757420083579682852) (lf 70922862469153) (lf 70922862469153)) (lf 8255283307) (lf 3408249))) (node (node (node (lf 11208351879) (lf 123157382692916) (lf 11208351879) (lf 11208351879)) (node (lf 8560118009301034123428) (lf 8781289767206029213708) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 118211661586583) (lf 122059750096976) (lf 118211661586583) (lf 118211661586583)) (lf 16980598971)) (node (node (lf 3825475609) (lf 8412526029114077249560) (lf 3825475609) (lf 3825475609)) (node (lf 97318457409704) (lf 9445804899425009385484) (lf 97318457409704) (lf 97318457409704)) (lf 105785658228184424664121374) (lf 141304224555201)) (node (node (lf 990895282853224588) (lf 8264898036627138740254) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 68723839311917) (lf 6936714450018637217824) (lf 68723839311917) (lf 68723839311917)) (lf 130307497681061) (lf 3293511)) (node (node (lf 55528357437477) (lf 126458199326806) (lf 55528357437477) (lf 55528357437477)) (node (lf 9445602264933595545776) (lf 122057602613296) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 139104127639725) (lf 3309953))) (node (node (node (lf 1155085) (lf 139650862661696) (lf 1155085) (lf 1155085)) (node (lf 103915728511141) (lf 8560009903114404757516) (lf 103915728511141) (lf 103915728511141)) (node (lf 1549291054145634328) (lf 130857722298476) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 141304224719069)) (node (node (lf 87421711769747) (lf 9150548914451132366872) (lf 87421711769747) (lf 87421711769747)) (node (lf 1515687) (lf 108861181181966) (lf 1515687) (lf 1515687)) (lf 6510338141) (lf 3260685)) (node (node (lf 122606352326799) (lf 123156577386536) (lf 122606352326799) (lf 122606352326799)) (node (lf 139101174472877) (lf 114359947362336) (lf 139101174472877) (lf 139101174472877)) (lf 128108608643271) (lf 3277145)) (node (node (lf 125905424130181) (lf 6051225685288554807304) (lf 125905424130181) (lf 125905424130181)) (node (lf 15638077577) (lf 1900648) (lf 15638077577) (lf 15638077577)) (lf 140203773485231) (lf 94568469331996)))) (node (node (node (node (lf 1204357) (lf 1294366) (lf 1204357) (lf 1204357)) (node (lf 15503581351) (lf 103363220307976) (lf 15503581351) (lf 15503581351)) (node (lf 6375989263) (lf 103365904662576) (lf 6375989263) (lf 6375989263)) (lf 8389566549)) (node (node (lf 221203) (lf 2031736) (lf 221203) (lf 221203)) (node (lf 97318524477583) (lf 8191147079233580695564) (lf 97318524477583) (lf 97318524477583)) (lf 53332555767837) (lf 141304358887615)) (node (node (lf 6241361947) (lf 6862963500321660567580) (lf 6241361947) (lf 6241361947)) (node (lf 16711622809) (lf 1261594) (lf 16711622809) (lf 16711622809)) (lf 141302345490653) (lf 3244321)) (node (node (lf 35736342732825) (lf 7084387492795500675124) (lf 35736342732825) (lf 35736342732825)) (node (lf 17114341567) (lf 108862657576996) (lf 17114341567) (lf 17114341567)) (lf 136904835916005) (lf 3195245))) (node (node (node (lf 90169349832837) (lf 116559775957036) (lf 90169349832837) (lf 90169349832837)) (node (lf 97318121824393) (lf 114358336749576) (lf 97318121824393) (lf 97318121824393)) (node (lf 981902380739747986) (lf 127555966140476) (lf 981902380739747986) (lf 981902380739747986)) (lf 140754200461544)) (node (node (lf 5838725143) (lf 8264852997332330070040) (lf 5838725143) (lf 5838725143)) (node (lf 35737416622121) (lf 8707754992490189996044) (lf 35737416622121) (lf 35737416622121)) (lf 1008927827197329564) (lf 70926889590881)) (node (node (lf 121506840682651) (lf 123155772080156) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738222026781) (lf 129752707727386) (lf 35738222026781) (lf 35738222026781)) (lf 7181492323) (lf 3473719)) (node (node (lf 123708011454621) (lf 8265105231896812109908) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197744817) (lf 122056797306916) (lf 141300197744817) (lf 141300197744817)) (lf 16040943843) (lf 3219847))) (node (node (node (lf 1122313) (lf 105565599039546) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034107016) (lf 84671790792716) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 118211594469526) (lf 122060555403356) (lf 118211594469526) (lf 118211594469526)) (lf 16846250171)) (node (node (lf 88520954929289) (lf 9371783742546483036184) (lf 88520954929289) (lf 88520954929289)) (node (lf 1482805) (lf 90169483231246) (lf 1482805) (lf 1482805)) (lf 123710025195679) (lf 1157564759124213952)) (node (node (lf 18144022421519) (lf 8412724190796216795166) (lf 18144022421519) (lf 18144022421519)) (node (lf 95507501207548606221221916) (lf 103364830920736) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 134706081079461) (lf 3244363)) (node (node (lf 88255274378863047984037892) (lf 126459138850916) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9445602263833815416992) (lf 1540156) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 138554371817644) (lf 94568200896536))) (node (node (node (lf 1206988891270258692) (lf 1736788) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 130304812916909) (lf 90169349013516) (lf 130304812916909) (lf 130304812916909)) (node (lf 6376104027) (lf 9445732873716808532038) (lf 6376104027) (lf 6376104027)) (lf 139104664527069)) (node (node (lf 120407060603027) (lf 125354526933016) (lf 120407060603027) (lf 120407060603027)) (node (lf 1368215) (lf 127552879132686) (lf 1368215) (lf 1368215)) (lf 6510338129) (lf 3211535)) (node (node (lf 122606218076303) (lf 136350717116456) (lf 122606218076303) (lf 122606218076303)) (node (lf 139100905971869) (lf 129753110380576) (lf 139100905971869) (lf 139100905971869)) (lf 131407143526599) (lf 3277149)) (node (node (lf 125906229436549) (lf 84671522357256) (lf 125906229436549) (lf 125906229436549)) (node (lf 15570878600) (lf 127556637229126) (lf 15570878600) (lf 15570878600)) (lf 139654017663150) (lf 105563585773596)))) (node (node (node (node (lf 1335443) (lf 94569274638376) (lf 1335443) (lf 1335443)) (node (lf 22542605918217) (lf 127552476479496) (lf 22542605918217) (lf 22542605918217)) (node (lf 184724396580942) (lf 122057602613296) (lf 184724396580942) (lf 184724396580942)) (lf 16712114389)) (node (node (lf 115459056910483) (lf 139654620758136) (lf 115459056910483) (lf 115459056910483)) (node (lf 131403519221903) (lf 8781496932788888633356) (lf 131403519221903) (lf 131403519221903)) (lf 12839366271999406669852) (lf 1153061709118554334)) (node (node (lf 2214830093) (lf 7084360458003596869660) (lf 2214830093) (lf 2214830093)) (node (lf 11585104751533025091610) (lf 127553684439066) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 141302345490593) (lf 3227941)) (node (node (lf 10625756950164884652056) (lf 8412670159695316156468) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12819226783) (lf 127554355527716) (lf 12819226783) (lf 12819226783)) (lf 15638257833) (lf 3162479))) (node (node (node (lf 1543626759) (lf 138550008840236) (lf 1543626759) (lf 1543626759)) (node (lf 128104984289445) (lf 129751499767816) (lf 128104984289445) (lf 128104984289445)) (node (lf 14765695186) (lf 8560280145480326545468) (lf 14765695186) (lf 14765695186)) (lf 140754200363192)) (node (node (lf 14429659287) (lf 8412471985918548705304) (lf 14429659287) (lf 14429659287)) (node (lf 1369129474381430828) (lf 8191345237617185357836) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 1826911) (lf 14167680482238421467232)) (node (node (lf 103914654638221) (lf 8486529180390187106332) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723570860085) (lf 8191345245313766752282) (lf 68723570860085) (lf 68723570860085)) (lf 15772475619) (lf 3195197)) (node (node (lf 1008911880453079196) (lf 9371954912317672259668) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115557105825) (lf 140748495257636) (lf 106115557105825) (lf 106115557105825)) (lf 68726792478765) (lf 3441021))) (node (node (node (lf 1188972292462395396) (lf 136351925076026) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 59926672416805) (lf 8559982881516640485388) (lf 59926672416805) (lf 59926672416805)) (node (lf 5839167513) (lf 140752253354076) (lf 5839167513) (lf 5839167513)) (lf 70926889492541)) (node (node (lf 101165808427158) (lf 9371810764144247308312) (lf 101165808427158) (lf 101165808427158)) (node (lf 103916265447589) (lf 114358739402766) (lf 103916265447589) (lf 103916265447589)) (lf 122610245099679) (lf 3178761)) (node (node (lf 86441664369572614550798358) (lf 7822257249148155150376) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 139101174472891) (lf 129753110380576) (lf 139101174472891) (lf 139101174472891)) (lf 1099005867797004452) (lf 3178833)) (node (node (lf 125905424130211) (lf 138555109113976) (lf 125905424130211) (lf 125905424130211)) (node (lf 1468229558850871302) (lf 122058407919676) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 61030076833839) (lf 117657945423896))) (node (node (node (lf 11544002701) (lf 1753174) (lf 11544002701) (lf 11544002701)) (node (lf 130303739076749) (lf 96766418878476) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832853203) (lf 8781650092559614853200) (lf 14832853203) (lf 14832853203)) (lf 9445872513900345131228)) (node (node (lf 837756402579759250) (lf 9372080980121890029592) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4362543145) (lf 8781650056275731136526) (lf 4362543145) (lf 4362543145)) (lf 53332689952801) (lf 3178773)) (node (node (lf 8191075032088930599054) (lf 9297969755648862617644) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9298023808194401697948) (lf 8560181050895361425440) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1044962122311188646) (lf 3211615)) (node (node (lf 8412526037914533249156) (lf 6936696422425988169736) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 876635) (lf 122059750096976) (lf 876635) (lf 876635)) (lf 2007267) (lf 1277980)))) (node (node (node (node (lf 73733) (lf 125355600674856) (lf 73733) (lf 73733)) (node (lf 31338833158153) (lf 96766150443016) (lf 31338833158153) (lf 31338833158153)) (node (lf 22549364817) (lf 8191246178216592326704) (lf 22549364817) (lf 22549364817)) (lf 16980549813)) (node (node (lf 5704687645) (lf 6641530511643681980440) (lf 5704687645) (lf 5704687645)) (node (lf 1071961176731410598) (lf 122055186694156) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 123709890978005) (lf 1148555359906676926)) (node (node (lf 51129505521677) (lf 9297996768450533867548) (lf 51129505521677) (lf 51129505521677)) (node (lf 104466222637210) (lf 103364428267546) (lf 104466222637210) (lf 104466222637210)) (lf 141302345375905) (lf 3211569)) (node (node (lf 88521357631641) (lf 8265096210403906191418) (lf 88521357631641) (lf 88521357631641)) (node (lf 35738356162593) (lf 7305703376888051138596) (lf 35738356162593) (lf 35738356162593)) (lf 16712016041) (lf 3309935))) (node (node (node (lf 10134560903) (lf 123156980039726) (lf 10134560903) (lf 10134560903)) (node (lf 101716705222793) (lf 8560280116893024223240) (lf 101716705222793) (lf 101716705222793)) (node (lf 16376365269) (lf 129755660517446) (lf 16376365269) (lf 16376365269)) (lf 8523833403)) (node (node (lf 14429708439) (lf 9297933715856727310360) (lf 14429708439) (lf 14429708439)) (node (lf 106114751783085) (lf 9445723834631716569100) (lf 106114751783085) (lf 106114751783085)) (lf 69825364451359) (lf 141304359002337)) (node (node (lf 846764701413228684) (lf 9150620974244193681436) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 35738221977645) (lf 9445732849527552720922) (lf 35738221977645) (lf 35738221977645)) (lf 1876069) (lf 3162439)) (node (node (lf 15235063971) (lf 138552693194836) (lf 15235063971) (lf 15235063971)) (node (lf 141300197695665) (lf 1441840) (lf 141300197695665) (lf 141300197695665)) (lf 1639378441399517228) (lf 3441023))) (node (node (node (lf 10268778629) (lf 123158187999296) (lf 10268778629) (lf 10268778629)) (node (lf 33538124849165) (lf 6936696424625011425292) (lf 33538124849165) (lf 33538124849165)) (node (lf 8120967253) (lf 140752387571806) (lf 8120967253) (lf 8120967253)) (lf 141304224768237)) (node (node (lf 32437673631771) (lf 9150539907251877609496) (lf 32437673631771) (lf 32437673631771)) (node (lf 134152768102564) (lf 140747018862606) (lf 134152768102564) (lf 134152768102564)) (lf 1144037465621479582) (lf 3326217)) (node (node (lf 122606352326811) (lf 8412670153098246389800) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115557138605) (lf 8117414157129253093408) (lf 106115557138605) (lf 106115557138605)) (lf 57731273252903) (lf 3293521)) (node (node (lf 99517413531813) (lf 78074452492296) (lf 99517413531813) (lf 99517413531813)) (node (lf 126458200121478) (lf 1622086) (lf 126458200121478) (lf 126458200121478)) (lf 13503584176538449985582) (lf 138548666662936))) (node (node (node (lf 1216014783430647814) (lf 1835104) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1062946280693858444) (lf 120955675049996) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16846151899) (lf 9445732885811436437596) (lf 16846151899) (lf 16846151899)) (lf 9335178535360133824700)) (node (node (lf 981886983952621714) (lf 8264852999531353325596) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12416622761) (lf 87971265249306) (lf 12416622761) (lf 12416622761)) (lf 70925010313297) (lf 3326229)) (node (node (lf 8191210140077751713934) (lf 123156845821996) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523358271) (lf 8560280130087163756576) (lf 8523358271) (lf 8523358271)) (lf 66527500755045) (lf 3342687)) (node (node (lf 6912598055) (lf 90169080578056) (lf 6912598055) (lf 6912598055)) (node (lf 5436465223) (lf 129757136912476) (lf 5436465223) (lf 5436465223)) (lf 1859795) (lf 94568603549726))))))
set_option maxRecDepth 524288 in
private def p27844 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5240da4e1f807e387a710c3ad052a0b2a70fc04105e10be62d285de844f35d402a82f9044d385e00f8e169c3b04e46d74e1b88ae015270cc0cb0ec2015436fc7390dbd1bae03486eb0e721d8420c4e178196015270ac5190841384e32d84989c23033427e819c9c1f00d46f941fb84760bc20f9c1fb002207ca706c0470532021a6edc16b05e133ee23b86008e630b8c39e87308e071ebc381476b99f61daa3b7cddb0edd37f6240816f1bf9382e112805a9c131b64371c7af0dc5381e0f182489c0b0e9c5ee4e03806a380600f8df2986730ac32a8c329bff11d42574dfd81f237ee00980849bf3192c34d4df78cb616fa6bcc01d1af137d637187af0db237ce06680549be30fd41f98d978cb6365a6f7c86710be1aa44314ded8a0612626f5c711032937a61d082b68e4f1ce43934ddf801a377a6f3c4230c013796066819a9bc718b41784d979b2e16fa6f0c01503e9377e00a81f09bbb03343e94ddb8f3a1b726ecc433092d375e066805a9bab05346e9c4f3194d3746064819c9b9f125c6e6cd9f0eb11e3e3c787af0eb1372e36c86f98f5e1be236dc7a50db6016a6e4c2ed07891c8636d87a50e41371e37387110339371606480a28df71e9437d4dc384060a7a6e0c2251b7f032c02dc01f00b536f60ca87018e021eb43854d4d88ea35326ddc7610e271ce43894db98b6216bc3004db7874206626dac08f014135be28b8d6e9b671a5426f4db18d1a17ba323c647064136be01480728e6f1ebc39b4dad860e0f126d5c4eb093136a628f84209b4f144c2104da58e721baa6d1c3f31a45368601e80868e231e743884d9f8f5e1daa6cecd851b3700340424d998a0e107a6cbc791198212626cac47509bd364e23a868d0a1e137a6c8c4ff083d363e30e86789b1b00746be4d8b8a0a107a6c4c03d0109361e3b7879d0eba107a6c2c13900e5360e00e806a9b030aec6bfc7250ebd35f61fa8d6a9af715a42f64d7980d21b8437187ad0f5e1c0436c80e3000e015a6bbc13b037535d600e80569a4b04146928d5c8e0f1e743834d738a0e29826b8c50716d135be34684de999308746644d6d8ad217aa6b5cd6100d535a613382c29acf196c13281290b7e32640364d658b7e1e4c3b84d6387620f041784d61993216fa5bec4f90a0e2df26afc4f915d51c963be872498f3059c26e4c758ec21dcc20b83f3092d31c66388c7509de13e463f4c7598e231d42738c7898e313c428284fb18e101e600780789abb008c08b80689ab705840b282f09ab3140420f4d57804601bc64c85bc8f271df43c94d5587f613726a9c0bb089933d61ca8cf49aa30c0416e4d4f80aa1bb637687ad0dad353628884b09a9700cc6a4c06b1a8f1b8c3d786d900a91d563aa83f89a8b01ac6a1c4171a831bac39c87609a7f1b9402b8d3d8f4a1b6a69dc5f50c6534e614e820f0bd534de3d7878e9a6b0c3c6564d338166035a698c0df062d05d617482e502e934be05981750e770b9406b43a98e760ea2696c30d0c6134ae239815501c534a617683cc9a4f06bc1e54d258dc21eb43808d23811e038a690c73f0f19347e30b8ce49a3b038c68dcc9d0dc134662cf87889a2f02fc211844e9a2b1d0c3d286f08f771dd43d687568e671eec3994d13872e0a72688c5450c01343e1868cf29a1b0e341e64d0b84060a9a395c5fd0cf51c661cc85ec844f089c171872b0e31294e0938a529a13190434b4d07821e2bfa682c36305fa340e30f82dc9493297453f810914911ea63d587a89a03186c33d472985fa0b720bdc7290f4d05de0bb82ed02f533fe0cb8cfd8dc633ee3d7870c8f47187c33d47858f461e1267cc619060618c267bc5310aed1cee39d87298f6a1ca267ac64d0d3533ce309863099e3188c16f4cef87321a7414882f094ef2f2c1318a7699db09945de4ceb8c760c52151c6410d310a8615082eb054533a605880d899cf06f410946fd8f3a1bf2672c4230875338e23d80f88d0305740ac82f08cfb1a042fa867c99c3191c1924cdf816e1566211844c8aab185446f43cf841614e42ba40dd8aaa17dc2ac40d581ba0ba406a43cb879e0b941e54cdd8c2e18d266dc2e505d6092a66cc9ab13ae1a9c4ec4cd78c4215423c5c38f0d350efe1df83af05e11b5636a878a99ab09dc669c02d00e9334617583c691d70c2431b4789861a18da21fc58d0f1e1ebc3c44437886e17e421f48e78bea17f421a424f84d201d2103c2070af1092612482e7049d237e186863491b3236446f88e708a623aa667c30f0c6d238e187863491b31164471845511b5116622c845f11b133362988574999718543174cc9804a09540358cc7856a1b8c3d7871e998b0bf41e44cc38dce33063ce876e997f00841118056997b16a41fe4cbb88fa180265cc5a90b9932de01d8cb5850e01fa659c48107f91c5e012871700d532c610d8caf806a015a656c6130c6532ae18383cc8e7f1eb439f472b8f761caa654c38b054d329e0628196994b00ec03f4c958736190464a4ca38dc232863d686ec993f033c1784c9d8f5a1c0264dc7030f5e1bba64cc7930efa1ba238bc1cf0dca1e9438b4c978a8216f264ac4d30d7e1a6a649c20705e10c8e1ca864d064532460eb81e70031323e18381ab01ad3236107857a92df27542c0896e9917081c2ba4c89816e1132118c24104620bc2643c04b07bd07860ea81e10031) (ReplayFast.packedGroup 6 0x3ec602a845b07a93ebe1e182cc9f5b1bd43b04fab829601f27d4c501082d3e9e72b85a50e9d3e963ab84149f47008465787391f431b7c3b04eaf803a3aba7cfc66909593e7632380fe9f371d0c3ad4f999a8201a264cc5bd193201aa7cbc01d1f2b1ce47c9cd4100d53c0600f8f009c6f106471b87589f230ad4040871d99421c727c7c30101ad3e362d485ee9da73b4c2624f8b804239da7c4c215058d3e1e715817182e202127c2c5310c011d2e3c9874a9f0700ec205807c8e9f1d0c3a74f8189e6054c207803b088613143bf8f7f8dea3c3a7abc0cd1ead3df634685ea9ef736241cb8da09ef305cc6c44f77850e0202784c0fd1e1203e27bac0291ecd32d62088cb49ee71954281849c9ee30bd43144f6f85de0a7a79acf3519c53dae7b580a29edb12c4257861d0c8618027b5c00700a93ca60478f289ed319341ca86989ecf04cc0394f6582de36227b1c27100e93d863b387449e37054c2768f1a9be700d400f8e571d1e37ca7afccc107f13d7674b8f0f0dea1dca789c0331e253d6e00f80331be61b6436b870319423c4a7acc14b1c893d5e0198f1c9eab1d0c3824f53841614e40e14f51817e11427a7c5a50b793d3678187409e973d1424b4f49881a1cba7a3c10508e6053426287770ef21c0c3a180e3000e0f52715c0851c56021a7a2c6ff0ee53d0e01e8e509e83115c0cb4f3f82e205cc1784e2b872e38aa79ec42b089d3a5e2768e969e770a140434f39804601a279bc1490f493cbe7978e0e9cef383c01a8407088639da79ac16d1e670ff407e864f06413cc623a84ac9e5f1b643718e4e9e5b077400c4f2b85ca05e2794c14d1e4f11cc0714eaf822e3abc6f94e578812395a6edc16d1bb53c96238814b01c61c040cb4df5806637d2741c47102963a0c0714f23802a07da790ce091c1d37162198dc49e3f054c0cb4f1d82a613cc78dcf0f1e33065c38886f29e2f01341784f0f881e3c3a78ac0d50f913c4e0a58da300f93c4604780a29e1f054c03e4f0d8076102c0a58105194701f465180689e1716a46594f098726191a657c223195d3c1e18080da9e0b03347294f038dc63572780cd3d1be53bfe275849484ef09dc01680709dfb09c403b46fd8dfa1b9a77dc6fb0e093be612a806a9d9718647654ef78c320b7277ac44307a53bce207815501013bc60b38d889ddf110c73d8edb07a53bb67068d5b1b113bae28e84b087a710242ae83d29dd316b4773c5ab0c0138c63138e309dcb188c1704ee3811e042c6954ee183e207d42a782dc9dbf0f5c76ec2850ab617b276dc7430ed93b6622183d49daf33ec3008ed58b5a0ff2769c74d0eed3b462ff844c9af716a46bd4ecf9ce63b3637680529d57103c7554ecb860618ca764c01703e93b1e18182dc9d8b0f5c68a8ca49aeb360c7048d748e2f002438b4e9d9d3a360a761c15b01153b0624186009d7f38fc14b8e0d02ca05846ad8231077a0b2a75ec5cb1d7719bc75cccfb07f93ade1c886469d6b0524759c10b1a453ac601a8d47803a04940658d4700d13abe70480689d5b16a413585cc9d57055403e4ea98cca1802753c6690b9538961358e249d4b1bbc371806c9d47086c06580589d431a7c3674d11872a193434f47858a923442171c78505c53a7e042804505e13a763728d3d1b7d3a6e01480749ce710447394e998c4a3542712c02b046a0b1c71082cd0522327c7124e9788de125a64fc0d1193d39ee2378e7a9d2b36940344e938dc201a2748c4c50b171dec3a241c78b16071c2c34e8f8e7e1b5a746c02d04d201c26b7cd6f0d1a39c2745c68d09b53a26047810f01c53a1e05c80bd00313a16650807c9d071c1c379807c9d03057407e8e7f8642191c2fe85f5087612ca73ec13900ed39ee27384969cf319542df4e778dae1cfc1ea4e758eca1db270fce1f00c939ce0198cb49ce30fec2f54e6f85060b32736c69f0d9939ae1e181b89cd3090c1654e67837a00623e0c7350f8139962df8e6387ee1262730c57119cd397e2408d6e9cbb1a343674e5b88e21cba72cc12500d9395e2ae83d69cab1e7c3a34e5180563942729c03300a9394611a80649c9f00740344e4d852e021a725c2310595392622187aa9c8f11cc39e4e45806601f2712ce2500c9390e12e8d829c83097471a4e3f852e022271ec03300fd38ee024808a9c7315ac1094e378dc638d6011806a9b1b01ac000807e9a3b19341ca83208f8f0a1c65247c582aa34ac3dac00700f91ece2d282870bbd1ebe2888d948f5b08bc11f82f08f5700ec1ea47a5809202123cec0330dc2328403f4227803a089a39ec0231a391ce61ff841888cb09746c6445988ca116239ac73d0e691cb63d5872c8dff1ce437f46f58e721bd23a6c7af0e991c563d787148f2f1ed43d947818f6a1e023bec77d0f8d1dd63ce87c48ecf1e743b347658f4a1d923a1c7a50e851cbe3d6872e8ea71eb43cb47518f5a1dd21fcc75107f11d3e3a783f88e9b1d341fc474b8ea60fe2397c74b07f10b8e39782e28e5b1cb41714d53825601ca652c40b1949166e2158d528aab166c2aa4e338bbe131c3cdc79b0ef71e743bd4d1d8216023c68e806e9c631a144ec4cfb88f233ea717c627111d38b622183f907aa1d343d787409c570a3c178479f8efa1e7a714c6850bbd31e623a851118f1389e2a085c29c4b0ef470f4e238db21bbc02a807d0186)) (q (ReplayFast.packedGroup 6 0x1262886c0810e3a0ada885c3a30cb21ae2884c11f00d9441e01490c685ef0ad417b82b6a20b094c6f45103827a43b2880c13300e13be60128ef88adb08b42b68ce6a1ff01ac87ec6e30eb23fba87dc6730c0143e623a90f89b831b9469e8dc0a1f3143426f50f7824601ba87ac253215543ce739828721e13f267e486f0a0df103c83750f18e3a0ad2876c02d21d943be016827300e938461d081211c2143b61398070a1d7046c65350d1806a434439c50e986020b622f0c0c9032d176e024875f0bc21e7c1fb85daa1cf0a5c6d050e58076395a871c433107937366e68498a1c30a5c7fe50df9e06107a0a7c037029e01f286ec6191aa13a167428054a1b700cc70050d982962cba6f0c00d1bc132be0108caea1af102485250d58a6215ca3bfc77f0dea01f26e5c0591b960282747ce8f00b1434e2028033083243467d080569e033c043ad50cf998e01b239ec4710e79404e80986ee9aef0edc6bb50cd826e09b403850cb8122056407c50c985fe0b62863c13700e143160908db6a18708ac0de81f0a183330c03650bf846a0b3285ec54f0a8e1802719c085010e05241428e328bc31d7c3ab879f0ea2131c26181490882022c1ef82850ab6178285dc1a30f49413e274904ea173100c2008c5ca16f196c2d28d60a16b0c0406c50b383fa158e2968562a163100c20d47ab88161eaa857c507019a42223dfc5a91fe637e41fe46898f7e1a2276fc03b19421cfc76f807ea15b09e403b50ab87420aea7bfce4900763dfc3a450a9806a110c74883d4a14f11c408480e2a07f0484276846f1c251eae39f8ca100761eac03e8441207d429601a83d6a14709740354d7d84ba35f2850c01d023e3cba84fc0bf089910f62fb843ca13b152c2e9509b82b61e9284cc11f1d2b126474a8772a12f0254217508f8a0e0334847841ea12b059c3d250938cd6174a848c3b3207708cc1664fdd88ea143c7cf4f17a07601b2025c04b1e2d350601180691a821ce2757c1331fb92e0e0198eae883b141420e499382221f12490cfad0835231628484f11705026e1c6817905d20f2204cc921118a026c04c48d19a8601a204cc0991325231646288a0913f0b4c44f48c5918a027c468508f9f42016a846c3070791422e17682e501b51fce3fc87f108aa1fca844c033080a3f3e7e780549e4700347914d49806600746a450878ff2117c3fa508587ae3e6c20c50838a0e105a840c01703ed41fe27b8416a0fb3c8c032507b81921f5283cc32d108941de20587aaa0eb1f243f5809d0fe124864508917013a2482839c405082d41c636d86e4a0df0554722506d8246302612f806e92fb134c1cd869c92eb2b3c578854115dd244609e8070921f113446c4041837a00ac02080188693212c430832b10a90ce61a283490672263a486c90f066a24341958910866b243c197833512e925ee1358ff692f330241328bd892e713bc20b490f921e25cc1a0897892ef41b44be8977065625ea836d06d12f20cdc4ba506d86620d0c4b9506b84b6095c5c550699852096c6085067821a2c72058c0b501620062832c40500fd353e20280331a9e01fa831c13b0cda12d2830c21d12d5417e2a08aa08f8b3274650840f0f891c1e383875ca0bb151467d505b8176006282cc56f07bd415e31282dea0ab02e400c4ffb8cce188425a47bd8c723fec32e87970f79414e2028080a0a313bc827c4010839413620284189ee3182c7b8504b8b0624f2824c7330f6134ae01089c58066015a4dac11100d926c664d8d2a91b3236422c89af935e116c22b89b4935f26c423089c488b3118c22c845d135d411e2c88cf6a08b159467d503d886640f2821c5a508061cba820c1490882132281fc14909b940f609290112077330c24b503988de10043a65037872e0a7a81ac4f9082d3d6e0818f5aa0331b8c650901900d140ce22184e7135d40c60148f62a05f1a14263502d827a40ae1368076a05336943d04d619ac201ba813c3b7059140960978ce2a04712040af84dc9d1311c47445021886639ea80fc685126940760ad8084a037056c6c44e819d0203e280cc00100f9405e20b90158eb2404e371901180460494034500f806a0f52789c0c50206023c05186f719423274789500d801a004c23d813301fa338c03884b107260d743234d3b8d3a1a5c1728d3aa017083c2ba5009890203ea803c01904120bc2321c6430c8a0ff2802c00d002a07e2801c29b2003059404444af827212ba46fc6d10d9e184c46f4c99804a150464c4fff8a3610827fec049010d3fee31c86869ff3101420c8fad00fd3fde2d485ce9feb190434d4dab88de36aa7f9c47507f93fc6012826300d53fbe20184189fdb3eb46524feb9cae3e6c39c4f99823e3e647d44fe987361a7a7f3c4ff08293f962178ee6849f00b41274fe38b52172a7f0c47509b93f7e1fd85cc9fbb11ec2574fdb87f612ba7ecc50f1d153c0e78187589faf369463a4fd5803a3f4e08f80689fa3007c707c3ff0a0e383c7e7cfa1082d3f3609c8efc9f9711ec07e4fc99a7a385a7e3c0351c2d3a1674286d69f8b044c23884969f870fe47e0ccc109293b9e2e985cd0c863b9a7dfc23704d60b327dec2e50c8d3eee73d846f1ebd3ee6334851d09623ede1fd85ca9f6b17fc2d94fb18dc63ec43ac84169f6300d437086e50e7e34f47d84e19803e38627d9c0cb0145) (ReplayFast.packedGroup 6 0x86c8388ef8a48f103481f51e389e6478a7a0c4531e8135be0b38d6ea48b00f48c98eeca37312048dc51cd825e4732921c3a7033949062c28938998f331c8515233880648ca91fc13b096948f617e82f0a47709545cc50c7805a431a91ccffd041e40da918d2311aa54676206919c8147032c08780a2a46f144423a8db2a46b17a42d052338b4a1772918c00d203948be2018fa4a45b3e6c76c522b8f1e1052863c273218d48a618485a0a44f056c81252258eb64142911c62305b9488674c82dd0c3e12d290fc4ef10fd48767fe87a502ca356c803820f2437166c1ef5193805603448c945c38f1e170a90cc38b078d485e1c5829e9b6b041c06282d31b691dae32d876a9b7b05346de8f28a42b15942f5472f8b4a102439752138742339e0648ce68e471c443915211871e1a72907c64f064948362b883dea41711b426f5209820e0672903c4f9083d48162b483dea40716942df520184b6196c732c1211cc918ae31585a0a3ff17a41ef51fd8d0617ca8fdc1bd03ed3dbe1768f6ea3f317fc2a851f78d1a143c36851f5812200628f9c3ff0802307a8f8c003214d47be0148daf00ea04f413e51ed883247ae6bf82b4a3d30bbc17380d6a3cf0bac0bc51e5847208ac17851e3888640fa8f0c0b305e137a612d8de881e302e407851df87220a7a0f8c01703e147760838db6a3b7096c6fb4dfb82de37ec07f4d238206348a24bc471092d47661428ffc8ed706743b5849c892f042424b51d78166024467151d5853605cc04551d3a0861d5a0fdc22d03f54746099847b0965339e08c819c8ad715ac673503f829a11cc2624d65a07e196c6b251cf8266473623d80fa9da711bc2768ed2a06f1e9481b8ffca3970e341e240f1872603c40bc51c9826205e28e3c3a70575471601e804907dd470e1498089071a0b22580c10b022e04945804f2d83de3cb2764c00f1d91470664683e10ae946fe07e80951dd146f6661806e82e301140b851bb88e2044c24c51b982de46de045801301fd46d61db837ca3670fec2e751b1808e38aa8d7c293011146b602487a502c238aa8d5c04907bd46a6092812316bd469e201841ca34b0a4c0b2808aa3470ef412082cca34309bc33a85d29f273e4c20c4b8589d213fc5c24b7f824a2dfa82ac23f04863ff4149828f0f4a439c01e918507be0f3c82a519f84de445274bc11f1d2d4676239872ea31b08cc8c64f87807a3e1a8cdc50109ee2fea63fc4f70a1631fa8ccc5ef0d06131a8cbc16f01094656097815b1bf6338a8c9c23900c90ae614282b89d83121476051918eb2413a8c7c62708d5463616b81f2a3173c0c7f750c386ea04b41934e9f8bea17ec2ab4c939ab63a7a05ec2970b52430c72685ef058e0b2404480bd07360c14649518987be0fba8c3c14106e5461605f82f0a30719ac7fa5181858e0b24182824aa2ff19d409d8d4c9c5310347145055807a1eb40309054a2fb0ecc16650b78d0a224a854c521036d1f0620487c09fcf099485b4e8382123a0a792c1091e493d1e2038f4699eb342467a4d8d880a36327bfc40721510ce62058f7e866b0ce419a4c9984c6326217ac4031fcd05ee17a817a9c93102c7244f13803e3c4a4dac265136933b612e8cec88b3030c22c50c3852e17b2305c38d0c1542ce01590c2a0c716048594e5f8a3a418a0afc15f1cbd44661b0911885b70d8c16d50578602415a8bdc89710ce45e63588898a2ef0edc166517585ba07ca8b9c515084145c623d812f096145be3ac916d8a0e41ca8b5c67522c145a623784c4a2cf052407f47bb8f76131a38cc7190bd544be015912ea2cb1bec3875163805201c2852c3ff2149458623d81350965457e096831902ba03da8aec15f090204b407c515b84f201d28acc0070e1a1be4051515789e6110c20384c49a2b14342104cb78076102c68a8cb6a2ab362481b8da0a2a71d648a8c4052069453e2ae888ca29b15744e7514b8a0e17828a4d07f0e0e3ca270dce1b07a9388e0198e22a28f12841fe514584620b3283fc40120fd450e2208468a28300cc787513f9ede05e279ac13308f601cc0078f349e53040c794513d98ea1b7c37f8f6a9e23040c788513b8c2e18ba846cd9f1a6e125c1fb85bc9faf00240e74f89850a3e222f8c5ed0be20e6c2d884d30d353f2601a8ed89f4f00d4370873f1db136fe7d08dbe9ee313e4808812508663f5a7a4c2230042434a3bfc153081e13b4237877e8bb310147d443f980663f2465a43d9888600ec2d2841108de139c3aa83f90e9a1bd43bd874109860f642ec807e8f8300ec7d3468788de3d2231fc25500dd182e0d2908c86bb0d7475b4383870618fc18a87c10d0d05ee305817b1ee144e66cd80729ccf01347334ed9880e3b6267ac69d19ea0e3c1bc51378bce0ff2314c63b0cb9181e303858505f70bec3145135817e05fa675c73319d544ce1c8829c8c17182c16a42db85fa187c16d46c58d8a0c24656513182764482897c23503e944b6309862ea2570e6434e512987220c9a893c3910bdd44967d68ef2a2470e647fa51218cda12c288fc62519c90b7e17f862303ca0b7a88ec619223900e601b80390e5944761818634a2370c0c30c82da9dbf102c76f471b84d6173a146c72d0e360a3288cc6250e51445e33585cea22b19d42e751138c4e220268acd151cad1dfe3bf84c4a2230d941e5510f9b3e))) (q (q (ReplayFast.packedGroup 6 0x29e46ab823f07a70f8c5ef423f96a2355c6d0828f21ce0be41e8857925e20a4c11f8be707a63d942ae8d151602050449e43d397ce0f4c128927f17d22f94210844309e64b7c7a392e7161d0f4e1e98be49aaf29e48418be098930be45f34a9b9cb61da23a1cef50e86489211fc23f12732e341318a78847f16d417c80dd007a24e411f90551b4236241428e2b1cde02cc6244939a5e20be449c8a9b08062f9c6ab85411e9e1e546d2806b14f1355e7c98a6e92730f8c17c8da1050a39bc2da80dd127231268738da1051e15e46248541139e23bc2ae80c916c931265508b6d022e355a49ccd891a660c3c05982f91b420a1473790e7051e15e40a482930b6a037449c8c4902f139be97885a5176229bc5a48ba9022e10242ae806f20521772624cd151cde2a846288c2d8e7a2cb249cc2f9185a36248738da1051e15e49788f6512722ec45378b49175e2ea41e9c117088601bc94483d2927334cc1878301029216d406e8939189239be2a0896b139e160c4e84c498b4a31226abc5a51cde355c769c54117cd24e609a89191cde045c5b6893916c939be5508a9920be453249cc5412299246649c890903922462624cc3d16da316462884091da530b66c48d33060e16d47374a9b98922a6c5b38bab0a82045c96742f9807a090c616802900ca0be48d28d65993e0a3c6d042f9848630b401e802900ca0be412892db1b110be6616903105f22fa24e1c0270232359217cc243185a00f4014806505f209b46c4917d1a650be6121803d185a00a403283e721ce2f844e191971f0e36841738307061e090c1f282f9028636ba17cc28508ea0be469b8f4f0a7e1684948857a85f3100c3ac8799082a469c17c84e50a0e1a0c3688b72938700f401483e704860f940328be1018602dc5f285a500520f944e18f7500e6040496b8b6522922c9296bd0510eb21d5c37c873f233a3b645838b1f0002001c6b2c2d30141270e29189c316ca30a46b28c38938713bc22189c2816f02dc2284c2d94f24bd49788c2d21fe098c5c64c2da5ee2fa453c83e717c200f495790e71de246949788243185a0a3c64f92f925ae49fc5e7812300de1b8c3ac91a717d94be601e91a5051e324a616c24305960ef4616527f979e097c5c64c2da55e0b6401e8ef10486022c16382cb24fe05240ad8251034230b4091806f12321b8c1698759234e2eda616cc2d1c8e2c7a97bd2ef25eb0f9c5f052f384de45f2978c023004e29ba977ca792107100c5a88f039e06420a95dc78f1e9d1de6221814d207e11cc08387770ef21c0c3a192bb01c54bb6117823f007a469464952eb99824082974cffd07d14b5e1e192d6a5cf19d48d091610c424b82769c4431da50d561aa814701f14b7696e8d88a5cb0c2446c52e3952a041c53352e18b9e174c2d585569643042c59052df8a4a0ee496a92ad0cd6155474f8e6ca5bb3d0c11a826b25b702cc96482cca43b058490e4bd997b22e5a93ec15b24f91cae2fc872aa5b30c4417852d78c5a0c4417085f50c3e39b296ac26f25394b4e0598178a5a303fc07c812d0641492e33a924aa59f098c2d28d56a1f719b492546638cc643ea1aac0ff01f20d541ad82cca3af04d48eb4bf197e2098c5c74c7f8a0231fa499c92312661a9c49a46798cf24b362fb85b296c32d845e952cb88f604fa964c30701ad4b1e31084350bfe155a962d0a71d91463e282918ea58713ec8c7435983e63b241ac50a7846608a417847b582961ed485352c182923a1295fc35501fd2f6612f8bd8a57b04ec1db826f0cea0df48d082df22ed4aee0038ed8a573401c10682f0a56f0b14959c2e725654ad62e985cd19720b3416385ab0d8a32342d052598a1a4962959c2e5054d1a0634080f896c32f7428584f516c14ac638a81caa55f090c13791769dcf09bc2e986711dcd36ae32c8daa9f630ffc7d852ad84de424a955c3fb09654aa66fa8068a54f196424e52a5881e3a126ffc50d1bfd4a8e10785a09fcb3f7c7f24191830e06447424f89938a3e2471e525189ca4942817c41108e6055481752a1871e17ba94fc45320ed45be371916ea53b0ee4166529b822e3502945c045071a4a2a94cc0fd012a180294bc11700dd4a5611882c6a527098c5a252918a6e0ff2947ccad0c66185c259528d87660b2a945d23d03ed391636f8e529a9701ac37187590dc232842028d4b1c8a062c83952898e7e1b82943c0cd0a124a160828cfd832e33f4034456b808e15aa941c6c31d954a0620287590eae1d6c3718ca11a7a393c72281831ca537be3418def0d561ab4440527f878639a292bd2571cd149f609681b2a4f7121c1fe527987860b2293bc65724054636133918ca4eb48cc939c79f24e31d7c7f7526f876e35a2936c655240549ae09d8376a4d3188c6a852678bfa19da932c04b08920f7a2ddc5a50b75498e0918c369d0b00cc742526188de125292fd1d31fdd0d661ac80fca4bb1954448525b87ee125292cc4750f55495e16383b70505493e1db924ea4ab0f6c46c4227880a3e4a02ac41100661b843728ca11a7a01f403f822700a939861488e60a4a73b0407f5251829206da70fcc9f1c3d493e13382cc9fcf04a47f3454d8a9a187c0f94227815a0e141448226a49b047c6f6c6551bd9492e23d81350961386e01a8e1a9e6314347985249821601a290ec03d232600ac778921ca0e3) (ReplayFast.packedGroup 6 0x12ba94fc73f253d3b162f785eb050a156c7624eb3880e00d42778eb2a6e713c423990e6a6e338348018c92a6df144c5eb536d8eb2481a8a9c6e322a51ed63ac87b50ead3a8e0108ea2a6d7089484752eb8a8a4baa745c1bf0ade3a2a9b4c66923663baa9b3c70902ad34ae10d8d2a9f9f140400f80c51f9d4d9610d908ea6c70a1c7fc4e5388323e8472952959c9a011414b91c325294d8600e8f92a6bf1d6424590b0a6bb086c8684fcf87fe3f3a89ec01f09f2032c89e535b8b4a1d2c7a741cf84ae073a9acc71905394d5e2b48cbd26ab17ac38c8df8887b17fc21e53538076351a705c6ed1c153dde2088f769bd737ac37949c18caa196c5ee49a3937e268c35389c0a477097491d53518c4e26f272ac43310dd10268728e550aba169420485dca69f10cc60a534d963a305c0aa8ae0a6970e6434c505fa0be29ba9a4c20f05e12ee612a825d17714cbe5bf829ea2f710cc54e517987160e5c0dc4cd9a2f6336499786ab22f14d1e54c803b14894d1612b8a6ea1e343c403f534389e6178278dc11b1e3549260aa8e8919363e0a604d011024a302236fc0351f921d2436f8e16a45b1a143f051578bca083c96b4f5d9d2e047c7ae8773000236947e94ed988de13bc81e4eb3a45a105a68dc0231d66346c924458b9db2162c8ab534187424432775c6691dd54cfe000811b000e371299ec279122144f6219913c8f6b1c0c65087b480ab1b846508e7300a94cee0988dfca673465c0b78dfb008e477c044533782de137a72ec5171cb93e1623e847f07f61a347fb85cd0bd619947c253358a023ea43ac8d9f1a6e4802999c279221319ac7fb4e7984ba442437486e70f26330473c83f7249947fe26a91fea1db00740374539826243b2105c20b0a7215da998c14b1f05398e73185c09d23103c2218e9120ed247648e825904aa2e9248ecc0f04be2e72486c43318551aa64a189410d5224ba19ac90d066a247448a832d122d247619f8333123902d605980b501092936549810f14992206638887511021154435532f8d462192996cdef11093a2e2d5853c9a2f11d47458d171b254cae65a8fad083d2dfe04383970109299e9958b7f14cd4cae08d811715714ca626683fca64f19a47fb53258866314a6a5c11300d1064600e819104a2352a921c50324854c8e21580bb012d4c8630b8632a63f16a45f5531d804a089a64cc02504c632641fa8f92a63704dc13b5319880a38f298bc26b046e152c0f9523f8cea48fa98acfef1f5a39ca989c13721594a062d48ff2a0e3091c0325027825636ba80cc21d0569248e137902691a7032c83848a18eb21d5c3718ca11b1920fe287883e831700a48ad4187819a1f320c1c1870316060c491418791a6061c4504845908a213c19b88648e3b1c746f44f898eb240643ab4191880a00749408f89082e0644727530da61a4c463ab85d8a61f040c8a5530d994232743da530ba2de3572984c65b10e53e2600e84050dc21b946508d3d1f114c1e11187cca60b03143e55303852e16a42f65301829a11cc7bf4f0187fe00d47808fa8a5ff007c8574dfb890237ea83dc43320f52496492833712394bf63088628a5f7141c42f52f98fda1fac19587eea5ef09e403852f58ebe362a976c26f046e152c84e836f03e54bae2a48ed6a5d3041458f52e78e16065a77ac1211de91a4636986cf0c5a1a4417852df84ca49da8a1c55b0b06450c1ef52dd889a17f47da52db8ab212ca96bc5370ae93cde79b8196a59f046c54e50d5803a43fa82ec54920b9081e10390d5079e07d2965c26321fd4ad60828b288eeb1dd43ae4e7f846e152c95a40fd82663d9c23d800f01f203f41c98e7ea32340e48c852978a820984938cf4f0f2649c27aac23f1ea94a461df82cca4430c04910528982de022a936c48102de13723c7c65309390bd617a878f24d9489670b8fa11fdd45f633485d2a29b4b2c25a50e78812110c7e486850e8a1dec2615055890205bc07c4f87873a0b327aac3d107d537b623881091bd93d1e237874f8e9e3f222ddc6550b753a3e136813100ed395e01a82231d1e395a7a1c1271deb196c24e4ed1886e39be21987d49acb11bc7bf4bb18c3e0b821e9ca11047f2ec41e9823f1e86033c01e91931c55355e66a8be887a708fc11a83d31e8600f453c8e8d04d202140598c8f05991e661278a7887a72d448c5879907a62f823cccd6516a208fc7a18d8901663684142803d046a38ac96e830717d2157420485a50bba1e643718d5704a20b326b2d2f517cd355e0119296847f08fc5d84c49824a3964604d2eb0dcd2ec68738bea8e0f150444342f982220094604423f807a08fc8d282f900524bb46b2806485f30be41f18bdf14f208fc6c4814920363bc46248be5161e3bd42398f551d650be617c8be114f208fc38387a517bd1c1e778814902b62f94587905108e61c1c75942f985f22e661e883e893ab391c596423f85f200f4873823f206200a47378b991b42362474d83e3051e0af45d480dd176215e4032855d12da34cc18789cf0b0a27525ccce6f047e40c45cc8ed11cde08fc17c803d17560fa49748b4908060a1428380c9082a1d7c3ad879f0eca48cc2ad83df088211a42bf8d569da339bc17c8b969cdf39bc11f903117d139be17c823f17ce15046abd03101ba221a49ec3cf03863b441ef45538a6616cc2fa8552847f)) (q (ReplayFast.packedGroup 6 0x12e417583c5034a204218bc3811a610bee18080d309720bac1e281b1110612f406fce9910e60c0406984b905d60f140d88e9910d6241418080d309720bac1e386a1078a069471c8e9909220bec4a689a10702037c19e863b062e1cd43dc82dd0c0618a217dc90509220c0406984b905d60f1c35083c5034a38e474c8605120e0bec2c282dd0c4626e217dc6a10922181417d87a70f2e2144314c33d0c51241e4a289570702037c19e863b270a18a2482d0dd01a612e418082eb078a06ac0d88e9914ae1fd22bfc57f121624ea2bfc937120a15fc48349378b06161449b4a97807a022a52bca570fe1299e3fd87fd0d461fe2496c2ab0fc912e625c80d31d3224b41e581b103561fc4765908694af117c3fc492d8602358c06b44b986022c8425c481589de2df2305c60b09822da40838b288c1730ac58f810916b51306090811515fd12e6080923d071a182c71c8e9906020b7468292210bf2123c26080f72012003c0398c8909722f5c0918ab68983040491090e925ce24fa247c101125a123a25ec45f112912e626084bd102a12e44054a4d97ba2f5c27a8bd2897b12ec25e887a9287021414e4903871a05e243ac3011641084e026920c83b31a8c4a140d386020364069830105ba17e404b862321d2017c02e80d7075a084c0ec801881a70c0406980d683d308fc57740d386020b7430c85f50bf2034c71c81b1075a06940d583c320121a6c644890281a707a471c83010202293443a8a57164643a416e80d31e0e299c31183ad214e2a5a591c1011645295e0808b2310ea07a452b81b10202488449f4f0786024884590c1b101ad2a5e07b8ec921d1294e0de81f490eb294c180922310e9294e11b90e890eb293418088750b4218648ba911a90eb21d4526c1011f1e06c459192211c720afc7c781b1075a06941e18a53127f24fc52681251641293649f8a4c94a7094408091cd01f640241fd8df921d2108459185ef04d6294c783812717a62f745ed82f5152d3c1e55e8ab7216e2afa529c12314a52c8e74690e896072a540928c3694a730ac0928a9090eb294c16344c1910a21d4260880c94af2c0c9718a5696073c1c591811d16053c1e088810516c530ce7838c3317b53c1e32c865718a507a62be911d03d125be73385749113250482589088c170e3c91e40d38c1606941df81bd01a507a644490e912de0b1c0f481eb110d2226444896f14a620846a8c5831119294e1c5820f2479036e0d880da911307a46a88623111125be87481e5110e07a687481e9045225bc1d68b8892df07a487482351e0d07a60f48f8e92d709945e7493f8246043452942138602036464f81bd225d07a6874853f126a0eb491e820f058e09ac0f48211034a06f40d58e8d078606c42be83010842084c16e8d05244217e42fa85f70d3215cc73383db012e408c4b5893f1207240c3548c5e92d72f745ed8bd317ae13d461989ca927f048c0938a9c921724fc2c0890a926b25ac4b789d0925b124c248886a92570e241904903920624b449584c1126924b625e84bb1259240e47f88fd0972240a9cec047010938e6180838905ba17d4190448d891e1fd424687f08ae3049c494448f8ff621cc24788828427084c71c857107d108161ed844e81a70c0416e80d30c4644ba100c2050401028e00f843301454e6e80583dea5cf00b40394f3982023ce27cdc7391f3641da68dc4731a354a160a587c525cd3a4600e92849beb00746fa4d5582a613b42378e9093b3189c4ec45e787f6138c6aa85e70732144c34c51bb804a35128acc4fb0caa46ea70cc0351c313c760a98f1d22b24d0a952c15325494e6638c8ff4992b16a470682972606411c04485ef192a172a762c03b08163b129cbc62f1996184c2e54dc79faa047c6e35311880a052c03e8ca126214e560a98f768403080400c4ba1894e10da515c6490d2d074e3d28085008a11420e6c309251d00160e980050399282651f8ba11456282251fd3951842086c51f5395843a088c51053938a82314293dc473029a162a3bcc4070ef13d1e9c98b6c8a6b14d40e14e638bfe17ec2434b3b9b3e34dc73149cf880e3d1a29dc1c30bfe17ec29d927a91bf237c165496d82a6052c59d496b939e25ac2bf896c939f16142c189cea7272dbc2a08b48a723013c06d538f83922e5a9c6c2eb05ca0912986c40526194e2e0b1816923c948be2f785eb041e15da845d08b25a53b8e821922e9cef007473b4c9b9dc6326c8374edb9db640829bcc08f08e2007c9bc4f6b9faa1b9437d8d3d018a045c2198f6aa5774aec8584edf823644f23d5c7ab07f63b7a9c4c0c91e214e1e14d808aa70b412418b4b8985fe0bc253bc5911999263e1a5833b131d264653b8b88865b0cb41a3833f13214e0e17382ef01b54bf67878fad20fd32c60108cb09407280c8e0c21b145708945cb4a0394560874501456b866e4bf2116c22d0ad52e162808b84a123099c84849af841e470222cc459135d1ece20887b2895f14442574e8b8a8e3a2a91bc169246d4e060068f669e7b09ac84e40bb81763cf2719c40d1c65176e20685da9b97007c6e54f6b803e3daa7b6c3fb1ed94dfe32483fca6fb25f48958088a6f703242354e578042395a6facdf51fa94de62198dd91e8a028a6ecc4f91bb14dde37193758eb2107a844c01f09f2032c844497388021d5c4b944af88ea) (ReplayFast.packedGroup 6 0x15ce2b9842114c9191662f863b9812315a2b9c61b0b92171442c8cc703ce0ff4321867b217a120c29291770ae6042c4ab457383ce186c42c86430cf61724663852522ee255c42c8643198e17142a585470c763e3c2b9852519960ff485e8483084a191423684e50056006c32987f31d2a42ec6278b291462326c57545739d7215ca7c7c02b001a152c2e283fd0c8a4622532c02b0a960fc252fca650232297a75cd09f19ee17aa663c5c507fa190c23e90bc911311fc85e48598a8e171430d8eb88d7b12842558f088c7719040f781e7005a006c00685470a9617142e4861b217a18ec35e83fd090622246fc885907360e649c381e70b920b14015854b12ae28446638f8f15c22c7464d8c169f1f08944104cc795de316464d8b2c92af00ac016854b154227744ab8a889113194c33586690d7e1b040a2893f06460cd45eb8c2b15221e042108bd28d7b1904016800f0d7a34247f4869f1a2219ac33486c124a6331c0a2893f066a222461746bd8d7a33cc17282a28c7718ec1fe4957844a079c41046458c8a255a722c3cf199a07da663c2eb0d1e15d2108c043042215da3a4cfc91c8a1d22549c25d06fe0a1c0008cc6951b0c2c7c7460f962a183c54640398072480a532d1a914be049c5324a5f94be045c08d8a9294bf46a452f403f807e47d288dc481266d0e361c6838b0111441e0ef90c885830c1416083c69b5b06ac6d650f3860a0b041e250f1803a3a52873c4750961437602583dea16b042c5308103149d0d7e17e835f078d428e0ba91caa13f17ac10785eea10f09b474d506d804a41b2105c20b00311ed620287b50835416e2d485eaa097314c9c98baca093197c2e5504384aa29e27e1cda104064552303c28717d5124e30384931509181e24986069f8344948274cfb99f632f27dcd05d19793e3e10188529e9f11e432184b29e4b13e4783c4051a893bfe3af841e939327244e586b1134d3bde28e91209d333a647754ec79a863be274cd05d1f7139fe82e85ca9ca709547c9410b82162c3a58ac10b024a2c520bec2e905ca05f271cc5c507f9383e30e84349b2b11bc32a8efe9b1f086c01089449aa3190c6c74d4785d60b9412644d789ae427a698c38d02f9341e1d18253056d3256237840d1f8532261938376978b16a49cb4bb988ea44c25bec0211c1d2d9e24080f8845b0f84116479584ba3d3c3c687951942369465a800121452c8e27490169643095c5de4aff977a095c10d90f2957710a426a848694e73e0c7d68738897b12f452e4a57936241ba529cd9f1bb1292e09a8fca949310ac1ef49a1888a0f7a4c8c47d07f924162a489050b9d255e21490bc929f0894879494d96fe05e24a3cdcf082910e62128438928b00cc4e286ed19691e467e087908ea70a1c3c687950f2600e43a987270ebe1ecc15b86ad216124ee27c8d44816302c406b493780664892496c5a9233d242e1318d82920f108414b8ffd19292416330860090f70244962452b8b52148c6d8852a845b09ac73f4015852e08b411b8e4d01120b2c0068015251521d635e8ff4834b0694699486b861218c2364c3090d924c8242cc38f1bf1214e1cb91e085ab18441a182d490a30dbc3d146198c323b1a060c0c120b521365158d090b9d209e32d9202903f04f4856481189e2439a3cec08f1e491d562d284110ea91e0e2ad92328f0311bc2748e948147023c05146898066351a32ec46f0b1518f628881671b2918e614285438f3a360a245c48b0e5d14b614f80888a071a14221887a897f13b48b4437f850e1044878403988061e343a987950e4e328414387b3196a020415b82f706fe410c25f80390c7a1a2222fc40319420a1c3d98cb501020adc17b863906fe410c25f80390d11114e29687830f02150a18ac3152092197219ec541103d0776065831681bf2134195885881a713fc2818b6680bb42d443a80df01a60d841b1805d096a188c21d84770961017621b80d301be0cf443a8f8f060233c40ee81ef034a0d841a8805d10de21fc229845f10f20064991842b201232223decd51111d1ee65df87b784ba29e23d4c7e9125a1f9a3d3d2e101b91e5e1f380dc8e6b1a8c413438187022a72399c603259e298237ecb01149118ee3258cba891f293c0878a9c81bf42d4069835f01be415c180848f092300ac24846298236341a307c10f1495181e9a289908c07049408b8b6885f7008c17d44bda5262d5a246c38d07162a5a19ec61901a60c0419e40df81a60c0406f8619067b181c3194317880a394a06fc0df10ea0c5c2468bc506020cf218bc0d306c20d8c18b40df860203640698f8f07560d7c031805f01be294c91e40df81a60d7c7c791070362123406f836106c612f418b8bb90c05181e1dd80d68c072aec12b8a72897b20c441a845f105d12e635187bc891b21d42464493a4762642246d0b501a60d841b184b520ae0d7c015848d092308ac529448d81a612347c7448f81ae12361d58c9e87034ad45b4433d81a60edc06b4317891e123217dc12520221bf405540df81a60d8c1af85d281a70c0425c80d321d208ac06c40d39a0a0c0477b80df05f638e442b830101a612e417583c5036238e422f885285f7037c18080d309720bac1e281b1120a0f1c35081a505f6124c307833d0c7618a43db87b10f521ccc16e8623062e0e0422f89470c0e253a1c0c0d30602)))) (q (q (q (ReplayFast.packedGroup 6 0xc4c8b38b309f5b3eb4998513fa27e4e7c9718af108263d5450cca19274932c61d08cb1083d286613e813d1b5e28629d2ce9b146d4e7e5d9913fa73e09c49a28ad51eea4e8489f53a39c0a2f341d28bbca5f7381497d53a180523de67bc803d1b420a7c6e182e7041202c4032539fa7123a6c5085389809e4d1620983eaa27f36246d08f7b227d4c463538892a5631b6437c8002a1e712348794b679eaa2b3a4f6c9ed16ce29e259dc2610cb6048459d5199829246625b3cbe916a22f8c958938916ce2e34988939f268a2f3a732c65b0a023ea43ac8d9f1a6e39929cfd379177d4c465a8931127112d9e01d8b510a020ffc99a841b25fa1d643ab86f919423e0c0a48b8d273e2f945e7813116ce02340138dc4a73f2d44988c03b26222c3a9c4d38915aa4e6611f8bbea7272b3c11f8b9ca7132e3412b8ad50a020ffc20d87610e261d7c392811b226300a401e8da11b120a140a482b52262065a9a2c11b26894e163ac87611b3e1be4389849d00060d0c0ce537984da4d9e0989162a6bf0e8487a913103394d161698c74a66f2bc411f8c1aa6070ce462752e396fa2d4263ac5010866032463a86ff00054ac65a892b125c33c04508482784c2209a38ec7c7050e1c72958cb9316a22df450a5209874248224f6c9ed25624afe8188a78a5632d447e88a10a54f3e2c62740bd84e202f2658c7610e26339a4f6cbe314f22d444f680290a020ffc7d487591b3e2e3495892a7177a4bdc9a7813119614a9e3ac86f902424d3c95352b183160ffc7d487610e2614047e3d213179d27b65a88fc713da2df450652a785a603240014fc796a20ffc7d4875b1a7a27b47e38a0093db2d441ff89ed1f514a7e01393889c0b0e847024cbb99760ff294ed30d1639380e9538af29963125c58e49ed96a232c43ad8d3d13d932c63ad8d3d1c0628124f6ccb114210426090810913d938de2028e36a51b19d42e5522b84ce4a7280ad01522a146ee13786611fed24ee1ff893a9937330464d50d189de35123d5c3ff00d6351437084e50f5542963fd8bb10fd541c63218486a07313e48dd472f8b4a00941318ff11ad61b84371935f0e5d122e6b5848b0dc12d3612e8b4ca01f0a9c177805d21653f6624092bf16cd3efe13a909c9d573f7c7844ca9846a08fc135854b1f7e0b1c2488ca89bcf32f482e8de6936326c475545c38e7215042e14dcf89ea341c6bf841a8f0f10cc4a347318eb2367c7c7431785a60c5a396c4f91b9e4542384c7c50ead13fe32c84ff1b9a41ca2ebc7390eb21d5c6cf849b253e12622b2cf751ef600f40148d891c1a3354940817905d202d410f90708ac3362465e80eb1b5d0c9632883248a5f11bc2748498870b33047c74317843a3fbc7f5875900124ac2145c42d21790906120928c85131db437d8002843f16a465e9281062e41742b285cb1d4e4e6482d41ff84da24420abd3030aca0c5a057c02107fe1d643ab8ca10e7e32947c190a5201e434414485d7051602bc10f874d0d0e3f6202bc021006a0ffc3ac87570eb6328439f8d3d194a3e0c852900f00ae07fc1c280af043e1cb439887090f0e1584297874d207211c40ab4fd98e5a11c49b34ebd871e1b047fa4e1388ea3f626f3c27b1fbd36461d1895a9b033f245b54d25803a2982651cfa1209d30960948e12862f16a47dc8ebc842f196c2df8df1245502b601984050042434c18b84191ff2085c10f8757194201f40568c24848b36441d18d808313080c15e8244830b055420781131945060e0c1818d03120614452496f885210ac65e896e815718846f340a588e23492001c0ab00060292741c03b08163a0c0018f0ca59f1c0c79452cb9f5a4e52962c399257142166fc937f0d353a961ff90848b0b221c2c2888e9c5b11bc716428d820a3a94998414f8816053c7c18ca502a20a323c1c0491ffa0a143c183de984b0e141464ba3a3823094112822317454b061dd86d29a7f007469f90eca56b2c845ce825b17492c861308b20a54f472c65252a18b4a1d4c2de4dc985d23722949c77d0d714a2e14e85eca4cb04c497b4cab836232aa56bcbc3050e2b5a88bc04f07dd4126548865b15393f0e2d690489def08fc7e14bb982763bda4c7c26f222d143e2878bb881b70c1c06d4347868e263a91dc10f26f1478e20391e28adb1a8491d41a5860e0692026c04d0ad9135e21484d680ab007402a525385d2499291dc41318e1371608d8dc49a2f143c68b5223804a4b2a6dac0211b6936f60818dbca37f0fec8df522182aa2bf21c4c38905fa0d441e3520d86b634728fac10b1522043452751e187164a8249cc93917d147363dc8be8891f2c5424742a387360a8a8e5cad50c0e2efa607d1cb181e0e9c5ad51cb87460e945ac4cd185ce334216ac2f305a9247648e8a911512094c53751bda4fe29e2285c6150b95034e0698c450a162da28d4cff51c42165c38c5189a37a12628aacd3d21b5072e33184b2813b002404e81caa26308540618064928b08944a2496988c2118c4b45125826e01ca2a8c61b0aa134a61748d289ec30ce455449259ec2119a48fc92506560d0c48f4a95972e098c1308a94a24311ec65e4f8f88e2043c6ec4e958866032c27c8466998f10dc2174c9b89fe4a9a42cc0c925811de627987788ae7152c01583f110b215cc335802d0842147c532ca5f028e1fda4abc54b1541) (ReplayFast.packedGroup 6 0x4d9a072c00b218e4d749188ad5177e03945e742219aae002a0bdc17b25c22d420bdd35d24622b548448a10818f025407f40a788de13a46e6904e80172f8c005800507fe029c110817b0afa031c5a885011f521d643ad8d3d195e0f4c4f1903126f225d45788b3b15c9031e00580c6862f10dc18ac4330fe1031e06380048443029c0058005062a2d44567823f04410c569188ace814f002c00283ff02f62e3418a80c716a23ea40538bbf00522fa49328fce814f029c5df43158afa104c3d842219e0228120bdc00b000a019c1e8817b018f48c456a40a78a82140439c875904ae046c063400b80ce0f440538b5102f6002c1108c53062a0c5c8188c551be628c218bcc15196e315218ac06707a2029c0bd800b16a20884629803b000a3c2c97e8c4e85a3007c952422180763fac168822113da40c4633422185a200ec97e800504422df45f48f0b206228ca168c3ff1f521d5c650803b1fd601ec701803b25fa00145f48f0b17c9088601d92fd000a2ecc7858bae8017019c1e880a702f62d4401d8ea50abe1ce43af86d50eb21c5437c8f9b0eae3fac11082a900162e32110c03b1d4a156c7fc82850e721d6469b8feb171a2fac0e8c5ed0b46325c12b8bbe829f1504063c4332119029e06380a7000a04ac77e8be8818f2f8c06380a72112053c0028beb1fde1d6469b882714224de45e7414f814e0014844814e818f029c5c680c70baa0aa4056414f825628149bc8437171610cc09387f081cb0ffc20c87591a6e175a063c005204e2842053c005204e436a005cca1004e15040a780c705a208840e8858d001611540534005961e03947e893a7000a40b40028fad01ca093c39c87590df20c5411f808f159a4e24569431588263d544ef43139b764c3a002c005177d03966758b50800b33ac5a88fd1161e4e9c67583ff08321d7c39287571942001450887610e262d44081933101ca0c4c74d82510a0e44c2189d10315c903966758a1916a100166758b511fa233ac1e8806706260c5c5a893a7161e0ffc20c875f0daa1c943ac87150e0634dc2da82a90912023c081939f04ae150410e8c970b8643d4002858d05760fdc2d386110d620e7c18a80e487db15f41f6431799d62d449d3831726be440c66a8bdb07424e9c8818bdb006a2d440628e0102321b74388850703394d7e1e8831719d6019c189936b16a1482609e8dae9963141c6584b199b76484a18bd209062e335458c5209862e27bc597802919d60f44033831316a20aa49d3933d24122b2401e8daf0aca040458f935f09ee4e84595535f883e1d7c3b087250e264d7c5825209807632dc97e8b2b25022cc250cc0c90a0e36646dd9208862f4e9c6758fad1aae0aa456a8a1907a2019c18982a9142200a474d8565267a09445c68bcf17d6009c18b4fad99d63eb45a84ceb9c324e9c70e8a108f630f441f647378e6e2b322b5c56b19d61ec270cce190e714e9e9ae8be2a74b09845e753938a022d429aed35d161d4e0609b92f68e6f1cdc4f1535d87fe4cda2ebc1270cb6476c1fb85d694a70fdc52953378e621062384c709209d4cae014915b251b050c03949b1807626c292dc72509ee3bfa56fce9915bd436e508801f171a4d745df4fa393c63e8c5674d7f9afe43d27e7c75f0e4a087487a8bce9f17087487a4e3f8cb6496c8ed4de788fe0ff26e8cc3318ad363e6c78ad498eb04641d08c749aff35fc6cc4a1b96363d6c50d4c758ec21c4c2838dd094171d84389875f0e4a44c22d8c47f0b620ff24f6c03b1f9e28e20bdc9c314f22d445f18d57038a10cc28383ff082e1d646cf8ef50eb61d9408d80c91ee631d40bd846a82af16a40ab8cbd1bce417494649c394f20c4e4f68b51062638fc4e18a0b067245b45be8a330eae32849988f751655282e19c916d0eae1d6c6508d3d26622c2c09990db1b5e282a4e1cf8b1c7e2d4499585b507fe141c5be84170eae1d843a88713266e4e048f189c31eea2b224e1c9c323dd4e065768f751b122cac0a4930ea66f2df4508532b9c7e2d441ff8baf0a0e105c3ab873f0ea23f248f18a051eea2c1a7c5ce3f16a23e2c89fc33917c93e2e71f8b51227e2f9c9958f8b266e0aa410f92e2a66f4cac7c5821f14314cae10f8c5aa27f2e5c10f8bb29c7f2d4489f8b5126564cdc5be83ff0a0e105c3b0871315aa270e71f89c3047e052498789eea66f2d449958b7d250247bc508532ba6560aa47e8939314094cae9408fd1273d4b8e99b8a369d4f16a475349c3a7023932189c9ed16a20c4c4e1913f971a2df48b6875719424cc45b3d2e31421270e99589c316cd2c8612889111641339e28392ba93872d4420993450a0e42c43ac86f901924e94673913f1eaa023c81689c315c9339e5708ce71b5e023c09e89c317794e9628390b10ec21c4c3af872504ae2b542838daf020244c25b3cb510b6a3f442098b67273f47bc5024fad9f5a45b29c4c0c913854cae5a88bb516fa286c1ff85071eea36bc20b8b31027a1d64064808f069e30c2971cf75161d44fe0148ce71ece2b22673cf551eea2c7239bc02126b90c4e1898be8869f1be44e1431393da44fc5a88313069e40c49a2434f8076141c9958bbe86272d449c48313206228e2189cbb5183a28e428383390052317499e84751862094c1d080c905a60464673870d0e161be439b8ca113860d3c9988f83011a)) (q (ReplayFast.packedGroup 6 0x47d4169808f1e4e1c1438186fb0eee02a405084570989018653c806102c602bc5758acf15c213e49bb8ef8815f02bc7cd416394f201847cd80af080a11240b18b8d037309545df41639f3a2e32057c3e504de248c8bb8f550522327c3d6816304de45dc1db8f010f1214840dc8437017e2202030ca7900c202bc5678ae515922bac17c83850dcd04460888fa480c329e47cd8061123a06fc5758acf15ca41b427c9376837f10140df8449975a184460a41bfa2a601ac036802502522e92030c061015e2bac5678ae515ea04a4224906c815f008c0df80ae889310cc64d86e6837f10140df8c2b04be3e4a0dfc125037d01860af806104a211245758c4915d91126011806b0dc61d6422445e998122eba224d15120a2313a117c4d707bd058e2d4925302c611242b785e909c646cc3388cba80c33d540218faf045e1eb40ac8091164e14d403080189e0309bc7aa917721260b7c7804fa5880a13d43e28fa49f4709ec2e94f9d880a40e27cdc50317bd3e5e12a8f069f2b0ba42264bc184aa2f027c2c50314f51c2608a870891bf0a5434783af11bd3d5614a83ad0591251e2378127128d3c262d48f8507f93c061db826f255a19ac74f8dbda18646d2123ce9f07fe1a6c75c42018402091a593c5d31fbe3e72517c3a51b79061601d8005164e28bc0c28c469df711f42d887851971159670e85649db71c449a148078796201a759c27922293a960a992209d133fec23b843a9d03008c87b4cfb9d4e151c2a78cfa9ca709ec9934e198b2a236265dc5b119750a662b0932b00524e0414c8cbc9c0700947864185803a0612700cedb1c9137ce203844309ce45a26f3c153218936c674f8db09b774ca42934db19cc6121c2fc85569b57190435f867a9abf1afc7fa4d578d063b126a5c1470fca441c3f54d41a6b217b24f6c4fd0192046c313924313da1d943874ceb9df63a22501ca0317790a6601e8da11b1200a46d7829901d6050c77881610a7600642168096951f3c2c34d816d270e2a3600980f68e7310dc8bd87f08abf1b7c5474503800a2f821ffc2eb19ee1c620fac2751971001670c8005142106de0db81bb151a0b2202bc23524dd00162af8ceb00ae00140918bce80af07d46754005800a015c11a924e837f454c0344005837e16d42af800507fe008c11ed1cd1f2507d625d855e837f2fa439c81f507a2015c2ea81bf040f104c1f441f583ea1ce42ea855f00ae35040808123022e042c5a8847b21963bac1038bbd179a09d433a917f182e4b6c67a8502840f157c01187390abe015c1ff8fef1f261d5c1288ca10f8e081c11e854b1d92489c56a42078baa015c01583d1040e453c5f344919dd20ff20facd410abe04945f141bf84d608fc11a802b0a964c5c79e81f50922153468281bf058a15ec15385a105ca186495686329a83157c01180690dc61d647f7873899d735042af4caf824a498a652d32f010d300612c8bce9767008c7cc473997d21ce42af8d4102164c7c5ccc47b07f91ce62af87390eb21b8c8088be296fb13dc9094b3b89d2498218dc12d063603ea58bc00f21012b762d68de694e718dc7174a198852112a4f6c43326f51eae82182b5050a46640454737948a3bc454f472f8a0a444a2ebc3bd1925170e3ac86e31c8112ee08b8b50883b1474925405780ae15f42098b9887a718445df42439df22efa0f4c47907f90646290887e80af015c2af40af9ee22eb202bcb8d0486015c057901517f902be01285d717fa02bc0f48a17180206440348d4b02022b746fe8b16832300947d840af83d23acc50b405787a6090c2eb83ff17c602bc0c88057206902be12183d317c60094057916f1fa502be2eb8243015e2d4420e927f255e284220ec24307a602bc13187ab146d02be39b8be280af02bc02b43d3848600942eb83ff07a6141c20b87590dc63f4c5f143d396a2107470c83ff07a6009457589e309f24abc5788d44883b29cc01282a907fe4b8c20e8263047e357c6a2441d9462278c51b872f13d9090e2e18be70976175c59d841307a2090c02783ea848700941ff8f9504a2097c5088243255e2df41638bdd050a3fb420e44bb967600143d58a1909751eae3d5826317d11eae2eb8243004a001403586e1194232941429256897700941ff8a3704c63fc49118d450dc228e4650873f0f563e0c83b84bb14652cee2eb8ad507a22cea5bec3c30cd214748be8faf0aaa1b4a59dc23f26892bc612f8ad294e7001450cc9391f2d27b675f8a389387147490f49b1811e26c22ebcbbf0abe175c5c6493b95e23bc462d47b1a39601fa39bc025127518460128e528baf009412a8f948b874a6c5a8455f800a29e2110d115123905ee0948daa801716a46d8400580160884002802d0abd00160bd800b026600120bdc3d100ce170c4e1817b044236bc2098f551f4505ee005817b0009170e110800b000a169e6c2800f205a11ec740455f84d2440400243ed82664b9a110c00b0abe0fb450f82211fa22d42110c22107da00149188ae087db002c0028f750016001409992e707d91636099847b249612c42e380791e110fb6002806708260f442c6923107d9163611087368abf3dd400243ed87da270a110c00b000a04cc0bdc47b14e6052407c800f1ecd03960958e8c80172f8c072824f00150396110817b001603945a8935d177e0ffc99a8bcf04e6) (ReplayFast.packedGroup 6 0x3ac3d240e3890214fc0108459209e1d6438a8be704463f5c07144599746242205ec0611422055c77e81010042055c2d48271197a46cc32185cd0c3619ec7848653017a11b42978487085210943d68d7b0ad20a1414a905b0b32357c22c875d15d51eb60ab8cbd0b5209c48d986430b9a186c33d8f09017a194c2978db088b311646a7475d89f21264660875d209e2bb2297c5a909063b043c285310bda0a143d68405006601fc37786f11b3e34f465f8c590a5e31423d6caeb014e2bb23d5c39b1fe91e1e2a485450e6f3b0465e4731905220ac195882c82af055c5f0452b8dca34f44e2409d813a016a0abcb8d02ae0184508415782ae3e1429587178b521c5c1e9c06107e1055e2818bdf0a5616a4398815707a61c5c20087370c223d245704737a2421eac20080211b061e1c6a286e11d4e13d46508afb20de2d021e9c52b0b520f4c38bc56920b61c642d483fd0f7e417475343d38a561cc40ab83d325021cdc1118d830f5a1c5c37184050a7e1d647538d8b15f10f4e9408c5882af14ac398815708020f4a3d6c0211f251eae12a8c188f0f14fc38b821b1831055e29592810e62055c39bc255182d055e295873102ae4a045d18e9c8e6324b487087310e6e35ec142927f1b061b84650931915a91cde49687371e9210040108af121a11cde200802117b24342398d0e125021cc238bc7171ae91cc64968bd720da1b8c3ac904d15d91cb620087bb082d14ae2958be28acb404c71e452b9ee229e2089c11308e235e2224c44109850be620290351f4234aa14cc033197d038e6518cbe80c32f845c68061047e038c2b282988373253404240e381c606e4030844905f20f945f34449a732018217cd1d91991038e22481b907ca018411f80e325022a8454e8a891ab21d7c392821d20860be48e387ac81c711240718a4f22922a7a224c06108923bc453044498372038c030844914c200f411f90031b123bb40b08a9d197a11e423b8327089a32f423b85a920b23b5c75d85cb1fee188c13d83b524d511265308a4f00f61cdc398904e8373018422480e30a0606e49408c390a0608fc5a88a9918223be43738cc1023e2c942388dd88373140c03080e308922d4454c81b91df21b8464e8b251e5230ea0dcca99004a08fc60f91f309ee06e46a2444981c60184281823f03722a646c481491de22c947238c3a81c7018411f850301c605bc044828517be0f945f382f9977e332453c40e381c60184890803d047e0be41f28449154231643968c5088934484224852b1df21b8c3ac907f17c914ae8908449043a16a454e8a9f0a021004237904f0ebe1d5c39287510f55112660b8c150e5a2a2217cd1210a062a6461d872d1871038e030901b16a101860308be081431b9c66087110dc21d4408f8153081e028474b40af8296054c58540619f361124014903107ca018405780e322424cf49408ac915ca2bb45778acb159e2b8412984f7029a0874855872323b9038e81883e515de2b2c5678aeb15c208740718ae5266627b457a40e3a1ea1c943af8d58815f3e6c224802920620f9403082f922424cf49408b51015e30645968c2f18b225b408384f70f8a1c2c8ee40af8b520ff49408029267a4484202846d015e14ac0a58d990eb21d5c3818ca11f56001c0718107179d14ae595925b11c502be9408029267a44848188c17177a02bc58e42f988923e6c1f2806116a20be462885010a561ed4596452b8a020f948188c1902fe3c2c62c8c2f02a604846db87110eba176217cc06108922d442d483fd08da00a417c817f25ee04046cc87590e0614ac594814b1a4514ae20285010f0d0be6030844916a216a41fe846d20620be430584051b321d643af87570e061c9465088df11c6052c29580e291c72c1c7c58b1e91bf4a7460a42f988923c2c0308b512062238c3b0871311be2eb45d78ba505f22e7246fc449206201845a885a911be0ff2471c5d920fe313a46fcf0b2336107c3af87570e4a32843a888df17ae3e2c60b48df880a11b40a990531103131c14286831f1911262248ad48a57001c7d544498a564a042958a790892101489088e30c2222044968c17163a4d3446f48e3880a2ebc583815311bf41fc0828f88910344848b7802520da4ba403447ad850a002c553452b8a562b52396c02508023e62295cbe3089214ac2028bb28a57112428080610e5a14ac8a8930d0eb61d8452787650e261eb40a4873322951eb624084dd088245ec06484668e5b2f8c396811f080a45447cc8f89004a054c5d7472d953e454497e87590e0b000400386f91b8915567a983de8a5711248a8875719421d6437c80610a560a1499f9064898b4b542aa86cc897f097c6a2444980c22d421c2c11926850be62808de6852313f4064879c837f0b9c1e241b9978229ea0bfc02924c9044610e8d7e815f041c3e2897281433d0425f406180c236bc0808e1d0b520ff42368be117c62b54219872c80c32f8456a8061014224b453c8b8d03724c72050c0610142448453c9281123a10140578e53263a2e945838111176d02be60b8611175d02867cd8061250244841f280af25e247d405080690dc61d6482881639b16317a050c0a1153d02be753851d0cd20f0c05786d305d2055630a8634815f3a9c28e86690786237c369817f0c2a238c73540a1949e10142778155149e11cc5488a6f25e2))) (q (q (ReplayFast.packedGroup 6 0x19362978bcc8c8f332c11c82d7076a03441884619819e01748598c9e8a5f09d423ec9a712fe0ac44b3439788fa22221caccf90f1207ca1a4c6fd0fe90d1e609934d0e5a305a19fd18306850cc667c8d2d03e50aae4108833055621020fcc1f910fd0cb644788930d46224216eccd906590b064e689cb0d4e269a145c3b706ea0e5432681f083f3224c352889083e30edc6de403f8016335401f41c9808600ac00c828b1979031e43088550662224201fc0c7001600fc2a78e8b039106d643093111121045600781f0818f002c01f854f1d161cdc39a403f87e2010c005802b018e16a401f8619036a340c16e85d30bea077c08a81c100ca13640a381ad03561bb44e486b10a5e1abc44841b5805608e41808064822b18640ef81b4807f16a42e6800b07e2010c0638115067e08e40fc803f0e1205120fcc3cb072e0b0201fc7350016075411c821500563a2c2d4803f23ca07e410680fb20123b042e58613068e1d748548a5f1b76352c3f787ed0656191a1a3cbdd068e4be219fc25100160fc40158043018e045403281f7037a333c5328c9f09b2034439486ed072e1fdc3ae920d0d2a31c41a4833e8d571fbc3fc86ab0ff91d76430888f0d56224a38bccd901be2f72358cbdd0cbf224444786b110c10cb61968c4c863b0d1c5ee41f98382193418e909f05e106d626c87290fed031e0da83f100c60fc4005802b036a299406780c71ac601748fd40c7836a002c5328717028a06b40cf81f90cca197c063471780163a2c7f187170e6b24fc3fb468f9b924b220fccfb70da61b3c30c868f0d162c5c96841b58b5204540058fe30cca197c1f8802b0086019411c822b086e29949228d4107b607e40da87351a261b047c641f98472340c021802b1d1605143848fdf03f2180400b842e8e6b19942d481b50376344c35f8f8c8e630ccc39847298e522c0a384c5a90e120782063ce8b0b523b0430081c1018d1ca6657812715711c5e2d486650cbe3b040e092988e1303bc1fe431f9a3a449c18f433f97a62f5c200833f082d1bb65628c811ee231ea323ca4d125d17be48f891512360cc448b4585855e1f92297c857112a0cc4431450b904a1cd441144ff8736421219fc7590dc601b45484333867e0ccc83c433f90860cfc42744d98b0a20821d8d185226a136484f4343a13e0a742f740df908a037c198834310850a56369868b1d5106d60da81b30d8e36ac14a4397876248641c78f8c852b48642f7420d87360e5c2f741c98e6e051208ac00b041a0452071c01d01c504560a38115001609ac27f82950ba5045652f811503922f4a281c6431a0113fe30f87292076340a08ac115127e05143fb4459921249044a043d38b5232ea1a5c89b11f6118c48041159e1604521a3c123024e2afa1a0c15712ee0d1c4ca833313390cb65538c5f1db2315a08ac00b022a083671283f0822b002c0a38115052a09ac2e9820d1a0608cc764429584d6153c0f287290599083675585d2822b051c52f81150393002c13587e703921fac1a583330ff6191c3f64157873a0cb44bb4115801609ac5eb8157041a28940218235052a18641a0926906023b2408a4341828e297c21b8523124e24c423188a4852b002c11a85a904d63a2c0f9854f048b3b041fe420d809e0fc20e4c2951f1a0e3c164415789ee13a45af41159e5a340c2e940e38066103c4e286ed00fd002e0058be0817b01e4812400b8a062f7c38b800a813f094c5e740118ca20c82005cb8d001600440ab827907a616a477d83fc802300447cd40619b7e107a008c157001632f499982790b5232e47fb93550ce215a42b785568017140c5ef8061017a004478580e3041a027c5128f0b197a11b450a8a1f0016094c08a821d048a287208ac9e513ea290c08a84fe81c701840088cbd1e1601240e483f08023018405e801101c60834124809f141e0d0450b821d10410d0651089eb13c21c24511420d997a16a410640e3802202f41e98cbd090612142d4856926aa1e1407185ca83833474893832081c719940e08ec08023004465e804903920f4a008c15700c20fc465e8483090a16a46bd85690f0a0a6c7ef85cb20b60c8422c8a8f197a11642d485c90cca0042005c5a9197a11f42d8800b0d1a17ac84f856f053a18041c586650a161b3204fc0e3013e02f465e85a907a608366bd8569039208346a040e380c202f465e809f0092038c0e4c56920b60f7c3258aba81c709240e440d385de1134109409f80c232f424284830a5e02f406985a9197a120403085cb0682070476086650c3a187c9ab824901c6258404f89548a7b30bc0938c50868316a40ab85cb020232f424080bd00c248c400886650c3e1d7429383cb049214f4111895b12ce25541a08b608a7b0f2c29e821b0f0e32046c88c368f0f046c5c28b6312a60d044ac453d9842049c5de40d38b5232f4241848500c2034c2e6852f8f0a0fc2069c0bd00c2034c3c38e0703932084071d1c104463062069c0e302ae16a465e8481017a01842e581c11d82199430f9357049224640958527039231fc0698b728393211c40e81c910f907062b7853d03823502071c157197a120405e80610b52116407185c90022199430f852f0ebb35ec2b4829b1bf2416a297c24912310046760856f0a7a004403940e3997a116412885a9017a01842e587871c0e038c51f890888b3) (ReplayFast.packedGroup 6 0x2c138884d17ca42dc5f5405d94f22f845f2800b217201740ef86a1009a13d40e481e502f6009425f8c30839313d485c81f10d0a07240fc8ae51a8641b20fcc02509ea49fc78341f1a17228e45da8c31004212fa0f2cbb502f71a140bd41df8d4219d48cf813b04de0edc8da8a2b1d9633620e4cba5159e281400e841911a23c1c3af834d068a4a4a02ec1c914fa072402e8c4682f707c4449405d83921a840268c45175601740bd8bd28393072400581df03e22a7c85b8aa483bf0724350804d001601740f881e518ba100c2b68c4f175e04940ef41e5a16e07920f8c6a124221a5c684912b1cd217d432f8d2d0595079662a8bb5186205ee8368cc302f501760e486a1255e01720e4cbe10d420134005856d217207940f8841b0eb21d7c3ab8d9f0efa1d440e481f915222a7454f865908de1a1459d86b708aa130a0fcc41b0eb21b8c012927f00d507c662e8c3118aa28e45528bb50cb204a4010878083cb29e400586a1009a15b485c8b8d04de0094468810119ea15b43508beb17ca1a1429089cc83bf009446841c9974a2ebc5d6817b14dd01760e481df076e002c684805c83bf0edc13781c9001607c20e4c00b0392197c908832c839323ac005804d03f207940e4852105810726150856d03be2b5c4c686b3039107e6005826f076e174c74f869719963362026ccd5009907de30984470661079e2d5857a809b01340c2c00b0542079a07cc12d01f50136026800b01f24c5c0c28d0504d6152c33a82370a9a07e20c2c04d01f209ac11b93170016341416292b31a06002c026826b01f2152c98b8d0503ee08dc764854d1fbe32a433092ed06b2061462184470b42159c1ed8cc70c0106160028185156907de07c826b0a96002c0268d09088e01720c2cae9030a311207cc26b03ee09ac07c41f783ee0fc20fcc2c5256645d20fbc28b07d107c668792b719e5077e63984eb18ed017663885212659013616f81f700ba3cf416f8bcd1f7e2f742a581f10b9616b41fd909d00160a8402683e503be24ac16e8c6b108207e4143911915bd077e1fd81b10476077c06f920f064204bc0ae868119d206ca16fc00b00ba152c0f885cb14560fec0da82dd1122224c35186a5111e1b2443f42d78b3e06c20f3d1cb108106c64108861055e210202ec05d07d103061fd834680bb03040f382d7001607c416f83f119a2010c0159193078e0bb41c48065035606c402e84b51c8a337c1ef438983c607542e5801925ae486a16fccd10016174c8d985cf0a8e33342d682dd01560f7c02183f085bb12b40d784b285af0fa413581e707e20a2e1d680430c3239420f3c1e717d9015602a8d8283cf197c1f4800b03ce0fc20fcc85511220cdc42541f7989a001462141f198e20642008c01107f9079e665878919f200ac02181f7079e18bc31b83df0bf23e520f2c69d0d2e0b942fa863081f342fc1f840c187d24c6c13a85d30a9e46cc00580c1222a04ec955884d1dd216b4258842722764af415080f9076a0eac0d492d100960c9c796837a81f30df466c81e505562f32060c2750ba6153c2a3800b05163ba406082a103e20ed41d5804b03ce03e20f8c0c100160a2c51582750ba6153c77485470c5e31c42908cd907e22f34021852f03cf322c5248c9081830a2c2d682750ba6153c774854700160edc0f380c103e235a40f782d720160a9c02583df0856399a07cc00b242209d42e9854f10d646cc1558bcd03f206a40d78a670c1e03e407d838902290a2e13a85ce83cf0edc2e982e50c62079c16282df05160b720f3c2e505da0edc67782dc8183075c1198c8b214e079c06090dc863f483c18f45a78256169a1cacccb072907d62a581f48a8b151448246958d4230ca326c2ef236117ce3c5833e888f3b2c656823b03e50a562fb85fb0cf507ee0a285ee8017002c7cd403f906a20dc35188388017002c01f85f30ad2416c32085a90e32152c745829524a61a340fd85a11d96184c79189a10c010a562d485690e32416c2a58d7b1d163fd46af88750d8248d414a823b03f6111c86e45f3807e16a4005854b0b95149e2778c168693447c256403f801600fc2d48e8b1d760ff41a3c47908ee42f42e5433fa3c20d0a0e4c9850d4a261a01fc00b039207d401f41c980160cfc005803f04ea44240e4854f068e21ac2d4834905da0b941c7838b0be610dc1ed8694884b10945768b6b08fb052c59544259d4a2b2c0a68ac88693002c01f82752212153c1a3886b0392149c1a48d29079a0c1c65e847d217a10a421288d888fb17f4473890e8693002c01f827522120fc4638854f068e07242938e8b0e6e40c44bd836906910d1e005803f04ea44240e485271d160fc42a7802b0e6e16a4665834708fa0bb43588661217a1c6465e896f084a1932358c00b0c8e00fa34ac5270c9b035c46c447d80163a2c2a78737068e09d402185a908fa19848c190bd213e0bc404983271d363cb48c3447d8c8e002a1a3c27505ca0b5c1a38661064e0dcc66a8140839311f40e4464784ea3fda23ec00b067f16a41cb83fc839300fc1f881c90016389492283ab04ea16a419f85ce8393002c01f8275221214840e4434784ea0dd4193865119790726005803f04ea0fc42d485cf0cc20d1c0eb81c8868f00fc005827522120fc4638854f0c8e18c49228e251d161cdc326932d197a1a0c236847d068d)) (q (ReplayFast.packedGroup 6 0x2efc53c848d02ba2f8412a83e500163bc456a8517209a1d6437183e9050e4d8c450800104a201a408093690d6219ac1dd837d223a1b4a1f4c0231ee201a462a81010de509565f0800515322f84002815d0016123477883e915ce001411e8fef050e2284128825904aa30a4335909d171d08f60028c4082bb08f45e5823d17c212345448bcd1de22b8401185170dd6089c7b8902319da305472f8d1f02b91bae202802302161baa11ecbe1091a1c1c55184b71276008c202823c8e0f2f842468ef10e0e2a9c12e8e3715e91c1e53c8be1000a12343838ef10e122f7c39180231c821ba437187930eb21cb41f28aee8e5b3bc423a825d0a2e3fbc64c841915e62b3c1fa8d7d0a1e364c709938b0b7a194c140853f069207ca391c25d1c6d1c2612e8e3715d51c1e5f0848d0e1231a42448433086e145c383470997c212347788709154e09743918af48e13123428b8489086e1c245f0472380463c92384c4330e0f13e44d943ab876a0eac178470189f221fa379c4751dd50d0e6dc8342891b123470e8be3086e3952274c4e9128d1a062ae8443138d18fe012863e891b29e45f0848d0a5f0f94293c00517bd12362468be103fa002c340852f179a147433491710a4e306460b8c1d163a42c43a184730eb230443818eb50f4914be0fe8681091a2f8400590b90a5e18464e18be48a5f001462186110a5e2eda340c48d17c207f4005843721721a0443787a52036008c24787f711a2067c23087da891b07f4379848d179a14743349171182e4d3468d8b1c891b2f840fe86f317ca002c85c84ef20a23b1c3ac87570dc61c0479c848c8e0301345db448d800a14743348eeb22e203042468b07159e264c5d246f397ca30245f146b1824a048c6154681800a30ec5918c3888571c0487541fd83fa2efa1acd08915a108ee918923b163907f65f481fd047610ac3588be10d02440c1ac8b508ddf4d94583435986b22842376c25b179d1a065f086b10d011b265e786c1874237a41428e3b02923792358cbe103fa2f944e18bec806f1c943cf8ca1006d08ee5f081fd0856387411d91030d032f9420084ef08361d843898fc716a110ae5f08be509de10ac53c45dd95ce30a42ee8b24847707f48f7860f047518660bb8425101d123609d84010a3a397c33683bb02ba185c3678d1106ee0c0c31a83e5153212345d4460f84ae097453745dd93261b844da44f5a2824b3c37744bf9db61bca17cc4070e9d07f65f48be317c207f417c8be517c213d482787591a6e367c27490c7097e2f3a2edcb5106b34d945c642f997ca11bc5f084e9000a0be42b3835917be2b543d281491dc646443968beb0b461a0c6b64359849203741ac91c11041167e7698b8c85f32f842b38b8d05f228421acca0506b228d22b3c005171a2f7c1f280dd0e0e2f9a2a6c74d0ddd0e3e369838f0d9514be90e87a489eb29e45f08be51db22f8a275c049206e48e490d8e66839f08742a081ce897f10cc71f448d89de3b1a22fd051043636fa224c51d10fd111e7a881d2885710042e1841a884f3d2c05143eb99d6028a1c4c129218230920aec51d0cda4b0207cc15d063203e21c3c48d1b590d662a09060869b455c1ef4347819a13cc233433181463d1481042f78232227a171c5a50d0d0b7e00e909882fb05f469942dd98b215045d742c18ebe0b043ab42bba20a1c8c9094039880a00e420c875f05761d5a162c28724650b0601c82bb8e4a1e7c22f428b804a141c7cb424384ba43520fec523102a21fa01bc25d0b4a0a1c2088795152632d43d987c71eee0bdc2ee81fd20c600dc1c382e2815302a47a2849a847709fc41942219b82390a0f8c22312e10796278887e83932f940e48be083bf28ac34b864b07f9072602e86a10a5213d443f419180921a1420084f50eae07242ed8751050a156c71d904107bd01765f2805d0d42002c0ef869d225606440b28e3b07d5077e85b80bc8393012427a840d0d0a1d7c3ab85db0f3e1d442ad8e2907be0fdc22441918d3a44ac0b28a9682f71a840c840bd80162faa02ecbe1017a2b6c0bd800b00ba02f462e8287054221020bdc05d182e02f60bd86a1009a13d420081c903be387498981e5017a2b4c1d1841b0ebe1c9456682530576086c4ef40bda626387409c840109ea0a1c0f8841b0ebe1d5c3928ca11eee3bcc0a482210746373c15b89e704a202f2110ce1d141d07c64908e7283bf07240bd86a1009a077c0f893130d0a100427a841b0ebe1df4569910b15b107c698982870d0a10040f88dcf050e30ac7e0904f163e1d5c8138ca11ce628920f8c4f5175a2e9482787752215077e02e8ad100ba05ec0e4800b080213d460a904f0eae32843a8902f163a409c50f80330f6107260bd86a1009a01740058c1d176a10049898c312396373a0bdc1c915020174350804d02f6072400581df178e2b6c20186a100160a1c5ca82551df23b1c37487251a0e0adc52686b30cea0a844c641df984e2eec5618af70a0a077a0e4c1c903e207920fcc2a1122507c627a84011d8e29e20f2c05d177d0726005805d0d4201340bd81c9173a29bc566840109ea106c3ab8ca10ebe1e7c3ac86e3050e363471482510b4608820e4c40109ea2e6c0e484f5183a2a1c0efc0251f2d07265718ec7148d05ee2b6800b0d42013485c841b0eb21b8c5c6805d048629e202ec05d0d42) (ReplayFast.packedGroup 6 0x59c63584f918aa11d47f0863d0a1e45c41a4832318620a040ab4061841e07142be8051000a016c15480611ffa1e0c14284410486298415c8a9f09ee41fc3af875b0f3e1d94919908f019a0d1c10c84690c121ee4229927085730184028805b0552090c53087830f4a17542688507019a1f649c1903680c3016c02887b7083a0ae454f820f038a15f4277805b00a249c47f787591a6e480c306804909d2476403044e9800a08642298f3b24e9114e2298562883b0ae402d85a5080601247fe828524ea3fbc2ad875f0eb60f7c3cf87650882177c341863d1d2a2a7215cc05b04860142107c051171a234c53c405b8a4e016c5084191a3fe44da030d1eb083d016e5f4806119aa2fa4028805b0826002c04ecbeb262a2b5202dc06117d2104c0058beb041e0274201805114f22f9c5f2822508324d843ac875f0eb6064460086e30e4a34f45f68e4f00b610745a88ffd031e0ae220eced9021610745f1420f8826002c5f5854b013a014453c8be5080641449b0819104a230048498bec813b100c53c84190eb21b8c727809d0e6e42d204eca7900a20aa4209820f1ee22f8a030c06117d2027402884130016147204ec09d082602f204ecd8f00a101863dd85e317d22e3402886670826002c10d809d00c22f942ed84ef0272107c74c819117d901863758060813b0084209800b217201445f18be50bb640d498992310eb21d6c04f872d0e2a34f404e84e88ccf014430bd0950bb5178e5f480510826002c2f18617171a008482190ff14f1185e85c8aa5176a1bac00e90431a89178e209800b009201441548ffd1ede2dfc39b9239206e00bc1ef82e72646401a28ecacf262a2ed21d1cd370e4a1df432b83a30b7e0adc35c85a30f0d027610d809d1d4504ee09d826f0cea46d46bb9057247d131613783790cd6131495644c1805e006221dc39d059104261df9144820f042451489fb020e27c2084c4c1021227da1d8c2a705da03648bc420f8c7a083c63c43439f6a10ea0afce13084614743468d93246e057c333834282bf108c0af868d1cba1b2c1e086171b720ec2222cf6f0371083e23a83fd0b562b740058ffd088a0e6477486991b860a7c7ee820f0c2e02ac2d083f08b4f0a4c800458b827235342578d510b16345a2aac0490f4a06e405f85551d0d162e7f985af027212bc2888d4d1eda35442228e1280a32efc0288a10865f11cc2c5432b9192235419588cc83bb052c0ee431384ca3a020eec3130831043685382cc80a30144293407d803e1d0a028c05121c201f456a40ad85c2188c2d0407d83ba014403e8be3021a175419781331d1a007c85780ad16910cbe19792ff15f90cbe7ad8b50821b43848168139049e169c56a85d5021a02b4583410d971a2f3c047810d05a6429452b86531a9a2f92070c5e307bd014629381dd0f7e01f45f180510f4a05248168f35049e1fac5c68b0f16a22f3c6da9165261d01460ee87bf00fa2f8c070902d049e3ff406a832f057a20843ed80cd00a21f1a197cb51019a1f3c9d28b8c81c340b479a8139235a0ef40248b7f002203846188b31021a1fda070c8550fee21841978b1f01c2497a3f5cfcd17d11f960a58f191eb11efe3df8ad48f8f48945b847bf926e2faa3d6c14b16350d66111835883bb00145ef87ad21c207723d6c7ad03b91eee20983f08f5b29e400287ad0f76420c62047bb94f21eb43dd8b710f7e42e478147bf8f4a0334283814902de3a4459847bb94f24bbc3d6cbeb0a4e426c87e87ac83bb29e456a801d03b91ed66b9841e8f67110c49247b185de479a3c1d2730f050de66888cf50cd60de23d6c10b1c9d0d66047810d05a6372a11dc391002101f603e8a0d00fa0d643d6823b1dbe2d623d6c07d1ee22a223cacca10f610cee466833b11751e4626b8789a4720f7a19dc33b11e90d6603e83588f0f0a148fe47818dc61c0c8f88fd28e6f05bc3d246519b0e3e3a130c2611c4d193e003807e8643193c32840118642193c008428f80923ff43d2828f02d624f239accdb1a151cb691d8b0c81f3099c24080f910f64572391c65b024e098410b438984ca0e2217ac49705133d1478840e582360a2477a407d94221cb4391874f00fa48c491d8b0e80fb1cd40958efd0e6e2fa409580e508062b545c68bcf0066209c130878d0f260bd4650875f17da01f485883c324a11dd6138814300ed1d3e76f8b508e8742bc5a8472d8e5a284239bc12b20551cd6844923b15911cb6396908915a91cb60028bdf21c22faa391c4890e4606043998f71227a2772391c0051ee2277454c8a610e46426c8448a448e4748ec52746518ca20ff21c3c03d21e60e1c03247098d4207f2383cf65265500de01b8e408e0300ac8f280648de7195c32c8c228dd713bc62e45c3803217fc0e145678cb61e448ed448d800a30e2035c25d006e01aa1fbc08104ab0a1c54342138426166c73340378dd200dc370415d886e21ba02ec15d04aa0174778818487d30a1c20443bb999e3b2c3c48ccb20f9085e10b8df107ee373420a437d8c4e15044e8425597d209540ae83e917c2387435090c70cfa22441dd837d0cae010c1f28c37232629ca1f4c56717c10eee00286a10cfa0df44488657186909565df8be914f22f840ae85c31b15057612a815d1c3a10dc72a8c5686fb27044484255891a057470e8be10a2e1c045f1415d97da))))) (q (q (q (q (ReplayFast.packedGroup 6 0x104c02e8be309f2107c3b0871314f23dec7b28d8902e2052438080c3032e0404038860a829f00e4054805b03ba2efc5f18a7900a2053c139936709f2055c3288ac882af4c34587414f89f2107c3ac8d9f1a6e48045e7407184e6458a02dc0a90072055c02d843703ba053c0388b97004e046c21981670fe204c4596407183ba014427c802901ba074403881010501074627c825103a2083c20f8ad50826014402e84f91eca18a4505420f80a22e7457080271eca059c58e41d18bb22efc3ac811b14a607420a7d2b500b60774209805100ba13e4014821704fa01c40a18f65029e083c5724217972e1c8c617420f8cb6048410b414f880a17647328759174a046c0a741dd8826014403ec05d16a1016e209805100ba2eb46288b69182a412c12b821d1ae2366495d87590ebe315469b87250daa01f402d415788260144054805d00722a24530905f153a183c28092bb154a36643ac875f1a6e1c9436a8156815329e412780a882c741cc3ac8d9f031902a653c8163041e01441f28005175207745a8939301ca30a49bc80a9164907760ee8051005243345e7420f80a2058c1f280390919058e53c803901ba2f8c107816309f201445e7826d26f210dc3148281883e1d646cf8433105e12742dc886c82c713e4140816316d90a069ba82618cb634dc1308b8c841f014401490cd17c603740ee8c2f171613e42a0887d0a2e19f45ee8655111507769b68d9f09f206362198f428153009c0b3409d824e2e5c596802705a611c404780a88073083c01c809d14f20144904818c83a3101420c8b8d0eb234dc02d418d9fe611d402880290a4e010c1f2818d177e2d440e891d51d3636bc6c48da11c1a05c41c3827d1e7e44dc2f2870123ca0c3c41091f70f7a1d7460541d199622b920c6cbbf16a22f3c2838b1922d9055e028800515320f945508a8914de183c82f821d056a1624142855b03a102761078a7916a2014411f8ad5080a014402781dd16cd00e6107828114f22fac0ab910300a24e845df803915962b94283841f0ebe1c948e58de88073055c04e8bbf050e0a240c68157177e0a248818b5b0ea649dc01c4289a2061bb204ec00502ae440c834809c82af055c9048050831b100c028818d07ca49c48f6858117cd055e028828907ca055a0c6c403050e0b143d0879f0e4e1bd43af82b71eee063420d4157800a01440148157013b30a40028c1116a201449d0850715ce107c3a9809c8513014414493a120d60ae4160897519cd0b0614384031fde49c48f692750ebe16043928de9185d0ae67a392a115950a265de8b9d252e3062140c0510a4e29e401483e500ea093c1288beb0b3e49c2121cacf05a62b9210cc043005608d48c98e611c3d083e0288e1d14f106460de912f24d242ca0bdc50721bd059e21980c905123e3a0b1c0e5172d057e36382cc81cb10cc16980c901c9055e5908b9f04b62e9a09cc11b0eae3284064843302ae4e14000813882af046c3ab8ca10eb21be406484331b8a4e140038139996a2ef2028c0511421027693b82c080fb162415a85a31db9014602887ba80c305ec0fe405b84ae325a028c0610a4e04e403e805100b60aa42da841302ae02742b4870917ca2b540af91030dda13bc8288bed0eb21d7c1d18bce82bf42245f1409d827202720abc13900fa2e340ab845f00a1055e028821b0042434c5764139800a2f7c02882a90826016c2da807d02be1c24024920502ae04e40b1910316a2014415483cb082614a497d413980b639f46ce813904a2058426b844d25b60ff421186530b463f6c2df84e50f263bfa0b1c4130a52110402881631692117c5b5416380a23664283908f019a1d5c3ad821b0ea21d945d78467080210c481f8eaf0ddd055e02882a90826016c2da807d0e1214840ab887e82bf149c03e90b902c6057c01691031b0a01f4028805b08321d7c3b087250e262f945e78b5109de1b020b1c52702c600b403e8051055213aa0b1c07d000a016c0af8c3b188230e4828846f23a5057e024807d00a2016c15485b502be1e9491c816107be113426b85fd0bfe16cc1fe407d80c2058c107910302ce0144154805b0b6a06442c5807d15a9064623a83fd0322472c15080d50fa203345a8420f82ce058c23a83fd0b46016c2da820f02be04e42c58d4d1772194c028805b171a095c010821b0b7e434c3c992f515e9083e0b1847507fa016c2da815f03231444257813921ce1874321834282cf058c2938167220642545a8805100b6141c6cc875f0ec21c9438986c882cf014430b852682c72f8c844816315a9027604e805082c72f8c29390950e9d057e2ed805082af0144154805b0b6a104c2b681fc80c300145ef8a7900c2014402d81571c861b8c3ac904d1b322b2a0abc05b00a201840ab805100b6097472186e30eb241349b0840115d9055e1218e430dc61d6412e82a9209a4d8420f8af308ca139432992071b162bac57a847502be12b2030ca7900c2083c0e2805100b6055c7fe8e430dd21c9412e8285056a086437187590f2615f4002936107ea11942de860d08a6058c2b4888c82c736645b8415780b6014472186e30eb20974154815726c216d420984010e12058a0abc06100b601447fe825d1c861ba43928285056e059c3718759009216d41549361083e119432986b302ae15a40c88d6f0f5e13e462b415789ca) (ReplayFast.packedGroup 6 0x324047834f0e8109a67b08ab684c333641a08bdc84bf146487d423d82a6052c52a4009843a095c004800106fd002610e828704ae0022113c50d21cd08660198e73019a008410d8ecc842f3724647420f9ce6033470542078db61bc20fed1550de107766ff90e70c3a010e6728042839f073c4ed41d1982e2c7483389b11821010e02184dc839f157c5454005800a2b5a0ddc00517a506de0028c4a8323001451e4185800a2c4a0bdc005166905a60028b0882cf00145e14157800a2fda0a7c00517f104ee0028a06827300145c8411197c603e605e8b50819f032c1ac40bd9ffe0132053c005142500261bf82b50012055c38f407d849e3bf42108271035e0b3439a82c880e300145fa4051800a2d4a026c00517c1010e15184da80732a8c1f48a44804b29f4002c0510a5e02f4002918b0826014403e8042800b0134002804305520774067841300a20174201803914f200a401287071d3636bc291915b070e217c1d08bce804b009401c805115de2b3c5758d99043a1d7c39290f515ca05fc99b8ac8800b0014026c04d14f1001602182a903ba0014209805100ba00e40058a7900524cf403893a11eea15545ef4071808600945778acf02222b92026ccd50071010e5df8051007240c411f8043080600947818a44808701c4028823f15aa009601c8051004a0014053841300160f945f940258086104c028802505520174053803900162dc2012c02500874c2c09c402580a203e402184130072002c0538139004a2dc460e8c63232604ec31b8c6b1ee21cbc62a8511009903e620980390016029c11e40cf830214046b840a7814e01ec0c240a7814e4c2c5a88139202a033c026c41300a20174012803904d608d47d7807b0099033e01c841300a20174012826b046a3ebc0058ca9000a10140678c3918a2315c02180231ca20e5406191a70a0a189c3af875b11a2208c36a87650d622c548a180f90a7e161a067c0390826014402e8025001632a4103841300a201740218e51019e0144728803904d608d4015919322fe3b840c88017193e0eb40b482c3258a1eba09dc051004a394401c826b046a01ec209800b058e0b341d7900e827300e40128cd514f1009609d8139029e059c0bd8139029e0094202807b082600e4005805118aa2a945da930d1f5200a4598875f24ca1c9461891cb220905ee0db817b02720094209803900160a2c5da41b78272053c0b3417b804a053c09c816700f600e4209800b00a22a945da91cb0a0e00a499e82bb1861059e01c8413001630720b1c14b162104e609c816302f504e60b18a79004a0144014814f080a00e42838be3261a3ea458792650271058e09d814f004a059c0b141858826061401c416782ce141c03d84130072002c02881b700524cf420f875f0e4a472c5e79105177d06de0c08a890f6a4b2c54f41678a0e01ec209803900160a848e58a79030200e40288029267a20fc1e593a31305058e0a7802514de2e746cc803900a200a499e8ba518ea00920a7c0a702774c2c01240a7814e0142012c02516a102a61e181b71f5d00960a780a90072104c028805d255e2e34012800500a2089c12f83e5185102a605480bd882602f401c40a9829e059c09d8413080a02a40b18521039e009478388d104a2040420985210152014402e803900161ac41db8379037622146678def17d9073e209803900162ebc5cb8bb70d0a1cbc69d888482c702a40b180251719058e209805100ba0f0c01c84050016234408084c50d6104ee0e78025080a184409d88d102023c1c128841300a2017401c800b02c62fb41db867506f246d488e8cd882770094209805100ba00e4272813b149a097c11341cf8072104c0058baf172e13bc828875f0eae1d6c3be87510eca11245db86850c4e40bc35b86bb160e194c1ce847b025e45c425984312276463c44b80c312fa06ca0b3c14f02ce05ee202817b202e2f8a0bdc4f917c5059e0a7803922fe058e5c6927f2639053e5a8805108260174053d2bf00732fa401c814f02f6029a0a7c039029e014411f841300ba05ec5ac414f95aa053c0b180a6829f014401c814f082601749858b58829f053c0b1d30b0071053e0a7852702c62fac5a88051046a388410c416380723fbc3ac86e31c6a01440a7823500722d44927896a829f053c71b8038829f00e4033893880e30144209805d16b101862ea91ca80b72ef43798bcc8073016c01c8051082601c4154805d14f201840a7910317ca029c5e7907f0ec21c4c5be414f88260144154805d029e018640a8060829f01440148413055201740a78e9b1b5e04f41c381fd181e21820abc715039d053e5f290510eb21c540538be715aa4bf40048001039e2e32053c051082601f6154807c80e300e41038a79177e01c40288043082608fc0ab814f102a148c0b38e8d04d2394408088310186105c3b0871303a2058c8c885b7014d058e028823f16d62bb49868b2b26f2058c5eb41d195d6313c78f8b6882cf104c2918051102a08fc0ab80dd10fa412c7a3897505ba106c3ac87570df2328499f8f0e829f01440388043029e3a341348e51035642fa0a7cbe700a208fc0a7815788021014576414f8152014401490cd082a1d645f18261179d02a627c84ef189d01c65df80511c3a08fc7ba8618807300e402dc52f00a100e602d80a90072053c0ee8051007a)) (q (ReplayFast.packedGroup 6 0x28b201cc0a9009a06040358061046e493c2be85a5038a00dc18d841100aa08a400e82f7007230ac6e882651ad500e6208851b07c2015c01c81e517b9015e03d874100ae3f2409785dc85ef0f0c7d782cb04a218e2114c31b030201ac0e2857d046e493c02a8a2507c228b472487410dc60c4a02aca3317ae099402a40a9809a060403085a5006e0c6c0888a9f13ba273c1f08a9880c3169401b831b076e02a41148a1100c22efa114c411153e2774544846f0a9a39ca054c3b7030201ec0358037009a0c6c2ea80a905ee08a46048c5918be195431382428453099c28f822885ef02a41db831b05ee11bc2738389179d0bde2d28d6717ad02a61db85a5030201ac026831b08222a7c550846f09ce0bdc13380a9154e19541a240a9891202a4080917b1f750bde18d8a9f09ce11bc24485a5009a10448248a9105ee2a9c1a2c6850c4e1adc3a687c285ef11bc2d2851f0786269c343878d0ed216fc1a2849881c7385493c8faf14620a1410a80e28593385451882f71855015e00e8e22807334dc371826525be360c51d4037807200dc02690270302044418d83e318b62cbc9248c3e807301341f38181006e04440268029224a0c6c1f185a51d3609446d7810117ca11bc2738d9707e900de18d83b7006e2a8c6048c5a806f01341f3804d07c60edc02b807b063600e45f2846f006e0eea01cca99154200e45444057809a0f9c5f4804d076e0f942d2818100d60f8c18d82c900ae0a1409283e920420fe6343876887d330ec2048c58859301341db83e507c60c6c164846f07d20fd661487c1185d0fa61328c4885932f5c61d8c5921ca348416443e58b4a01ec1f1831b153e2a649a38348877730643e08c10876f060408843b186362f92153c4e7086632520ffd1c1103103e610482a6819f03e40678c2f0cb610cc04e40cf8a82088c0ff8bdd019e2cca07ccba5176e2c1c32d84fb086603e2030c01d128a01821c3c365070d0ebe00f8fb2874700ac1dd438b87f64d521bfc2e70c990df6241909686f3241c00543598842002a1a7c53f12690d262038e2c868f15142e6434398a232dc61c431ba2e60132114d279245608a418d433d8c8619da191cc4918dd0c6e95983b085ef032c1328d48859316941328df68153147c05442c388660b0a162c48506350b0e32d81271ebe126a160c06b14b90aee0358b5085732594963895c856f1e142e642b5982a0ace3448a1e8547104412b854126b503e623880a31e8a1252035c04d01f229e4035917317c60f9c6048a3326a60f8461d428b8c4e1a144478d3b112501ae8b98be30bd236a45f3868900d62f7c144c3e3142101ae219812521ca157477787410e8e317c37186d500d509ce32a837d0a8244b44e942539812320a121c88f225a224210cc1251c01083e4088aa683ff189c21f85ba83f33f2421980cb09ce1eca0e3d2b100b106fe2d284110a821d2c2e0405d80ba029a0b1c0a308e21bfc3aa406b9cb2189c0e3406180d63182010c3a104a60aca002c11114f2018400280fd030203540b18a11019a00845df416382c60fe45ce41638192175450082a1050e1f4209dc38b037d001603080050302035409d4021804200cc10d8ece8277060468a8177027603343e5815308f904ee06487cb02a6052c4f940af819202bc3e54005827606042ea80d50192058c150800482c70324099841102c607fc007801b19c6052474280a682c7060406a8133037604e40b182e10c3e18948e84005800a1f4209dc41104e604ea0b1c0c905ed018600483e7009900260048ad517ce0184127910302c604cc2ea82a1239607e41078a1083f3060406a8bbd143e033408c889c82c7093c881816304ee0404103820f13de28940a583a1019207e20b1d103049e081c2088287041e27bc5128163146d081e50f8f5b163905a67468133030a3d6c0534061a206093c0b48cd507c6018460c8c6117de1c74617406180c232dc5ef406180c2306c2048c1082d333540b441f99bd63dda0b4c24f02ce0a1c88181bb0baa04640b4813303f105a60db83a1050e104412d82432219058e12d814b268101e6279928480132b5403c816300122e5c0b48bc8801306041f882490baa002410c8207050e087406a82a1019222ca103c411143e033401092a51d0a305c0a5850d1fe6163458e400984320a240048207146d0a2610c80dd0492287c60d8223067908665ce89ff040f03348e082071ce5058e03c804d1d363dd41f1825117ce08642088bbf050e32dc10e81631f2108665ce8cb7171d05a610c8a16811f054c25f939480f3023c56a9031030209c406a85d5082201e468a80fd00ee01d470a902d02ee040400d884d0842139425585d31dca332c0b484110512033495287e10fbe1f743f286a3167d0a2651289e902960a0606482d3115105a650280cd254a1f945854079882240c41388139014e00840b4813300f22164671424382960612047c08f15de0a0456680dd12ea40b40c080d513c6033411188b72192090c4634281805207fc4ba80dd04860a2c8748848811f023c07e818101aa0a2414040fda05a03f2144c0dd17ce10441518a37019a008414442a38a820a2e06488ee851343647424281a05a03f45028f5b160d09ce0538169830a0334010814b1d0904ee0b48f5b0275023e0148f6703fe01341f18be7171a2f3c5878bdf21ca) (ReplayFast.packedGroup 6 0x1545da80e5186101561f19087049e13f405280551aaa30a40728ba880ab13f402a8bae814b1e5c21083e7086e36bc0a184b71b4e32cc052867d0b5e032421988e1137647a403190e9199e15dc4b18999069e4e3a0c6c4fd0e660f9c0c68a9f1c020f8c54c418da2f610dc399818d046a0664289922b028e249a0cccaa1154e0e8c9a8418d81ba417c4dc4169837e2f8a0b1c0d520f5053e9618e751ee5033e99485ea814b196c32a807c80ab03945eb403797d20134033803700aa033c05287b9051a0a9a052c07b029e029411a83e317c6052c08284fd1d0611c43c083890e1a30a40cc82671f0d02960a583e3014a2eb47018c38819f013401b807b019e053e68a8618819f019c0b48b2902820c5a02ac037161e0154508408d9bea27ca02ac105003a4aa201bc04d011a00dc02a8be31c2a0f9c68a83a3038a317c7178c5880ab0134046805507ce345406e81c505ba221a02acbe3006f008c7e986e70e221b9437d8489086e047c27e80670192015481e843304c611b43f88037105d02365c18a1080d733fc036405d87aa1d143b3846880ab047c27e80c91aba10cc17d86e70e2233040ce8197031a3dcc24e82f305aa05441d440379b8a023424484fd028e065c1ad9166804b00140a740099216382414c4005819e01ec0358067001200942448cd50009009601b81ff009a0a8c0648287004a175403d8162801301ac026807b044600241f381ff009a01ac02e82230912019c03d80052206002451b8a250e3a0152111c05d050e01340ff8025006e175403d80c902c7058c1f1826507ce0d0a0b1c0c90baa0994518408f9462096c519405d80d601340ff802500f6287c60d805d07ce002202ec025009a01ac0ff8a1f1b5e040474d82510b4a10442ea807b182a10dc9a784fd1f76017460b8b1d02622ef40c687710f260a848e59277046e2622035c04d004a00dc2ea807b05460a1c15280c902c6023c28682a107ce0f8c0358e15044501ae026807b0baa00dc01282a3050e03240b183e700d5023e53c82a3022e023c5f242a5854a2f8a153c3e318210a9601280370baa01ec152828701920992152c0250822175403d8a892022008c37086e519421bec6e291cb0c9d0a8e0128bbe84cb12242198437107a08a43ea425b8866046c0648f1b0002032478e42378a262f32114d1e9054a0bb439d4223987a310c1d385090c4e2604475898a83ff01ec01280330822175470b87950dad03e606a934f01f107965d483e1172d058e06a82a10fa100960b180251421071608b8d5d02a63b6c37341bf81aa06de21b907a804b00945c180ce830b033427e8dc682d3019c08f838082c701341f38025019e01341f18be717be3d34872407f87ce284201cc2890099009601280cf14f2013400f803904e201dc0808411019a00cc78286d70dba3284388842100fe1394142843b033904be2418485217a3f7a067c03716a100e6012804f006e29e412780d50072032c097807b000a314a01cc037004a013c06a80cf019a04bc53c824f0071033e2d28037004a29e40678411022205a40c2826d00ee04c40b18afc830b00dc5ad4169891210dc02780d50652196c065843305862384237867d1b4e2daa067c025019e0334027803701aa04bc01280cf14f2013c03d807102d2001209cc0cb114504be2448ed081f310dc3ea40cf806e0142053c7851dcd01f69b78bdc80bb2a6c24b40258f3200dc01c8489004a017406a843720f627e202ec03700ba40c48438b51171a2fa427e80e5179d017624482bb22f603241f183e715322a848728d550e8a2a7c3b38da725862a9a012c039014e00dc208802500a204e4818843309fa06dc2d280e503764de40c2929f1cb61bda02bcd9f0f1e0dd201cc07b000a2f8a01bc03700f6015c1db84110baa472c2b28a11006e01741f183e700722f7c035ccb717cd00e65df8037806e015c34483b6806f175401b8057030201ec033806b00722842030cba924922c1a02bc5d500ae01ec1db8489086e033a02bc037063617540268057049e09ac1168da9072a213454f8aa11c622a9a02bc037009a0edc18d818100f617541608efd00ae04ac1f08be517be49245874057a06201f201cc26b046a42fc92782c7077a0eb411a826b005603e4770403797d201ec0c080390222122402680370baa10dc0308057019f0a848e590e280af0f8405481810222169418d841100ae0ec423789cf058630a2030c07b030200e40888489086e00dc18d85d500c2033c87782490542472c09781ff173a4d3c60c822312a104be5198a35143e281423782a2819f0604088831b025e06fc23784e7019e334c973825102020714617894f1779071623785a50cb60fe424c40cf819e2bfc5d241bf98b22f5c60b825b129d04be2d28a33144a287c23784e70866159a030c039006e013412780dd00c202a609b902a80c3093c0c081110636015c030846f015204ac03b82511b52033c5c58c2f17ba19540df40cf8b4a104416140a986360604088824f00ae00cc6d480ce80c3122421b8baf17ae0b7421980cb05a62374874899680af16945198a250cb60a9a01ccbe9015200e401b841114222efc143825d0a8500e6030818100d600dc026831b082208dc92780a90072122402b801d05ee19f4097846f09ce0e2492e8bdc825f3f9c5eb4057863628cc1ec805587c2))) (q (q (ReplayFast.packedGroup 6 0xdc2d4800b07fa11ec2368f0b01220f8c0bf8bd704b603a2048c07904b613f481e8a9e80f3313c01b800b00f2045c1f1826880f303240a984f301ca0f8c61c405d806e3c2c02e8079012213f40df8bbd17ae09c403b81011eae28920dfc0d50b520ff423d84831e1609e474793331fee4d3c06485251c1e236a048c5a907fa11ec785809117ae03e607c8a28812316a41fe847b1d1e305203cc05d006e3c2c0df807904b62f5a03cc0370b520ff423d8f0b01aa00dc2d4843700f202420dfc05d006e16a41fe847b1e1606fc5eb8a5f1eae28a20dfc0370b520ff423d8f0b01aa00dc2d48437182a01e64c7826f0a4a0e2c65c859107de2f1492a405d806e16a41fe847b1e1600dc005807901220f8c02e8bd7067230a2048c25b182d01e601b800b182a0f8c02e80e917ad01762d4898f008714941ac4037806e06fc1d08079008601741548005019210dc0a780910d1e216a0dfc04300ba001461841a58192069208dc4f31809014e154880d0a3238144034043800a017402180c90122010c029805d00f634bc0028437029e1eb440441038236040c59c41a5886e053c4514053800a017402180c900a6024621b814f0fa9014e002803700ba010c029807b055208a40488437029e035442d883d055e018c40d4091834a4b240488fd88327053c3f840538086014a0a7c43318a903ee08b917a8087053c07d813d00ba064c23a850d044e37fc33686730085064e0c980fb027a36bc06a800500ba03240cec07b032b05dc0cc87ca8327053c02e819d029e097c07d813d006e0aa403d81931a5234c48e78ce306a6003c4884193806e017407d814f027a36bc064825f01aa0aa403d82a1000a181c46183a718d5059e0618193011d03ee02e800518ce001402e80fb031e03240b3839d006e06fc72086e70e2206540a581d081f7059c0a7805d006e0aa4002847b026a097c69481cd2592067406480fa833b097c09a847b02a314340ee40fb9a5204d423d8489065201ec9088d3101f6338c18c835306ae0d441e68305022a124c45e88a7117e230430281510971059e02e800518ce059c0ce8489029e34540e241d1800a2c6a0e2c00500ba063c0648037073e0e9c03d817703320ca4154807b0f961f8c1148801055a1ffc1b5835b06e2200c402856b102506760b3814f00ba00dc00280c91a2a06720dfc005031e032452d814b032a1c3438587031942368c1fb419d831e06640ca870d0e161b8c7208a5b0f8a2b0a0ccc14b02a62cf20c7c1170206296a0b3c14f00ba00dc002807b0192059c1d3825f158e045c09a82a90f92475c11480d70fd20c2c2c2416780ba00dc0648167022e0aa403d87d30452095441d4167826a1fba0a7c05d004904ce1e58dc921461a3428984e109be10a41028e7081d30ce461a40e19aaa2a6205bc7d310ba115c42d408f915e25240c788fe80bb02dc0648433009a023c03c843701d2017205bc0b700f22ffa047c04d016e023c03c803717fe13f4064879d0866046c002843715462cbc80886e70e22490c90980e118d102de0268079019210dc05b80e901aa39bc5f140e980f210dc04780c9006e0aa46d78e9b1b4e444407484fd08661e7442d83a71c0a04c459940e998ae0e9c43040e18902144c346892709be26dc0748383133d02de01b8079011e01343998be309fa032415491cd14f239e481e806b17da0524289868d2415023e03c805380a62ffc12d8c0280a701e401b80b701aa032403d84370332023c0298177084a22b42198c4f09ea2ca2029c0c900a6313c27e811b08660384451813117ad014e00f80330192096c8a08f570de2046469e8c2b00a614e410d8bac816f01e401b819d00e3032421b80711b5e0f8c05b87d508664c0c61c40b7886e032405b814f189e13f4219879d026604c4595414f8192096c0b38c3880e301ec0ab814f00e1067603c819997ca096c0e28a9c80f301e40bec0d501921f6a03cc07917d1059e03d81530886202c0be87d680f3032402681671b5e0f8c7ba81011a2a01ec212807901ca0636272842080f330ec03c8b2482cf013401b816707c62f7c92c86e11c8229e20b3c04d07c644fc54c81c5187504ce1548bd70742085c42d40e187421daa02ec0d50fa900de02e803700ab001460e403780aa00dc02e818d0332038410380d50192059c1f0813281c3015402e8037031a06640708206826714340998dff1a2e2f3428488e881c33fcc099847507e214346ff8227201a187467284db01c20fba0ccc05d031a032450f82d1182d063602a803700ba06341f38daf1d3604f460c81990a1a369c5e69111274609f42848627074626a20ccc05d00aa00dc0c68daf027a2ef41f18f7503a1063602e816682d300145f540af800a2a9202ec04d00aa00dc70a8d150842139405783e707c63dd45ef80c9081600ec5f28f81088611cc02e8b2d0c4e2cca057c055006e345470a902d049e01ec06a80fd084a05dc0579305144a28ec51b8657074a032414088b105b622aa052c627081e110c02e4037806e29e202ac055014a305207cc1fd2281029602a816700aa03e40528c171aaa0a9a052c3e71832306c6d380a5179903e602a8a1f019a03e202acbe317d205a401b80550099053e0a9852309fa10dc064843311b605f44a540e59e323e0a052c433023603240a7405589fa00140c6824f210e) (ReplayFast.packedGroup 6 0x4020802300ba3454000804100f2008e0118043000200dc012818b0285009601180372062010402a80251a2a00040208043004604f4012800500f605dc0cc811b00a501e600280c901aa067202ec00502f63d6c0c84023800a010401180011435008e0008041004a0f8c00280af00462cc47868c4080870104000800500ba36bc06a804302060692021c005008200dc02e8001004a36bc06480d500f6010c0ca405d806e0104000802500ba010c21b86fd000a064a021c4750086054202ec001008201ec0bb80050332063c3f140438cd2146425880791f6d010601b85a900820ff4000808d08ea264421b8043028609e49998e9b01aa0d1c7fb8cb90b520ff45e2805d0bd60e5c0674043806e16a402083fd011a11d421b89910b62000403d8daf1dfa03540218091011e0264309867b04f20ada04ccefd0b5226442d883fd00f601747c6909f0bd61e142b48cb904f20cfc14e93a305da113c05b408f80163bf40488daf011d024600585a92666144c3468f7d0266165436840439b5e035477e82770b520ff423a84370b62010c5e2809100ba17ac0678cb904f20cfc9d187a30131033e30d85310aad0176266805c8123002c6d78efd011f09dc06a85a91fee172c13c8ee502664e8c04c4043801636bc2d485130d1a0fbc2f580430ade19941e9408d806e16a402083fd000202340478091028609e49998cb90b220e2a048c5a9019e0ff2047c037001602341f380d50b520ff40488437011e14941c583e10b2a286446c408f80f600dc020808d00160f9c06a8091086e00040bb85a907fa4ccc074808f1f86121c21480f9113623f422b88fa81f3000403d8424811f00dc020808d00160f9c06a80912666023c074c0010c1502462d4800b07fa11dc048838b07c2112c0749147094a3862074c5a90b22172a046c0370b5201041fe800101d210dc046814304f24ccc65c8e9b1fee14945e2838b0102035492a408d81d210dc03d800102ee00dc2d4804107fa09dc6d78efd1b6203541248cb90b9609e432184870e56182c04686c30d8a059a074c0370b520ff406780370082039406a8091178a03e407483ee81f316a475980911dfa4e8c03d83fd08f217cc13b838b0b9614c42ab80710c4203e2072c5a907fa36bc067c4a306b1017626a88d88083000402e86fd028200dc2d4807b0082054c0bf80e501aa05540df8cad0d8a05d40b38595019d059e0c1889b02ce23e20dfc5a90b32172a0aac03700ba00040a086fd02aa01020bfc037000201040a98bc500ba1bf40a081558b520d641fe843709961fca0a9cda70015010e2d485eb0b961b3c365859106120552020c05d006e0104021414ba0e20ff2046c34b08b225b2020c07b000205dc02e84370dfa050401b8041011a03541ac86c3037d03961f3800a8083010401b85a90b96023406a800100ba1bf40a0808f80f600040bb84370389023601b800b07ce0106000805d086e00dc2d48041011a0ff400585a91cc60f8c91786bf06b1023603d800102ee1bf40a080d5011a0d2c44d88fb0d861b14230808e811b052c0a9823d011a2cda020c07b000205dc02e8037001616a47fb85cb01ca05fc0f6854703b60ff402083ef042635041ee8019085a121c04b864b05da250c7c6404187fa0f8c75c83ff0d16121c21680190082084494540e58b52172c38d80e4838b16640dfc425069505fe000805d006e058e2d480e59b620ff2040ceb907fe3fd202ec0370016345401b85a900020174040813f012203940b1866f02fd06de3c582bf1f1905fe1fe90450715058e01b85a901ca3ee42e540e5806e000402e8081027e024406a85a901ca0f2c9d1835907de0ff41c5849f01f30f6c05b40e580ba0fbc01b800100ba020409f8091178a035407280e98b520ff48a3838b094a4952072c0370b521c6c2e58e9f000201740408ee5005e0c7c09f8091178a0ff423b838b1ea60f7400c809705d20bb41e4869b0e2d020600585a9125a19d488a85cb04ea0d6470a802f010203862c885eb0bda0e2c89b40819c2a0fbc04080a189460ff2040ce9f07fa11dc1c5856f07ba3d4c2ab80190c46025c1768d291911017601b800b1a2a00dc2d4800b0002020409f805d01220ff41f384790b5201c42e584a106b101c60388eb88123002c75386690a3201e2040c037001601741f385a9222a09d400586750b963a7c75c83ff1c2a1a6a03cc4b11d1212d2038c69b07160bac67b405d87c6002a000c1690002017401b85a907fa11ec2368f0b086e01e40b18079006e002c81883e3010201c460b4081824213f40a98f81182236dc040870a80f300dc62784f302a602043858384800300dc78585a907fa11b402e807909fa40f401b8a9f02423d5c000809113b900060a984fd1eba02840408fd30e1600047a0877e8123002c1f180e080f300dc78585a907fa11ec03c805c8103103c65087511102020203cc32914be01e46278f571461017602e809101aa00dc2d483fd08f606da02ec0370b520ff423d8f0b17f6039404880d500ba0aa401b85a907fa11ec24184851e1613cc07c82790a724ccc0748cb9056e09245048525178a14fc4b482b881d316a41fe847b0906121478582790a724ccc15b82491412149445a40e5806e3c2c2d483fd08f6024406a80e502a6313a072c47b086e03243e587d501d645ec30187c88123)) (q (ReplayFast.packedGroup 6 0x398c26b939a80470f9c66a803706b1002e1cb8cb8801332e46808ff6800305a400485a9000201ec01183fd06b2002c2e5804b00c1002e00593131ffe36a48b985a90c861cac68081c1029632e46a9812b204e09c4007804101ee016c106803280c3002c2d483fd22e636a41c593131ffe0d6466a8ff70b9609c477285310b22155c74f82471b6217e42f981c107c6034c6a9812b1c0e003c07b820d034e056496c404b801616a428a851f272e163c1c540419d7a0cfa019cd391f19008e004800b000245cc0048023006600ee2d485950b32416c38c88750b9500ce020803b00020024011806106b206bc000800900660104011803b00c2040400583e70b520f8424484e50096038465c85cb04a23fd438c83990b2e0ff423681b1269e3c5c0e7404b8b52012c8d485ca80c316a4030800b07ce16a402d804b0b95016e7fa87ab00b5012e2d480e0807700242d4807b1f1a00ec65c804b057e0cfa025c009001616a4011803b006632e4128804107c21d747628323156500ee01180090b22416a011c0090b5200cc24480410076012c2e580911fea0bac38c8577052a008c75e87ab011902460048033008200ec2d484890096172c65c922f052a09bc1b38f8d213e01ec6898023011b00041ac81b309ca030c3fb812500f62a645508aa7268e029454f404b8b523ae41ff9084807700240208bc5001616a401d83e3009602342e58ff51d7a351c1cc84d903623062046c04b0012002c1f1803b008200cc0468ff71fea351c1cc82ab05662a22046c04b0012002c1f1803b00822f142e48e07011a42141cc81b10cbe2f32046c5a900c34784842404b807600242d4807b067e01040198009001616a4025909f1f1a0f8c01d8bc500f60a746a384d90eba094c562404b809600242d4800b0bd6427c7c6800107c600ec019848900f617240678043011a051419f8060811b012c004803b008216a4000807b0cc202442f9808c812300242d4800b009617ac067803b07c6198485e8653213e3e340208bc50066122421b807b02020a7417682e501b232f4236842911b2139404990f10121024e244843712ae45ec9a88aa6811b16a400583e3213e3e34030cd13053a016e17682e5015d012e00485a90bd615bc01d8041178a00cc244807b1fee012c13d80090b52172c2f5856f00f600cc2448041178a00ec02585570c46427c7c6800122660cfc1bb812d02c5012e2d485cb1fee427c7c6854f03d609d4899833f07fa3364760831d03f62f7201dc00900822f140198489001600041f180610096190434d8f5504d600ea025c001001200cc2448041178a018400583e30b523e342f583db07ba012c65c8ead04de0af40178f5300b6122421b84d90e521fca025c56f0b92186c06785730a0646ec025406180160f8c2d48ff70b9625ec137802f1d3e3b9401d81c1036e1a6c66c909f0bd60c745ee853507ba17bc02dc14507fa03bc00c404180020104004403380662f8a025d24f21223d540eb90a70c02012c0498018808336a40054033800200247ff800a80132fa404c804d000236a405b8489086e00cc33e800907ce0f848b980e90866009c9848bd7144a010461440098132016c154800901c602da02dc0b7091201340008da9006619f402d83e70842122421b800114222fb432a8bcf0866032c03081ad11c10186219857080b702dc244804d000236a4019867d086e026406e805b22e60024210803b210a10cc5c68bed0caa09cc4d1853d035e24a202dc0dd0cfa10dc9a7805b173a30642a089ba80130134004800107c6409c6d48099016e00cc06e9173086601845f6865504e60274617406180c22eba019c0090002013405b8da9026e36bc8b98a1100662fb40468be481d32edc50280e9175d038e2448437049228448e08433103502de1db8000815f03640d940998012013400090ef005a36146d4867d086e02645e7865b086621ca04cc009000200b46c28be2811f483c19283fc80f317e4933403b99b63882004c001009a45cc000804d00f20f9c7ff800914f200ec5198c4f26a630ea01dc40f011e00ec72484430e8a1dec04c846f09ce0d2426185a31aad026636f8a30811f28b43448c3880f3002402680011ffe01e462d8c53187e103c23784e7088600ec1ea83490e8a168c3bd8d57098501e60048a79009a00047ff80791b52023c61e821918b1023e21b808f0132317a047c437011e02663138098811f0864621407980023ffc5f1400994f2013404783e117ce2fa400483e300f202465198c09146101e603c82b480130f8c004809101f100261f180b70012316462884e710fd00261f180b7015e038c0048a3309ce28c2071c103001300243448001175a313c07182670591040e21b8a31086626ca05bc0010a3e02dc07cca3518c231646288c6501d300cc04640b78002147c048c091015f28dc3448c528123024431380af0012223c1218ccb0c6e19546e8918d175902be21b8a310133195421989bf225a26f2048cc570d1228ea047c04d1ffe0002046c4331c2e1dbc6ca4079803a390c112852a80bb456457e400180022d4202ac0cb13f9014e7a3886c808704bc71c404181961d2201bc5a907fa398c6d88525245e1afc2e540258b52133c1fe40238b5232e41b885ca800b16a40408647048d00060008041004600940e88005029e0a447898a40804b) (ReplayFast.packedGroup 6 0xc6c0768f0b02b2019c09780bb20aa01340838147025a05bc24080ff06b620ca097c001025e12040b7819282b30004097848102de05640c9d13709c50566000831b017641540ac813114c10566000812f02de120407f829b002104be000816f011104b65ab8b4d14b9041e000848102de143487c8ff324da36cc89b85af237204b40ac40ed800203b40c98045002612040b7831b025e041c0cc823106a9066600091c5032506565598ac514ea395c56340ed800237ec6fe80ed0002415409a816f090205a407f4193a32e00020c8c6751f7d063e136928c8317451c2e54189a33a3a4a05bc4fd016d060e8428cd882ff09ac1ca884d13b105ee08f803681eb0e4c07a8178825717d4966408d8d0a103402487a51ffa0f840a4828502561e6c046417786420c9a0bac37f0cd609bc4c783b925aa470c2d6824b061a39b20b9c5a903cd05a6008816d0722022203dc07b228d059e03b84ab0681058e083800082bf10841bf80490f4a134426783df25ae0ff20accdff08463db20aac4210099048e0d08902823304640918a6c80ab013c066805482a7451c060415187f640740ad8013011203fc1c892d0829b0fec2f3809109c5052e1778045194904ee77e8f630346366a099c4f11c6504be0b991ae825b04d4008412b898e13242368441069a0ff2083c16f1bf64cec11d808880471a640b98022800b44240028cb881f309742d2801d0916390a00fc01f0196071a072c04f01a902967b78083037232940738209003101f61cc9084801f003c2d686430b96003c2d6800100fa02940dd83fd0c9612143218cd515ba3a7c21085cf0b32164413885eb01ca029c29280470d9a0e3408d40e58002003c05281bb19aa3a7c2cc84210b5a0ff432586431b522f7466c81af035244e2052c5ad0bfa09e433085d119aa0d1c74f407d801e17ec2fa85fd1dad003e007807d103e06ea045d129064e0e4c045407d801e000440f8f351c2a01f4138823f06f23bf47e6842106fe3d8c68a84ab001a174c04281b914ee026c05f8c87059a16741f7407d8002003c40f8f3500fa00a401e80e51c3a3de4053407d801e3ffc0078001103e34545eb8bbd1c2a3cd466a83cb014a0f8421080ef014e01f4023811b271a208407c814d101e020c0d840f993ee086c5a340ef8b5232f4706838b228e04aa052ccd5001e207c05240a7888a021a052ca0304922082007c00f179d01f61e58afd27462182012cfe90d3e008e1cc8088801f000402680230b5616a41fd9313215a456c098800f001a021c0428025037202fc7b789af07be01f466380a680fb062c1f7402580460004026915b001a021404385ab0b5200941f0900b07be13442104025809a00048ad800d010e008c04290ad026244a4007818b07f6009421084d1086e0fbc21780a6804b0094000915b001a021400782790842174c268867117423f92012c0010b52456c0068ca505ce0214989827919aa17146788da71a1a0dd2011c04d000233541fe80250bf217fc4c8848301de01f421080a5020e155c2e5872b1b5636a49178b4f00461e941248a03211603e2083c0011c1a0ff4241899107c2041c395838b0257411c2e54107800233545eb83e707c22e9421084e5177a0ff42368da9028601cc03b80d5001a021c04281b902920ba40c487f7020e086c7bf812a814b00041fe80251322120c077807d084210a4052812d07de04bc0068073026636a40a141338e562f7434b8d270b96166466c412f8bf22dfc0438085194a1a7c7b782e7037236a40d4872b17ba18cc66c412d80921e2208dcca5008a05e429640efa62609e421085cf0cd6149203ec001047e3bf4210812f0eea42ec1f7402587fa03bc5ea800107fa009407780a508da335409683e10842139409787850b96194c08d86a11b4e1b0c03e848718621034099816d01d601cc0068087194a370c9514133810a02249ce80130062477c14f80f7271a04042d0855b221e1d041eb8c288237000421083e1014a335408d85250cf60a54267861301124e74646829f271a1682097c42104e217342e7859d02be3402096c00107fa00940528103025a09c47b1837f07de00342e68a77045e1e92096c00101de2f4402487910f4904ae5ae8187144d02960008d891b5e40c401e8da1014a1c1c0758444823700049189173090d040e1e883ee81df0004856915b026200342438085099e1082012c00107fa0d6407790ad22b604c40068487004a0212077c00106b20de41fe80ef090e12dc8b98da7004a4ca403e83cb010a17ac8e285950eb903be000837919aa158491880d501de172c3c2824914062d3c07cc187144903be06a8bb1196638341ac837901de0fbc29286650d7e485430040ef87c21e9412485251bb61b0c3638310804703941f1802281d317e48fc40e38276485a070c4ed1e520534215400180022b52069c0bb0b86113a067c85b10c6115442e40c3818621c422e87d48187115c22a87dc804f13f40648027016f10cc17a40379faa1b9c3888036815f0dfc80e8ddb02d614941199290814b362401e8daf0052067c77b8064813b03240354099867a190c9664093a1920b6417e82cc8043086c010409188fe4dfa046c5a51c5101ee321867880c30254760849080b718d42bf404b88e60be2020c4fd1faa033437387111e6d00de27e8ca68067012484a8ffd0f4a)))) (q (q (q (ReplayFast.packedGroup 6 0x30a07bcf7f08de314a061c00101da005470a823f07de111c05780d306fe10dc3eb8de3018500fe0008015015e034c1bf823f21c20a5c1df8e4b07dd005600080ed007e0a5c044815b01ee040c0008297015e0dfc06982f104824a54044802f01fa108414185f10b22005207bc00121c2020a06dc00100924b741ef403f81da00fc069869d01fe2fb400080ed015e034c11f842101b60484292901d02b606b4009808901ee08c4000837f059a0d7466c830f19250486000823f232a035207fc001007e034c076869d015e2fb407f919507c211440908b6b000208fc0964129819a1f6a090c001047e284485b8b71019a310422188e481ff00045f680ff005e03b4069869d007e08fc508811d024204a41f08b6f18b630fc73b8aa28253000401783bd24fa10dc33e93251345048600080ed17da03fc01780d30d3a00fc0948121077a49f421b867d029e268a090c001047e28440908b708253000407681290a4a0f8443f87db088e116c43b412980021694076811d005e08fc508815b23460ef40d9825124fa10dc080867d134645ec00e86951ac104860c080cd0a121494474411d800248c408140ff8002034c057837f05e102be000804502d6021201fc001007e1e94041c23f07dd00fe000816b010600fa055c8f31172160c478408380022e64076802f06fe08fc96e80aa807f000401f824f015e056c0b580d301da1a74017837f05e2424433e814714be03fc29286a911d6268c4998509025d00fe00080af02b605ac11f80d5007e020c0848b99005e0474095862e823b000407e802f010e064c15e82bf05060c441b69160810703b4081403f800208fc0ad80af02d603b41bf9181010600fc081c525084100fe000823f06fe035406980ed0d3a00bc5088b9901fa108496b8193025618bc01f813507663d3c2d985ff089a0f7c3ae8001047e03545088c0700aa06543e784bd1cee2fc201fc001173204ac317855302d201ec1708261060a24d4081803f00aa22ea081c979152a2a12057c00102d603b41bf823f0ab202ba07fc001047e28445ee811900aa0532057c001015610f42ba811c815700045cc83ef25ae46aa017c00101a60dfc11f8379084200bc076816d02d6056c08180af01fe14945cc91a122d616ac96b80ab023b0fbc8e283de822b03ac07a83728207121476a40af800205b40ad816b01da034c017842106f20dfc05781df0a4a0484081826b214e0e54166923d022a1af41968b7282070004081837901a600bc076816d02b602bc0ef837f084214945cc92d7024208fc06a80fd02d6284408e8b7b16ba2dd45bc8b4b02520b4c3428b89133504760008049000203b4069802f06f20f7c2cd811c82532ddc0948b4a82070004069802f047e040a094c0cb260d0486000823f02da056c21080ed015e149406a80d3005e0dfc1bc8b9925ae03f40b48a1107de47141ef859b0d7a047413580cd067630bc6188bd705162f7208ec001047e0a3c26040af800205b40ad814901a600bc21084e506f20dfc11f8e1507de47147fe80af07fa11b407584d71dfa0f7c53b85cd0b96094415e86530d8604a40ba81211856047426c8ab88243047c0908a9082eb11640ba4129800208fc5088b5514c204a45ad40af800208fc069802f07de471470a816902da056c0b580ed06f20dfc50883fb25ae0f7c2cd844d077e3ccc2fc80af028e003c06a82e101960caa0bdc0df0b8e1cc2057c00102da03b4210826b015d05d65fe8aa116da000411f8037142105b600080d3005e0214084d1c5000103fe0008379047e05d485392d481a70004149816d011100be00083e1045a034c042816b06fe08fc178823101fe00bc0844129825205f2017cb990b5616b40b9802f0386006404a80610f0a18aa084c00101fe034c042816b06fe0f840a482f104624bcc80e80ed0842139411f8a11021206645b5817b189d06660cc8b691cee30e20ccc46f1efe2d94614811d006d042653f8a9f1aca2a6207fc00101a602140b5837f05e208c4979901d01da108479a827102121492069c001008a004c210837f05e208c497980d302d206646d4815b077a03fc07b83fb090612140d687850b961e8c33d861306210666000804506fe0bc411892f302d2034c0068f63002603b41f0842109ca0de411f8a110a4a0efc31682cb228a020c12880ff01ee0fec2368483090a04043c285a10b96156c329819914fe43b4371819d170231f473b8c6c833b1d0486b8c38833329e40bec01d2311034e00092f302d2004c07683e1088e10841bf8b9908f63f2c0b980ff0952020c1be82cb25d648a205dcd1f0da5014e18d80bb0281009e18d80bb02b205f49958daf028610dc87783e70f2e009c0978052804f00040be803d02b20c6c1f1802902e202ec6d7814321de08fc7bc8e0d01a6369c9958e9b06e20e1c000879707ce10dc01e802700ca066468c80c310d2118c43c402781ae0c3c185865f09b232045cb802716810666000803d00ca1f5c68c80c282fb2844065817c832738ac000417d863603543ed4159863602ec0a086fd02b21ce20b7c31b16a1056605d806706362c040a087f6829b000411f8f14820f000424083fd02de49b4271814d0a263da48db40bb817603b4083412f88662da2083d339000102ee000810701763d9418d817c825b1f6c0668a10820f1cdc00040bb8002) (ReplayFast.packedGroup 6 0x1041f08b25066230e2020c0010e7e08fc7e48a10806700dc7ff8001006e0dfc04c8c9305d200ca01bc04b1c2a2f8c5a88001002a00d40258e15160208fc508805d0082000411f8a11006a3f54373871106fe005459284711baa00dc0c284fd187605241ce82df02e2021428986530d22042202ec001047e284485080348097000401a8be9002a08fc508804b160201a403d805d188642845b9407b8002005401a8b01047e284400e8b691e5e30e202ec001006a08fc508805d1faa2d4202ec001047e284401a801d002a1b8437286e70e7e34f4660805d249a37b47b983f31c362c9202ec035002a0172034c001002a00d40258b010f4a05245a88001006a08fc508801d00d21b9c38880cd006e065c2848c568097000401a8015047e28440258b3315fa033468a8b2b1cee2c9487087a51662077c845922c809700045f4808d02921e9404482971a2a01ec5b5804b16e101ee0008035047e284400e810500d23c8403d408d97d2023468a8001006a08fc508801d180e4a1c5b5408d809606340008473047e284401a801d1efe023408280cd19f902360008b6521c22dc2025c00108e608fc50885a5009602345b280d316e50236000823f142200d400e8105031101ee0008035047e284400e8015164a30ec62085a5031100d601a8001009a01ec726800d052e022407990e1047e108407e81211c2a02341f740358002024c03d829701120524726803106f203cc870803506fe005452c8aaf14d23cfc1978ac081270004026807b1c9a003414b808901e600540768d1501fa056203dc04d013600d4049807b015a02a406f83bd024236a40ef867d17fe10dc21989a318d1037e00080ad013203d2056c00100f6013404d8121012600d400a823f142203f40068087010a06e40a480bf0842139408a83df187e03dc62d407b8002013404d8121012600d400a823f142238548168fff17b6032c601807b16862e1c5178c8480f7000401a809b009a3ffc0498121205a300c11f80d51422032c70a8015181a00040478bdb03be231434288ed119e01ec5ab88f7074a0cdc46b88cb071a331204dc035150a013404d8d1502b1026e000804d08420dfc00a823f0136146c05683ef01b7000402487a51ffa06e403c80bf190d02b602683e11532000402683e101363854210851b09ca005411f8a11150204b45278fc90e8a1dec2218473248e2044536409b809a026c1f080ad15322a7c0008015047e28447e487450ef629848f18a4e815b013404d83e11b5229fc54c8001047e2844540846f041e2a9204dc001047e2844056809b15862ac40fc8abc815b0004026842106fe005402487a51ffa2dfc03c83df017e166c8c281b9077a02b4135810c815b000400a837f047e14ec260409b800201341bf823f142215e404d8aab155a02b46d481df15661a140bf89d914e234640f840ad80020dfc2bc809b155200545288aab047e28440708a62813700042238a810d022a0a049c001049e0054210800f1dfa3d8c138812102760ca40068143011e024c0428e150136059a03cca7725ae062c08a4035806a01e404cc5a7000101e602680351ffe16d4079831b002a03fc17483bd006608c403c82cb049e02a408a8099060602b204cc04d006a3ffc210851f0b6a03fc03c80a901322f7400a867d077a05dc06f4099800216d401a804d0842147c7ff80ff00f202a433e8437002a0c6c07983bd02ee4df44d181831d96037c4864033800203cc18d8015047e47141f780870066045406d83fc80f3000402680351ffe03fc1de84210a3e16d4079831b26fa0054553812b013217e42ff80790b660ff421c813282573ffc473864302650266210851f1ffe0c6c24383fd0256026421a8133a2f6268a07fc001006a03d61bf8c9281e700047268ebf238900d601a80f501fd00d601a80f2811b02342cb85f081eb00d40268d1501e703cc54f408d8002005407a4035800203cc026803521c204cc70a842109ca2a94000804d011a2a9a099c001002a12dc02680350f4a01240dc80bf21c2321c08a8ffc806b03cc53d80f314ba000411f8a11006a49ec0798015149d04b653584f30002005411f8a1114b629ac9808ab081ff0564079c0f301fd048668a8026822b26bc29b8e6307f903fe1278b8c81e703cc02640fd802a063c03a40f5810e0b2c0448045120503ce000801501e62d44013823f14222c3c5f280e117c503ce079902d1a2a2f9c1f08b51002a2c3c5e78be50ef22f7a079c001047e28442a0857d01aa093c2da80dd16a2033447740ed85d23caa069c0010b4a0124342813281871a7c32481e8807f272401f86b30d5e26aa01fc9ad0d6a275a017c149004b1e940004015809a0004061802f015e03b400a803f07c23ff43d2804921363854069837f077e0bc407e83df135e455c2fb85fb004a03cc1868b89057a1b341fe81150cfd03ce00080c300921e947fe802f015e03b400a803f07c203f41ef9157213605241bf83bf01a60bc453b89af0bf63854166842107fa03cc1e78019003603d40758251004a17dc11f8a110242194c361867f1d1e1ccc07f845915410486366830306ee037c5e740ff80de1b9c38880ff16d600dc62740ff81fe374c5b440ff89ce11bc0be40fd815e00bc076844d07b617e42ff80db0489030e0008015047e030c6d480d48187000411f8a110196)) (q (ReplayFast.packedGroup 6 0x532052c04d1c2a0f8405284210a1a0584063866f0942129c8a38e390b8e168400f816d00263f92063c21f0a1a3ffc046800119b22f7404780c6814b029402683e1043e32342bd804700b102962d5804d02e20ff2039c05900ba00a40398075014a02cc65e80eb02990226086808881230434048400b801632f206ec10d07820352068c01f00f102a601580a8805b00b402640a981a204f2041c0e51bb900b6054802d00fe020c05fc0e5025102861a98a4a810702a45a8402d815200b4041803d0052017403a8f67016634540a64083805a02a4041911707da4b9c02080ab004a03cc68a8179084202fc050915702ed020e054806900f6470406e80e501063d1c06588b6810701a40b4807a805b02a40168083004e043c03d91c100d20474066843701ba04bc7a3895e823b03943e6402d815200b407280cb0fb500b6669802d007a017405980f305124b9c054811d1b4e05e4073801903c2082c0ed80651a660c3c49a8be6823b43bc973811d0285020e05b808300ea00a40a2807a821f00f4014805d01e601cc03a80b3239102a60568fff01520664006802900ba05245f183eb161d02a6056831b015206545f1810f17c9066603a91250105043e21981f909ce11bc592810f084d065e58383eb175902a697380a908410656973803d00ba064e0d18420831301ec1d087d2828b47040348816827b062403240b784a2051403a8cd300ee006c03d8be904ae41ac09e813702622e4c5a280b71609022e190808a82b30c3c9c840b983c6164c03440b385d202e40598e8700ca07540ac411b803e0592071c0af01460bc205dc50d0636046c33480e30175063e1839390831b009c026418b85ce0b9404c40d9807a0162027c04f01b101e6027807880d3013c034406580ca2842068c0d11421062611c8a1080c7018c50841838456284202fc05f142100a60148a10805700ac508403d807a2842077c0ef06b1058e350818280871724021411b9b52046a05bc0c9016d04760b1811c8047008c0ef416782fa375a047c167011d027e04f807a830f410c03d416b8b8a05aa032c03d00c905fe02b82c482fb089403d417780820f7a048c3050111008e048802282eb1334269913700cd05c61fd905d031610820b6ccbd02c905ae299855081270434184809282d347040c3411b8a323e7c334914c80034df400040038006046c00040a58006029400040a78006029c000416782d20002011c0230001038e00180e282cb000c65280008117022c000415182a20002077c0ef00010586223800082bf4a24000415b8006485a0acc0030401055e0018fa2829f4dc4000414d837200020a5c0032745051600191cc8277000c6554139a2360002099c0031b8504b60018cd08257000c694411580060d7a086c38d0001042e80e8000820b074c00040ffa73a000207ed26d000103de001934e816b02d400040f59d860002079cb7f000103b600191de81bf49f400040dba44e000206acc930001034e71d8000818b44e400040ada4620002055cffd000102a685d800081473834000409b9ab60002023c0470001011602280008133000c14f409380060f12046c0030795022600183cc810f000c1e34085800609ea041c00304f901ee0018bbe80f3000c126403d807a0002034c0030491019e044800080bb02140004059810e000202bc15b0001012e0b080008093059400040418092000201ac30f10a500ce00080030295007e00080470406021a00ec00305ce0bac1e64015800213fc03e8088800f09fc001c001009a0054019804b013205dc0208489006a042c21084e5047e284400e8067019610cc0018145034606bc137808522ee00c410a8059003e1b641678056800700040208433047e2844065804b013200d400a810b06fe007403483af000e000c69e8059042a01743b98da51cb209442eb82cc80bb0004019804d008210cc11f8a110196108427280030eca11ac025831b06f236a40ef8035002a042c73d805d0939000e000823f1422032c0208433006a0054085806900060b3c026804b1b520c6c21084e50dca1db472c8e7b093a094460386530cb246d45eb406980020104219823f1422032c025831b006601341bc8da903be00d400a810b0842139437d86f90eda1d8c73d849d08d601760ec8c06809700040208489009a1084272803500ce005411f8a11028201a457e80a308661bec3b68fc48083000402684210096010411f8d150a3601741f74069800200d400a810b047e2844062814c8097000402580410105012e0008041006601342108379002a08fc50880491ffa1e940af805d234a314408a8161034e36a402580cb04d6429c1ca80aa808300040268033008236a47ff831b07c20de400a823f14222ca462a8c57189e4dcc61c4041808201340348e151a2a000400a8afd009a00cc1f08379047e28445b58b6516e24dcc5b94069800208fc06a8035002a042c0338a11028210dc097813880bb0004026837f006610841bc801507c2036a025c001009a0dfc01980151ffe14ec2108379006a019c11f804907c23ff403c83df0b361302020c001009a00d411f8a1107c2010468a8bdf21422f8a020c001009a0f8401a823f14222f7c73b8be4806f0c6c0ab4033809a00dc18d8be5000200dc1bf8099006a324c11f8a11003a005401991a31ffe094458a806f0dc2) (ReplayFast.packedGroup 6 0x2c0b28ddf00f633e4008810d05fa056c043808900ce0d8402b848f0f5100463508010801700040268009002a094405b8ff700661a8401185470a96153c669804705ce03fc0de80190c620184005831b091e33640918a668017153c350854b05ce18c401d4009806e1a8400582e719e6002401dc01d00230134011875c8017005405b86430d4209440088037007605ac00490bd0086002c4c880a6807732e403c8164806f1a840268015016e008c128801100120f842a581f70b9a00dc3ae400b80020d640058524802300540088012806f0074048803702e61682008c001002a02dc321800904a21a8403a8077001e003400888510652016475b8332802f00045f14009802a005c0048013830e2e32004c6a1002a005c004831b04a200ec085805702fe0104009804700ce02dc0a8915f013207d40408cb8807700040268015002e00ec02e819300e100ee3508015002e002405b866106360154128804500760dbc802854b0211011601e8363076a40146ef854b01a100ee000848f002a0944350803b00920c9c1b98ecb0d5500ee01e804500ce06cc894804f06020dca004c00104a219f48de86430f46340400481f3200a046a00bc00104a2334c03a80ad00ee0034014813700ba052404f8196802b000441986a100be0c6c00a810d086e005c1b281a1035606bc043810525c9005e00a805f002e013406281a90841005e0008437002a017c00b917b0fe2000454e848f024e042c0578a91008e0eaa00bc00100be0c6c21b8015106600ec62784f100c62c543588353002d018e350810d022a018c183907480c7000418d8c4f021a1a8406a814f01fe077c62a81a9203d00ee0008437024a0c5200ac05f06361a8400a81b500be01ec18d88330d42018c3098d35195a44b4186806f00fa00ec0c581b080fb000433e837101be01c624787f680df000401f86430cf5018e02f86a1063601543ae405f800201340138001009a1a840814055a2461eac03340518a4a014443388650d4a217a028c05111321acc44240518d4e1ab4441403f84f200b2018c0010319008e00a802302ea108200bc057151a042a008c3690119000e045837a800302f400080e50fb6032c000c0bd009a01fc001803d01e6017406c8001005a34542108e150512017c031816125a601f4667813b17321d748ab91e902ca16bc00880171c2a333c3ae8421016a035c1808031011e1af438b403188f604d4018837d039500c60008cd7126a3192008c0b100320c0407880e7012a1fdc08c8bdd0cc60dda001c03d01e60364000802d000604cc03280110056001a001c4210a1a00f402e8001005a00440038003005602cc0a64011800202dc4194003807a03cc000802d000e038c015813c8003013470a800300020044194800f154d00060268421007e000402a804d1ffe0044194800f00062974066850d00621f6c0198158807f0004350804d1ffe00de1848088800301347ff80110652003c001805514ba142406686a10cea0004095818f11d21a8428680150fc21f7435187de80031a8402680110cea00fc66c850d000200c635080110cea087c5e28070800700dc02a807b0d42013400886751a2a108400a80030b5232f47fb8fe3043e2f142f58153017247042854003806e01bc0268d1500aa01ec3508fff002219d40198051032205940098031021a02440ad800301420aaa018c165006200cc3508d15002a3ffc66c82d71d96062c076837706ea4e4408082510fb634fc10d80cd169101be02686a11a2a00547ff80110cea0b9c07f801d0f623364990916a80a3013468a86a11ffe004433a805080ab1a840268fff002219d403f80d91a2a0a2407a80ef003a056a028c083003a03d201bc04d1c2a2fb2008c04d006e0604008805500de14349408add044e0144052813f0212041c0af813901764d2a037c03700de052c0c0808d10c1020e084814d08f605b2037c0550022146403786cb071e030c7fb8cfb010901be008806f00aa024c28c8cfb01820ff404185ad018d024e0ab80850c2a1e9a041c0c119ba12b2037c0a5006e060470a80930296218202ac0370302004468a8e15011a052c02a808300fd01560078181021203d4039805501ca062201bc06f006e01bc7ff8d1516d5029e08480a680a3143479882271a3e03f409f4037806e0142037c01101a601bc73f83fc80df0134069807f02aa146410f80a51d96036c7ff808d0022168c1fd810f050a062c319928f0a9204042e98251025201bc0ab4129801e023c0bd406f99aa349452e8b7100de40a4714410f809a034c03d81550a3202947ff808d05ad034e06d804d1ffe055428c808d096e004407a407182c633641cd839900021a4c06985a9197a01c47f140f5802a042466c8059178a062c31b40db82aa013428c8fff16e5031e17283091d41004602684210cd2128425580db00222f740268fff07fa38e404685c7018e4a0c6568fbd0669004606d84a1197a12ac337866901ea3ffc1fe8e39011a171c0638cad05ce0b9400891bf000503d60e480db8a1a0132063c129014a03d465c85cd0cde036c0634079808e00f48028de105fe01e206dcfff0376036c19a8d0305fe062c6f0805881eb19bc0878fff03760b84094833501b7338475b80db002603d2094c4ab02a9043e0aa80a51972173433784ab018f023c0198109237e))) (q (q (ReplayFast.packedGroup 5 0x34f40b38dd7043601647e48bae8017002c003c00900220094003802102aa2d940138002800f335400e80130196001a026c07f0099001600280ce80030004580405983ca013202bc001091d01566d3804c80a7000421b4051800a217a027c005134901260008146808f000462740038006310a022c00118a1010e002819a807f000c632403b80022d5201bc001175900d60018aa6804f147c0264025800600945b9831b03f2301a012c04d1b52369c0fc8b6a80130444000800914fe000c026800119aa315c5d68da7254d00861f0804c8013000c026800100f62a7462b8c39001e33546d480ab07c200245d68b69050a375c3908020803f00045f1801f000a00940c28b50804b01340018da9188600941f0814900ae3194599817d0225007e0008003009a007c18d8da90c89007e00f90a116a1007e0008b69009a000473b8027189d0016002804c801b00f407980e30051001600a8181017e0012005c001153a060421b80e520f5001e03d806923820472002c015030200f40908005001600b2002c03d00ba052400a842109ca0014003800d003e032400a401f800201ac8bd400d800200540c08732800f00040ae4005800210dc437800104a2001c144807f024200f400a818101ee0ac44108a65003e00140b24007816e00340038832801b000421b80150302048403f80230056036405b8029001a1fdc437800101f50036000800d007a017400a8181073a051c019c0eb01ce20cc051802b007a017406c837103c2019401a91370d9900a601e80f302ca04cc8f4806480470004015803d00ba050437e814d016602dc3f3400d8002000c00a814b004600340148053180d00a60008003002a008c0a5800d18ae3024553400d8002000c62b8027001a04c460380e11665008e00180150296008c553803f00ed008e00080030046009c60340238002000c31d401d80062fb200ac003002a2fb200cc07b04ba275462c401596a2004e6d4804c802300045a8804d153a004402080250216052452783eb051100460018001009a2d4454c8aa70a3e0c6c54f8a9d02c210dc8bd9032801b00a401f8074801701fc0394009a38201ea001c04d024201ec3508015016e00241288ff70006002c006810d003a024404c82aa801b0004350804d002a008c004800300a2002e05b80132626027c5c640038006005412880090ba602da001c01504a2013400486a1016e3fdc2a7854b00460044005800d03de016402e81650316006400e812d0342042c00140198d4218c43ae40118d42013400a80b7004600241288ff7003e34b40b2803d01a20c1466c400b8002002400a8251016e3fdc2a58cd30d42) (ReplayFast.packedGroup 4 0x4400b8019185a011200cc013016d005e53c8015805a004e00b8005003a00440018013009a01540398019002a00e454f8a991be619743828776803301ec00b8011003a001c001801502aa1394009811f0bc21c34371806d1fa6094412c801b179e4424014401182920022007c285000d002e00280f28013001402e400780060362002c03d0007002c0078005002e3ac4001400580620014005807b000e003c1108e43187a3e9c62c40058012028c00880070b6a00b4005801702de05840028a5d15322a7c01380dd09ce110c027400580160024008816f02c2001c03d8e430dc21cfc00c80a3029e0374029862d000900660058d8116c9004600b8f6b001f001c2da802d14f1002602a8009001e002c0038017153e2a64552846f0b4a0be2007c00b00f6005c0038e430dc2003c62082e31875003e00b8f6b00f6001c72186e10e7e3f2462e8b6b01f2009c43f400b80f6008400385b5005a003c0058b6d005e003c02080070636042c00c8aa0801f002c0078017000e05f4110800914ba0c6c0138a9f09ce2074028830501a1003e00385b5007e088401680348017001c005870d0dc6390c3878d3d0b6a008401681671541002e00b84fd019a00bc0214009800e16d4016400797d2007c0048007001600c466a800f00f63844385870f0e7e)) (q (ReplayFast.packedGroup 3 0x14006400b802e002c0928005001600ec08b80168017002c00a80130062001400b8939003631245b5400b802a004c0028031002e004449c803b008e13cc04e40058002001408540018006013400a80570026004400b80150016000449c831b001e2ebc7238b06801f004c00b8015001624e403d863f0dd21c945f3800f2031000600a8013002e003c005807b1272000400f8037008a0874867401f802a004c00880170002002c49c801b0e7a2bf200dc017002213f404e400b80260054001800b0062008a005c0070016000c00a80090026006c015804b0152026c95c93490306019404b8057033e17e4074805a8037) (ReplayFast.packedGroup 1 0x3801500020024002801d0006005c005802b0032003409e8307005212ec3fb80330091003600380010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27844 : (runProg 6 (evenMask 217) (s27844,get4 s27844 0) p27844).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6409 := (m.poolC false [20, 33] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 33] [58] 0 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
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
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h34 h36 h38 h44 h56 h72 h74 h85 h98 h102 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R (R (R (R Z4033 u8 8) u56 56) u72 72) u120 120)
  have u69 := (R (R (R (R Z4034 u8 8) u56 56) u72 72) u120 120)
  have u33 := (R (R (R (R Z4035 u8 8) u56 56) u72 72) u120 120)
  have u97 := (R (R (R (R Z4036 u8 8) u56 56) u72 72) u120 120)
  have u100 := (R (R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72) u120 120)
  have u25 := (R (R (R (R Z6409 u21 21) u34 34) u85 85) u98 98)
  have u89 := (R (R (R (R Z6410 u21 21) u34 34) u85 85) u98 98)
  have u59 := (R (R (R (R Z6411 u21 21) u34 34) u85 85) u98 98)
  have u123 := (R (R (R (R Z6412 u21 21) u34 34) u85 85) u98 98)
  have good : Claims4 f s27844 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4770 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z964 91),Z6794,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1960 37),(R (R Z7623 u21 21) u85 85),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z4886 u8 8) u72 72),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1145 u85 85),(R (R Z6966 u21 21) u85 85),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z2317 101),Z7839,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3210⟩,⟨⟨Z671,Z5070,Z671,Z671⟩,⟨(R u91 Z1423 91),Z7301,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2450,Z3441⟩,⟨⟨Z777,Z5535,Z777,Z777⟩,⟨(R u27 Z1565 27),Z7477,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2651,Z3776⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z4795 u8 8) u56 56) u72 72) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1004,Z6823,Z1004,Z1004⟩,⟨(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),Z7674,(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u10 Z480 10),Z4910,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R Z1197 u85 85),(R (R Z6997 u34 34) u98 98),(R Z1197 u85 85),(R Z1197 u85 85)⟩,Z2358,Z3264⟩,⟨⟨Z687,Z5139,Z687,Z687⟩,⟨(R (R Z1495 u85 85) u89 89),Z7347,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,(R Z2482 u108 108),Z3547⟩,⟨⟨Z806,Z5677,Z806,Z806⟩,⟨Z1620,Z7506,Z1620,Z1620⟩,(R Z2695 u120 120),Z3825⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R (R Z4822 u8 8) u56 56) u72 72) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1033,Z6872,Z1033,Z1033⟩,⟨Z2170,(R (R Z7739 u34 34) u98 98),Z2170,Z2170⟩,(R u121 Z3132 121)⟩,⟨⟨(R u91 Z558 91),Z4965,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1238,Z7028,Z1238,Z1238⟩,Z2401,Z3294⟩,⟨⟨(R Z719 u74 74),(R (R Z5187 u56 56) u120 120),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1512,Z7394,Z1512,Z1512⟩,Z2554,Z3644⟩,⟨⟨(R u65 Z872 65),(R (R Z5813 u56 56) u120 120),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1651,(R (R Z7569 u21 21) u85 85),Z1651,Z1651⟩,(R Z2778 u38 38),Z3886⟩⟩,⟨⟨⟨(R u100 Z183 100),(R (R (R (R Z4855 u8 8) u56 56) u72 72) u120 120),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1113,(R (R Z6936 u34 34) u98 98),Z1113,Z1113⟩,⟨(R u44 Z2236 44),(R (R Z7763 u34 34) u98 98),(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3193⟩,⟨⟨Z628,Z5027,Z628,Z628⟩,⟨(R (R Z1358 u74 74) u89 89),(R (R Z7108 u34 34) u98 98),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,(R Z2433 u103 103),Z3372⟩,⟨⟨Z755,(R (R Z5386 u56 56) u120 120),Z755,Z755⟩,⟨Z1538,Z7439,Z1538,Z1538⟩,(R Z2616 u59 59),Z3696⟩,⟨⟨Z921,Z6736,Z921,Z921⟩,⟨(R u100 Z1850 100),(R (R (R (R Z7589 u21 21) u34 34) u85 85) u98 98),(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R Z2831 u56 56),(R (R Z4750 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4775 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z973 91),Z6800,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1970 37),(R (R Z7627 u21 21) u85 85),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2949 57)⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),(R (R Z4891 u8 8) u72 72),(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨Z1167,(R (R Z6972 u34 34) u98 98),Z1167,Z1167⟩,Z2329,(R Z3234 u59 59)⟩,⟨⟨Z675,(R (R Z5084 u56 56) u120 120),Z675,Z675⟩,⟨(R u91 Z1427 91),Z7312,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u44 Z2454 44),Z3463⟩,⟨⟨Z783,Z5552,Z783,Z783⟩,⟨(R u91 Z1580 91),(R (R Z7489 u21 21) u85 85),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R (R Z2670 u36 36) u56 56),Z3794⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4800 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1016,Z6833,Z1016,Z1016⟩,⟨(R u121 Z2102 121),(R (R Z7688 u34 34) u98 98),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R Z3074 u59 59)⟩,⟨⟨(R u10 Z484 10),Z4924,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1201,Z7003,Z1201,Z1201⟩,Z2368,Z3270⟩,⟨⟨Z691,Z5163,Z691,Z691⟩,⟨Z1500,(R (R Z7356 u34 34) u98 98),Z1500,Z1500⟩,(R Z2486 u108 108),Z3564⟩,⟨⟨Z813,Z5735,Z813,Z813⟩,⟨Z1628,(R (R Z7522 u34 34) u98 98),Z1628,Z1628⟩,(R u101 Z2729 101),Z3860⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4832 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1038,(R (R Z6919 u21 21) u85 85),Z1038,Z1038⟩,⟨Z2214,(R (R Z7744 u34 34) u98 98),Z2214,Z2214⟩,(R u121 Z3142 121)⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R (R Z4987 u56 56) u120 120),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z7058 u34 34) u98 98),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,Z2407,Z3309⟩,⟨⟨Z724,Z5261,Z724,Z724⟩,⟨Z1517,(R (R Z7401 u34 34) u98 98),Z1517,Z1517⟩,Z2578,Z3651⟩,⟨⟨Z898,(R (R Z5847 u56 56) u120 120),Z898,Z898⟩,⟨Z1655,(R (R Z7574 u21 21) u85 85),Z1655,Z1655⟩,Z2797,(R (R Z4733 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z4868 u8 8) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1133,Z6943,Z1133,Z1133⟩,⟨(R u44 (R Z2248 u36 36) 44),(R (R Z7767 u34 34) u98 98),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,Z3198⟩,⟨⟨Z647,(R (R Z5038 u56 56) u120 120),Z647,Z647⟩,⟨(R u91 Z1381 91),(R (R Z7129 u34 34) u98 98),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2437,Z3378⟩,⟨⟨Z760,Z5400,Z760,Z760⟩,⟨Z1542,(R (R Z7447 u34 34) u98 98),Z1542,Z1542⟩,Z2626,Z3742⟩,⟨⟨Z926,(R (R Z6766 u21 21) u85 85),Z926,Z926⟩,⟨(R (R u100 (R Z1865 u98 98) 100) u108 108),(R (R (R (R Z7594 u21 21) u34 34) u85 85) u98 98),(R (R u100 (R Z1865 u98 98) 100) u108 108),(R (R u100 (R Z1865 u98 98) 100) u108 108)⟩,Z2850,(R (R Z4754 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4781 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z982 91),(R (R (R (R Z6808 u21 21) u34 34) u85 85) u98 98),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1974 37),(R (R Z7643 u34 34) u98 98),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u65 Z443 65),(R (R (R (R Z4899 u8 8) u56 56) u72 72) u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1181,(R (R Z6982 u34 34) u98 98),Z1181,Z1181⟩,Z2345,Z3247⟩,⟨⟨Z679,Z5091,Z679,Z679⟩,⟨Z1446,(R (R Z7323 u21 21) u85 85),Z1446,Z1446⟩,Z2465,Z3472⟩,⟨⟨Z790,Z5596,Z790,Z790⟩,⟨(R u91 Z1590 91),(R (R Z7493 u21 21) u85 85),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u100 Z2676 100),Z3814⟩⟩,⟨⟨⟨Z88,(R (R Z4806 u8 8) u72 72),Z88,Z88⟩,⟨Z1022,(R (R Z6842 u34 34) u98 98),Z1022,Z1022⟩,⟨Z2117,(R (R Z7695 u34 34) u98 98),Z2117,Z2117⟩,(R Z3100 u123 123)⟩,⟨⟨(R u91 Z541 91),Z4935,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1212,Z7007,Z1212,Z1212⟩,(R Z2379 u102 102),Z3277⟩,⟨⟨Z705,Z5175,Z705,Z705⟩,⟨Z1504,(R (R Z7360 u34 34) u98 98),Z1504,Z1504⟩,(R u121 Z2516 121),Z3579⟩,⟨⟨Z822,Z5793,Z822,Z822⟩,⟨Z1642,(R (R Z7527 u34 34) u98 98),Z1642,Z1642⟩,(R u101 Z2740 101),Z3873⟩⟩,⟨⟨⟨Z149,(R (R Z4840 u8 8) u72 72),Z149,Z149⟩,⟨Z1095,Z6923,Z1095,Z1095⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R Z7755 u34 34) u98 98),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,(R u121 Z3150 121)⟩,⟨⟨Z608,Z5003,Z608,Z608⟩,⟨(R u10 Z1321 10),(R (R Z7095 u21 21) u85 85),(R u10 Z1321 10),(R u10 Z1321 10)⟩,Z2415,(R Z3315 u120 120)⟩,⟨⟨Z732,Z5331,Z732,Z732⟩,⟨Z1527,(R (R (R (R Z7413 u21 21) u34 34) u85 85) u98 98),Z1527,Z1527⟩,(R Z2588 u98 98),Z3666⟩,⟨⟨Z907,(R (R Z5857 u56 56) u120 120),Z907,Z907⟩,⟨Z1765,(R (R Z7579 u21 21) u85 85),Z1765,Z1765⟩,(R Z2804 u102 102),(R (R Z4737 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4873 u8 8) u72 72),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1137,Z6950,Z1137,Z1137⟩,⟨(R u37 Z2285 37),Z7803,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3202⟩,⟨⟨Z656,(R (R Z5047 u56 56) u120 120),Z656,Z656⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z7134 u34 34) u98 98),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,(R u44 Z2441 44),Z3385⟩,⟨⟨Z768,(R (R Z5414 u56 56) u120 120),Z768,Z768⟩,⟨Z1546,(R (R Z7451 u34 34) u98 98),Z1546,Z1546⟩,Z2639,Z3747⟩,⟨⟨Z930,Z6773,Z930,Z930⟩,⟨(R (R u100 (R Z1870 u98 98) 100) u108 108),(R (R Z7602 u21 21) u85 85),(R (R u100 (R Z1870 u98 98) 100) u108 108),(R (R u100 (R Z1870 u98 98) 100) u108 108)⟩,(R (R Z2857 u103 103) u120 120),(R (R Z4759 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z4785 u8 8) u72 72),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z995,(R (R Z6815 u21 21) u85 85),Z995,Z995⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z7648 u34 34) u98 98),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u10 Z471 10),(R (R Z4903 u8 8) u72 72),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1193,(R (R Z6992 u34 34) u98 98),Z1193,Z1193⟩,(R Z2353 u38 38),(R Z3259 u123 123)⟩,⟨⟨(R u10 Z683 10),(R (R Z5123 u56 56) u120 120),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1476,(R (R Z7329 u21 21) u85 85),Z1476,Z1476⟩,Z2475,Z3508⟩,⟨⟨(R Z801 u8 8),Z5623,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1597 91),(R (R Z7498 u21 21) u85 85),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u100 Z2687 100),Z3820⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4812 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1029,(R (R Z6846 u34 34) u98 98),Z1029,Z1029⟩,⟨(R (R Z2166 u74 74) u108 108),(R (R Z7735 u34 34) u98 98),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u91 Z550 91),(R (R Z4948 u56 56) u120 120),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R Z1226 u8 8) u56 56),Z7023,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,Z2388,(R Z3288 u56 56)⟩,⟨⟨Z712,(R (R Z5179 u56 56) u120 120),Z712,Z712⟩,⟨Z1508,Z7386,Z1508,Z1508⟩,(R u121 Z2529 121),Z3613⟩,⟨⟨(R Z828 u72 72),(R (R Z5803 u56 56) u120 120),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1647,Z7554,Z1647,Z1647⟩,Z2771,Z3879⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4847 u8 8) u72 72),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1109,Z6929,Z1109,Z1109⟩,⟨(R u44 Z2229 44),(R (R Z7759 u34 34) u98 98),(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3174⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z5021,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R (R Z1354 u74 74) u89 89),(R (R Z7101 u21 21) u85 85),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,Z2427,Z3352⟩,⟨⟨Z751,Z5366,Z751,Z751⟩,⟨Z1533,(R (R Z7424 u34 34) u98 98),Z1533,Z1533⟩,(R Z2593 u98 98),Z3690⟩,⟨⟨Z914,(R (R Z5870 u56 56) u120 120),Z914,Z914⟩,⟨(R Z1791 u33 33),(R (R Z7584 u21 21) u85 85),(R Z1791 u33 33),(R Z1791 u33 33)⟩,Z2824,(R (R Z4744 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z4880 u8 8) u72 72),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1141,(R (R (R (R Z6961 u21 21) u34 34) u85 85) u98 98),Z1141,Z1141⟩,⟨(R u101 Z2310 101),Z7811,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3206⟩,⟨⟨(R Z666 u69 69),Z5062,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1402 27),Z7166,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u44 Z2446 44),Z3413⟩,⟨⟨Z773,Z5443,Z773,Z773⟩,⟨Z1550,Z7459,Z1550,Z1550⟩,(R Z2645 u123 123),Z3753⟩,⟨⟨Z934,(R (R Z6783 u34 34) u98 98),Z934,Z934⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R Z7610 u21 21) u85 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,(R u121 Z2933 121),(R (R Z4765 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4771 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z967 91),Z6795,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1961 37),(R (R Z7624 u21 21) u85 85),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2946⟩,⟨⟨Z343,(R (R Z4887 u8 8) u72 72),Z343,Z343⟩,⟨(R Z1146 u85 85),(R (R Z6967 u21 21) u85 85),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z2320 101),Z7845,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3211⟩,⟨⟨(R u10 Z672 10),Z5072,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1424 91),Z7303,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2451,Z3443⟩,⟨⟨Z778,(R (R Z5538 u56 56) u120 120),Z778,Z778⟩,⟨(R u27 Z1566 27),Z7480,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2656,Z3786⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R (R Z4796 u8 8) u72 72),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1005,Z6824,Z1005,Z1005⟩,⟨(R u121 Z2093 121),Z7675,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u10 Z481 10),Z4912,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R Z1198 u85 85),(R (R Z6998 u34 34) u98 98),(R Z1198 u85 85),(R Z1198 u85 85)⟩,Z2359,Z3265⟩,⟨⟨(R u10 Z688 10),Z5141,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R Z1496 u89 89),Z7349,(R Z1496 u89 89),(R Z1496 u89 89)⟩,(R Z2483 u108 108),Z3548⟩,⟨⟨Z807,(R (R Z5721 u56 56) u120 120),Z807,Z807⟩,⟨Z1621,Z7507,Z1621,Z1621⟩,Z2700,Z3830⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4826 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1034,Z6880,Z1034,Z1034⟩,⟨(R u44 Z2175 44),(R (R Z7740 u34 34) u98 98),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z3136 121)⟩,⟨⟨Z565,Z4968,Z565,Z565⟩,⟨(R Z1248 u72 72),Z7029,(R Z1248 u72 72),(R Z1248 u72 72)⟩,Z2403,Z3302⟩,⟨⟨(R Z720 u74 74),(R (R Z5189 u56 56) u120 120),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1513,Z7395,Z1513,Z1513⟩,(R Z2565 u34 34),Z3645⟩,⟨⟨(R (R Z878 u85 85) u89 89),(R (R Z5819 u56 56) u120 120),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1652,(R (R Z7570 u21 21) u85 85),Z1652,Z1652⟩,(R (R Z2779 u38 38) u56 56),Z3888⟩⟩,⟨⟨⟨(R u100 Z187 100),(R (R Z4856 u8 8) u72 72),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1114,Z6937,Z1114,Z1114⟩,⟨(R u44 Z2239 44),(R (R Z7764 u34 34) u98 98),(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3194⟩,⟨⟨(R Z640 u5 5),Z5029,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z7116,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,(R Z2434 u103 103),Z3373⟩,⟨⟨Z757,Z5388,Z757,Z757⟩,⟨Z1539,Z7440,Z1539,Z1539⟩,(R Z2618 u59 59),Z3726⟩,⟨⟨Z922,(R (R Z6738 u34 34) u98 98),Z922,Z922⟩,⟨(R u100 Z1851 100),(R (R (R (R Z7591 u21 21) u34 34) u85 85) u98 98),(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2843,(R (R Z4751 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4776 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z977 91),Z6801,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1971 37),(R (R Z7629 u21 21) u85 85),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z2950 57)⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R (R Z4892 u8 8) u72 72),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1168,Z6973,Z1168,Z1168⟩,Z2332,Z3239⟩,⟨⟨(R u10 Z676 10),Z5085,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1428 91),Z7315,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2455,Z3469⟩,⟨⟨Z784,Z5569,Z784,Z784⟩,⟨(R u91 Z1584 91),(R (R Z7490 u21 21) u85 85),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R (R Z2672 u36 36) u56 56),Z3799⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4801 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1018,Z6835,Z1018,Z1018⟩,⟨(R u121 Z2106 121),(R (R Z7691 u34 34) u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3093⟩,⟨⟨(R u10 Z485 10),Z4926,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1202,Z7004,Z1202,Z1202⟩,Z2371,Z3271⟩,⟨⟨Z699,Z5165,Z699,Z699⟩,⟨Z1501,(R (R Z7357 u34 34) u98 98),Z1501,Z1501⟩,(R Z2487 u108 108),Z3572⟩,⟨⟨Z815,(R (R Z5747 u56 56) u120 120),Z815,Z815⟩,⟨Z1635,(R (R Z7523 u34 34) u98 98),Z1635,Z1635⟩,(R u101 Z2732 101),Z3861⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R (R Z4834 u8 8) u56 56) u72 72) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1039,Z6920,Z1039,Z1039⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z7745 u34 34) u98 98),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z4990,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z7072 u34 34) u98 98),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,Z2409,(R Z3311 u120 120)⟩,⟨⟨Z726,Z5278,Z726,Z726⟩,⟨Z1518,Z7402,Z1518,Z1518⟩,Z2580,Z3661⟩,⟨⟨Z904,(R (R Z5848 u56 56) u120 120),Z904,Z904⟩,⟨Z1656,(R (R Z7575 u21 21) u85 85),Z1656,Z1656⟩,(R (R Z2800 u102 102) u120 120),(R (R Z4734 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z4869 u8 8) u72 72),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1134,Z6944,Z1134,Z1134⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R Z7768 u34 34) u98 98),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,Z3199⟩,⟨⟨Z648,Z5039,Z648,Z648⟩,⟨(R u91 Z1387 91),(R (R Z7131 u34 34) u98 98),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2438,Z3380⟩,⟨⟨Z761,(R (R Z5404 u56 56) u120 120),Z761,Z761⟩,⟨Z1543,(R (R Z7448 u34 34) u98 98),Z1543,Z1543⟩,Z2627,Z3743⟩,⟨⟨Z927,Z6767,Z927,Z927⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u108 108),(R (R (R (R Z7595 u21 21) u34 34) u85 85) u98 98),(R (R u100 (R Z1866 u98 98) 100) u108 108),(R (R u100 (R Z1866 u98 98) 100) u108 108)⟩,(R (R Z2853 u103 103) u120 120),(R (R Z4755 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4782 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z985,(R (R Z6810 u21 21) u85 85),Z985,Z985⟩,⟨Z2011,(R (R Z7644 u34 34) u98 98),Z2011,Z2011⟩,(R u121 Z2973 121)⟩,⟨⟨(R u65 Z447 65),(R (R (R (R Z4900 u8 8) u56 56) u72 72) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1182,Z6986,Z1182,Z1182⟩,Z2348,Z3252⟩,⟨⟨Z680,(R (R Z5111 u56 56) u120 120),Z680,Z680⟩,⟨Z1447,(R (R Z7324 u21 21) u85 85),Z1447,Z1447⟩,Z2469,Z3475⟩,⟨⟨Z796,Z5599,Z796,Z796⟩,⟨(R u91 Z1591 91),(R (R Z7495 u21 21) u85 85),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2677,Z3816⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R (R Z4809 u8 8) u56 56) u72 72) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1026,(R (R Z6843 u34 34) u98 98),Z1026,Z1026⟩,⟨(R u44 (R u10 Z2130 10) 44),(R (R Z7696 u34 34) u98 98),(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,(R (R Z3101 u108 108) u123 123)⟩,⟨⟨(R u91 Z544 91),Z4938,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1222 u8 8),Z7008,(R Z1222 u8 8),(R Z1222 u8 8)⟩,(R Z2380 u102 102),Z3280⟩,⟨⟨Z706,Z5176,Z706,Z706⟩,⟨Z1505,(R (R Z7361 u34 34) u98 98),Z1505,Z1505⟩,(R u121 Z2519 121),Z3589⟩,⟨⟨(R Z824 u72 72),(R (R Z5798 u56 56) u120 120),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1643,(R (R Z7528 u34 34) u98 98),Z1643,Z1643⟩,(R Z2748 u85 85),Z3874⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4842 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1106,Z6926,Z1106,Z1106⟩,⟨(R u44 Z2224 44),(R (R Z7756 u34 34) u98 98),(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3158⟩,⟨⟨(R Z612 u74 74),Z5005,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u10 Z1324 10),(R (R Z7096 u21 21) u85 85),(R u10 Z1324 10),(R u10 Z1324 10)⟩,Z2418,(R Z3316 u120 120)⟩,⟨⟨Z733,Z5345,Z733,Z733⟩,⟨Z1528,(R (R Z7415 u21 21) u85 85),Z1528,Z1528⟩,Z2589,Z3668⟩,⟨⟨Z909,(R (R Z5858 u56 56) u120 120),Z909,Z909⟩,⟨(R (R Z1786 u33 33) u36 36),(R (R Z7580 u21 21) u85 85),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,(R (R Z2805 u102 102) u120 120),(R (R Z4740 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z4874 u8 8) u72 72),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1138,Z6953,Z1138,Z1138⟩,⟨(R u37 Z2291 37),Z7806,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3203⟩,⟨⟨Z657,(R (R Z5051 u56 56) u120 120),Z657,Z657⟩,⟨(R u27 Z1395 27),(R (R Z7135 u34 34) u98 98),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u44 Z2442 44),Z3386⟩,⟨⟨Z770,Z5431,Z770,Z770⟩,⟨Z1547,(R (R Z7452 u34 34) u98 98),Z1547,Z1547⟩,(R Z2641 u123 123),Z3749⟩,⟨⟨Z931,Z6774,Z931,Z931⟩,⟨(R u37 Z1879 37),(R (R Z7603 u21 21) u85 85),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R Z2858 u103 103),(R (R Z4760 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4790 u8 8) u72 72),Z35,Z35⟩,⟨Z1001,(R (R Z6816 u21 21) u85 85),Z1001,Z1001⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z7649 u34 34) u98 98),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u10 Z472 10),Z4904,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1194,(R (R Z6993 u34 34) u98 98),Z1194,Z1194⟩,(R Z2354 u38 38),(R Z3260 u123 123)⟩,⟨⟨(R u10 Z684 10),Z5125,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1483,(R (R Z7330 u21 21) u85 85),Z1483,Z1483⟩,Z2476,Z3539⟩,⟨⟨(R Z802 u8 8),(R (R Z5649 u56 56) u120 120),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1598 91),(R (R Z7499 u21 21) u85 85),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2688,Z3822⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4815 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1030,(R (R Z6847 u34 34) u98 98),Z1030,Z1030⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R Z7736 u34 34) u98 98),(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u91 Z554 91),(R (R Z4962 u56 56) u120 120),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R Z1227 u8 8) u56 56),Z7024,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,Z2389,(R Z3289 u56 56)⟩,⟨⟨Z713,Z5180,Z713,Z713⟩,⟨Z1509,Z7388,Z1509,Z1509⟩,(R u121 Z2532 121),Z3615⟩,⟨⟨(R Z829 u72 72),Z5805,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1648,Z7559,Z1648,Z1648⟩,(R (R Z2774 u38 38) u56 56),Z3881⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4850 u8 8) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1110,Z6930,Z1110,Z1110⟩,⟨(R u44 Z2230 44),(R (R Z7760 u34 34) u98 98),(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3178⟩,⟨⟨(R Z616 u108 108),Z5022,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1355 u89 89),(R (R Z7102 u21 21) u85 85),(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R Z2429 u103 103),Z3353⟩,⟨⟨Z752,(R (R Z5369 u56 56) u120 120),Z752,Z752⟩,⟨Z1534,(R (R Z7434 u34 34) u98 98),Z1534,Z1534⟩,Z2594,Z3691⟩,⟨⟨Z916,Z6719,Z916,Z916⟩,⟨(R u100 Z1799 100),(R (R Z7585 u21 21) u85 85),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R Z2827 u56 56),(R (R (R (R Z4747 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨Z300,(R (R Z4882 u8 8) u72 72),Z300,Z300⟩,⟨(R Z1142 u85 85),(R (R Z6962 u21 21) u85 85),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z2311 101),Z7814,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3207⟩,⟨⟨(R Z668 u69 69),Z5064,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1403 27),Z7169,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u44 Z2447 44),Z3415⟩,⟨⟨Z774,Z5452,Z774,Z774⟩,⟨Z1551,Z7460,Z1551,Z1551⟩,(R Z2646 u123 123),Z3754⟩,⟨⟨Z935,Z6787,Z935,Z935⟩,⟨(R u101 Z1901 101),(R (R Z7618 u21 21) u85 85),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2939 121),(R (R Z4766 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4772 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z970 91),(R (R Z6796 u34 34) u98 98),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1962 37),(R (R Z7625 u21 21) u85 85),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 Z2947 57)⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),(R (R Z4888 u8 8) u72 72),(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨Z1148,(R (R Z6968 u21 21) u85 85),Z1148,Z1148⟩,⟨(R u101 Z2322 101),Z7852,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3219⟩,⟨⟨Z673,Z5082,Z673,Z673⟩,⟨(R u91 Z1425 91),(R (R Z7307 u21 21) u85 85),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u44 Z2452 44),Z3445⟩,⟨⟨Z780,Z5540,Z780,Z780⟩,⟨(R u27 Z1570 27),Z7482,(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2662,Z3789⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4797 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1008,(R (R Z6829 u34 34) u98 98),Z1008,Z1008⟩,⟨(R u121 Z2096 121),Z7678,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u10 Z482 10),Z4914,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1199,(R (R Z6999 u34 34) u98 98),Z1199,Z1199⟩,Z2361,Z3267⟩,⟨⟨(R u10 Z689 10),Z5146,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R (R Z1498 u85 85) u89 89),(R (R Z7353 u34 34) u98 98),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,(R Z2484 u108 108),Z3550⟩,⟨⟨Z809,Z5725,Z809,Z809⟩,⟨Z1622,(R (R Z7512 u34 34) u98 98),Z1622,Z1622⟩,(R u37 Z2703 37),Z3854⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4827 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1036,(R (R Z6891 u34 34) u98 98),Z1036,Z1036⟩,⟨Z2207,(R (R Z7742 u34 34) u98 98),Z2207,Z2207⟩,(R u121 Z3137 121)⟩,⟨⟨(R u10 Z576 10),Z4980,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R Z1249 u120 120),Z7033,(R Z1249 u120 120),(R Z1249 u120 120)⟩,Z2404,Z3303⟩,⟨⟨(R Z722 u74 74),Z5199,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1514,(R (R Z7398 u21 21) u85 85),Z1514,Z1514⟩,Z2568,Z3647⟩,⟨⟨Z883,Z5820,Z883,Z883⟩,⟨Z1653,(R (R Z7572 u21 21) u85 85),Z1653,Z1653⟩,Z2784,Z3890⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4857 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1115,Z6940,Z1115,Z1115⟩,⟨(R u44 Z2242 44),(R (R Z7765 u34 34) u98 98),(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3195⟩,⟨⟨(R Z643 u5 5),(R (R Z5032 u56 56) u120 120),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1379 91),(R (R Z7118 u34 34) u98 98),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2435,Z3375⟩,⟨⟨Z758,Z5397,Z758,Z758⟩,⟨Z1540,(R (R Z7444 u34 34) u98 98),Z1540,Z1540⟩,Z2621,Z3727⟩,⟨⟨Z924,Z6744,Z924,Z924⟩,⟨(R u100 Z1854 100),(R (R (R (R Z7592 u21 21) u34 34) u85 85) u98 98),(R u100 Z1854 100),(R u100 Z1854 100)⟩,Z2845,(R (R Z4752 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4777 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z979 91),(R (R Z6806 u21 21) u85 85),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1972 37),(R (R Z7631 u21 21) u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2951 57)⟩,⟨⟨Z406,(R (R (R (R Z4894 u8 8) u56 56) u72 72) u120 120),Z406,Z406⟩,⟨(R Z1170 u21 21),Z6976,(R Z1170 u21 21),(R Z1170 u21 21)⟩,Z2341,Z3245⟩,⟨⟨(R u10 Z677 10),Z5089,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1429 91),(R (R Z7321 u21 21) u85 85),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2463,Z3470⟩,⟨⟨Z787,(R (R Z5582 u56 56) u120 120),Z787,Z787⟩,⟨(R u91 Z1585 91),(R (R (R (R Z7491 u21 21) u34 34) u85 85) u98 98),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R (R Z2673 u36 36) u56 56),Z3810⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4802 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1019,(R (R Z6839 u34 34) u98 98),Z1019,Z1019⟩,⟨(R u121 Z2109 121),(R (R Z7692 u34 34) u98 98),(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z3096⟩,⟨⟨(R u27 Z518 27),Z4928,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1203,Z7005,Z1203,Z1203⟩,(R Z2376 u102 102),Z3274⟩,⟨⟨Z700,Z5171,Z700,Z700⟩,⟨Z1502,(R (R Z7358 u34 34) u98 98),Z1502,Z1502⟩,(R u57 Z2490 57),Z3575⟩,⟨⟨Z816,(R (R Z5748 u56 56) u120 120),Z816,Z816⟩,⟨Z1640,(R (R Z7525 u34 34) u98 98),Z1640,Z1640⟩,(R u101 Z2734 101),Z3866⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4836 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1040,Z6921,Z1040,Z1040⟩,⟨(R (R Z2219 u108 108) u123 123),(R (R Z7747 u34 34) u98 98),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u44 Z583 44),(R (R Z4998 u56 56) u120 120),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z7082 u21 21) u85 85),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,Z2411,(R Z3312 u120 120)⟩,⟨⟨Z728,Z5282,Z728,Z728⟩,⟨Z1520,(R (R Z7411 u21 21) u85 85),Z1520,Z1520⟩,Z2582,Z3663⟩,⟨⟨Z905,(R (R Z5849 u56 56) u120 120),Z905,Z905⟩,⟨Z1657,(R (R Z7577 u21 21) u85 85),Z1657,Z1657⟩,(R (R Z2802 u102 102) u120 120),(R (R Z4735 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z4870 u8 8) u72 72),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1135,Z6945,Z1135,Z1135⟩,⟨Z2276,Z7785,Z2276,Z2276⟩,Z3200⟩,⟨⟨Z650,Z5041,Z650,Z650⟩,⟨(R u91 Z1388 91),(R (R Z7132 u34 34) u98 98),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2439,Z3382⟩,⟨⟨Z764,(R (R Z5408 u56 56) u120 120),Z764,Z764⟩,⟨Z1544,(R (R Z7449 u34 34) u98 98),Z1544,Z1544⟩,Z2630,Z3745⟩,⟨⟨Z928,Z6768,Z928,Z928⟩,⟨(R u100 (R Z1867 u98 98) 100),(R (R (R (R Z7596 u21 21) u34 34) u85 85) u98 98),(R u100 (R Z1867 u98 98) 100),(R u100 (R Z1867 u98 98) 100)⟩,(R (R Z2855 u103 103) u120 120),(R (R Z4756 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4783 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z989,(R (R Z6812 u21 21) u85 85),Z989,Z989⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R Z7646 u34 34) u98 98),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u65 Z450 65),(R (R Z4901 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1183,Z6988,Z1183,Z1183⟩,(R Z2350 u38 38),Z3257⟩,⟨⟨Z681,Z5115,Z681,Z681⟩,⟨(R (R Z1469 u21 21) u25 25),(R (R Z7326 u21 21) u85 85),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,Z2470,Z3489⟩,⟨⟨(R Z798 u8 8),Z5606,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1592 91),(R (R Z7496 u21 21) u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u100 Z2681 100),Z3817⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4810 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1027,(R (R Z6844 u34 34) u98 98),Z1027,Z1027⟩,⟨(R (R Z2164 u98 98) u108 108),Z7699,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨(R u91 Z546 91),Z4945,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R Z1224 u8 8) u56 56),Z7015,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,(R Z2381 u102 102),Z3283⟩,⟨⟨Z707,Z5177,Z707,Z707⟩,⟨Z1506,Z7375,Z1506,Z1506⟩,(R u121 Z2523 121),Z3596⟩,⟨⟨(R Z825 u72 72),Z5799,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1644,(R (R Z7529 u34 34) u98 98),Z1644,Z1644⟩,Z2753,Z3875⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R (R (R Z4845 u8 8) u56 56) u72 72) u120 120),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1107,Z6927,Z1107,Z1107⟩,⟨(R u44 Z2226 44),(R (R Z7757 u34 34) u98 98),(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3172⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z5008 u56 56) u120 120),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R Z1329 u25 25),(R (R (R (R Z7097 u21 21) u34 34) u85 85) u98 98),(R Z1329 u25 25),(R Z1329 u25 25)⟩,Z2420,Z3326⟩,⟨⟨Z739,(R (R Z5348 u56 56) u120 120),Z739,Z739⟩,⟨Z1529,(R (R Z7417 u21 21) u85 85),Z1529,Z1529⟩,(R Z2590 u98 98),Z3670⟩,⟨⟨Z910,(R (R Z5863 u56 56) u120 120),Z910,Z910⟩,⟨(R (R Z1787 u33 33) u36 36),(R (R Z7582 u21 21) u85 85),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,Z2806,(R (R Z4742 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z4876 u8 8) u72 72),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1139,Z6958,Z1139,Z1139⟩,⟨(R u101 Z2304 101),Z7807,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3204⟩,⟨⟨Z660,(R (R Z5052 u56 56) u120 120),Z660,Z660⟩,⟨(R u27 Z1398 27),(R (R Z7136 u34 34) u98 98),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2443,Z3390⟩,⟨⟨Z771,Z5432,Z771,Z771⟩,⟨Z1548,Z7456,Z1548,Z1548⟩,(R Z2642 u123 123),Z3750⟩,⟨⟨Z932,Z6775,Z932,Z932⟩,⟨(R u37 Z1880 37),(R (R Z7606 u21 21) u85 85),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2931 121),(R (R Z4761 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4792 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1002,(R (R Z6817 u21 21) u85 85),Z1002,Z1002⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R Z7650 u34 34) u98 98),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u10 Z475 10),Z4907,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R Z1195 u85 85),(R (R Z6995 u34 34) u98 98),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R Z2355 u38 38),(R Z3262 u123 123)⟩,⟨⟨Z685,Z5127,Z685,Z685⟩,⟨Z1489,(R (R Z7333 u34 34) u98 98),Z1489,Z1489⟩,Z2477,Z3545⟩,⟨⟨(R Z803 u8 8),Z5661,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1606,(R (R Z7502 u34 34) u98 98),Z1606,Z1606⟩,(R u100 Z2689 100),Z3823⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4817 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1031,Z6861,Z1031,Z1031⟩,⟨(R (R Z2168 u74 74) u98 98),(R (R Z7737 u34 34) u98 98),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,(R u57 Z3117 57)⟩,⟨⟨(R u91 Z555 91),Z4963,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1228,Z7025,Z1228,Z1228⟩,Z2392,Z3291⟩,⟨⟨Z717,(R (R Z5183 u56 56) u120 120),Z717,Z717⟩,⟨Z1510,Z7390,Z1510,Z1510⟩,(R Z2537 u97 97),Z3620⟩,⟨⟨(R u65 Z859 65),(R (R Z5811 u56 56) u120 120),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1649,(R (R Z7567 u21 21) u85 85),Z1649,Z1649⟩,(R (R Z2776 u38 38) u56 56),Z3882⟩⟩,⟨⟨⟨(R u100 Z176 100),(R (R Z4851 u8 8) u72 72),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1111,(R (R Z6933 u21 21) u85 85),Z1111,Z1111⟩,⟨(R u44 Z2233 44),(R (R Z7761 u34 34) u98 98),(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3181⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z5023,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R (R Z1356 u74 74) u89 89),(R (R Z7103 u21 21) u85 85),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,(R Z2430 u103 103),Z3355⟩,⟨⟨Z753,Z5383,Z753,Z753⟩,⟨Z1535,Z7435,Z1535,Z1535⟩,Z2600,Z3692⟩,⟨⟨Z918,(R (R Z6721 u34 34) u98 98),Z918,Z918⟩,⟨(R u100 Z1801 100),(R (R Z7587 u21 21) u85 85),(R u100 Z1801 100),(R u100 Z1801 100)⟩,(R Z2829 u56 56),(R (R Z4748 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z4883 u8 8) u72 72),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1143 u85 85),(R (R Z6963 u21 21) u85 85),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z2313 101),Z7835,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3208⟩,⟨⟨(R Z669 u69 69),Z5065,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1421 91),(R (R Z7294 u21 21) u85 85),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u44 Z2448 44),Z3417⟩,⟨⟨Z775,Z5462,Z775,Z775⟩,⟨Z1552,Z7474,Z1552,Z1552⟩,Z2647,Z3756⟩,⟨⟨(R u27 Z945 27),Z6792,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R Z7619 u21 21) u85 85),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,(R u121 Z2940 121),(R (R Z4767 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4773 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z971 91),Z6798,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1969 37),(R (R Z7626 u21 21) u85 85),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2948 57)⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R (R Z4890 u8 8) u56 56) u72 72) u120 120),(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨Z1158,(R (R Z6969 u21 21) u85 85),Z1158,Z1158⟩,Z2325,(R Z3233 u59 59)⟩,⟨⟨Z674,Z5083,Z674,Z674⟩,⟨(R u91 Z1426 91),(R (R Z7310 u34 34) u98 98),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u44 Z2453 44),Z3446⟩,⟨⟨Z781,Z5541,Z781,Z781⟩,⟨(R u27 Z1572 27),Z7486,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R (R Z2668 u36 36) u56 56),Z3792⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R (R Z4798 u8 8) u72 72),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1011,Z6830,Z1011,Z1011⟩,⟨(R u121 Z2100 121),Z7680,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u44 Z3069 44)⟩,⟨⟨(R u10 Z483 10),Z4922,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R Z1200 u85 85),(R (R Z7000 u34 34) u98 98),(R Z1200 u85 85),(R Z1200 u85 85)⟩,Z2367,Z3268⟩,⟨⟨(R u10 Z690 10),Z5158,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R Z7354 u34 34) u98 98),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,Z2485,Z3551⟩,⟨⟨Z810,(R (R Z5734 u56 56) u120 120),Z810,Z810⟩,⟨Z1626,Z7513,Z1626,Z1626⟩,(R u37 Z2708 37),Z3859⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4831 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1037,Z6899,Z1037,Z1037⟩,⟨Z2211,(R (R Z7743 u34 34) u98 98),Z2211,Z2211⟩,(R u121 Z3138 121)⟩,⟨⟨(R u10 Z577 10),Z4985,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R (R Z1250 u72 72) u120 120),Z7036,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,Z2406,Z3306⟩,⟨⟨(R Z723 u74 74),Z5201,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1515,Z7400,Z1515,Z1515⟩,Z2574,Z3649⟩,⟨⟨Z896,(R (R Z5828 u56 56) u120 120),Z896,Z896⟩,⟨Z1654,(R (R Z7573 u21 21) u85 85),Z1654,Z1654⟩,Z2788,Z3891⟩⟩,⟨⟨⟨Z247,(R (R Z4858 u8 8) u72 72),Z247,Z247⟩,⟨Z1132,Z6942,Z1132,Z1132⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z7766 u34 34) u98 98),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,Z3196⟩,⟨⟨Z645,Z5033,Z645,Z645⟩,⟨(R u91 Z1380 91),(R (R Z7128 u34 34) u98 98),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u44 Z2436 44),Z3376⟩,⟨⟨Z759,(R (R Z5399 u56 56) u120 120),Z759,Z759⟩,⟨Z1541,(R (R Z7445 u34 34) u98 98),Z1541,Z1541⟩,Z2623,Z3729⟩,⟨⟨Z925,Z6765,Z925,Z925⟩,⟨(R u100 Z1863 100),(R (R (R (R Z7593 u21 21) u34 34) u85 85) u98 98),(R u100 Z1863 100),(R u100 Z1863 100)⟩,Z2847,(R (R Z4753 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z4780 u8 8) u56 56) u72 72) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z980 91),(R (R Z6807 u21 21) u85 85),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1973 37),(R (R Z7633 u34 34) u98 98),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R (R (R Z4898 u8 8) u56 56) u72 72) u120 120),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1180,Z6977,Z1180,Z1180⟩,Z2342,Z3246⟩,⟨⟨(R u10 Z678 10),Z5090,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1430 91),(R (R (R (R Z7322 u21 21) u34 34) u85 85) u98 98),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2464,Z3471⟩,⟨⟨Z789,Z5587,Z789,Z789⟩,⟨(R u91 Z1586 91),(R (R Z7492 u21 21) u85 85),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2675,Z3811⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),(R (R Z4804 u8 8) u72 72),(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨Z1021,(R (R Z6840 u34 34) u98 98),Z1021,Z1021⟩,⟨(R Z2112 u97 97),(R (R Z7693 u34 34) u98 98),(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R (R Z3099 u108 108) u123 123)⟩,⟨⟨(R u27 Z531 27),Z4930,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1206,Z7006,Z1206,Z1206⟩,(R Z2377 u102 102),Z3276⟩,⟨⟨Z701,(R (R Z5174 u56 56) u120 120),Z701,Z701⟩,⟨Z1503,(R (R Z7359 u34 34) u98 98),Z1503,Z1503⟩,(R u57 Z2499 57),Z3577⟩,⟨⟨Z819,Z5789,Z819,Z819⟩,⟨Z1641,(R (R Z7526 u34 34) u98 98),Z1641,Z1641⟩,(R u101 Z2738 101),Z3868⟩⟩,⟨⟨⟨Z141,(R (R Z4838 u8 8) u72 72),Z141,Z141⟩,⟨Z1041,(R (R Z6922 u34 34) u98 98),Z1041,Z1041⟩,⟨(R (R Z2220 u108 108) u123 123),(R (R Z7754 u34 34) u98 98),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,(R u121 Z3149 121)⟩,⟨⟨Z596,Z5001,Z596,Z596⟩,⟨Z1307,(R (R Z7085 u34 34) u98 98),Z1307,Z1307⟩,Z2412,(R Z3314 u120 120)⟩,⟨⟨Z729,Z5292,Z729,Z729⟩,⟨Z1521,(R (R Z7412 u21 21) u85 85),Z1521,Z1521⟩,Z2585,Z3665⟩,⟨⟨Z906,(R (R Z5853 u56 56) u120 120),Z906,Z906⟩,⟨Z1658,(R (R (R (R Z7578 u21 21) u34 34) u85 85) u98 98),Z1658,Z1658⟩,(R (R Z2803 u102 102) u120 120),(R (R Z4736 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R (R (R (R Z4872 u8 8) u56 56) u72 72) u120 120),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1136,(R (R Z6949 u34 34) u98 98),Z1136,Z1136⟩,⟨(R u37 Z2278 37),Z7790,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3201⟩,⟨⟨Z651,(R (R Z5043 u56 56) u120 120),Z651,Z651⟩,⟨(R u91 Z1390 91),(R (R Z7133 u34 34) u98 98),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u44 Z2440 44),Z3384⟩,⟨⟨Z765,(R (R Z5412 u56 56) u120 120),Z765,Z765⟩,⟨Z1545,(R (R Z7450 u34 34) u98 98),Z1545,Z1545⟩,Z2632,Z3746⟩,⟨⟨Z929,(R (R Z6769 u34 34) u98 98),Z929,Z929⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R Z7601 u21 21) u85 85),(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,(R (R Z2856 u103 103) u120 120),(R (R Z4757 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4784 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z992,(R (R Z6814 u21 21) u85 85),Z992,Z992⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z7647 u34 34) u98 98),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u121 Z2975 121)⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R (R Z4902 u8 8) u72 72),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1184,Z6990,Z1184,Z1184⟩,(R Z2351 u38 38),(R Z3258 u123 123)⟩,⟨⟨(R u10 Z682 10),Z5116,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R Z1470 u25 25),(R (R Z7328 u21 21) u85 85),(R Z1470 u25 25),(R Z1470 u25 25)⟩,Z2471,Z3491⟩,⟨⟨(R Z799 u8 8),Z5619,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1596 91),(R (R Z7497 u21 21) u85 85),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u100 Z2683 100),Z3818⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4811 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1028,(R (R Z6845 u34 34) u98 98),Z1028,Z1028⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z7719,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u91 Z548 91),Z4946,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R Z1225 u8 8) u56 56),Z7022,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,Z2382,(R Z3285 u56 56)⟩,⟨⟨Z711,Z5178,Z711,Z711⟩,⟨Z1507,Z7383,Z1507,Z1507⟩,(R u121 Z2525 121),Z3599⟩,⟨⟨(R Z827 u72 72),Z5801,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1646,(R (R Z7530 u34 34) u98 98),Z1646,Z1646⟩,Z2762,Z3876⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4846 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1108,Z6928,Z1108,Z1108⟩,⟨(R u44 Z2227 44),(R (R Z7758 u34 34) u98 98),(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3173⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z5011,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1344,(R (R Z7099 u21 21) u85 85),Z1344,Z1344⟩,Z2421,Z3351⟩,⟨⟨Z747,Z5354,Z747,Z747⟩,⟨Z1530,(R (R Z7420 u21 21) u85 85),Z1530,Z1530⟩,(R Z2591 u98 98),Z3689⟩,⟨⟨Z913,(R (R Z5869 u56 56) u120 120),Z913,Z913⟩,⟨(R (R Z1788 u33 33) u36 36),(R (R Z7583 u21 21) u85 85),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,Z2819,(R (R Z4743 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R (R Z4879 u8 8) u56 56) u72 72) u120 120),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1140,(R (R Z6959 u21 21) u85 85),Z1140,Z1140⟩,⟨(R u101 Z2307 101),Z7810,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3205⟩,⟨⟨(R Z665 u69 69),Z5056,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1399 27),Z7165,(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2444,Z3412⟩,⟨⟨Z772,Z5441,Z772,Z772⟩,⟨Z1549,Z7457,Z1549,Z1549⟩,(R Z2644 u123 123),Z3752⟩,⟨⟨Z933,Z6782,Z933,Z933⟩,⟨(R u37 Z1885 37),(R (R Z7607 u21 21) u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2932 121),(R (R (R (R Z4764 u8 8) u56 56) u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R (R Z4793 u8 8) u72 72),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1003,(R (R Z6819 u34 34) u98 98),Z1003,Z1003⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z7655,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u10 Z478 10),Z4908,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R Z1196 u85 85),(R (R Z6996 u34 34) u98 98),(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2356,(R Z3263 u123 123)⟩,⟨⟨Z686,Z5136,Z686,Z686⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R Z7343 u34 34) u98 98),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,Z2481,Z3546⟩,⟨⟨Z804,Z5673,Z804,Z804⟩,⟨Z1614,Z7503,Z1614,Z1614⟩,(R u100 Z2693 100),Z3824⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4819 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1032,Z6870,Z1032,Z1032⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R Z7738 u34 34) u98 98),(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u91 Z557 91),Z4964,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1229,Z7026,Z1229,Z1229⟩,Z2398,Z3293⟩,⟨⟨(R Z718 u74 74),Z5184,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1511,Z7391,Z1511,Z1511⟩,Z2541,Z3642⟩,⟨⟨(R u65 Z866 65),(R (R Z5812 u56 56) u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1650,(R (R (R (R Z7568 u21 21) u34 34) u85 85) u98 98),Z1650,Z1650⟩,(R (R Z2777 u38 38) u56 56),Z3883⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R Z4852 u8 8) u72 72),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1112,Z6935,Z1112,Z1112⟩,⟨(R u44 Z2235 44),(R (R Z7762 u34 34) u98 98),(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3186⟩,⟨⟨Z621,Z5026,Z621,Z621⟩,⟨(R (R Z1357 u74 74) u89 89),(R (R Z7106 u21 21) u85 85),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,(R Z2432 u103 103),Z3359⟩,⟨⟨Z754,Z5384,Z754,Z754⟩,⟨Z1537,Z7438,Z1537,Z1537⟩,Z2604,Z3694⟩,⟨⟨Z920,(R (R Z6735 u21 21) u85 85),Z920,Z920⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R (R (R Z7588 u21 21) u34 34) u85 85) u98 98),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R Z2830 u56 56),(R (R Z4749 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),(R (R (R (R Z4885 u8 8) u56 56) u72 72) u120 120),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1144 u85 85),(R (R Z6965 u21 21) u85 85),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z2316 101),Z7836,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3209⟩,⟨⟨(R Z670 u69 69),Z5066,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1422 91),(R (R Z7297 u34 34) u98 98),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2449,Z3420⟩,⟨⟨Z776,(R (R Z5490 u56 56) u120 120),Z776,Z776⟩,⟨(R u27 Z1560 27),Z7475,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2649,Z3757⟩,⟨⟨(R u27 Z954 27),(R (R Z6793 u21 21) u85 85),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1959 37),(R (R Z7620 u21 21) u85 85),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2942 121),(R (R Z4769 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27844 ok27844)
