import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s30179 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522871) (lf 57349) (lf 57349)) (node (lf 88255274414894044227608610) (lf 125355600674856) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1630403) (lf 84671522357256) (lf 1630403) (lf 1630403)) (node (lf 16040943843) (lf 90170288537626) (lf 16040943843) (lf 16040943843))) (node (node (lf 110511187370117) (lf 3539303) (lf 110511187370117) (lf 110511187370117)) (node (lf 8560118009301034123400) (lf 7822122132363240767512) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7852499029) (lf 78074720927756) (lf 7852499029) (lf 7852499029)) (node (lf 1859795) (lf 8117459195324550135844) (lf 1859795) (lf 1859795))) (node (node (lf 7822122132367603810436) (lf 16912572540) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1098979476296204436) (lf 9298167905236374257692) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 53332690001951) (lf 81373390077966) (lf 53332690001951) (lf 53332690001951)) (node (lf 139105067180253) (lf 140753058660456) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 51131384569877) (lf 1035944475614822484) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723839311917) (lf 1135032458745249836) (lf 68723839311917) (lf 68723839311917)) (node (lf 130307766132963) (lf 8117261028144852451348) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304224555201) (lf 9445732879214366670928) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1335435) (lf 3227973) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 105564793733166) (lf 1368103) (lf 1368103)) (node (lf 1035937878814244998) (lf 114358336749576) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16913375460) (lf 7305757414586021543962) (lf 16913375460) (lf 16913375460))) (node (node (lf 1206980094170578948) (lf 3424633) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 61026049777679) (lf 9372080980121890029592) (lf 61026049777679) (lf 61026049777679)) (node (lf 122060220809366) (lf 9445426597056309575692) (lf 122060220809366) (lf 122060220809366)) (node (lf 16712114357) (lf 8781641061171104284708) (lf 16712114357) (lf 16712114357))) (node (node (lf 14429708439) (lf 864776899690758172) (lf 14429708439) (lf 14429708439)) (node (lf 8120639541) (lf 9298194927933650157598) (lf 8120639541) (lf 8120639541)) (node (lf 1144037465621479638) (lf 7674584203072756809742) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 9445872510601273245884) (lf 122057602613296) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8117414155484147122316) (lf 1135043454868357240) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115557138589) (lf 8486529196882861523002) (lf 106115557138589) (lf 106115557138589)) (node (lf 13208364209916567371814) (lf 108861583835156) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3211529) (lf 8707863122861712195676) (lf 3211529) (lf 3211529)))) (node (node (node (lf 303109) (lf 3293521) (lf 303109) (lf 303109)) (node (lf 22542605918217) (lf 123158187999296) (lf 22542605918217) (lf 22542605918217)) (node (lf 1925315) (lf 8560136001704948105224) (lf 1925315) (lf 1925315)) (node (lf 7449976937) (lf 130852219371546) (lf 7449976937) (lf 7449976937))) (node (node (lf 95668115988618) (lf 3441023) (lf 95668115988618) (lf 95668115988618)) (node (lf 26941189365801) (lf 954848888547016732) (lf 26941189365801) (lf 26941189365801)) (node (lf 16846151899) (lf 140746884644876) (lf 16846151899) (lf 16846151899)) (node (lf 1153058410180968632) (lf 1540156) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 32437673631771) (lf 954870334661230632) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622809) (lf 1117002670025932840) (lf 16711622809) (lf 16711622809)) (node (lf 12987084341976450695248) (lf 8560081961807954444302) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 1153061709118554302) (lf 127555966140476) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 122608365592719) (lf 138548666662936) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341871) (lf 9150621005030519259220) (lf 8523341871) (lf 8523341871)) (node (lf 7047274597) (lf 8560136008302017871892) (lf 7047274597) (lf 7047274597)) (lf 3522835))) (node (node (node (lf 13355786375) (lf 3244381) (lf 13355786375) (lf 13355786375)) (node (lf 128104984289447) (lf 125358687682646) (lf 128104984289447) (lf 128104984289447)) (node (lf 184724396580942) (lf 8560280116893024223240) (lf 184724396580942) (lf 184724396580942)) (node (lf 8657903665) (lf 129753378816036) (lf 8657903665) (lf 8657903665))) (node (node (lf 46731190542357) (lf 12483387450) (lf 46731190542357) (lf 46731190542357)) (node (lf 12886352040) (lf 7822257242551085383708) (lf 12886352040) (lf 12886352040)) (node (lf 12839492374438441811996) (lf 130851279847436) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 17114816699) (lf 130855843250256) (lf 17114816699) (lf 17114816699))) (node (node (lf 4093878299) (lf 1116999922052169780) (lf 4093878299) (lf 4093878299)) (node (lf 137451705688218) (lf 954865381221548076) (lf 137451705688218) (lf 137451705688218)) (node (lf 15772459235) (lf 130851414065166) (lf 15772459235) (lf 15772459235)) (node (lf 70926889590849) (lf 8560280150977884684358) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 1297071879068287000) (lf 139648446742556) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 4362543153) (lf 8559928836122088685576) (lf 4362543153) (lf 4362543153)) (node (lf 136904835899561) (lf 140747421515796) (lf 136904835899561) (lf 136904835899561)) (lf 3375401)))) (node (node (node (node (lf 286739) (lf 3522875) (lf 286739) (lf 286739)) (node (lf 99517145063587) (lf 11677319212) (lf 99517145063587) (lf 99517145063587)) (node (lf 21743960068) (lf 90169080578056) (lf 21743960068) (lf 21743960068)) (node (lf 7315742821) (lf 103364428267546) (lf 7315742821) (lf 7315742821))) (node (node (lf 900803497552822404) (lf 3441009) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 59926672416805) (lf 1026904284635430936) (lf 59926672416805) (lf 59926672416805)) (node (lf 134705007206549) (lf 81373255860236) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121131109) (lf 8117504231320823922724) (lf 8121131109) (lf 8121131109))) (node (node (lf 7822230220957885309060) (lf 702645114081869848) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1396149973103722518) (lf 9150620974244193681436) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 105784551419033653416149022) (lf 8781316789903305113614) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304224719069) (lf 103365904662576) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121506572230805) (lf 1135023667417153620) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723570810909) (lf 1144050653250650156) (lf 68723570810909) (lf 68723570810909)) (node (lf 130307766132901) (lf 90169885884436) (lf 130307766132901) (lf 130307766132901)) (node (lf 1157564759124213952) (lf 130856648556636) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 1597603) (lf 3162439) (lf 1597603) (lf 1597603)) (node (lf 6912598055) (lf 105565196386356) (lf 6912598055) (lf 6912598055)) (node (lf 128106595147913) (lf 127552476479496) (lf 128106595147913) (lf 128106595147913)) (node (lf 8523735119) (lf 8781496940485470027802) (lf 8523735119) (lf 8523735119))) (node (node (lf 85771370446980) (lf 3539321) (lf 85771370446980) (lf 85771370446980)) (node (lf 105015240155279) (lf 756690502258327580) (lf 105015240155279) (lf 105015240155279)) (node (lf 1794139) (lf 8117306059743079727116) (lf 1794139) (lf 1794139)) (node (lf 16443547861) (lf 9445777891021384646692) (lf 16443547861) (lf 16443547861))) (node (node (lf 1677893641) (lf 954870333855924252) (lf 1677893641) (lf 1677893641)) (node (lf 3825541145) (lf 1116985074618040360) (lf 3825541145) (lf 3825541145)) (node (lf 1144036915530088606) (lf 8781388847497343172622) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 14093889002893577404478) (lf 8191345257408394657840) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 6375596059) (lf 1144052853146370172) (lf 6375596059) (lf 6375596059)) (node (lf 864795044787683484) (lf 954873085050912832) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 128108608643239) (lf 122055723565076) (lf 128108608643239) (lf 128108608643239)) (node (lf 3178765) (lf 8781713149551467921500) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000375941) (lf 3424597) (lf 10000375941) (lf 10000375941)) (node (lf 31338833158153) (lf 139650862661696) (lf 31338833158153) (lf 31338833158153)) (node (lf 128657491771530) (lf 8117459179931387346952) (lf 128657491771530) (lf 128657491771530)) (node (lf 7449944145) (lf 9445723842328297963546) (lf 7449944145) (lf 7449944145))) (node (node (lf 1812111379) (lf 10470121500) (lf 1812111379) (lf 1812111379)) (node (lf 4362477615) (lf 1116978477548273692) (lf 4362477615) (lf 4362477615)) (node (lf 9224371956933029675162) (lf 8707655913298387664908) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056315) (lf 130854501072956) (lf 2056315) (lf 2056315))) (node (node (lf 102815008792731) (lf 1135014319756378152) (lf 102815008792731) (lf 102815008792731)) (node (lf 1414197357364871227) (lf 9371900844932887904296) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 141302345474257) (lf 8707709957593427836942) (lf 141302345474257) (lf 141302345474257)) (node (lf 2105473) (lf 8560280145480326545468) (lf 2105473) (lf 2105473))) (node (node (lf 999903581552459918) (lf 10469343260) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575583) (lf 9150621013826612281444) (lf 12953575583) (lf 12953575583)) (node (lf 7047274537) (lf 8191246162823429537812) (lf 7047274537) (lf 7047274537)) (lf 3277077))) (node (node (node (lf 13355901063) (lf 3162463) (lf 13355901063) (lf 13355901063)) (node (lf 128104984289445) (lf 138553498501216) (lf 128104984289445) (lf 128104984289445)) (node (lf 1835217) (lf 8560289124092278980616) (lf 1835217) (lf 1835217)) (node (lf 13577380159482921549872) (lf 7674638258362913259556) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 83418980732527781374738436) (lf 1638539) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11363716799950966136852) (lf 9297996768450533867548) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 139103322218709) (lf 9445723834631716569100) (lf 139103322218709) (lf 139103322218709)) (node (lf 2072701) (lf 1900648) (lf 2072701) (lf 2072701))) (node (node (lf 51129237069845) (lf 1135014320964337722) (lf 51129237069845) (lf 51129237069845)) (node (lf 35738222026781) (lf 1144016568389681196) (lf 35738222026781) (lf 35738222026781)) (node (lf 15772442787) (lf 8781641049076476379150) (lf 15772442787) (lf 15772442787)) (node (lf 8658034785) (lf 8781650087062056714310) (lf 8658034785) (lf 8658034785))) (node (node (lf 1297089473536032792) (lf 98966650126366) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 141300197744829) (lf 81372987424776) (lf 141300197744829) (lf 141300197744829)) (node (lf 1117020816129425576) (lf 8781641052375011262484) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3391789)))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 1204357) (lf 1204357)) (node (lf 125905424130181) (lf 1638444) (lf 125905424130181) (lf 125905424130181)) (node (lf 1468220762757849094) (lf 90169080578056) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 8389500973) (lf 127553684439066) (lf 8389500973) (lf 8389500973))) (node (node (lf 900812294652502148) (lf 3391859) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 33538124849165) (lf 9150395792063801491480) (lf 33538124849165) (lf 33538124849165)) (node (lf 134155184283796) (lf 9445399575458545303564) (lf 134155184283796) (lf 134155184283796)) (node (lf 8389566549) (lf 120957285662756) (lf 8389566549) (lf 8389566549))) (node (node (lf 5838725143) (lf 1035935126880305176) (lf 5838725143) (lf 5838725143)) (node (lf 1564839) (lf 9372080982320913285148) (lf 1564839) (lf 1564839)) (node (lf 123710025195679) (lf 7305604285601620901902) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304224522429) (lf 8191246178216592326704) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 103914386137229) (lf 1144037459983581280) (lf 103914386137229) (lf 103914386137229)) (node (lf 95509714816837451367415836) (lf 9298276001523035996206) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1062977070778040484) (lf 7674584206371291693076) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3195139) (lf 130856782774366) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409359877) (lf 3162443) (lf 1409359877) (lf 1409359877)) (node (lf 15503532199) (lf 138550545711156) (lf 15503532199) (lf 15503532199)) (node (lf 1044949476249747592) (lf 96766150443016) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 69826438291503) (lf 8560181047596826542106) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1171471) (lf 3391869) (lf 1171471) (lf 1171471)) (node (lf 131404458745999) (lf 8486258964412544385052) (lf 131404458745999) (lf 131404458745999)) (node (lf 6241869851) (lf 103363488743436) (lf 6241869851) (lf 6241869851)) (node (lf 2039929) (lf 108863462883376) (lf 2039929) (lf 2039929))) (node (node (lf 101715094446217) (lf 1116999920441557020) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416622761) (lf 9297942731852075089960) (lf 12416622761) (lf 12416622761)) (node (lf 6510338141) (lf 114358739402766) (lf 6510338141) (lf 6510338141)) (node (lf 141304358985951) (lf 8560289146082511536176) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 52228882915351) (lf 92369177608216) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564735) (lf 9150620994035402981440) (lf 1564735) (lf 1564735)) (node (lf 131407143526599) (lf 140747421515796) (lf 131407143526599) (lf 131407143526599)) (node (lf 3293453) (lf 9445795942803289505896) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1105927) (lf 3359063) (lf 1105927) (lf 1105927)) (node (lf 89464347826477860678582308) (lf 16644636792) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 5436465167) (lf 8707800026287440527368) (lf 5436465167) (lf 5436465167)) (node (lf 7449747505) (lf 8707908122574102265882) (lf 7449747505) (lf 7449747505))) (node (node (lf 10403094675) (lf 11275427880) (lf 10403094675) (lf 10403094675)) (node (lf 4362477609) (lf 8412499009715336232988) (lf 4362477609) (lf 4362477609)) (node (lf 68725987057749) (lf 108861046964236) (lf 68725987057749) (lf 68725987057749)) (node (lf 8523833403) (lf 127556637229126) (lf 8523833403) (lf 8523833403))) (node (node (lf 6862900449933387776138) (lf 107214866432044) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105016045559963) (lf 9298194933431208296488) (lf 105016045559963) (lf 105016045559963)) (node (lf 1153045214564942032) (lf 8191246159524894654478) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70927023841345) (lf 8191291226307494019142) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 6509813789) (lf 105563585773596) (lf 6509813789) (lf 6509813789)) (node (lf 17114325179) (lf 9372081023002843512934) (lf 17114325179) (lf 17114325179)) (node (lf 66527500738601) (lf 8560226080294565445652) (lf 66527500738601) (lf 66527500738601)) (lf 3162395))) (node (node (node (lf 1188963496369373188) (lf 3391845) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 101716705222793) (lf 136354877866086) (lf 101716705222793) (lf 101716705222793)) (node (lf 14430150867) (lf 8781695088973470040072) (lf 14430150867) (lf 14430150867)) (node (lf 1007715) (lf 8707655926492527198244) (lf 1007715) (lf 1007715))) (node (node (lf 86321931657349) (lf 15033524320) (lf 86321931657349) (lf 86321931657349)) (node (lf 101716973625493) (lf 9298023790048298139676) (lf 101716973625493) (lf 101716973625493)) (node (lf 1135030266232520916) (lf 8707908114877520871436) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 68726792364093) (lf 122060555403356) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1946329101) (lf 1116998270033264704) (lf 1946329101) (lf 1946329101)) (node (lf 68723570860085) (lf 125357748158508) (lf 68723570860085) (lf 68723570860085)) (node (lf 6778806309) (lf 8781695092272004923406) (lf 6778806309) (lf 6778806309)) (node (lf 141304359002361) (lf 127557308317776) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 124255955353763) (lf 136350046027806) (lf 124255955353763) (lf 124255955353763)) (node (lf 141300197728433) (lf 8117233999950018412552) (lf 141300197728433) (lf 141300197728433)) (node (lf 1925227) (lf 8781650059574266019860) (lf 1925227) (lf 1925227)) (lf 3375413)))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 1204359) (lf 1204359)) (node (lf 1026913085091496068) (lf 15435874348) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 127007083520135) (lf 9445471630853560107016) (lf 127007083520135) (lf 127007083520135)) (node (lf 138554371817700) (lf 8117360110635189665818) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1155211) (lf 3539315) (lf 1155211) (lf 1155211)) (node (lf 11068532865974057410596) (lf 8265096191712208519192) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 122609976631495) (lf 84671790792716) (lf 122609976631495) (lf 122609976631495)) (node (lf 7852433461) (lf 130852890460196) (lf 7852433461) (lf 7852433461))) (node (node (lf 14429659287) (lf 85771235459100) (lf 14429659287) (lf 14429659287)) (node (lf 1515577) (lf 1116979577059901470) (lf 1515577) (lf 1515577)) (node (lf 140202699612375) (lf 8707556835206096961550) (lf 140202699612375) (lf 140202699612375)) (node (lf 139104127525053) (lf 8191291214212866113584) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 846763051944411276) (lf 1144039662764933220) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 139101174472891) (lf 9298023803242437673012) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892455) (lf 8707601874500905631764) (lf 1892455) (lf 1892455)) (node (lf 3514795) (lf 140753058660456) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483134469) (lf 3178833) (lf 2483134469) (lf 2483134469)) (node (lf 15503581351) (lf 125356808634426) (lf 15503581351) (lf 15503581351)) (node (lf 647179) (lf 8707655911099364409352) (lf 647179) (lf 647179)) (node (lf 139654017663206) (lf 120956614574106) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 9961593105864873598986) (lf 3539325) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1071961176731410574) (lf 783712100156801052) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14832853203) (lf 120955675049996) (lf 14832853203) (lf 14832853203)) (node (lf 1693419988130267192) (lf 127555160834096) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 828746454143238280) (lf 92368305225768) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953526425) (lf 954873083440300072) (lf 12953526425) (lf 12953526425)) (node (lf 70925010313297) (lf 129751902421006) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304358756543) (lf 8117459208518689669180) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 87421577519247) (lf 13423018008) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228341807) (lf 1144030867007455316) (lf 4228341807) (lf 4228341807)) (node (lf 1044962122311188646) (lf 8781442893991406600212) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3244303))) (node (node (node (lf 4764852231) (lf 3490135) (lf 4764852231) (lf 4764852231)) (node (lf 97318121824421) (lf 125358553464916) (lf 97318121824421) (lf 97318121824421)) (node (lf 7449862223) (lf 129751499767816) (lf 7449862223) (lf 7449862223)) (node (lf 8657936465) (lf 114360215797796) (lf 8657936465) (lf 8657936465))) (node (node (lf 14161240211) (lf 11678081070) (lf 14161240211) (lf 14161240211)) (node (lf 105564995961000) (lf 7084360458003596869660) (lf 105564995961000) (lf 105564995961000)) (node (lf 12839492374438441861204) (lf 120955675049996) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980599003) (lf 120960238452816) (lf 16980599003) (lf 16980599003))) (node (node (lf 8043618172539877081226) (lf 138551552344108) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 104466222637210) (lf 837768490630152236) (lf 104466222637210) (lf 104466222637210)) (node (lf 6913040483) (lf 120955809267726) (lf 6913040483) (lf 6913040483)) (node (lf 8658083937) (lf 129755660517446) (lf 8658083937) (lf 8658083937))) (node (node (lf 4362313753) (lf 123155772080156) (lf 4362313753) (lf 4362313753)) (node (lf 1581121) (lf 6051171642093026263048) (lf 1581121) (lf 1581121)) (node (lf 136904835915977) (lf 122055723565076) (lf 136904835915977) (lf 136904835915977)) (lf 3211553))) (node (node (node (lf 1188972293469052932) (lf 3408231) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 6789194545579406164104) (lf 139654889193596) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14698569875) (lf 9445804897225986129928) (lf 14698569875) (lf 14698569875)) (node (lf 2007267) (lf 8117414159328276348964) (lf 2007267) (lf 2007267))) (node (node (lf 117110136316053) (lf 15436177510) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702322458773) (lf 9150539909450900865052) (lf 134702322458773) (lf 134702322458773)) (node (lf 1135030266232471708) (lf 81373390077966) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 114852565098911132447113276) (lf 140752253354076) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6241361933) (lf 125357748936804) (lf 6241361933) (lf 6241361933)) (node (lf 35738221977645) (lf 1135023662652096556) (lf 35738221977645) (lf 35738221977645)) (node (lf 7852630117) (lf 84672327663636) (lf 7852630117) (lf 7852630117)) (node (lf 141304358969537) (lf 8560280156475442823248) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 29140078370853) (lf 105564391079976) (lf 29140078370853) (lf 29140078370853)) (node (lf 1153027620231151800) (lf 6051225685288554807304) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8255299691) (lf 90170288537626) (lf 8255299691) (lf 8255299691)) (lf 3522869))))) (node (node (node (node (node (lf 286725) (lf 3359035) (lf 286725) (lf 286725)) (node (lf 88255274378863047984037892) (lf 126455112319016) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1728707) (lf 8117261021547782684680) (lf 1728707) (lf 1728707)) (node (lf 16846282987) (lf 8117306067439661121562) (lf 16846282987) (lf 16846282987))) (node (node (lf 110512261111941) (lf 3309933) (lf 110512261111941) (lf 110512261111941)) (node (lf 8560118009301034107016) (lf 7822131139562495524888) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 6241820693) (lf 5682263784414951669772) (lf 6241820693) (lf 6241820693)) (node (lf 137455329886418) (lf 8191246171619522560036) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 7822230220957885309074) (lf 16913031292) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1098981675319459988) (lf 9371954881531346681884) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 69825498701855) (lf 8117234003248553295886) (lf 69825498701855) (lf 69825498701855)) (node (lf 139105067180221) (lf 130857722298476) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 51131384569869) (lf 1117009265149542484) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311901) (lf 1144039658134208556) (lf 68723839311901) (lf 68723839311901)) (node (lf 128108474425509) (lf 8707556838504631844884) (lf 128108474425509) (lf 128108474425509)) (node (lf 141303956119745) (lf 122060555403356) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1597579) (lf 3260741) (lf 1597579) (lf 1597579)) (node (lf 2751782947) (lf 116559910174766) (lf 2751782947) (lf 2751782947)) (node (lf 1035945575395639430) (lf 1114120) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1957999) (lf 103364428267546) (lf 1957999) (lf 1957999))) (node (node (lf 1206988890263601156) (lf 3449251) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11142328850567662002214) (lf 8264852999531353325596) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 118211594469526) (lf 90169349013516) (lf 118211594469526) (lf 118211594469526)) (node (lf 16980549861) (lf 9445723847825856102436) (lf 16980549861) (lf 16980549861))) (node (node (lf 7895918115861830975622) (lf 109961632899100) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543145) (lf 9372080983420424912926) (lf 4362543145) (lf 4362543145)) (node (lf 1008928926708973726) (lf 90169483231246) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 2089087) (lf 127555160834096) (lf 2089087) (lf 2089087))) (node (node (lf 990895282651824268) (lf 1135043458626453624) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 139101174472885) (lf 9298194943326812946490) (lf 139101174472885) (lf 139101174472885)) (node (lf 13208364209916567142438) (lf 114359142055956) (lf 13208364209916567142438) (lf 13208364209916567142438)) (node (lf 3227913) (lf 9445732885811436437596) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9463472261) (lf 3342673) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663433) (lf 126456722931776) (lf 26940786663433) (lf 26940786663433)) (node (lf 1925339) (lf 8707709954294892953608) (lf 1925339) (lf 1925339)) (node (lf 8657952877) (lf 140747824168986) (lf 8657952877) (lf 8657952877))) (node (node (lf 783713206178758790) (lf 3473791) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 35737416622125) (lf 1008892084880769052) (lf 35737416622125) (lf 35737416622125)) (node (lf 14967070875) (lf 96766418878476) (lf 14967070875) (lf 14967070875)) (node (lf 140754200461496) (lf 120958896275516) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 85232590831888008332066826) (lf 1026927928699289640) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9150449853405299277976) (lf 1144024267790204968) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123710025212113) (lf 103363622961166) (lf 123710025212113) (lf 123710025212113)) (node (lf 1153061709118423230) (lf 129754989428796) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 855771350710796430) (lf 139648178307096) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523341855) (lf 9298276022413756923988) (lf 8523341855) (lf 8523341855)) (node (lf 66527500755045) (lf 8781496937186935144468) (lf 66527500755045) (lf 66527500755045)) (lf 3178773))) (node (node (node (lf 10134610055) (lf 3277149) (lf 10134610055) (lf 10134610055)) (node (lf 128104447402121) (lf 139652339056726) (lf 128104447402121) (lf 128104447402121)) (node (lf 15034097864) (lf 8707854069482969071624) (lf 15034097864) (lf 15034097864)) (node (lf 7047094321) (lf 130852890460196) (lf 7047094321) (lf 7047094321))) (node (node (lf 46732801155093) (lf 13087752250) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482805) (lf 8264979100320919928860) (lf 1482805) (lf 1482805)) (node (lf 139103322218715) (lf 140746884644876) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846250171) (lf 140751448047696) (lf 16846250171) (lf 16846250171))) (node (node (lf 6241361947) (lf 1135014320561684532) (lf 6241361947) (lf 6241361947)) (node (lf 1548349) (lf 963872580610506796) (lf 1548349) (lf 1548349)) (node (lf 15369789603) (lf 140747018862606) (lf 15369789603) (lf 15369789603)) (node (lf 8658067553) (lf 8781641079862801956934) (lf 8658067553) (lf 8658067553))) (node (node (lf 1297089471254331416) (lf 92369580261406) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 8657575985) (lf 8707502788712033533960) (lf 8657575985) (lf 8657575985)) (node (lf 128108474212521) (lf 8191345242015231868948) (lf 128108474212521) (lf 128108474212521)) (lf 3408169)))) (node (node (node (node (lf 9518673074317735018500) (lf 3178813) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 125905424130211) (lf 12080021548) (lf 125905424130211) (lf 125905424130211)) (node (lf 21744091140) (lf 6493992579054663139336) (lf 21744091140) (lf 21744091140)) (node (lf 68726792478821) (lf 114359544709146) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 900812293645844612) (lf 3457393) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 33538393350157) (lf 1116976278525018136) (lf 33538393350157) (lf 33538393350157)) (node (lf 134155184283858) (lf 8117234002149041668108) (lf 134155184283858) (lf 134155184283858)) (node (lf 8121131093) (lf 8191291207615796346916) (lf 8121131093) (lf 8121131093))) (node (node (lf 2080579607) (lf 711652313336627224) (lf 2080579607) (lf 2080579607)) (node (lf 1564857) (lf 9298194926834138529820) (lf 1564857) (lf 1564857)) (node (lf 105785658228184424664121374) (lf 6051225688587089690638) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224719037) (lf 8707709976285125509168) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 103914386186381) (lf 1035945575126450262) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570745373) (lf 1144052852273938476) (lf 68723570745373) (lf 68723570745373)) (node (lf 134706081079461) (lf 6493992585651732906004) (lf 134706081079461) (lf 134706081079461)) (node (lf 1157564758855778496) (lf 140752253354076) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11342766243) (lf 13423247412) (lf 11342766243) (lf 11342766243)) (node (lf 128107132035209) (lf 129751499767816) (lf 128107132035209) (lf 128107132035209)) (node (lf 8523735087) (lf 108861986488346) (lf 8523735087) (lf 8523735087))) (node (node (lf 9463480452) (lf 3187075) (lf 9463480452) (lf 9463480452)) (node (lf 131404458762415) (lf 6862945485923151052828) (lf 131404458762415) (lf 131404458762415)) (node (lf 6376104027) (lf 8560027917512914272268) (lf 6376104027) (lf 6376104027)) (node (lf 16443547829) (lf 9445795905419894161444) (lf 16443547829) (lf 16443547829))) (node (node (lf 3825410057) (lf 1026927927893983260) (lf 3825410057) (lf 3825410057)) (node (lf 8120639529) (lf 1134999473395957800) (lf 8120639529) (lf 8120639529)) (node (lf 1843297) (lf 9445471634152094990350) (lf 1843297) (lf 1843297)) (node (lf 14093889002893577273406) (lf 8560280138883256778800) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 2080563215) (lf 1144052856904466556) (lf 2080563215) (lf 2080563215)) (node (lf 1135012671898730676) (lf 1008916280579457088) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 131407277777095) (lf 127553281785876) (lf 131407277777095) (lf 131407277777095)) (node (lf 3195149) (lf 8707908159957497610334) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074117765) (lf 3473749) (lf 11074117765) (lf 11074117765)) (node (lf 57727112224777) (lf 15034024032) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436465223) (lf 8191246156226359771144) (lf 5436465223) (lf 5436465223)) (node (lf 7449944113) (lf 8560289133987883630618) (lf 7449944113) (lf 7449944113))) (node (node (lf 5570256915) (lf 13087506460) (lf 5570256915) (lf 5570256915)) (node (lf 35737416605737) (lf 1134992876326191132) (lf 35737416605737) (lf 35737416605737)) (node (lf 1810525) (lf 103363488743436) (lf 1810525) (lf 1810525)) (node (lf 8523849851) (lf 1622086) (lf 8523849851) (lf 8523849851))) (node (node (lf 120407194837147) (lf 1144021519011135528) (lf 120407194837147) (lf 120407194837147)) (node (lf 11585104751533025091610) (lf 8486529186987256873000) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1153045214564942032) (lf 8781496933888400261134) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70927023841401) (lf 8781641074365243818044) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 999903581552427150) (lf 95667980976156) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 17114341567) (lf 9298194966416557129828) (lf 17114341567) (lf 17114341567)) (node (lf 66527500754985) (lf 8560181044298291658772) (lf 66527500754985) (lf 66527500754985)) (lf 3326229))) (node (node (node (lf 13356032135) (lf 3318163) (lf 13356032135) (lf 13356032135)) (node (lf 101716168319113) (lf 139653010145376) (lf 101716168319113) (lf 101716168319113)) (node (lf 15034097864) (lf 8707863076682223829000) (lf 15034097864) (lf 15034097864)) (node (lf 13577380159482652917808) (lf 96768029491236) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 83418980840616371656237060) (lf 1638595) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11363716797751741415444) (lf 9371783744745506291740) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 123709890928797) (lf 8560289126291302236172) (lf 123709890928797) (lf 123709890928797)) (node (lf 70926889492573) (lf 1933420) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 33537051025421) (lf 1144021520219095098) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311931) (lf 1026926274868150316) (lf 68723839311931) (lf 68723839311931)) (node (lf 8634112179769926238370) (lf 8560289127390813863950) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 8658034753) (lf 9445732873716808532038) (lf 8658034753) (lf 8658034753))) (node (node (lf 11208532131) (lf 105563719991326) (lf 11208532131) (lf 11208532131)) (node (lf 141300197744817) (lf 6493920521460625080328) (lf 141300197744817) (lf 141300197744817)) (node (lf 1049465172316979368) (lf 9445723839029763080212) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3440941)))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 1335429) (lf 1335429)) (node (lf 125906229436549) (lf 14227767340) (lf 125906229436549) (lf 125906229436549)) (node (lf 1468229558850871302) (lf 8117306057544056471560) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 68726792429613) (lf 129752707727386) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 106507) (lf 3424627) (lf 106507) (lf 106507)) (node (lf 59927477723173) (lf 7822284261949826400280) (lf 59927477723173) (lf 59927477723173)) (node (lf 1761367) (lf 6051225687487578062860) (lf 1761367) (lf 1761367)) (node (lf 8389566517) (lf 122056797306916) (lf 8389566517) (lf 8389566517))) (node (node (lf 10268893331) (lf 711654512359882780) (lf 10268893331) (lf 10268893331)) (node (lf 1564823) (lf 756691601769955358) (lf 1564823) (lf 1564823)) (node (lf 140202833862871) (lf 7674539167076483022862) (lf 140202833862871) (lf 140202833862871)) (node (lf 139104664527069) (lf 8560181059691454447664) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121506572181645) (lf 1035953271707844708) (lf 121506572181645) (lf 121506572181645)) (node (lf 95509714830349899516968988) (lf 9372080992216517935150) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1099005867797004452) (lf 90169885884436) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3227907) (lf 140752387571806) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483101701) (lf 3195211) (lf 2483101701) (lf 2483101701)) (node (lf 11745419427) (lf 105565599039546) (lf 11745419427) (lf 11745419427)) (node (lf 127556839325832) (lf 8117360100739585015816) (lf 127556839325832) (lf 127556839325832)) (node (lf 131407411994799) (lf 8117504225823265783834) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 9961448981879698046982) (lf 3416479) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 855780697969049742) (lf 9150341751067296202780) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8255168603) (lf 108861046964236) (lf 8255168603) (lf 8255168603)) (node (lf 1693423836756607080) (lf 1441840) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 828746454143238280) (lf 1135014318951071772) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416622745) (lf 7822257249148155150376) (lf 12416622745) (lf 12416622745)) (node (lf 70925010329681) (lf 1163278) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304358985919) (lf 8781650074967428808752) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 52228882915343) (lf 10200907800) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362592315) (lf 9298276011418640646208) (lf 4362592315) (lf 4362592315)) (node (lf 131407143297191) (lf 96766955749396) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326221) (lf 9445804950002544263272) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1006706695) (lf 3408215) (lf 1006706695) (lf 1006706695)) (node (lf 89464347790445215167578120) (lf 16913072252) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 6375989319) (lf 120955406614536) (lf 6375989319) (lf 6375989319)) (node (lf 8657936489) (lf 96768029491236) (lf 8657936489) (lf 8657936489))) (node (node (lf 14161191059) (lf 13087604776) (lf 14161191059) (lf 14161191059)) (node (lf 11215908654132681343016) (lf 9150368772665060474908) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 53332555767837) (lf 114358605185036) (lf 53332555767837) (lf 53332555767837)) (node (lf 8255135803) (lf 130855172161606) (lf 8255135803) (lf 8255135803))) (node (node (lf 8043492070650799079562) (lf 123154631229484) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 138001528627387) (lf 9371981909726180720680) (lf 138001528627387) (lf 138001528627387)) (node (lf 140752589668560) (lf 114358739402766) (lf 140752589668560) (lf 140752589668560)) (node (lf 8658083961) (lf 8781587036667273412678) (lf 8658083961) (lf 8658083961))) (node (node (lf 4362330137) (lf 13423050780) (lf 4362330137) (lf 4362330137)) (node (lf 12819226783) (lf 76974940848136) (lf 12819226783) (lf 12819226783)) (node (lf 8121032745) (lf 8781587009179482718228) (lf 8121032745) (lf 8121032745)) (lf 3195163))) (node (node (node (lf 1188972292462395396) (lf 3424613) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 128105521225897) (lf 138553901154406) (lf 128105521225897) (lf 128105521225897)) (node (lf 14698586323) (lf 9445777875628221857800) (lf 14698586323) (lf 14698586323)) (node (lf 811091) (lf 8781442902787499622436) (lf 811091) (lf 811091))) (node (node (lf 99516339658901) (lf 15033983072) (lf 99516339658901) (lf 99516339658901)) (node (lf 103915996881045) (lf 1035937875927810076) (lf 103915996881045) (lf 103915996881045)) (node (lf 1008927827197329564) (lf 8781695091172493295628) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 114852675792889672658419804) (lf 127558113624156) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 4093878293) (lf 1135012668542779456) (lf 4093878293) (lf 4093878293)) (node (lf 33539064438813) (lf 136352864600108) (lf 33539064438813) (lf 33539064438813)) (node (lf 7315726437) (lf 9445777878926756741134) (lf 7315726437) (lf 7315726437)) (node (lf 141304359002337) (lf 129756331606096) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1351717) (lf 139648580960286) (lf 1351717) (lf 1351717)) (node (lf 141300197695665) (lf 8559955857719852957704) (lf 141300197695665) (lf 141300197695665)) (node (lf 7449976939) (lf 8707908119275567382548) (lf 7449976939) (lf 7449976939)) (lf 3391797)))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 1335431) (lf 1335431)) (node (lf 8412526037914533249156) (lf 16643981356) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023044231) (lf 96766150443016) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906717924) (lf 8191147086930162090010) (lf 15906717924) (lf 15906717924))) (node (node (lf 1171595) (lf 3252619) (lf 1171595) (lf 1171595)) (node (lf 1433647) (lf 9150611964845915668504) (lf 1433647) (lf 1433647)) (node (lf 118211661586583) (lf 8117261023746805940236) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980582645) (lf 140748495257636) (lf 16980582645) (lf 16980582645))) (node (node (lf 10671546515) (lf 107212853051420) (lf 10671546515) (lf 10671546515)) (node (lf 4362543157) (lf 9297942726354516951070) (lf 4362543157) (lf 4362543157)) (node (lf 122610245099679) (lf 90169483231246) (lf 122610245099679) (lf 122610245099679)) (node (lf 9445872513900345131196) (lf 8560226095687728234544) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 990878240020267148) (lf 1117019164512288870) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 103916399665309) (lf 954873084245606452) (lf 103916399665309) (lf 103916399665309)) (node (lf 61029942616135) (lf 8781388850795878055956) (lf 61029942616135) (lf 61029942616135)) (node (lf 3547567) (lf 130857722298476) (lf 3547567) (lf 3547567)))) (node (node (node (lf 106501) (lf 3211601) (lf 106501) (lf 106501)) (node (lf 15503515783) (lf 136351925076026) (lf 15503515783) (lf 15503515783)) (node (lf 876635) (lf 8781442887394336833544) (lf 876635) (lf 876635)) (node (lf 131407344877742) (lf 122056126218266) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 96217938911367) (lf 3359103) (lf 96217938911367) (lf 96217938911367)) (node (lf 8781505959783715618958) (lf 810733698323677212) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16846135515) (lf 122055186694156) (lf 16846135515) (lf 16846135515)) (node (lf 136905641238713) (lf 129754184122416) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 101165338640520) (lf 107213658357800) (lf 101165338640520) (lf 101165338640520)) (node (lf 16711688377) (lf 1008916278968844328) (lf 16711688377) (lf 16711688377)) (node (lf 6510321745) (lf 140747018862606) (lf 6510321745) (lf 6510321745)) (node (lf 140204578824415) (lf 114361826410556) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 105014032031887) (lf 116558433779736) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228341791) (lf 1035953272043389028) (lf 4228341791) (lf 4228341791)) (node (lf 1071984270166769830) (lf 7305757411287486660628) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3260687))) (node (node (node (lf 9597689991) (lf 3539287) (lf 9597689991) (lf 9597689991)) (node (lf 92919941079177) (lf 126458065109076) (lf 92919941079177) (lf 92919941079177)) (node (lf 6375989263) (lf 130851011411976) (lf 6375989263) (lf 6375989263)) (node (lf 8657936433) (lf 1343524) (lf 8657936433) (lf 8657936433))) (node (node (lf 945840594210685075) (lf 13087653934) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 11879694504) (lf 900818891990007836) (lf 11879694504) (lf 11879694504)) (node (lf 12839366271999406669852) (lf 122055186694156) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980598971) (lf 122059750096976) (lf 16980598971) (lf 16980598971))) (node (node (lf 1286173) (lf 1116999921649516590) (lf 1286173) (lf 1286173)) (node (lf 137451705696443) (lf 864790088797028396) (lf 137451705696443) (lf 137451705696443)) (node (lf 7181475939) (lf 122055320911886) (lf 7181475939) (lf 7181475939)) (node (lf 8658083905) (lf 130855172161606) (lf 8658083905) (lf 8658083905))) (node (node (lf 6509797401) (lf 125354795368476) (lf 6509797401) (lf 6509797401)) (node (lf 4362592305) (lf 78074452492296) (lf 4362592305) (lf 4362592305)) (node (lf 136904835915945) (lf 127553281785876) (lf 136904835915945) (lf 136904835915945)) (lf 3277089))) (node (node (node (lf 92919001325703) (lf 3424615) (lf 92919001325703) (lf 92919001325703)) (node (lf 8560118009301034123428) (lf 702645107706527768) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8043744303020015894674) (lf 78074720927756) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007251) (lf 8707709969688055742500) (lf 2007251) (lf 2007251))) (node (node (lf 99516339626117) (lf 15436636262) (lf 99516339626117) (lf 99516339626117)) (node (lf 846777897163456660) (lf 9298113862040845713436) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1826911) (lf 6936642382528994508814) (lf 1826911) (lf 1826911)) (node (lf 141304224768237) (lf 129757271130206) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 6241624093) (lf 126457260564582) (lf 6241624093) (lf 6241624093)) (node (lf 35738221977629) (lf 1144030862041055276) (lf 35738221977629) (lf 35738221977629)) (node (lf 7315693605) (lf 6936669407425293664276) (lf 7315693605) (lf 7315693605)) (node (lf 141304358772929) (lf 9445723872015111913552) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 55528357437477) (lf 13423149096) (lf 55528357437477) (lf 55528357437477)) (node (lf 1153027620231151792) (lf 84671522357256) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16040960235) (lf 6493992588950267789338) (lf 16040960235) (lf 16040960235)) (lf 3359031))))) (node (node (node (node (node (lf 155655) (lf 3391803) (lf 155655) (lf 155655)) (node (lf 88255274414894044026257412) (lf 136350717116456) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1859779) (lf 8559982879317617229832) (lf 1859779) (lf 1859779)) (node (lf 1126030764565946594) (lf 8191093043734633545754) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 110512261243017) (lf 3285391) (lf 110512261243017) (lf 110512261243017)) (node (lf 33538393350181) (lf 810731499300421656) (lf 33538393350181) (lf 33538393350181)) (node (lf 12544308438262509879316) (lf 6493920523659648335884) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2007157) (lf 9445624768634053771300) (lf 2007157) (lf 2007157))) (node (node (lf 7822230218758660702340) (lf 17046790270) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 466983) (lf 8486529180390187106332) (lf 466983) (lf 466983)) (node (lf 69825364418591) (lf 8191020979543525720078) (lf 69825364418591) (lf 69825364418591)) (node (lf 139105067049149) (lf 140753327095916) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 86322065875085) (lf 1117009268907638868) (lf 86322065875085) (lf 86322065875085)) (node (lf 33538661785629) (lf 1117019159478976556) (lf 33538661785629) (lf 33538661785629)) (node (lf 130307497681061) (lf 8781343814799604269076) (lf 130307497681061) (lf 130307497681061)) (node (lf 1157564759124410592) (lf 127558113624156) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 1335443) (lf 3293509) (lf 1335443) (lf 1335443)) (node (lf 3154452519) (lf 138550143057966) (lf 3154452519) (lf 3154452519)) (node (lf 128107132035271) (lf 120955406614536) (lf 128107132035271) (lf 128107132035271)) (node (lf 8523735143) (lf 8117414153830718210074) (lf 8523735143) (lf 8523735143))) (node (node (lf 1206988891270258698) (lf 3473785) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 97318524477583) (lf 8412426952121298173980) (lf 97318524477583) (lf 97318524477583)) (node (lf 122060220711062) (lf 7674584201973245181964) (lf 122060220711062) (lf 122060220711062)) (node (lf 16980549845) (lf 9445732855025110859812) (lf 16980549845) (lf 16980549845))) (node (node (lf 1253401) (lf 109964250284060) (lf 1253401) (lf 1253401)) (node (lf 4362543129) (lf 837761893560320040) (lf 4362543129) (lf 4362543129)) (node (lf 1144037465621479582) (lf 8117306060842591354894) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 70927023726687) (lf 129754184122416) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1302559) (lf 1144050654123114616) (lf 1302559) (lf 1302559)) (node (lf 139101174472861) (lf 9298276008120105762874) (lf 139101174472861) (lf 139101174472861)) (node (lf 131407277777123) (lf 1212436) (lf 131407277777123) (lf 131407277777123)) (node (lf 3293449) (lf 8781695135152958406748) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000343173) (lf 3375445) (lf 10000343173) (lf 10000343173)) (node (lf 26940786647049) (lf 136352327729216) (lf 26940786647049) (lf 26940786647049)) (node (lf 1794187) (lf 8781496930589865377800) (lf 1794187) (lf 1794187)) (node (lf 7449976913) (lf 8560280126788628873242) (lf 7449976913) (lf 7449976913))) (node (node (lf 1204243) (lf 3539327) (lf 1204243) (lf 1204243)) (node (lf 3288719405) (lf 1026906483658686492) (lf 3288719405) (lf 3288719405)) (node (lf 14698569883) (lf 8117360102938608271372) (lf 14698569883) (lf 14698569883)) (node (lf 136905574121656) (lf 127555966140476) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 85232590957989897477251082) (lf 1035935127954047016) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1531963) (lf 8486457129393218813992) (lf 1531963) (lf 1531963)) (node (lf 141302345490653) (lf 8117414147233648443406) (lf 141302345490653) (lf 141302345490653)) (node (lf 1153061708313116862) (lf 130854501072956) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 999886538786652302) (lf 86871887822876) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575611) (lf 9372062998708729348180) (lf 12953575611) (lf 12953575611)) (node (lf 57731273498665) (lf 108861583835156) (lf 57731273498665) (lf 57731273498665)) (lf 3195157))) (node (node (node (lf 11208351879) (lf 3293533) (lf 11208351879) (lf 11208351879)) (node (lf 101716705222821) (lf 125359358771296) (lf 101716705222821) (lf 101716705222821)) (node (lf 15034097864) (lf 8781641045777941495816) (lf 15034097864) (lf 15034097864)) (node (lf 8657707057) (lf 140748495257636) (lf 8657707057) (lf 8657707057))) (node (node (lf 46732801187861) (lf 12886040640) (lf 46732801187861) (lf 46732801187861)) (node (lf 33538661720085) (lf 8412553052910864777244) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709890977949) (lf 8560280119092047478796) (lf 123709890977949) (lf 123709890977949)) (node (lf 16846119099) (lf 1802332) (lf 16846119099) (lf 16846119099))) (node (node (lf 15944730714125) (lf 1144021519816441908) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738222026805) (lf 1116994970222805036) (lf 35738222026805) (lf 35738222026805)) (node (lf 15772475619) (lf 8560280120191559106574) (lf 15772475619) (lf 15772475619)) (node (lf 8658067521) (lf 9445723866517553774662) (lf 8658067521) (lf 8658067521))) (node (node (lf 10625756967207314882584) (lf 10603560990) (lf 10625756967207314882584) (lf 10625756967207314882584)) (node (lf 96718788228421268288241712) (lf 9445372551661757775880) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 136904835670185) (lf 8560280123490093989908) (lf 136904835670185) (lf 136904835670185)) (lf 3424553)))) (node (node (node (node (lf 1106053) (lf 3195197) (lf 1106053) (lf 1106053)) (node (lf 125906229436579) (lf 12482723884) (lf 125906229436579) (lf 125906229436579)) (node (lf 178127595274244) (lf 6936714436824497684488) (lf 178127595274244) (lf 178127595274244)) (node (lf 8389501029) (lf 1261594) (lf 8389501029) (lf 8389501029))) (node (node (lf 7379454317793297612932) (lf 3482023) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59927477755949) (lf 900818891721572376) (lf 59927477755949) (lf 59927477755949)) (node (lf 120960574963860) (lf 8559955859918876213260) (lf 120960574963860) (lf 120960574963860)) (node (lf 8121131061) (lf 8707800041680603316260) (lf 8121131061) (lf 8121131061))) (node (node (lf 5838675991) (lf 864774700667502616) (lf 5838675991) (lf 5838675991)) (node (lf 1515687) (lf 9298275991627431346204) (lf 1515687) (lf 1515687)) (node (lf 123710025195735) (lf 84671925010446) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304224653533) (lf 108863462883376) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121506572230797) (lf 1117015862219309152) (lf 121506572230797) (lf 121506572230797)) (node (lf 95509714830349899919687708) (lf 9297996778346138517550) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 1099008067021611234) (lf 6936714443421567451156) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 1157563659344150720) (lf 127558247841886) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 1089541) (lf 3227975) (lf 1089541) (lf 1089541)) (node (lf 11745435815) (lf 116560312827956) (lf 11745435815) (lf 11745435815)) (node (lf 127557309112518) (lf 130851011411976) (lf 127557309112518) (lf 127557309112518)) (node (lf 69826438324327) (lf 8117459189826991996954) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10470137994) (lf 3219847) (lf 10470137994) (lf 10470137994)) (node (lf 131403519221903) (lf 7084306414808068325404) (lf 131403519221903) (lf 131403519221903)) (node (lf 6241869907) (lf 8707601870102859120652) (lf 6241869907) (lf 6241869907)) (node (lf 16443416757) (lf 9445804912619148918820) (lf 16443416757) (lf 16443416757))) (node (node (lf 10330428896601853558792) (lf 1035935127148740636) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8120639513) (lf 1144006672784916520) (lf 8120639513) (lf 8120639513)) (node (lf 53332690051153) (lf 103363622961166) (lf 53332690051153) (lf 53332690051153)) (node (lf 14093889002892771967038) (lf 8707854091473201627184) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 4228112399) (lf 85772107743256) (lf 4228112399) (lf 4228112399)) (node (lf 1135011022429913244) (lf 1135017070146060352) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 131407277777063) (lf 129752305074196) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244301) (lf 9445777922907221852254) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074183301) (lf 3490133) (lf 11074183301) (lf 11074183301)) (node (lf 31339370061833) (lf 15302459492) (lf 31339370061833) (lf 31339370061833)) (node (lf 6376005711) (lf 9445624753240890982408) (lf 6376005711) (lf 6376005711)) (node (lf 8657952849) (lf 8707863086577828479002) (lf 8657952849) (lf 8657952849))) (node (node (lf 10109185061857406386195) (lf 10604339230) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 3288703017) (lf 1144000075715149852) (lf 3288703017) (lf 3288703017)) (node (lf 53332555817045) (lf 8117414146134136815628) (lf 53332555817045) (lf 53332555817045)) (node (lf 8389615723) (lf 120959567364166) (lf 8389615723) (lf 8389615723))) (node (node (lf 102815008776339) (lf 95666840125484) (lf 102815008776339) (lf 102815008776339)) (node (lf 1414197357230645274) (lf 9150611973642008690728) (lf 1414197357230645274) (lf 1414197357230645274)) (node (lf 123709958095056) (lf 108861181181966) (lf 123709958095056) (lf 123709958095056)) (node (lf 8658083965) (lf 8781695117560772362300) (lf 8658083965) (lf 8658083965))) (node (node (lf 8191210140077751713934) (lf 98966515908636) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819325103) (lf 9371981942711529554020) (lf 12819325103) (lf 12819325103)) (node (lf 8121032805) (lf 114359142055956) (lf 8121032805) (lf 8121032805)) (lf 3375385))) (node (node (node (lf 1122313) (lf 3490145) (lf 1122313) (lf 1122313)) (node (lf 128105521160357) (lf 136354743648356) (lf 128105521160357) (lf 128105521160357)) (node (lf 5839167571) (lf 9445732839631948070920) (lf 5839167571) (lf 5839167571)) (node (lf 13577380158383141290032) (lf 8117360116132747804708) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 86321931657363) (lf 14228676692) (lf 86321931657363) (lf 86321931657363)) (node (lf 103916265447589) (lf 7822284264148849655836) (lf 103916265447589) (lf 103916265447589)) (node (lf 139103322218653) (lf 8781650055176219508748) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926889492541) (lf 1949806) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 51129237069837) (lf 1008911878976176192) (lf 51129237069837) (lf 51129237069837)) (node (lf 33539064504365) (lf 1135012667535654956) (lf 33539064504365) (lf 33539064504365)) (node (lf 1876069) (lf 8781650056275731136526) (lf 1876069) (lf 1876069)) (node (lf 70926620958785) (lf 120960238452816) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 15235063971) (lf 117658348077086) (lf 15235063971) (lf 15235063971)) (node (lf 106115557171377) (lf 7305577260705321746440) (lf 106115557171377) (lf 106115557171377)) (node (lf 1117020816129196200) (lf 8560289130689348747284) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3359023)))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 1597573) (lf 1597573)) (node (lf 810740302977712260) (lf 15033172012) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1468229559387742214) (lf 8191093033839028895752) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 13429788191944845590572) (lf 130852219371546) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 122891) (lf 3473779) (lf 122891) (lf 122891)) (node (lf 59926403915789) (lf 8412580072309605793816) (lf 59926403915789) (lf 59926403915789)) (node (lf 1540282755446358038) (lf 84671790792716) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 7852564565) (lf 127554355527716) (lf 7852564565) (lf 7852564565))) (node (node (lf 10671562903) (lf 756690508633669660) (lf 10671562903) (lf 10671562903)) (node (lf 1368215) (lf 954849988058644510) (lf 1368215) (lf 1368215)) (node (lf 123710025162911) (lf 84671925010446) (lf 123710025162911) (lf 123710025162911)) (node (lf 139104664527037) (lf 114361021104176) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 121508719730837) (lf 1117018065000661092) (lf 121508719730837) (lf 121508719730837)) (node (lf 106115557187765) (lf 7084387492795500675124) (lf 106115557187765) (lf 106115557187765)) (node (lf 1099008066820260004) (lf 8117306064141126238228) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3252619) (lf 129757942218856) (lf 3252619) (lf 3252619)))) (node (node (node (lf 73733) (lf 3244363) (lf 73733) (lf 73733)) (node (lf 15503515811) (lf 13423296570) (lf 15503515811) (lf 15503515811)) (node (lf 127557309112456) (lf 8191147077034557440008) (lf 127557309112456) (lf 127557309112456)) (node (lf 140203773485231) (lf 8191291202118238208026) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9961593097067773902854) (lf 3441021) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1071961176731410598) (lf 9297915703657241051164) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6376087579) (lf 114358605185036) (lf 6376087579) (lf 6376087579)) (node (lf 13872528070710125199416) (lf 120958090969136) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 84122707067016) (lf 864777999202385950) (lf 84122707067016) (lf 84122707067016)) (node (lf 16711622837) (lf 9297996775047603634216) (lf 16711622837) (lf 16711622837)) (node (lf 6510338129) (lf 120955809267726) (lf 6510338129) (lf 6510338129)) (node (lf 141304358887647) (lf 8781695110963702595632) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 52228882882575) (lf 98966247473176) (lf 52228882882575) (lf 52228882882575)) (node (lf 4362592303) (lf 1008922878186094676) (lf 4362592303) (lf 4362592303)) (node (lf 1071984270166999238) (lf 8117360107336654782484) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3162383))) (node (node (node (lf 4764803079) (lf 3424599) (lf 4764803079) (lf 4764803079)) (node (lf 89464347826477860678582280) (lf 17047289982) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7449731143) (lf 122054918258696) (lf 7449731143) (lf 7449731143)) (node (lf 7315726417) (lf 103365099356196) (lf 7315726417) (lf 7315726417))) (node (node (lf 10403111059) (lf 1138732) (lf 10403111059) (lf 10403111059)) (node (lf 106114751783081) (lf 9297942725255005323292) (lf 106114751783081) (lf 106114751783081)) (node (lf 68725987057693) (lf 8560226075896518934540) (lf 68725987057693) (lf 68725987057693)) (node (lf 17114833147) (lf 140750776959046) (lf 17114833147) (lf 17114833147))) (node (node (lf 8043618172539944263818) (lf 125357412614188) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 138001394393243) (lf 9372080988917983051816) (lf 138001394393243) (lf 138001394393243)) (node (lf 140752589652176) (lf 8117504219226196017166) (lf 140752589652176) (lf 140752589652176)) (node (lf 70927023808609) (lf 120959567364166) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 6509813785) (lf 116558702215196) (lf 6509813785) (lf 6509813785)) (node (lf 17114325167) (lf 9445363544462503018504) (lf 17114325167) (lf 17114325167)) (node (lf 128108608659657) (lf 9445669795834234535956) (lf 128108608659657) (lf 128108608659657)) (lf 3326235))) (node (node (node (lf 9740061028098481635332) (lf 3457381) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 128104984289417) (lf 138555109113976) (lf 128104984289417) (lf 128104984289417)) (node (lf 14698602707) (lf 8781713103371979554824) (lf 14698602707) (lf 14698602707)) (node (lf 1666398940121808978) (lf 7305757420083579682852) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 117108525703317) (lf 15301959780) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702859460773) (lf 1117002669220626460) (lf 134702859460773) (lf 134702859460773)) (node (lf 1135030266232520860) (lf 9445777877827245113356) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 114852675792889672658419772) (lf 129757136912476) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6241361941) (lf 1135014321366990912) (lf 6241361941) (lf 6241361941)) (node (lf 68723570860077) (lf 1008922871206674476) (lf 68723570860077) (lf 68723570860077)) (node (lf 59930430971941) (lf 9445804900524521013262) (lf 59930430971941) (lf 59930430971941)) (node (lf 141304359002305) (lf 140751448047696) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 55528088969251) (lf 11274649640) (lf 55528088969251) (lf 55528088969251)) (node (lf 869299194305118384) (lf 8707529810309797806088) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8255283307) (lf 8781695095570539806740) (lf 8255283307) (lf 8255283307)) (lf 3424565)))) (node (node (node (node (lf 1597575) (lf 3178821) (lf 1597575) (lf 1597575)) (node (lf 1026919682161262724) (lf 16912449580) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1035945575462789314) (lf 103363220307976) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16913375466) (lf 8560081968405024210970) (lf 16913375466) (lf 16913375466))) (node (node (lf 1269899) (lf 3375481) (lf 1269899) (lf 1269899)) (node (lf 26941189316623) (lf 9150620972045170425880) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609976533143) (lf 8559982881516640485388) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712114405) (lf 8191345250811324891172) (lf 16712114405) (lf 16712114405))) (node (node (lf 14429642899) (lf 878297595318222876) (lf 14429642899) (lf 14429642899)) (node (lf 3825639465) (lf 8265006123018195828766) (lf 3825639465) (lf 3825639465)) (node (lf 140202699612319) (lf 6493992582353198022670) (lf 140202699612319) (lf 140202699612319)) (node (lf 9445872513900345000124) (lf 8781587024572645507120) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 990895282651873428) (lf 1135033563021803622) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 139100906021045) (lf 9150539925943575281722) (lf 139100906021045) (lf 139100906021045)) (node (lf 61029808365639) (lf 9445471637450629873684) (lf 61029808365639) (lf 61029808365639)) (node (lf 3383707) (lf 140753327095916) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483200005) (lf 3244369) (lf 2483200005) (lf 2483200005)) (node (lf 8486285992611741450374) (lf 138550948364346) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1486246157188972554) (lf 103363220307976) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 139654017663150) (lf 127553684439066) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 86871016292486) (lf 3383707) (lf 86871016292486) (lf 86871016292486)) (node (lf 1071961176664227982) (lf 837755296490553372) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832853147) (lf 127552744914956) (lf 14832853147) (lf 14832853147)) (node (lf 141303956185273) (lf 130853695766576) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 101165338624136) (lf 783718703467708456) (lf 101165338624136) (lf 101165338624136)) (node (lf 12416524441) (lf 1026930677478359080) (lf 12416524441) (lf 12416524441)) (node (lf 8657838173) (lf 96766553096206) (lf 8657838173) (lf 8657838173)) (node (lf 140204578824383) (lf 120958896275516) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 122606218076303) (lf 125354526933016) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341883) (lf 1117018065336205412) (lf 8523341883) (lf 8523341883)) (node (lf 1071983720075411622) (lf 103364025614356) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3326223))) (node (node (node (lf 10134560903) (lf 3178845) (lf 10134560903) (lf 10134560903)) (node (lf 128104447402149) (lf 138552693194836) (lf 128104447402149) (lf 128104447402149)) (node (lf 7449731087) (lf 140746616209416) (lf 7449731087) (lf 7449731087)) (node (lf 7315529777) (lf 120957285662756) (lf 7315529777) (lf 7315529777))) (node (node (lf 1220629) (lf 12080734260) (lf 1220629) (lf 1220629)) (node (lf 12886352046) (lf 7084387479601361141788) (lf 12886352046) (lf 12886352046)) (node (lf 12839492374438441861148) (lf 127552744914956) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17114816747) (lf 127557308317776) (lf 17114816747) (lf 17114816747))) (node (node (lf 1946378261) (lf 1026927929504596020) (lf 1946378261) (lf 1946378261)) (node (lf 1126004373065261210) (lf 1135006070465789996) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6778806307) (lf 127552879132686) (lf 6778806307) (lf 6778806307)) (node (lf 70927023611969) (lf 140750776959046) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 6510092317) (lf 136349911810076) (lf 6510092317) (lf 6510092317)) (node (lf 4362575921) (lf 8117206978352254140424) (lf 4362575921) (lf 4362575921)) (node (lf 128108608430249) (lf 129752305074196) (lf 128108608430249) (lf 128108608430249)) (lf 3326241))) (node (node (node (lf 110511187370119) (lf 3457383) (lf 110511187370119) (lf 110511187370119)) (node (lf 8560081976655523119240) (lf 7084252369413516525592) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1744981) (lf 6493893502061884063756) (lf 1744981) (lf 1744981)) (node (lf 2056419) (lf 8781496945983028166692) (lf 2056419) (lf 2056419))) (node (node (lf 117110136348821) (lf 16644137080) (lf 117110136348821) (lf 117110136348821)) (node (lf 1098981675520925860) (lf 9298122869240100470812) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 53332690034719) (lf 7305577264003856629774) (lf 53332690034719) (lf 53332690034719)) (node (lf 141304224768221) (lf 130856782774366) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 33537050976269) (lf 138551888470140) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723839311925) (lf 1117010363385823276) (lf 68723839311925) (lf 68723839311925)) (node (lf 7852564517) (lf 7674539170375017906196) (lf 7852564517) (lf 7852564517)) (node (lf 141304224751841) (lf 8560289163674697580624) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 55528894308389) (lf 116559507521576) (lf 55528894308389) (lf 55528894308389)) (node (lf 1153027620231119024) (lf 6493947543058389352456) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906726115) (lf 6936714446720102334490) (lf 15906726115) (lf 15906726115)) (lf 3408183))))) (node (node (node (node (node (lf 286727) (lf 3440955) (lf 286727) (lf 286727)) (node (lf 88255274414894044227608580) (lf 138549740404776) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 21744091220) (lf 8707556831907562078216) (lf 21744091220) (lf 21744091220)) (node (lf 1941613) (lf 8707601877799440515098) (lf 1941613) (lf 1941613))) (node (node (lf 756688309476966532) (lf 3375473) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 26941055082509) (lf 954846689523761176) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510330785941) (lf 6936642381429482881036) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389599349) (lf 114360215797796) (lf 8389599349) (lf 8389599349))) (node (node (lf 7822230220957683957892) (lf 17047249022) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 516135) (lf 9298185919634883772444) (lf 516135) (lf 516135)) (node (lf 105785658228184424664186958) (lf 8559955861018387841038) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224719085) (lf 140753461313646) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 103914386186389) (lf 1135023663659057236) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723570810925) (lf 1135043453861691436) (lf 68723570810925) (lf 68723570810925)) (node (lf 134706081112293) (lf 9445426601454356086804) (lf 134706081112293) (lf 134706081112293)) (node (lf 1157564759124410560) (lf 129757136912476) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 1597587) (lf 3342661) (lf 1597587) (lf 1597587)) (node (lf 6912548903) (lf 102266661453876) (lf 6912548903) (lf 6912548903)) (node (lf 114912455614601) (lf 122054918258696) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927727) (lf 8560136011600552755226) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887652997285959254020) (lf 3506553) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 131403519221927) (lf 9297870667660967264284) (lf 131403519221927) (lf 131403519221927)) (node (lf 999917328870719638) (lf 90169349013516) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980549813) (lf 8781695104366632828964) (lf 16980549813) (lf 16980549813))) (node (node (lf 1677910025) (lf 954848892238331932) (lf 1677910025) (lf 1677910025)) (node (lf 8120705081) (lf 954855485616783400) (lf 8120705081) (lf 8120705081)) (node (lf 1144037465621446814) (lf 8707601871202370748430) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 14093889002893577404510) (lf 140749300564016) (lf 14093889002893577404510) (lf 14093889002893577404510))) (node (node (lf 2080595983) (lf 1144050657881211000) (lf 2080595983) (lf 2080595983)) (node (lf 139100905971869) (lf 9372080998813587701818) (lf 139100905971869) (lf 139100905971869)) (node (lf 128108608643271) (lf 120956211920916) (lf 128108608643271) (lf 128108608643271)) (node (lf 3326217) (lf 9445777921807710224476) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074084997) (lf 3391829) (lf 11074084997) (lf 11074084997)) (node (lf 57727649128485) (lf 138551351017536) (lf 57727649128485) (lf 57727649128485)) (node (lf 1925259) (lf 108860778528776) (lf 1925259) (lf 1925259)) (node (lf 7449976881) (lf 8781641055673546145818) (lf 7449976881) (lf 7449976881))) (node (node (lf 1543675923) (lf 10201686040) (lf 1543675923) (lf 1543675923)) (node (lf 3288719401) (lf 1035913683047645212) (lf 3288719401) (lf 3288719401)) (node (lf 16846119067) (lf 8560081960708442816524) (lf 16846119067) (lf 16846119067)) (node (lf 140754200363192) (lf 129754989428796) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 87421711769747) (lf 1116999921246863400) (lf 87421711769747) (lf 87421711769747)) (node (lf 67624059232283) (lf 9298113868637915480104) (lf 67624059232283) (lf 67624059232283)) (node (lf 141302345490641) (lf 8560136005003482988558) (lf 141302345490641) (lf 141302345490641)) (node (lf 1148555359906676926) (lf 140750105870396) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 999903581552459926) (lf 92369446043676) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575599) (lf 9372081013107238862932) (lf 12953575599) (lf 12953575599)) (node (lf 8121032807) (lf 8117459186528457113620) (lf 8121032807) (lf 8121032807)) (lf 3227925))) (node (node (node (lf 13355835527) (lf 3342685) (lf 13355835527) (lf 13355835527)) (node (lf 97318121808009) (lf 136354475212896) (lf 97318121808009) (lf 97318121808009)) (node (lf 1712328) (lf 9445723832432693313544) (lf 1712328) (lf 1712328)) (node (lf 13577380159482921549904) (lf 6936768495413189017636) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 83417800140907063963435012) (lf 13087801408) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11363716799950966136868) (lf 9150422815860589019164) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 139103053766813) (lf 8707854071681992327180) (lf 139103053766813) (lf 139103053766813)) (node (lf 9372081034554964132026) (lf 1818718) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 33537051025429) (lf 1135009370007896122) (lf 33537051025429) (lf 33537051025429)) (node (lf 35738222026797) (lf 1135009369000722476) (lf 35738222026797) (lf 35738222026797)) (node (lf 15504007331) (lf 8707854072781503954958) (lf 15504007331) (lf 15504007331)) (node (lf 70926889394241) (lf 8560289158177139441734) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1297089473536049180) (lf 95668115193886) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 106115691421873) (lf 6051198663690790535176) (lf 106115691421873) (lf 106115691421873)) (node (lf 1117020816129425608) (lf 8707854076080038838292) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3457321)))) (node (node (node (node (lf 1138821) (lf 3309885) (lf 1138821) (lf 1138821)) (node (lf 125906229469349) (lf 12885426220) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 7305649318299359805448) (lf 1630279) (lf 1630279)) (node (lf 7315693613) (lf 120956614574106) (lf 7315693613) (lf 7315693613))) (node (node (lf 900812294652502150) (lf 3359091) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 59926672416781) (lf 8412526029114077249560) (lf 59926672416781) (lf 59926672416781)) (node (lf 134154714497172) (lf 8707529812508821061644) (lf 134154714497172) (lf 134154714497172)) (node (lf 8389566565) (lf 9445669804630327558180) (lf 8389566565) (lf 8389566565))) (node (node (lf 5838659603) (lf 1008889888743620632) (lf 5838659603) (lf 5838659603)) (node (lf 1515671) (lf 9372062967922403770396) (lf 1515671) (lf 1515671)) (node (lf 140202833862875) (lf 6936669404126758780942) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304224653501) (lf 8117459201921619902512) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 121508719730843) (lf 1135030264486920288) (lf 121508719730843) (lf 121508719730843)) (node (lf 95509714830349899919622172) (lf 9150539919346505515054) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9003074085041039229092) (lf 7305649324896429572116) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162371) (lf 129757271130206) (lf 3162371) (lf 3162371)))) (node (node (node (lf 872488965) (lf 3342663) (lf 872488965) (lf 872488965)) (node (lf 11342766215) (lf 123157382692916) (lf 11342766215) (lf 11342766215)) (node (lf 114362699792520) (lf 140746616209416) (lf 114362699792520) (lf 114362699792520)) (node (lf 61030076833839) (lf 8191246166121964421146) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 85771370446980) (lf 3375485) (lf 85771370446980) (lf 85771370446980)) (node (lf 131403384938639) (lf 8264898035527627112476) (lf 131403384938639) (lf 131403384938639)) (node (lf 8255152219) (lf 96766418878476) (lf 8255152219) (lf 8255152219)) (node (lf 9298276040562678857908) (lf 103365904662576) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 84122774184073) (lf 1116978478823964700) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526453) (lf 7822203205952626606120) (lf 12953526453) (lf 12953526453)) (node (lf 70925010329693) (lf 108861181181966) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304358985967) (lf 8781641067768174051376) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 6375596047) (lf 86871619387416) (lf 6375596047) (lf 6375596047)) (node (lf 1135012671898681500) (lf 1144024269400817728) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 128108608413863) (lf 130851816718356) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260685) (lf 9445804944504986124382) (lf 3260685) (lf 3260685)))) (node (node (node (lf 738671712145571973) (lf 3539285) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 57727649128457) (lf 15436677222) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449747535) (lf 114358336749576) (lf 7449747535) (lf 7449747535)) (node (lf 8657952817) (lf 9445732849527552720922) (lf 8657952817) (lf 8657952817))) (node (node (lf 10134659219) (lf 13087522846) (lf 10134659219) (lf 10134659219)) (node (lf 4362477613) (lf 6862972507520915324956) (lf 4362477613) (lf 4362477613)) (node (lf 68725718605909) (lf 8560136003903971360780) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389615675) (lf 122059079008326) (lf 8389615675) (lf 8389615675))) (node (node (lf 120409073901723) (lf 107214463729708) (lf 120409073901723) (lf 120409073901723)) (node (lf 1414197357364863002) (lf 9150620980841263448104) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 140752589668572) (lf 8117459183229922230286) (lf 140752589668572) (lf 140752589668572)) (node (lf 70927023841377) (lf 114362497499206) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 2080612377) (lf 102265050841116) (lf 2080612377) (lf 2080612377)) (node (lf 12819325087) (lf 9298276032309361573990) (lf 12819325087) (lf 12819325087)) (node (lf 7047258153) (lf 8117504222524730900500) (lf 7047258153) (lf 7047258153)) (lf 3490073))) (node (node (node (lf 9740061028098481635332) (lf 3514795) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 128104447385737) (lf 138553766936676) (lf 128104447385737) (lf 128104447385737)) (node (lf 6107603027) (lf 8707908112678497615880) (lf 6107603027) (lf 6107603027)) (node (lf 1007733) (lf 8191147092427720228900) (lf 1007733) (lf 1007733))) (node (node (lf 99516071190675) (lf 14362894422) (lf 99516071190675) (lf 99516071190675)) (node (lf 103916265447573) (lf 8265006121918684200988) (lf 103916265447573) (lf 103916265447573)) (node (lf 139103053717661) (lf 9445732841830971326476) (lf 139103053717661) (lf 139103053717661)) (node (lf 70926889361469) (lf 2097280) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 51131384569883) (lf 1026927930309902400) (lf 51131384569883) (lf 51131384569883)) (node (lf 33539064504349) (lf 116561655005228) (lf 33539064504349) (lf 33539064504349)) (node (lf 7315693667) (lf 9445732842930482954254) (lf 7315693667) (lf 7315693667)) (node (lf 8657838145) (lf 122059750096976) (lf 8657838145) (lf 8657838145))) (node (node (lf 15235080355) (lf 123155906297886) (lf 15235080355) (lf 15235080355)) (node (lf 141300197728441) (lf 81372987424776) (lf 141300197728441) (lf 141300197728441)) (node (lf 1117020815994978472) (lf 8707863083279293595668) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3309873)))) (node (node (node (node (lf 1138823) (lf 3440961) (lf 1138823) (lf 1138823)) (node (lf 1026919682362613922) (lf 15301640236) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 127008023060679) (lf 8707601867903835865096) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104127639781) (lf 96767358402586) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 221195) (lf 3506547) (lf 221195) (lf 221195)) (node (lf 59927477723149) (lf 9298023787849274884120) (lf 59927477723149) (lf 59927477723149)) (node (lf 1540278906820018198) (lf 6936669403027247153164) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 7852564533) (lf 129753378816036) (lf 7852564533) (lf 7852564533))) (node (node (lf 10268893319) (lf 878294296783290396) (lf 10268893319) (lf 10268893319)) (node (lf 104465954029718) (lf 1008893184392396830) (lf 104465954029718) (lf 104465954029718)) (node (lf 140202833862815) (lf 8559982882616152113166) (lf 140202833862815) (lf 140202833862815)) (node (lf 139104664395965) (lf 8117504237917893689392) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121508719730829) (lf 1135032463510175844) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115557187741) (lf 9297996781644673400884) (lf 106115557187741) (lf 106115557187741)) (node (lf 1099008067021611172) (lf 8191093040436098662420) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3260675) (lf 130857453863016) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1409392645) (lf 3342667) (lf 1409392645) (lf 1409392645)) (node (lf 11745419399) (lf 123157785346106) (lf 11745419399) (lf 11745419399)) (node (lf 745551) (lf 8560081958509419560968) (lf 745551) (lf 745551)) (node (lf 140203773452463) (lf 8560226083593100328986) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9961593105863866925062) (lf 3473789) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1071953480082833550) (lf 9371702679952213475356) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14967087323) (lf 1146892) (lf 14967087323) (lf 14967087323)) (node (lf 1693423836756607032) (lf 122057602613296) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 101165338640532) (lf 1008893187278503966) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953526441) (lf 900825489865179176) (lf 12953526441) (lf 12953526441)) (node (lf 8657838175) (lf 127552879132686) (lf 8657838175) (lf 8657838175)) (node (lf 141304358887615) (lf 108864268189756) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 52231030431759) (lf 105563317338136) (lf 52231030431759) (lf 52231030431759)) (node (lf 8523358271) (lf 1117009269243183188) (lf 8523358271) (lf 8523358271)) (node (lf 1071984270166999206) (lf 8191147083631627206676) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3211535))) (node (node (node (lf 1543626759) (lf 3473751) (lf 1543626759) (lf 1543626759)) (node (lf 89464347826477860678565896) (lf 123159530176596) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 5302181903) (lf 127552476479496) (lf 5302181903) (lf 5302181903)) (node (lf 7315726385) (lf 108862657576996) (lf 7315726385) (lf 7315726385))) (node (node (lf 14161207443) (lf 1597484) (lf 14161207443) (lf 14161207443)) (node (lf 105564995961000) (lf 6862999529118679597084) (lf 105564995961000) (lf 105564995961000)) (node (lf 68725718556701) (lf 9445669791436188024844) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599019) (lf 1704016) (lf 16980599019) (lf 16980599019))) (node (node (lf 8043618171440365453450) (lf 136352529055788) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001528610971) (lf 1116988373152940076) (lf 138001528610971) (lf 138001528610971)) (node (lf 1859683) (lf 8191291195521168441358) (lf 1859683) (lf 1859683)) (node (lf 70927023808577) (lf 122059079008326) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 6510092319) (lf 117658213859356) (lf 6510092319) (lf 6510092319)) (node (lf 17114325151) (lf 5460875831733246869512) (lf 17114325151) (lf 17114325151)) (node (lf 128108608659625) (lf 120956211920916) (lf 128108608659625) (lf 128108608659625)) (lf 3178785))) (node (node (node (lf 1188972293469052934) (lf 3359079) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 128105521160329) (lf 139654620758136) (lf 128105521160329) (lf 128105521160329)) (node (lf 14430134419) (lf 9445795890026731372552) (lf 14430134419) (lf 14430134419)) (node (lf 2056437) (lf 103365099356196) (lf 2056437) (lf 2056437))) (node (node (lf 99516071190661) (lf 15302418532) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702859460757) (lf 8265096193911231774748) (lf 134702859460757) (lf 134702859460757)) (node (lf 1135028616763703452) (lf 6051198666989325418510) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 114852675792889672658288700) (lf 130856648556636) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 4093878285) (lf 1144019867797536832) (lf 4093878285) (lf 4093878285)) (node (lf 68723570860061) (lf 1117009263874179116) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047258149) (lf 6051225691885624573972) (lf 7047258149) (lf 7047258149)) (node (lf 141304358969569) (lf 8191345275000580702288) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 55528357404707) (lf 95668786282536) (lf 55528357404707) (lf 55528357404707)) (node (lf 9445602264933595545776) (lf 8781316786604770230280) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7449960547) (lf 8781713109969049321492) (lf 7449960547) (lf 7449960547)) (lf 3473717)))) (node (node (node (node (lf 1204363) (lf 3195205) (lf 1204363) (lf 1204363)) (node (lf 1026919682362613892) (lf 17046683692) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 963880284776317062) (lf 108860778528776) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 138554371817700) (lf 8707655920994969059354) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1155085) (lf 3408249) (lf 1155085) (lf 1155085)) (node (lf 61026184060943) (lf 9298275989428408090648) (lf 61026184060943) (lf 61026184060943)) (node (lf 122060220809414) (lf 8707556834106585333772) (lf 122060220809414) (lf 122060220809414)) (node (lf 16712114389) (lf 8707854084876131860516) (lf 16712114389) (lf 16712114389))) (node (node (lf 10671546503) (lf 878304192388087836) (lf 10671546503) (lf 10671546503)) (node (lf 3825639449) (lf 9298113863140357341214) (lf 3825639449) (lf 3825639449)) (node (lf 140202699579551) (lf 6936714440123032567822) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445872513899808129212) (lf 120958090969136) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 990895282651873420) (lf 1144040762276560998) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 139100906021021) (lf 9298113878533520130106) (lf 139100906021021) (lf 139100906021021)) (node (lf 61029808136231) (lf 103364025614356) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178761) (lf 140753461313646) (lf 3178761) (lf 3178761)))) (node (node (node (lf 172037) (lf 3260753) (lf 172037) (lf 172037)) (node (lf 1384489) (lf 13423345728) (lf 1384489) (lf 1384489)) (node (lf 1794243) (lf 8117414143935113560072) (lf 1794243) (lf 1794243)) (node (lf 139654017630382) (lf 129752707727386) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 95667109314694) (lf 3408255) (lf 95667109314694) (lf 95667109314694)) (node (lf 1450033) (lf 864776894657429532) (lf 1450033) (lf 1450033)) (node (lf 14967070931) (lf 129751768203276) (lf 14967070931) (lf 14967070931)) (node (lf 140754200461544) (lf 108864268189756) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 1269787) (lf 878300894658461736) (lf 1269787) (lf 1269787)) (node (lf 16711622825) (lf 1035937876733116456) (lf 16711622825) (lf 16711622825)) (node (lf 8657838161) (lf 8191147080333092323342) (lf 8657838161) (lf 8657838161)) (node (lf 1153061709118554334) (lf 122058407919676) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 122606218043535) (lf 136349643374616) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228243487) (lf 1117019164847833190) (lf 4228243487) (lf 4228243487)) (node (lf 1908841) (lf 8117414150532183326740) (lf 1908841) (lf 1908841)) (lf 3391763))) (node (node (node (lf 11208302727) (lf 3195229) (lf 11208302727) (lf 11208302727)) (node (lf 97318121824393) (lf 123159664394326) (lf 97318121824393) (lf 97318121824393)) (node (lf 1712209) (lf 8191345235418162102280) (lf 1712209) (lf 1712209)) (node (lf 8657903697) (lf 127554355527716) (lf 8657903697) (lf 8657903697))) (node (node (lf 46730922074131) (lf 13087703092) (lf 46730922074131) (lf 46730922074131)) (node (lf 105564995961000) (lf 900822190524940316) (lf 105564995961000) (lf 105564995961000)) (node (lf 12839492372788973043740) (lf 129751768203276) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17114816731) (lf 129756331606096) (lf 17114816731) (lf 17114816731))) (node (node (lf 1946378253) (lf 1035935128759353396) (lf 1946378253) (lf 1946378253)) (node (lf 137451571470490) (lf 864793387331960876) (lf 137451571470490) (lf 137451571470490)) (node (lf 15504023779) (lf 129751902421006) (lf 15504023779) (lf 15504023779)) (node (lf 8658067577) (lf 8191345269503022563398) (lf 8658067577) (lf 8658067577))) (node (node (lf 6510092313) (lf 138548935098396) (lf 6510092313) (lf 6510092313)) (node (lf 8657575997) (lf 8190993954647226564616) (lf 8657575997) (lf 8657575997)) (node (lf 136904835899593) (lf 130851816718356) (lf 136904835899593) (lf 136904835899593)) (lf 3309861))) (node (node (node (lf 92919001325701) (lf 3506535) (lf 92919001325701) (lf 92919001325701)) (node (lf 8560118005452542083208) (lf 900805697581842456) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 6241820755) (lf 6936615359831718608908) (lf 6241820755) (lf 6241820755)) (node (lf 2056403) (lf 108862657576996) (lf 2056403) (lf 2056403))) (node (node (lf 6641530511650192507012) (lf 16644595832) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1098981675520925844) (lf 9150593952646429409308) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 69825498701911) (lf 7674512145478718750734) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224768189) (lf 129757942218856) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 51129237020685) (lf 139651400097918) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738221912093) (lf 1135030259721961516) (lf 35738221912093) (lf 35738221912093)) (node (lf 107598678076773038304280612) (lf 84672327663636) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141304224751809) (lf 8781650092559614853200) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 55528894341157) (lf 123156577386536) (lf 55528894341157) (lf 55528894341157)) (node (lf 1153027620096901296) (lf 7305604282303086018568) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16846266603) (lf 7674584209669826576410) (lf 16846266603) (lf 16846266603)) (lf 3506487))))))
set_option maxRecDepth 524288 in
private def p30179 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4302881c85f10751f163d08079915a1f1203bc079000201da880c115205143fe3d787db03d11f1e44d87c68fa31f44455881c90ab228c42a50fd845a0ad23ebc7d111561f5a3eec8110fb943ee30186010d05030604d80c0a1f30f740f34f53801a006c10c4f519ed23d4c22c8f509ed3113c2268f68a1ef03240735063896e43848318524a1eb009c22450f3824a0402878c7350c7943be1e790ed8db60d6a875c4050d052036456880ca1d30ce41fa50a582620c5a21cc439086e4292873c05b20314396371835aa1c7151c23447b390221eca3edc8850fb5217e456885ea1c312dc39a85450a4935362288d4ca1b7026486d50df813a034439050dd8136436e02d80bca1b303442618152a1af00bc05150d581421ea43d588ab115a1f443d08143000a01ca869c53f1f15434635d8682a19f00bc03950cd82be430c064909ea19714ec77246ff8dfe1c2c34147ef90d61fba864c84310ce118421b84daa13b00ec84e40af803e004405750c79f9e1082862c27702620232861c093006e05c405050c18116022419e8136a17f089c7da488390d6220a85ec33d027542ee2218522a1730474250504987a241224d0c6cb0e9a18ac394497781e625ce19982fe8eaf26843ab89730e9625da3abc7570ec226a285bc0710f6b1ed4455879ea0e341c447e4837906e10f285ac81f107542ce01d909581461184839c7b31022210a3d1c89b0f4524de15982390c7122ee83988ba926b027404d9094921f0d047f3490d8336244a485c90b12da24dc487490b926a242c486493583be24d270cc1791c3142c60a0834aa15f0c3c18581c2a15b22f445d50ab867e1b02854c4b50366050a853c31307f942960648142a147425c05150a18f6e207e456881ea13f050c7ea87a8a13b4264050509b8bca408a84cc409212f1ecc4088826a12b0f4c15983150385424e416889b0f71424643488ab1071206640c881b1171423e46681d3118d1fd645187f4a11b038c1744803917a200a485c1d7121524de0e981df126d422e10783a891b30e7481b42c385862362844c8e511fa1d5c4825087846216e2842c20f0c35420e2c08682a1030724174507f867e32ba83ec5e10d8141ee11682b293230f5431d47cf8f9e1dac3b4896c8923264424848518d163f4435c907310a13f8612883091fc21f82832c6a7060126468328990a0f3060c6e0506b8302326a3fcc3d120d51e6e3cd87f8908f22cc42347998f3204b283bc3a3065e41d635382fea0e722f444e506186564182838c9010ec22392837d05d04a91f9e44687e6a0db027404d8517038941ae04e86e106c126464bb876d132141a640b88a191462282833c6a30e3924d60ea89348f331e6445350658eaa1d5c4b65041813a4102831c6d50e35418612a905f8d7241763f3888d1149416e19782fe9af7057c6bd41c98fe6227a0e2c1c50626072282cc1e320af1eac45687d8839b0f5c0e650559af605b46df50538d4e1c72828c79b1031413e722815f19c941362af858ca0830f141ac41cd813a026c09081cc90fb215c446887c911f1a8419a86c08f3b1e7444786748f9b41043e6504b8abe16e23f9c8b30fe5412637087428ff71e743fd83088fcb228c3f24877917a21da657c69b0d81222e446888a931b1aac180497187aa1d1415383168f9f25c43b7898c8f331e643e741cd8a3e07324d2ce531d760a5465749a1934226943a88970a08f0a5c757504587721b3c1a4504390ee22f43f05041917a214215cc6d50e810ade15b8311057140fe81d80e8a07b07ac11e503b90461f2644287c8a07311c42474721897a054a38fc7210cee1c7a81bc6db06bd165e23884a08b231a7480f43ff846a159c2db413d8b2219e42cb4135827a0c3c09a43fb87fe0c2c1fd50358d3e1b12819c6a90b1940c63bd902f87961d0a816c33d050140ae04c8049015140a619c813aa04f0fcc1f583168157026402580aa9043226c41043f7866e0a0418883f6832701240c980a8a04b0cec363442188021082811c33f0d8d12464d2898d0eba25c2246c48d0cf61242810c6770cfe122a141c2310b7509f613e830d0505407e19f86c4a03b0d04363501b86821b1280cc09b017d405e11c90158abe16da809c69d0d7d4046090851f07ae403e250867f0e85403604d80bd017e022c044812107a60cf47e7500b813202aa804c15b09ed401e2b980350815401605187958f5a1e54410840aa00704a46f050018f5e3ffe44288629ffb15ec2054ffb8af601042054ff9846a08cc31d4ff78066092c0394ff58bf611227f9c2fd06660402102c0410816081441287df90d61f7a7f8c4bf0d053fbe2fd861a9fdb130c22440a38126028a7f5c041048a3fa602a80729fcf1a6c36140b7812a02da7f2c01b00263f8e13a808a9123125433a885311662242414c8ab10511fc618487f11fc322f43fd4fdf85360b6a7eec26701153f6e02c80b681e30f5c36a80f09fb31ea47ebc8ab0f693f5645587d09fa71f4c45687b690db21bc4364fd188da1252078c5170ee61d0a076c0ed01e200aa7e7c231062d3f361e886e106b93f2e34a860f1f7d3f26105821100553f1e19c81369f8b18dc7e1c2390b792d3e2e085cf169d3f0611885b69f7f17042ac857e9f7b04642504fbb84e6098418b4fb980d2108a7dbc31b06ca0f927dac5590b412a4618d83251521) (ReplayFast.packedGroup 6 0x48e6106802aa46f0c2c0e3523583d60c5a919c1a9096a050a8dfc171237e47fa8b3c45522cd450e0dd9142a41703449059162a4631214419c84d1065482e0ab81bb241548be2368559090a15fc425c871109548b611387a7217d48ae2368495090a211c42952298962069c0a187d78fae078a913c1312085489600d821a90b704ac400885aa44710047fa5221a42e078c3ddc7db0f75487e0978316a43b01ac18b521788b6485a90dc1a7087310e405a5219819203a290bc1af016948561e7835aa427016422b81a702be484605a8fd90141483e389848909ed48362fd8fed813a3fb2905d0ed09ed48261258fe8a40f0ccc09d520580a601c2901c03b0ae648063ca80a0a3ff04a403851fd808602a28fdd09722d147e605091f78f921eba8fac287014547ce3868fe6a3a71a848e951e7a3ce3f6a8f8c209005547be07f86ad020147b619882fca3d700ec14391e98aee40128f3c7b723cb1eac05151e38bfe17f434151e181fe040435682fca3bf03240b28872a3bb085410c858b05fd476e209829b0b3218ea8eccf7f0d0617fc22451cf813617ec2c491cea3af1a04250459b88aa166a8eac23f00e543162fd90c4a36f116c8db51d3866a1b0a8e8c0d308f546ee0128218a2a346ec8a25093a2a20bfa084c41321263f6a081c1090022040a8e7d09d23894736143824521ae44a486751cb805e092c8cc9157219d472630b8448a38f1314341487990f221a42bf51c58c32449638987011efe449434151c384d2013410c8025020147061e690eca37f44a405051bd850e3fac8ddd12921ad46e60bf8483112d465e8cb90d6a36f06cc05a51b5890603a28d9c7070d0546c63868618a35f120c20451ad88ea146425051ab8e8e1e228d4c6e90c31469e1e886e10e8d420e2c39082a347468c20547ff8afe21c43ff51a580c60c5a8d1c56d0c35468625584daa33f1ecc050519d8f5202822cdc5770b35466e414881ca33315dc2055197807645148cac1fb0815166e205859b103a20a420951938b12186a8c8c7ab0141463e414879ea2fb45f48c4518d809602a28c5c7350a41462606481690285446e372911aa30f0c5c8c2c11b023e00aa8c1cfd7016946060648142a2ff0d6c876867f0cee123c27b517d8fa245a28bdc5ab083945e68ab840aa2ef217426d5175a086021a8b9c26905c145c63a38786a13b07b484e516f83d600aa462c809118945b60bf8037014d45ae21d84dca2d3120c20651678b36104a8b2c04704ce021a8b1c0d102a5458601780a0a2bf0ab480c50cd9f760b7a862c5ab0c75223625a888ca153014c05a509f851e435a84ec5830b4a15aa806c053016d3f8603380c29f6f14947b4c6e107a20d6a7a8c29f1fb522f60d988731167001405a48b18b561082456c25f04e20c5a455c0670179228e02987a91fae02da44dc02f1fc1226602d900c912f024c84e4895812e4332449c03b2009223601b909e851b0a348964875808a4312439c0972151051604b81448287025c0a140b9812a02e2059c095016502d604a80b490df0ecc7db40a181260282052c0930149029e04980a690373d442258f68819b206c066480990362022418c8a31061212645188729023228c42447d590221f523e5c8110f951ef640887bc8ffb22b43fe4791915a1e4242cc86f10b12136437884c90e3223443a479791661e5a435c8b3116121a64598870900b22cc40247e991661fa23f6c8bd0fd9203e435880e8f27226c3c9482d913620b23e0c8ab0f811e3e455878e906b22ac4344675913219d2419c8970ce920c644986748fff225433a443d906a10f23fec83308791f06418843c86131ffc18447bf8ffa0c22066c7c101991e5e3df80cc80171e5c00547918f22002a3c9c79300151e3e3c7800aa2bb027404d81c49fb7115c04a8fda93430f044d050b988ee42e283ec33f20f91c8604e872082ab02740aa4151813a05420abc09d02ad056604e815888471004211441d88021072061c09b01853ee62008fb895230c9c5484153813a054a23dc40308f502b604c80ac883f100420f456b880a15aa05ec09b017902a604c80a88b2317842c841938132064a8adc47d09e5427e04981650192427c05351598b6608f28abc81f0f413dfe25d8f7ea2ab0a9418b5153855a18ea8a8c04d0431453e01d82950af64012821c05d208545362cc85eaa087017c18b4fe1a19e01c41948fe08f4f410c128409190221e9a047c08f001a02428a5c54908d1452621b91478de213728a2c055219d087e1368316842f087c0098216817f026c03282af017d450e0dc83169eff12e43414f519ea2114c22a8f7ea2833f0c2f4513f833e272289ec277062d2006184881b10011f4e45687d2a27705ec0b08e32a2730094082513791421aca89ac5ef0bda157c2de5133885e17aa898d12f192e058c666512f82be05e4712512d851e32c2895c24f00ed44a63d087ab915a1eaa893c33d062d44962018448a24700bc88650d987c63d1a442c09d21b1218e43188851045448625b84f2a23f1b7c3a150d5805e435288ec05b008a021a88dc3cf06b944660bb816102f6326a88bc4890d0643ec2028448a22b0b8c08251138a8611a243dc8a310f511c62388682a22309ac0988086a21f1af418b510d849e3fa2885c049030a03440835109853606940605107807615cc8025105822a)) (q (ReplayFast.packedGroup 6 0x8729c7d05f04a14e362368484a7170d6c0ab53898792071c18783f894fb05cc1ef8a7ca70f100422447b580a6114485487b526b94e160af921aa707019c20f46b9822248aa175c2eb0fe6227c35c538186720fe2251c11909454dfe189830b027521a6434889ea6fb07ec0fe8392a1eb43d40ab5225801a48929bdc1c905d548560ab921502a54de60268105004a086a9bbc53508c14dd61b38a2895db115c98c4a7d94fa2b640718aeca6e711442305371836642a29b7c17d01414db638987091f392efe34586b6972b145c1eb874496b3065c0544abf8842128a55dc37f070a0dcc5ca436f96b20da455d8365157d0da65ac836906de2d6a59fcbbf1682171c59f4b7380a64b0c0394b7196e217345b9536b9dfe2d7e14b8ec496b32af45ac837b16bd4da614590471d754d9e73d8cc8a6cb4d945b68b5d06ca2d9a9b2d36516be0dc45ad536586d60df45ac5363806a45e49ae4f0b81f23c2a9b0c117022600aa9afc40b216a11829aec03500e14d6e01d80a2a6b3114405b50b788a2014c85b80b6a6af1c4427c48bd9faa3f5c22d88bca6ab425c05353538b023dfa900c03b24014d4622185a50c754d3e2d884229e171ab41804e67852e0a547334e7b9cf63c2c1488e709cf70a2c1438e7aa69b0a14656534b823600aa655ccab0af633c2059c05301654d2636590910dee21ac45f534788a202e2937c68d24dd4d163cd88b8a68722844445341900622ba5dfc5d30b922efa851c03b2146102299fc05300e54cf60348420a677013407f53398bb21b12439cfd310e54cde2ea904aa66b441c7b84b3d967a173c2e98bbc967b2d042e68b3ca307014c8c187a887230e441c7831b05d54cce0de90dca6630694291532f82fe4c2c996d00109b54cae95b883b103e46ba8a4c53b22914ca63d687ab104220ec204846108fa14ac27c532780b2104a992c3d3056949860ae926080031eac7eb800101414c8e08f811501114c8601d92c8a63f3ffc27050e5837a439400e80bca63b010c805531b832e02b298cc05908214626258918889bf218c26f5317884e119298ac7d510cd4c4e204886309b54c460178053201a02d48678071077e042c160822511354c3e098930d85de03fa000c00101694c2e01b817f01414c2602a8410a60f05b490dc03b01411f0e094815d019203a43e18fd71faa486a80fc5e5203d4c1611c85b6a6071b542899030a603144c818867f1f794bfe0158233062d1b5e36b86d908914bf61a0813aa5f70f0439452f98b863ed297bc00d0036087297ac42900c222c235cc68d0d714bce368834aa5e31a4426b86f6a5df019c80c50918d961ca2283d0910a0d4b9e2fd861c9ffb1b543a147e98f5a1eac4108ffd25ce102a3f1c25105321fa43f152ed896e1122956c179255a4ada975c3d70e8d4ba623d928690ab11ec8f144958cd2222443d88550b4219cc24a52e780aa1e84415922d80e201cc209832924594b962fd8618a5c71e8c87944ad80aa12ac2565265a4ca458a970c55902564b5e12892d70afd4b7e02a91bf006a1e84415883b00e2104423081270a6a076c05088970f5a48ac410869508154b76221861aa5b712f427952d99f7e4b5e43487e2a5ab018c81352d38d6a41a41f252d18a8a462a8ffc03123fd4b3e261818522c54b369659073256d4b2e01792c982f20282963c7bf08c14b1625e8156a587460c3cf51c38b12470a960c4430c314afe3408604a57b069c95dc451257611823dec7bd10854aee41c8fd721514ae60d380b4a56f14ec23047bf8122210a3c8c7910f2e1efa953d2a708254aae22592aaa56b01548dfc02f237d4ace38684f0a56343b40ac52af905a20f2956d07301414aae02a80a10f521eb441487a3082617248a252a989621ff2953c5c51fd14a962a284f4a547116c0d780b8a54316bc18b529f866604da94ec4c303954a6e40f8408a53317ec31e5297806a115c85490a1a142102a442c1bd1109080e2058007904a209c3ef80910406001c039528d806a4a321aec6db06b94a5611f82daa52702440395291a2aa4a3e0df80bca51b3fac2bd9178a517207c2055289800a01ba943d1e30c354a162af8682a507158c11981f0a50301042bd840ca4ff016422b80b4a1e700d420490f300e112b625784ad006a1044038810d24fd43ce23e90f2a4ff10242058411082612042ac8890a4fb1cd431c527ba1b60f4c87345098a12124c20f5279853e02e293bc15721de054a44cc0610842226420f5275831a02a2939c483235e218c8d052718dd614f4270526f86421ad2936c3150569490e9218720a4d7208c41387c9012249a6074800500e1499e064923287a31b841e88740a4cb0f3c0ab51af807e46ba910c1af0a624882872c1bd098602f4060844900320aa48728158a4c7468490b87bd10cd486e029921aa4c300c402991ff0f421e7c3e98fd7243544168828088a4bf069c854525d846a159c0f8525980b645544569258a4b70c5c92cc1312239495e09084a4a27b098c89e525588b21f02925c05b249645928aac0bd22aa4062929c795014d494615782b1062d493e24391e2a2cb016c8b2524d837e070418b524b817a4064098812f22ab0f4c8aa5249808e016c7ee524788ee128a8d0c531234149160c480d102ad490e0dd9241889243940ab523f896e13c291ec7a10f56458291dc49908f5) (ReplayFast.packedGroup 6 0x487e19b827ea2eb487c8ba534b80b6026c45680832695526e1f682e0a93304bc88e5497822a4552a4ac40b216a5192a49c115026d52463748620a7c70bcc10b53c7823a4f8a8bec03f22f948a60b19228a5a70b449694abb88b64f1a1b4cabb06d1523e22592b6a55700bc955459b8082166aa46c42b1fc5072619081c8a843404ca10543d8ebe50f29b7c03f26dd1f0e01887c2a6d30d8c9b44e67851e399a823c28f208d4c3e022930ea91701048cc5489806646628b4c03f22d13f962158fe4a88b1704a2253cf808a4f3a9e8c04727a14c9e22b9326a8370ef4a0d53398d3e4ce297ec11925f94bce1de92f2a17f171485f5439874650e2a43c77d121d3c2e1998f0aa13b180484e507d8d3a41f23b0ca7714921d8453c5093a126085a7eec061084e3f72a42d0b50815520e2128466a8fb09d40238589042e3fbc10c81eb03da18843869483003651f2a41c4290b7a474c2f4547da8fa0232a40c42b08cd51fe08a81caa8fb243c2f7547b8f5e486aa3cc71928e151de2138466a7c7046424d93e29323264431c542b808e50aa7e0c55f0bae3f029e9c04d27a547ee01d91fb2615456e998915b2435002e3e4800aa1bf062486f547580aa4d72a39c44b276951c625e818f09ed49ce0ba9272a65f14c4255932ea75f1ecc9d74fdd808e3f72a37d0dd264a439aa36d09722d943060218061084e4302a35c0ef005551a62718448a8cf3eec1705465889a14b42305377889a4ddaa31c053242d518625584dca8bf0a3c88350eb880643aaa2ec24f2526401a933c1a50179490e0c684bd013202a4008801524852a360ae926681cb039454650f380a243ca934c4dd0be246a2864c43708c11f2e29d8035090604a40ba90c901221f2c9344885830a221290cc15d2431516e34f86bea8b30a6c94a511b8956114c3e0450988b614220a7c14f2235515e22892b6a8ab116c05a5293a526209a92ac4ab24a9514e02d915ea8770ef43688349118a1ca20e4d43b039249baa28c0d102a145be200806b22dd513e08c8136a89b18d422446f78d9e1bdaa25c68f0d9e183437a5131a23244c2a24c5012739511e35680f912e5511611486271f69510e19586b4a8830cb45df4937888e026c49b82b6a87f1dac79352d38646174c346876b25a550f634385d30d6950ee34682e6a8730cbca1bc6a705f950d63bf833b1fcd50ce08a813aa86303cc09b542f81e60662a16c2951cb14e6e346939aa857099c10c54298d361afaa13c3d50e895096365872aa8470f3431e54218042003c8e990230435460e8c19160a83f42b4394541d90d6227a192c099064a32daa0dc6d10e55502e0d78e3aa47b00bc029923d00e547e619886ab041e0c028edceb305163b02847c56d240142162e792009217109445848c78d42231a482c3c907f124068ae890a91e30cd417f48c7866a1b1240ac3350d420bf21cdc45723b50c96a0588c923f2111c8428363074e0e841cd88d51202239447086cf07660d244028815064a0a3c14382cb1dd6396c468820f0c3d0c96463832507ca1d443b3908f120a41b447850859d82111c46a829105160a5c72d8eb31dd6464c77484472326187430d90850d4e083c19786c511a2174c47e5085888e4214170541982be05e471c541782be388aa0ac3731d81504e0af81711afd50460b28e0ca81f1c3c30e540d85e63a428fcd1f92817027404c8e0d02be32da8fcd1f901e62322a04c1a70352356aa03c28f1dd547e604c8cb7013a47e470654058e3218728fcc2e3024a369401b80c902ca47e4073540382d2326221ec8210879128e200840309454c8e47988f1005544161e9808901164c8c8828131045a0c5aa00d09b203a021a9ffc85f09b94ff60bc80a4a7f7011c176826b04294fe60cb918ca3eb00e48fa53f78b5e40f238bc7170d054fd60c2902aa6e3116c9b853f3837603449204aef8a7e2bba2e1c5c314094fc619982faa7df07c401553ed80c2022a9f5c05922cd4fa609281e8a207440c26e53e7888200aa9f2c2ad25dd015e02b81ab01694b0e9618070a7c747bc2458100a7c3006c1ff8420a41300cc90453df88aa4ed29eec42727b7018421047c580ea1f14073518f801a402a7f4c0551fd2463c8b353d9831a47f29ebc33105f54f560bd90f8a7a70bcc10a53d184b607ac10a53cf819e04bc08253cd84ce0b829e5c58b0b0a1a0a9e4c23f0ada085a96fc44b25bd20061dd8800a78f06bc5b953c580ce16c421052a7806a20ec41c883d103e20a43d192a7081543d604e84c706aa43d298cc45726314f0e2c585851efd4f062f985f90ffd4efe2fd92ed223e11229dec5891fdd476e02c8fd71052476c05b53bb8432085c0f682f585ea1a0a9dcc4b102c6050a8a3c17b0a6212ac8a353b7806a1022998c03b0811142625588351fae14c490b81af00a2142298cc8291fae016498c80b509264cc28e5c05323954ed602a8412a767150c23253b1851e028a8adc15b22b54ebe0ad80a0a75b102426cc86309b14eae09084a0a753162431050c18112107c08c90c0a74f05e48cfc4dd233e219a9d2c0d908f54e8e3878620a7430fb413282e0a73f12dc2a292b2a65b4cb4052539d82223f429cdc3210d6d4876034921ca5b7063496d5399917a1ea29cbc053237d4e560b588bca727014c22892c7a58e01c29c8c0250026041289cc04d2272))) (q (q (ReplayFast.packedGroup 6 0x56ee15080a0ab73487424e8422ab6f05f47a45079a0f23792961c053258556d62bd85731cbd56ce14a82971a3d56c60128013020d4c463d087b726214446295937290ff444443f55af9ff63a1a3f4c03b0fd156b625b9318ab574f8c69655a9a29e196474d47e988ae1fa2ad3d0d722524812802c56d200956960ad80a68543117402987a90f5a3f5c3d180b5016e0a8403855a3a20e3572ad0c37d1415567e7b684831b991c463888788ab23453c72d48b18b5622c499e95911f7556768e38158ab3710ac23555998c8a3bb2acbc42b18454fb621493ecab2b226c35185eeab27014c01d90a105360b6411f80730c1e45e2850c03b08a2403430790a0a53711f494d48b18b5622c42f6933d00d61af418b959185561cdc31f489b8bde17b42af85948543042c1df82a1113555be01d956eab1f114c3f4558d8f56207c8ad558b846e4bfaac4c54908c551b6a368f54ab0f00ec27884f508fa056c84c5585897a063c27a55839bbe4ad47ad551585e65452882c05b21ce441486e520b831212f4905551d8312547291fc543247d55462b69550ab03029cabfc56d0f2955f62f18434a1e7006487950fb888611ec87d54618a625182abdc287051e3a5aabcc23f05c6085a9abc19526ad554e067955287330e6487640df81be01c2abbc17903cd07a61f181e8aaeb10140f6802aaae717e425987c0aae308e42dd556f88961fa29e0c3ef0f1517de2fb93c0aadb0cbc18b4e53852a394aab5c56d112545f6258917ca64b4bbc11c9324a9af1164a6b531581a6122a92ac6370bd148ce85f9315231148c68d78863217f12c4241816909b521369c6884d217d43de19d85e885731dd415c4205878e0ad2004c03502520b940b9800904090d1e0b0812905ca43da0a2c5f324a9032e0b09233028a0d1c0659230aad314ac96d40098012039aab3c5d5084555960948dccaac720a425687c0aac3169431c526b8be611543e04007806a3fec2bd8289048a001a42cc85927392246240847f112146d601a8129235e120c0ba926aa07746bc81d91b4a6f301c40398125047e4de2916c0351076207c205883d0f4620e4414805524591e9e85f822702561e9aaafc05502524d8aaaed1af090605d498fd31f1045556e371835eaab306a425a850aa5c3167c9705557883e108c2d58434aaab16cc211555381a2071aaa8c47d26f14a9625b92a4aa9f11b4419938c8d771aec2f4554d820e009410e40df81be1e3a43cc55910f21682aa5c2f126f1536604b94d8909b213443f5549aa5a3b5aa9ac1312a6949b6189926caa8f1cd42a2878a81ab035401555458af639aaaa1d05d0d6955068d78e9083230644054553f808a04bc0678100aa7b42d4a45553b8622071aa9cc26b04b60c5aa94c18702ad444642c8fd0837f06fc8889528aa6f045418b553585e24ceaa99c12f019e048aa98d14321bd54be32a86451e6954b6759952b8cba3baaa94d499038d4a86214887525421082a92c3cd056906fe023805b037e5492888c04700b644448a1551b808e09aca8d5527807e536aa92d111062d548e1588fe0a36b058c01a8129019246d2a61c1bd298605628c0c15d23011c8608a80d50e41548615881c1018545de255853102ea120c8bb421f84ba087aa8fc18d2a3b12f427b503d8b5a40f2a8dc2f1042954664418614a34305d48d0551781a20614080551581a2061c99d51a189064682a6bc09729ad52be26194aeaa270bcc09b532591564c94977551187920fd2a4fc5fb293d4fce25e93f2a48b12f4922550f8a7a54361ef81e6aa17016c0338432aa130aa406083c905b9541e0b8815f02f2360291cc2132471541610b907705c146ee00891ba9db73b6c6d192731db1540e13282f1042d54067e184250b6d44be89781569af705dc0b88d7aa25f03648f15119813e446489754ff85223962947c063251d53f6258816d09b953ee00c8158a9f3100421888eaa9ef110c30e54f5862a53ce0329154a9e30aa406054ef80ce108a723d4ef02d6060c72354ef9c5205b47a55099a132029aa75d4eb1cc51f468d787d1231153b6296853918d953ae1488ec8a9731c64310546da8da46ba9a5c7192972501244cc08325de0aa4a4c925881074bbc15488ab00b609c444c80830842107c0908fce913309c413a92ef05520a94455840128a6016c44c94a508460ffc9a554e980b60114a73c42d0115317662d864d18b953960bc91a0a9c7186422184f0a9c3115498452a780aa4a9aa6fc2ad29bb17ec87854dba90a4ddaa6cc44d29af12d43e0513985e644e410b8125047e01daa6ac12923fe001407354d38f5a1e8c3d4882908a645142e293b4a9a301548b354b184ca52c2a67c05b2521051625a81a902893f8e02d80451fc5432686484dca99b14ec86954cb8a7614d4778411b8236045499d54c98a6a14fc7d154c7817a06e48aa54c5837a02f2a61c019017953061358086a97f0d841e69018a97703440c394baa97b0344a5dc04d05e6041a8e3c4c7238d52e622184f4a7e7026c86f818927e552de92784f6a96b10d421054b3802a00a410a54b185da085aa57c0d102b152b635582fca95719dc33e8592a953019c45594a50845047e15685fb22a6457c31e82db05ba030408f83d7066e3f3aa53c5fd0b6d52960908316a9470eac0a483aea9431c3c7fe549f8b56454aa4ec2db05ba) (ReplayFast.packedGroup 6 0x181c215827505c20fb41f892fd0c22294a97ecfe72b29487e90f926bab5605c46d2521fab7a385413393d300764f8c2b6840b104e1ecc01282f327a2011c900932102b6057c07f930f025e487c76c8e0b062e0d44922521f8cb219147778eed252a45ee1558316a1df515c839d0732641404620584090ada11f480850bd9fb6189c9935011809a0bcc0ca954c9c2b0b5c61147e99f760b6a16bc7e9200e209c3d98091202242f496590c32406056c0bb815f1c2a030480c800d003601440328063219e08fc16b8215079255b270ac5bf0c0e0ab415286411b5e385477b8ec92ad60994a9850bd8fd240442df91070c8242f480c82dd05b6019490f50bd855a45ea808d007104e02443d985bf0c0e480c883815b052e5644861815f2022014c867823f297a3692808cd2d19f255ac11f8077024a545468a4d53802200549204833a1be4914877951c8fd33ba4ac890bd112615b46a982690fd24044a4188332b060ab405f915f01820b7c006801b00c60f24ab6821a906700ec05187ad10421e8c3d488930ade15e485188331b8a49ac8a5946c906717cc414803b00aa538403891bf106549ae3218f5ca1e715b4a82860d143940466a987e9217a5644449856d04d200ec05187ad0f461ec440790a308fa0afc026913921e649ac97e8f5b1e8a0154808817726f23e4417182f1251e572c8aa8f9f00ca409c18b82a905bd4bf644990a30076028c3d687a301ba20843d488290ade15e42f98ecb00aa53840388833821a20ca935c2ad017e457c06082df0032018c88083c92ada0412879c269084a019c45593830bde048497e954b22a91fa63f48d3300a646fc6d247e9ab2242f46a9803b0146453c15f90f30fd14696086922aa1e700ec05187ad0f46428c23e88930ada44e413490f30bd6453c15f85ab1a6600ec7768ec102ee56ea879c4250076028c8a782bf0fd334cc01d87e91d9542860bc81711b2920ce414809308aa49aca7090a12ac611bc9c6957310651fa615087e8a17b181c01d959121e64dac8d290bd0142480444b87ad0ada11f43d187c7227253546d550bd82b6057c0bc81711c223bcc6d5951521be06e485e956aa34b181cac890f326d634dc02991bf1b564694ab7823f2479469602991bf1b56056c0af8179285a384477982652a2a50cc86f50f3ab220a5c87991a52b57183c90051a584d20b6c152950902b6057c0bc81712b56367c6bc93a1234a531aad5c26905b60a94ad58e091d86437c8a182f129664fcaad5c26905c20bcc9e9802500364cec88080bca1e709a414b803b21e6028490087ad0ada1e8c3e394d51b4a55be900856d052e4f8c76050f382e236940bc815f02b609a487994bd9d8250b601d93e305e64f4c2b6802508164cec413812501224812879c2691a5a343469a95ab248a43cca5e4d53aade3084ae79007104e02443d9956f1aa6181c901910702b60a5c79d90c302be50b46d1956b047e01dc09295151c15573eab78d531ee1535609494d4ab9b441c77455a98a761bc4864559381461eac41d87a91fae1144ad3958fa15255e60ea9372aadf354caab556b809a0bcc9f193d3004a07b48198106a9ab01dcabc94d4aaaf195477453f782e2377a8a4d14f1cbe36240b89202a1e7121c244858306aa1a0a6a9cd531dad428641480930be61154a7095632455404601d958e9aa7354c6114ed3aad64f8a6a9cd530b7e0afc01d8ed30c8a028cab7901121420ab48799149018601448df8dc4a293354c76988930ada0afc2df803b0c8a028cab790110cb2453c73f826921420ab481e8269085e4fdc2f750f39da6224c2b68d53229e00ec32282bf0b7e028cab790111cfe09a485082ad27c6224c2b6804d207a00ec05187ab10764ddc32c87af1ffe1eb441087a3085e17bc9fb80c3003643cc10d815b23a63cdc7ab90e11eaa452496653f78076028c3d5883b26ee3d747ab910f8d7a4932850c03b01460afc2df86452ade3d6a81ec0652079404676988930ada354c03390a104d2564c9fb8fe12b3216acaab863f0bd204841eb910f202148b67c881bd1c81428601d8ed301461eac41d93771aa6019c322914f21423f8474c85ab2aae18fc28f8e92a1430ab474c4ed39aa616fc15f8297214209a4ad48ed30c8a48b475f82d907e2196476a4ed3857e0ab4322922d1da556a685082691aa6019cac993f71fc256642d582d92aae18fc8088121204d564e15695989dfb536c77e50a1a29e354c85082ad0c8a398a850c5bf057e42843229593245b453c2258055245a55bc23091610c1e076c9b15593a29e395a850c297229e39546a980671fc242842d595570c7e04841eb90111f764a561f882d8a14319148a78e629aa7564c62795932142354cad4803b00a6435c3d687a3252a01caad4d5a92859564e8509593229e56a46045593807634cc22880532b26569c86b90b30f523f5c0ea80b4ab274284ac995a984d20b6aac9c2971a66453cad4959307e239520e7c451107620e441e87ab1fae1e8c8b090a9039e4812ae5c6ed07be0e4a850ced718460a6c699803b08a2428445180a2ab9305c490055c79e0e19147ba55c589921122ae1c6451cb157062198466ab7f190472f538f86564e3a8bdc2951cc545b63228ed69d5315ec2b98ea8a12f45b484b9168a01f16ac8bd933d0c72264480749738d5625caadec2951cb5)) (q (ReplayFast.packedGroup 6 0x16248b982db04320f1c0f58fef05791c8632c8f3b007634b42288721182e4804050856d0f521eb43d586211fae1e8c41d8d8d28ae4dcc61f853f18a31c347a34c17983a073e228803b039e34e423047219e760e4460b8c428cb30e4401d865904d245249f1856d0b12102c410883d0e4248040ad942d18a231dc29f93728e4300ec13493e30ada102c41387b30b12013417982150042006c01294b307222f8c96591611ace056c0af93a105c20b6c07f8d1907ce1c8497f46598f363b5c01d8ed30cb23b8490080a10ada1eaca5c862110761c3ca2b93730a7e319a770c15b02f235346124ec9890e476232cc4510076073c9668ec926e6102c69c856d014248f4a5c87ab03f61962769c3911856305e22883910076073c9b98ec9081634e4050923d0f5607ec60b4d3983a2076c961479b872234e476992010f3615b4a5c4ed382be05e469a8d0d29721c64a028587249e51c2764c81d104e3f5c0488d8c9ceb028491e87ab03f64c4270ac03b285a08fc99f4df987223bfa6e9c7190c3d363699f945920193586029933f08a2516405b4c179d1a114460b4d4da972501438c8587088652da60bd311182d1e6e01d80a10f5620ec3d78fff0ada34e431086e90e1e34d4698879b1a752d7e01d95ba8f3714e48644659a622304a0dfc267037d0e466a683910cb2385430382970f36514c9b586411d911e6e14b865900762d7c2b9840b104e1ecc3cd90c31b3d1e6e70a879b0cb20e4414b8b5f1ac23f746968ebf007615cc20588270f6620747eb829724064c840af8ec3286638226b0c03b0ae6102c41387b3103a3f5c14b82950c0e04f4ad992032642430c526815f1cf236342138dfd21be4bf473a4b5f8cb20e445af479b8f3635361c895cc908b01140459227011d1e6e32c82971e760e4432c86070caa4daa1c8c6591c2a09d4ac88047072210aca46808f00be017435c46d3868204da35cc2db05c20f1c813938087230e4476b8e1528a656621c8ced70722566469988930076028c3d487ab107616fc31190a31fae20a49b986091c2a4bd47654609a64e2bb493f8fdb04523ed443e9448872349ac70a9481072115e68e986c30d3a086a1c8c3911dad13f61e5863c899b00ec8f243919ba63854ac886590076028c32287ab10764ddc1c8945322ca04c4a678f90872300ec05187ab10761ebc7ff87a90f62203c449856f0af2428c06e81f3012613340bb95a909fa112c1c844fd81ba07cc30492f51a9a13f2304c64503e613f42288d6089fb00ec44980a30f5e3ffc3d5883b02ee56a43d487b1101e15bc2bc90a301260e46304860d0f8211bc2428845109e1e6c1c886d30f39133601d80a30f5620ec3d488291fae224c2bc86452146024c27e844b08c218243e084cd1a8513f67a292f51e6d1336266927f15da13f435c4dd39c2a564402382750cb20a5c6e98f3b1fca523416d82e12a360f1c8214dd3852e385432c86451ba6514c7644dd39bf220ec3db82971c2a196430792011ba64bd46968ebf26e6074493f4dd3852e19646e94df99c2a56440238275052e196401d87ab103e4c84050840b0812056c0af856d08fa540c10c91bb2a7e07ac7048ec3062e12f40ab83cf02a5374e3228f448e2305dc6cf42a7854e45ea32ccdf91126181c70a8dd30cb21c446fc8267297a45942b694b1292643726e9cdf9112656d4388ce150cb2514c6fc803b1f321c44924842b22923b842b6840b104e1ecc05381711da6374c3218dd49da7385438882751da53b8670a86590e2209d48b2805b29624f8c09b811501791c4601d8e151bf219647cc87110816209c3d980a702e209d4a298ee11fbe43cc6e94ee184ea016ca298045291a3b84879c64305c20fc4ae347119c2a09d432c856d0af643cc99a90dd08561c4299ac57b21e63e646fc803b266943ce7cc8e1521e6196299acd9102e2029c3d688212b5d43ce02d8045291a3a1a7ccce1504ea19646fc914f112619142b68f9927c643ca7ccd4531d311c462f7808f0682524a32ccdf91c2a01b415f9591008e099c3889107112615b42bc8219042e07ac0f68659266a3f744fa85b91432231c113906114351966ac88e1504ce37e4a4b88930ada085c01d80a30f5620ec883871126ee1964a2b8645118e3e147c68f991f2e0fc4aa354bd807655ac9f1815b2b01525e3888df92b451c46ac88e1504ce011c6fc8d33112615b47a9948d1dae37e401d80a30f5620ec9bb865928ae4dcc322852b1dca3b9c7768eef0e6a0fc43884ed39bf23b4a9fdc18722c5487e2a3846a9cbf0fc41704df99c2a181c6fc8e5f2492459490f90e721ba10ac1548115249604dc9fd82ed07da52c42b1858d0cee1a8ca518361075551b644c94e8a2930fc48b94e5f9c2a37e414a8e5f1fbe514cadf8e629fbf437402d842b04ea0b8404783ed292d397e14a8e151bf2514cae18e629bf33854303803b1cbe16fc2b9840b103a209c7eb87b3243e37e41338fdd1a66480c861815b2ad636847ef8fda9bf3397c2df91491cbe16fc303813d1c2a487c01d85730816209c3d9881d1fae0a5468d9203264229340af8e5d084e37e472b9433a1be4bf60d2927e9cbf385490f92fd1cbe3ba41338047085652349d0808f00ba04da97ed21f1c2a181c01d8e5f04ce3f749e993e30ac63f948198ed11a6e52ec9098e109cbf385414a921f1cbe) (ReplayFast.packedGroup 6 0x71a1dfc3bf21652eeea6590b28e2f2eec2e38bbc85071c5ca29917301060a0c7748a4f0b82171c526859114a145ce38b924928a651b47748ed7229227ec8ad86491b35456e0b89084a29b1a042db51498aee19249fb9200a28307f474a4efd807619242bb8efc9fc71c64ac2471784ea016c0478fe321e602f21dfc535077d1c163828716a27305640a9839705c1448629d94c8a223016c8aa46058e3619e430250f3822a04dc19c82e095eb12f40cc4af395e6171c57a50c982f205dc6a24da785e601346d350b58d52122c3408592a11f014c8ff4ff3886a274a7f2c3df071d3f7e94e81569e9b120c7c34ea780b2166a42cc8590a861ea440e915a9ceb197c7a34139861a04e212cc26504b20c5a459c1a711664ee26d3c40b081215b423e954c81db03b47744d379cea3d32111c40b0ada1882076c223290203b25afc315061a04da076c0ed1a662d7c69b91b91dc934de6e690ef1b4d2d7e699822318ee34dc5af8ed70076028c3d68821081615b43d5883b214611f49b9852b29c61c3401d80a30f5620ec9b9853f1ddd2d7ea3e8b5f1d4e3536a7f8f3a96bf51f46a68b5f1fbb3fbc31094eb0e1a3e663268eee9a6f31dc111947d1a6603b469b8da30076028c3d68821081615b43d5883b214611f49b9852b1e8b538c386853f1bc134de7a08b5f1b45310e79e82911d2130762258460844734cc1118c43272e46e462942239a660e4401d82bf1886307405190a30f5a20842058223184530766218d3318ee03b49cb8d4d297218847f78c1d0e2634da7a0cd9f05223622111c69501461eb43d187a90126088a60ecc1d0522302269bc269042e41dc69b82fe9dc309a42c4950527513a9ea5c8d4d8ada572269bc2d9057b0c3415e4c4381da36925afd4b90542310a43ac62129ee0a8427a4223ab4e014c99f832901be07d411140ed81da3ba2184cff3020d073e9c3843281db0c24a4083091a66073c07688751dae00ec05187ab1076305ca2b8f5490eb09d402293ec81db073c01d900518ee0c2413a81cf01da17ae310861b1fde0b8416d85fd286a45021dfc53f1f2503b6a3e8275008a100421480610bd617bc04688750b4e16bc85181f108fa47cca718619077e111c07643098612308a42cc5432b590efe6a694871a6d0c265af8d33039e520c01d95a72146435c3d48fd710521eb43d18ecb00764cfc194805308ae2bb49da927f1fb6043411383bf0612485c42c42bd86160af25afced71a66073c5af8c229d0f53b462f853318cd39960228621286a17a411c91749c2b188438a92869a5b491486f83cf297234b26a6d1c3020620549d191d29a6f186468dc44309ed34662b6914c982f00ec05187ad1042102c3d5883b0f5220a47eb90a30c124dca111c2230aba4b5a5afc03b2b25243e1c88c58839f3ba463b81cf121e52045af947d1a663b5c8778ee496bf0a4401d8d1b02ee4804050856d0f56188441d8b5f1d221c347f78e651cc61934a7f4b5fa8ae3a1a487c90f009a09a460b8c76921f073c1488c771a660afc0bb92010ada3fbc5af8c088e431bbc27041cf839e3b02130c45b2585073e0e78261121e3ba2150c15b211d098601d82bf04c2353469b8721112e4804050847d0ada1eb47f787a3054244e462b42a1985200ec91e81fb05423a9a390c03b02b6057c0bc8ee1009a0bcc68c882701223854602872118c134662058d190ada52e47224ee19de637e638c94b9280a53dc2fe920f0b2534de1308d369a9b37e4130cee1047e09841398c771a66308c01d8d4d267e48f43d0815b02be05e440f840b081215b423e92dd0c421c5470780d12a52458c1a894a50f353b8663b8d331846196415f8ee1240248f42b681fb1fde2d7e5af8e989dc33534769c1791dc935360ca8d4c9d93150c8904c51847217a2487c04504ea523417083e707da410a3cdd2dd25d1073e0e7879b121e31447a04e758c9a3d1a628cdf918a23dc26c6c1a7277131468778c51032a3e126a4c56d29b5314662190ef1f09310e01d8c42921f0e4401d890f1e7643bc7a18c5102b64804050856d0f56188441d93730a7e3d1c3868f3c98a343bc79e803b18a238240af88972402028423e856d0f564b7441d911109e5314625e90df248a0f3c696856d0816208441e93730a5614fc62884f49a5b43b4310490f84ea011401d8c771a5a056c0c38195112e4804050847d0ada1ea43d586211fae20a441d870f074a0e9c16c829b1fb635244878105003202342148f4e9a931144a2b9373017214fc0d38e489a5b34b476b490f921e17bc2f484290b324c9c7a74d4388823b2427b4d2d8076310c6969201014215b43d5862110761c3ca2b90d326e534b601d8c4308a209d4022815f02f2383c68c881d10423f5c41e93730a7e074405c829b252a3e2a68cc0d1081610242b6847d25ba18840ab839d020d31de1c88eea8c1342f43044c43a9724d2c2b6852b081642d49b9479b9a6e1e6c6a146598b124f8a0e7c03b0cb2310c79d8c411a8e11440e78e752401310e32c8c431dba31dc68c845100764804050856d0f521eb43d58fd70f4620eca2b94b91b1a318268cc1cf185131de2288391007631bc76981cf03e63462621c6591a6d1c86a8a90df0e324404a5146598722196479d872103e601341348c77182e114401d8c43039e34668c8931098ef09a40268d49182f)))) (q (q (q (ReplayFast.packedGroup 6 0x558c256862d024e07d42fc88910f1e19d429880cd0352142a065d0a10e22026c82a80cb1dbe350c7f28edc81973cec26580dd19a60154020809302ee225c90d92010f521eb47ea88290f4615f42b894e100e201cc236938d024e07d4427922b0f1e032c0664d438e320654a5c940529ee16042c38d42a1e7130c0de8152a143428482a40e78dd24df2005c00b01cd428665a92b51b4541560418c209fcb00cc7f25017881e04d421789b8a0130344a9447118e223fa4802c04920153fa61c88cb69fcb092c7f44fdd8de23d1a7a0c6ed1fc93bf68cd94d09dc3062c0564d4d86560942388c3911dae32dc6d28e5b08d214ac04187111dc202b4805818b001a02f40d28d4c9dc33b84004cec11ff6208c3e4857b05260022770cc3d18a61bc4aae4711a636490c8898ffb103a17cc31187109cef1a9c1814e658c8a3baa712c3ff03e2475c2114df9810e0c34a49494f929e07f44aa40e7807a05cc17280e69ba704642524d9d8c8a337a6bdd02705c11036410840c9aa7522c66e4ced889e11346764a7d82c2333a041c083111b4c7465b43bf8c3a18842fe8592837f0594712408387223bac1df90dd21ce0aa415281bf010509c694587d881070efc87382a922e6020c23483bf008a09c4a4090e70552437404f945314fa22340dc9258911b554c0e3819f061e04548f043bf877e09c41c8888c9887528c0cd488da1ba06946d68ef524e61f4470993331df50efe86e888d04e2020ca40945321ce11a486e81a505520efc6218a7d266636946a6ce0d0fa23b9253ecd4d0a9d0efe041948104e229f41df4d4d87e2397c9d1870f0b2252ac8b84a7d94fa36921dfc03b2142029c3d688212a82364a138d0e705520a9486e83bf037e09c21dfd0dd111a09c6138808329020e447758c430e3252e4a0294f70ada17f42c986a9077d1c467738eed29ae3832138cc7701061c4492590dd21ce0aa4889955308d252046fc8271022a04c48884271808a447413891e123e613ac0824711a1ba1c44446d16504ce43ca388c083290200ec388871929725014a7b856d0bfa102c2c988270d521eccad284f68e23020c234852b2902452c86e81a5111a049401d8d531a9a1c449aa4d53807629f40b880a70f5e1f6c73b8e9b07be079253ec03b1aa6209c3d98171014d223604d805b0106439c86e82a9229611a48898d9d290200ec44684bd14fa056c05387ad1042396c6a9d48b1dd129f687382a900b6026c53e82711aa6021a53ed0dd21ce0a948a1488d834a00ec04f8199038e0c3c17d8d7b014e1eb4410840908fa29f44468d9294fb522c7808d4d14fa3b126cec03b07f20b541878087038e004400a84bd2482056c27680a72afe18826a6cd89291636aa621cec117770a4472d488d9dce2234706489989ce187a356c6bd06860c0c33b86a722e10a0e82a816b03063602041cc7721ce0aa415282830106099c8f286ad1dc2405c8b246ad8106439c3568282891f00ec40f8222877f40249004083a1ce0aa4141805b010602f40de848f077e22642168275223a0b840988e650ada506490043bf891e020c02d80bd037a0efca29950717763b5c01d945301421eb44108c431dd2452432495411b35310e13a82e107da533a5ddd4eb1a9a310c7a0448f81064a3c87382a9054a0a0c2478899085a09d492d448f8106016c05e81bd077e439c15482a5050600eca29809b17761c64247827529720b84a02856d0b0e0fb42ff840b06020d8441393af07592eee6a68bbb1e81020e87382a9050600eca298fdd01062264216881b04ea447472f82e10262154c6ce8e650ada102c410883d1dae532c2304d9d832a4d2a041cdd31db6374c2a68fdd077e439c154828328a6532c802842d1dd2020c77e8e5f13fe1d148ad8a6b1b3636743928d96a00b00ec13a842913fe206c230883b0f56207c99090c3081607ec6ca4dd39fba439c141900505520a94a29842d0106374c72f8552a00b1c6413a8e5f0aa621d27eec3bf21ce0aa4152828300b6514ca758d4d18863d0444c8045085a09d48e180869887113c5dd932b18852eee0b892010ada3f721dfd1911776016c05e81bd077e0a0c2168083113240148bd923ca00b027c6bd81992402271c2e78ee897770efc01d94531dae028c3d5883b26ee3e343248f90877f439c154803b00b609d41df80bd037a2eec8bd82e107da48f48028e64a47b027ca83819b13912eee1df805b017a06f4947827521ce0aa4152925b013e35ec0cc89c8877f0a0c214827528a6206c5dd8e5f077e3b5a5ddc27521ce0aa41528bbb244f526492d4bbba8a60a0c214881b00b63b5c5dd83bf0e1a02f401d809f2146028c859847d265214ac278814b03314646873826723ca3b848b282a9054a0a0c3569017885a22ac08a93a1062d1ab613391e51dc245941529190891f1c6425b842d080211242fe85ff0b6e0d842118515093213c424786ad294a0fb41d54dd391563f8c0e3830f2952405c2db85651ba537e60ca8df8a3e752b4a1b8620a3cb459415482a5238752648525191885a22ac08a86b8a2f7016c05e81bd21ce0aa4152828328a6026c25b87192b0e14548bd842d0802108ca538448a2f71c6401d84290bd60b84a02856d0b0e0fb42ff840b06c2209c3d980a702b60eb427b830101f244728bac4a30a4145ce9479258a0e741cca474bbd822a) (ReplayFast.packedGroup 6 0x15cc2bb8caca2d705d49105165897a062427946338c6608e416b515b8f664b222fbc4c70bed037e01880de91671f4c7eb88b2984f53140de8c2700ca54940605155837a14928a4c4bf0982110c39a92e70c3618e43839284a2671c3c97347ff8a2211a22adc55b0c161b343ff511d82da4582888c2350ace16e2441c1a724fd185605287b10f5e220c7ff916b0c29439604180ec8233046420b813b248e16e403e8081046a00aa56ec33b0d3a1e0c3614ad9a7020fec1e382da95af0ce4a27436f891a0344a9a809d2042011c821836f01f204bc18b953903d6086c01586a921d50dbe24680d1204247bca8a848b08e64e2a1b4c36f06d22b7456b836715b12b761bc836d15b93abe1488eaea1430134179821c822f045408b80bc992f33346438169192d3dd68508f8b0a5a3dd2850c52f0a663db27b7cf931ede14e47c150558bfa15aa09cc315027140ee8ab948a9a6f3d1c32f8d36a02f40641e980bc9bcb405c67281711bc9405e0ba8179191940463688348a01b143c2244f738e1a4b9a050c16d01413d1622592cc88ef11dc08e80da9dfb014ca2a4edf8d3e1b0a746c9f9059227da72ac3cb078a1b9a210c0670841050e3e981429c6f11448064a2d89060b945164e0f848a27ea704c5fb25d936ae13d80869b53020caa448dd91c223741b288e49407171c2e98a029b4f01fc03d802a9b3b14ec01f932b090610dc9894d7d88964caa4d8c129136128a65148a3306e2291a65acfd92435000641d8001107132963d5881f0122465a613c4c329852bc6578837115b92fa694387130c411fae033840101364e0c21090b90b5e4fba3f1c58723b101de12580768cff3ef421146738f524c822fbc0d106aa54a22cec6ff0b39167e03394c48b3b1e343c486bd0e720c5a2cbc4a10cfe4afa22ac59709ed0b5e2b285b685333dec2988f808017020c0058c22819b161c9a94079810630aa005c00b200a01e2065c56d17d1002e01a807901ba0afc2ce8363001619240658607196e41cc6be8cd325be0a6440f87eb276e102c42488110d2a15fc33984848197032c0418d9d1afa0b5c73040cb8c92032c32c8cbd20e6383a065c455194a4b346ce400b8b3a01e422a8c270196024c0058da9019a4b2c0bc87a90f5a225c90088290f46208434a847f29a217dcab1400b81060b5c71b8363006a015422a82bf0e32123c11187a11056209c867807129a24ed43d9812b0b3e028c00587e2984f01546138659196a3b7477e8da68b3b00d403c859d1b5632dc8398d7d25be1eac05081771ca936ae3248035081e020c0268dab1d1a41cc96f87ab103e02849db817702be11f4761920b1c113a363118cbd04d2162410c81ed03d616f48994dab806a020c6ce907305ae4b7c3d580a102ee3b1a2cec03500aa115404182bf1e7636ac06582d702ee225c90d92010f521eb434a88290f4653449da90cf00e2167c2ce812b00164b5a71bc00b1d1936ae79d803500aa115415f81f31b56181c65a8177112e486c90087a90f5a1a5441487a329a24ed486792e100e136ae0418cb505ae3b7a0c8c049032132967078ca51b55383e02a92df103e369a6d5c64519cd329601a84cb2022207c96f8d9c8197032c652465984d219626d3c2f3006a102c2048da70ada11f40ad93792252486a613cc271ee536a60058e888bd709a42c485ea99a700d405187ab25bd309e1c88cd297d3166489947c5831a49d425e801102a6055c1e7917e80f338dc76b808300f21f14324884f810630a23e2c7c51fca36ac09490168f8b192474a4079810601e45f480791dae213c04187c50a7649cc9188c2717f630f68c794c48f8b1f1403c83478106309203cced71c6e1f148b68079006a015422a840f0106375c95b883b107220f440f88290f46102ca3980730ada166482a4079806a01542078129236a47fc9b187a10f3e1e8c2b68079105220f4a39864d26ee166461e8ef51de23be49d1809b1d860d1c8728e0e987b020c74e928f226654247dd47c5810636a45f7884f1b5238dc98d840f0c46020c3e28c11187a103c1728083085e28aa6d4ced72076191402a840f006a36a441d883d103e1e8c6d6840b00e615b411f85ea9b533b5c01a884f2076191402a84550c46026c23093770a563d143d0882b00e6538411f84931b5a402c16d82e1002a0a941548da9096e4a3c29084490bfe409c3a04f458a5600d440f93b7081611f42b68f451b59415611f9132a07704a404190169c6f02ac4274e35837a030a206c40d0f5938ce26181bd0a45382e38c848e9b471ba42704d7da0e6024c0208055256a4b7c3d5881f0146465c9db840b0f3e1e8c2be81f7105220f43c794e126ee043e087922a95eb15b4a71484f95ea213a6a1c70d0c412bd665b92b51b491f1618186ab0f89213e0418c228f8b205418182fb066217a433c830d0b791c4657a84f88ceb0d140ac45f9a9f6030a005c0cb200a002c82a8055015a402c00685f9031619d46d1903b1db119d67198d7d24e6166c71a8e37251e54248aa8fbb293517e60ce94c51db5002e98d8f3b0326415402a8041015a0634705800b0816208c3e483471b45002e0ad8f3b1b46025c09482e501921f140fa800a819742840659055196a0336049805501ba010422a8ed9259605e490088970f521eb42be857108fe20a441a87a310424ed4a70807100e6)) (q (ReplayFast.packedGroup 6 0x4e2e186b90026013411546b98b8615b410c81eb0d7117462e88931190605bc645493182ce41aa2e8c17d0505172e10c81eb2ad9036e17f867b01b5170e19285c28b8b24bc2e889148b870ccc17e867927e203cca1c8815295a16fc0a689312ada409c1e5897b12b625e42e185c517422c145e48bcb179a0dcc3a58f468b8b172c53645c392ae3d1c4c285c50b85261653885d116a21d2c5a9495b86660bf433c93f1102a52b42df827f12b6021438bc7170b82293a4bdc333102a52b42df897b04fe02145b8495b866609fc03d85b90802256a4bdd3f106660bf433c8815295a16fc11e89798b72100459e841912b749749bc493186664fc407780f7102a52b4498903d047608f24abc95706ea0e2c55585d115cd255e4ab8373156a174458649579746171459a45cb8b9628024a0cfdf02a124ce5838ae506ea2b1211dc235047524c618889311f9e22b420085bf086625e42e0897a926308f411c82da8e4f251c2e78994829b0ccc1e2814d275e0bf211ecb4b169e2d345e4423b84764de20a6c3c5066647b48b1814d208644020e5c4d709aa295a0a7cd4d0d0e24ca0a6c1cb20820ccc1e2835b062e0fd48f6916306b2053433b82ff01ee45bc11082590dc619f47b490ed029e48d4a239379047a13dc31e938b06660fd48c682ff04b20afca23863d0b6a1c9c4984933a0ba1aca498c13b00da24c449989570d0e256c830894092b7135c66c81771e79255e4c289a712ae256c26b862b07163d2a4a2c32b1fe91c9e1fa82590bb2211409d41cb86660f141ad8317044219dc17f83f504b21b8c364867d1ed243b48f69163029e0afc9c092352082511c11c8237054a424c9bc81cb0c3a16342df917509f61d243c1813b00da1c9c499c9891292268c34590608e4f23fc34386b320c222744a58945215a18943934931922e24a449989310d2241828f6d3af12ed185614b86f10c29458e9dc83c523da458c1ac51ed887e47b29f7c06501794ee619983c505fe4ebe33b835aa74329744ec84d113a929764ef8a5d09a629a29c5c5bf0b694df6088885186562142117cac315961344560422b86660bfc09986ab285504e61998317115a04e4117822b26f303dca35503d845e40f285dc803202118d62218529217618d41ea85470e814dae3018448a2b7456c433526382ea498a9b4c5190c714c4e241931284c306bc13053559fb2485a9a9d4d32401216625b8858a66b26447fe4795806a1e5486b532f8d7e404c34d8618a1ff4b2c0bc90fea65717ec0c684bd015e49dc30e512780b602fc044808b202e045c893532988a220744108fd7105220f493f8aed0a021182988c44b021239d297ec4d1080d40f6115802a8d131a242e686b49feb18ac3a983c10d6a22ec3964d158dba1cfa619c4b70e1a4e7c27a847d02b6225a15dc22d0575129604d8ff4840f22ac05e806309490806a04940b1a29000e10380030401091e1238e6d207a304a123c2471e5609146304247848e092c61952e983223b02971c401086545062e79140a5c3158c0f84b238d0219f42644b1b963618ac59152df8f06153a2b4c02903e21a0433e85692b894b56340867909152d362e48b4c9c9706bc0d38e4aa50f4a1c35a4b4b8ba6171c2e68b4aa58f4d0c35a45db8bb6421a950c62525414afe3118fc2a5431ca433588c39116230a94ec06d027547b61ac835b01a2131c92051df86220c2c13c51d7806a5172459c4511166515a881c53b1f6f440ca2b4609912e48043d586091f6d3f4e93f87bd18393ede41d8c1c9733130ca5793fb1f6d2db640f92e2917b057c45e87a927092d760d4815f20b24e125add1df1fa64dc256dc05523ad29fe221839a81cb29fc07080e494ff29fc0718ada8c131ea44148fd723da18221c1c483265d0dfe99f87a1103e52221bdc37b06fe0e2c1c28b9886ff0dec5b6838916b50dee1bf838306f62d7294ac2af22854a2e43d8888a50f4d0c33548198eca0dac1f2881928953ec636786f526820d2a754cea91f6142061e481caa0d3175480a494d8d1a4204937493d87ca41a4937493992720b34162893c927324e4163894c972f0d9c1c08379172d4a169bb87bd242d30366069279848a40f61278e94981b31041238c0c9b7f05e40b88dbe8faf06a43eb4ec7a6d23b1a757c2871d5d097612e903c9ca70a3c729526b8cba54ba932c2392a0107b62c281eca4b703449325011877a404292cc05d2a65491e195943c823b04749235241813a4902863d21d218d435604b90d4a49741cc96f4b958dba112243ccb95284e0302240c48110f14926068926506dd48f67eb88828213016439a863d0c720a6c2cc8108a417116c04a87c08faf2a3429a815d02521f5a8f9c5471e7d411e03092a09d8f411c76351ed8f521eb4414882123cb4c9c2e0840a916720ec45988388fc716043f14f458816218c26e41ed83da16c482a4cd39e8a334a3f4d15f00c60ab4a8487e8a3c30e44aa45195806a1e8c4109195267d47668af80bf25a9475e22592c6a387264415946d38c72264488f405f80be017404786d32269466e2128462a323117493c518f841247b27eec6eb1fb945fe16889f4a2f728743068a169cf70f543a04e679cce39ea8b9c287051e3a7a5d9d01705691d863b087530eb61d345d9516d9e3e120c6d9440d80761032655ccad1955103620680a6995b) (ReplayFast.packedGroup 6 0x4642df833304f640b403f807b010a08244918925005504660a789a701e650bc28289290666046435588c32959046628289a701e650bc0a789850b7e0ccc59e83ff02320bf433c89790b72100448b41198a0a269c079942f029e0ffc59e8985066604dc38b814f0b7e269c06d89290b860534a23833312f204621ffc5c511e9046617c80f7066624b4aba802907fe04645274717802614144d380f3285e053c199943720ee24a435388c3117603dc2df8209205a01ec0428717064a255a45dc9292ada14144d380f3285e053c3538333286e004c45d88c312660f242e1894513b9230e2df820f130a412c2af85b7134641320f5caf70d162bfa0a7c333029e1a9c46181eb1267269c079942f0a0a511c4ea868b13b9230e3bf86c2869f18ac97d41eb8026053c45d834f134e03cca1785052ada0f242e1814d13b227b40f589ce91771e041fd434f8a0a269c079942f13b907ae3aa89e083631b3c112832b2886227440190ad0ff650940d8834e829f269c079942f0a0a24a42e18013029a053c2b681eb14e222ec1fd86210e92230c565860f1d75230e46186131d8e3322461cacd0c56268430688c30cd122ee0a689290a0a269c079942f0026053c0f58a71058a24ca3aac755117524ce28289a701e650bc4e448158582271a0f5cf090ada272489686211e85053e4d380f3285e141449485c3002605340a78f0903d62054553820f12662ac455c4aa795a20b1456241eb9e12511c19989db295a083c0f58933a25a3d0c2c48ec483d72b2c5608acd157a2b2455486910e9642ec44e9442829f269c079942f0a0a0534499814d066652b410794470a0a269c079942f169a004c1fd814f0f0607aca2384f913be13447724a5f8bbe231a0a7c01307f607cca23814d0a0a269c079942f169a24a45318a71029e2c3455a8a5f1595053e3a4814f154e2ac61638aa8954f0dd41608aaa94e32b3c56a83751571298e34586911619297e1608b5281e703cc0c9929e94bb0cac5df4a038ba6510a4a2c9cb13c227b44e389db0b9a2512079c9a701e640ac94f49f3961a2a9c55a8afd26fa2bea0f5cae303d62c02079c0f30339269e1999431134d27b64ec89c50a06278245dc6b31176506a4d3c14d2ada0f241999451026d14160ad956d0792053494f94510a0a269c0b081771929269ea0b8cb0925b0be407780f726f255d421f84410946256a282d29f02b640aa0e5c15b03962972280c5050a0227cc27f89ec8a0314042818a6292530f1cab6491d817a0aca48bc33327e20bf49bc867903e11ae61e481c68ba30f1c11b956c81b70ccc07780da87d73dd47b741eb86ea2b0a009c33303d652b440a85d114be0fac009813b010a1ae457285e88d73439465e46b180d655522e5c75f14e10a0e07780f7078e04e20f5c1eb03e64a7c07780f70ba20a0c1f58013057e511c19983250b96083410786b112f200aa358c91712521ae43458931271e089c49645cb864a07ac35881f3253e03dc2e8828307d6004c15f9447066625e448e85cb078e2d4248ec269010a082497193788d73247448b8b4f125107ae94f82f901ee0fac19986b9118e177c2f286c303d6409a35cc5d1050627722e8c5d101e6066405593f08ba30534199929f01de03cca288a0312f50a0e94f8283029a491435c428382b6297c141801314f904e6199956d0272562c16d45838b063274667816f19c9160e5588ec483d707ac10c42838666174414186ab05fe52b42c1820d064a056ca2389a71efe0b6c1e3956d046e4de487584f70dfa2b624d3c3330ba20a0c35582ff134e52b251ec1631a1d269e077815b029a0ccc16d83c7134e55b22e8c33314790a0e1998ae50bd21a8440a909323a607ac81341bf8ba22e84141817f037d2e862e88c9696e303bc09b4a5fa31a40ac9f846b9866604dc0ad814d066603bc81586b914be55b25a9c225271d2d464e389d5139627745a7c2251a9a0cac345905e956305ac0c18e4494bf5144a79897a93df3704667817f1e910fae009814d066627bc35086ab14be4fc407983eb248a064c55889d2969b2b04570837515f52d2ea0e86f2956329f42f78a3d84ea04ea1b9cab1147a0dcc50e4ab187160ddc50643eb94be4fc407980f7029a0ccc55883eb160f2c1409d4ab1a70202a45584b05915a211252fc9ef05f23f1a500d3cb25b927be1998a01027514165358a5f0a0a27ba500c33305fe28040a6924512ee0bf40099447231a2c1453e89d2960b0ccc55982670bda2b9649882da95671b0ca1a878309f129f65598a7d19392ace0af81771c4d2806500814d12ee4e0419982ff05fa4634558c6b913a5053e558837515ce2b3c0a78aaa95632aa455c8ac9029f08940a74a71961a1d4c588476394e21d8c3a68b0294e32c343b48b00949f43ec31e4a0186660bf450082670275280e041813a94030ccc1f582ff108a481a4d3d18d134d004e2df88c70025269e89894f31281268e2d985fb0b8618f24c2c9850ba6171c55849859566172458448558c3a53dc42a497b87921c9a4bcc07d0275256e23d86e70d05170e1e5956c8027004c2e182da92af03bcaba9379080216e2009c0130b86280c498c3c7047255b2009c14d1476004c50d47279282070a35cc3c928a244c2009c013282a2772009c01312ee1aac53640138026170e2e18267240d08ae2b685cd0e4d))) (q (q (ReplayFast.packedGroup 6 0xec41ddc0130ef60fa407c83a107460ccc68d85450276501400983a30742230c68d82f301de03dc04086ab0666248c7bf88ad0b1d0a0e25182828763004c07780f707420e541998cd9041250644e4434d99723ad41438e5c85830f1c2e892fe8507101442a859484c70f2c3bc83fc8363541c1dd41398dbe3fc2079c08114be04e2040c0f90666004c1ca83a101e602040d8929f05e603dc13180a9050603bc10489d302c6327c2bd8c928507004c1d08263253e03dc054808101de06c41ca8333027644144bd94511932058c55281a71901098e94f80f7002606c41604209a8a240244bd9143087e0822075c11925e21b2c5b44037806e03aa0d8c08100260e840d8817913a506c60d8808100260e841ca83a306c6284414189db14da296451c8a6f0d0e1b3c131829507622b5c0af8a61069a201c408817127190ec622a940d00250a0e0408a1100260e8c529861304c711540798ef4845f1b3c0a69341023106c604081398d42004c19988c70d860fa409b813b2ada098c422408188aa03cc00983a1072a0e8c1b1833302721a8436188c70e920fc43c187790bb204dc04082f3015206c4499822f142e28745068a1f14321a3c1de8625269106c605481cb197105065ab89311709020619980f7010204ca09cc333027604e41ff845500260e841ca83a30666021404080a9028208bc2aa8137085603bc0d883e701060b6c4a08931047a141448c891b050506c619983fd07620f241e583c70361050609c814108aa03cc00983a309a645ec79644d38102134c0798c7689a7004c160c3a10152115466c413982820ffc22a8013074204e41609207010202a466c845501e6004c199813705e6397414a8ef482731154079801307420e54199813b0aaa04dc0428081263a10ac07782f3134a0f9c04182db09a6250449888f5047a1414495813889a7020c16d8931047a03b465542c180260e841d181ca845f08bc16084d316fd0b0626b84d516e9050615f83ff08aa03cc00983a1072a0e8c199813702760ff407b80ef05e602141d883c907960f1c0548151036205042d481cb0aaa0b0421588bb102a272a45dc4d70a0a173452c42c1940e0b0451245a9a2e622ea0d8ca1b13ea174c0d841d1942a27240e889e487ff1154079801307420e8c19983f1026e04ec07b82f3010a01f41ff8eb30b5202a449981cb1177339c1448ca88b53072c8bd8f8689a7134c5bc43ff80260e84199813701ee02a417980ef07d20fc422a83950ef616a445d823d122e249421f92ff1d2a40644a083fe924b004c19981370b520bcc45d823d1d2a0e8407b80a908aa0e5480483fe922f3acc49b89389177004c17b80ef01ee0e541d189312ada08d42b384470dce43ac45d45a980260bdc07780f7072a0e8c2f489312ada16a411a8567088e256c25188bb84761c5e49c8eb2888f111c9f34567888a10fc015445580260e841ca83a306661c5c07c8d1b240e230c22a8917087e12e425d84b71f7a40c494f80f701de0bdc559892507d224a404289790bd200ac2b388ba925317bc7e785e6924b0ccc38b80f9240e4a7c00983a105ee2acc1798917097a12dc35c84bb206211544a283a301e6154c21590dd124a09d4494820113c924a64d2957b14a62954660874b14a124962a9842b0bdd245e00983a301f20e8427b41b1941228745068a1b13ca287c4fa86870e9606c20a0ca75140a29b40a0861303f6381a456c01305ee03bc07b839507460ccc49190471ba6256a22ac33316e2115237bc3c92102020c1fe44558e2e004c1d083a30dee22b42a18fbd08ea1152456c33300260e8c1d0871701f2230c37b84a315ae0bcc07b8917072a49144639301240e251468d852b01e6049445689291ba6154c03083e925fe00ac31e956d046a08f474a892519e233543228cf292534c044a284cb06c615141fe83b1078e24b4494823d082e10b2496ce95125a2694499828919e124b65048a1d1436287c31586870e9a4d22456c33300260e8c1d080f911861bdc2518ad705e603dc48b88c7240e25141f380832ada08ec11e89568def1c5c07c801307420e8c37b83cb0ef622b42a1911f09ed22b600987170dee0f2c1d0920706661dec1fe88ad0b860e8c07c88c31259255e0768cbc925b0ccc8218137108a10b4200823b08451bde0098333125a1bda4a2c04316b124b617b813692530ff4188827b16791bde00983a307421c5c07c88c3240e346c29580f3072a0ccc09288bb080a1bdc18080f7248a064c559891712460f9c22484b7125201f44968a11126632b45264933aaf62692496ccbd1d2a3e54729857b142d24a6202802b0ace08f474a8cbd124b453c7288b5d1f55248e202956d208607bc0154917a07a55b41f3827a8def19f42028681008e4eec37b88c3888a13da45dcf7f12b51c5e00983a1074603e427c46f7808e01ec8f845c585e607c49bc43ff8a0a0ffa07cc33301f204da282d04f02c638f2104c0650411072e0e593a08a03120c6bf41698a0205b40b48c908a0333a40b28dea8283277451d814113e10ffe4e389db03f62722104c31104110eee644940319b1082604d92ff2031053e1f58501029e2762075c17f261647dc075414f83963e0a079c01307461882009c013066603cc18883f4829b0eec858411986ee1bda079c14f0b7e231c0a789a701e650bc06d85050026) (ReplayFast.packedGroup 6 0x55b46d383e723bd053600983a3074203e4199820901d605041dd813b88ce155208cc933196d03ae1998137041203e404086ab00260e841d1833305e603ac09d807d023204cc2aa88c30b2a10142b19378826710ac09e4119a9ee187427b8555085615842c940eb80260bcc04086ab01d6157c2ca80810666082400983a30d5603e4179811907fa0f1c075855f07960c4407780f725324b8430e88550b7a106c223411980260ccc1f3813281d7004c179811901d603e407983a1072a0e8c0a6822e84a3226c09e423b8c3a16520a6c09f0bda2cfc74a814d052a3bfa117c0f300260ccc2f68b3f026e064465e414da9ee402428281419a36501208cc11900260e8407989dc823303cc00983a1023224c44c280eb01f20e541d18363029a050455a8aab0ebe135489b88b48283004c1d183a101e603e40a6833304120464498898501d60e541b1822f15d205042e58b1128860d2444e4141878e0ff4980814112e213ec4f9422f80260e8c1d080f301f205341998209078e0ff4040839506c608bc2e182a704421d04364875f06560afc1b19443114a227c3f3886b04a21bd40f98295131a0644660422f829a172ca2183c1113e21ac26a411980260e844e580f300260e841ca83a302310536531868715f504ce583813682330d8c4e389df13ba273c82288071142491a075c0130742272410480f901e6004c1ca836306660a8c11d80eb164e2ddc5b092470d0e1d7ca0e811881d70ccc0098363072a03cc07c8209054608ec040869101d60f2c2e1930107fa088415f814102661d7c0a692470656174c452889f0fce211c4358251023207cc5b1898d01ba4e320a6cb25045e2c4a099c0eb0b86088434880f30102004c1ca836306662ca45b28b7d0d9e11b458c814d100e20243f288311172155c08c86f90ca6181c1d8898d026607cc036825287631aac179859482830f2c28b86f70e861ae42fb813281d71a440798013072a0d8c0758b6517121d341de93490c5618940a040eb8ebe03ac45a88af1142200c8569247165a2c943658455029a2c4a151c0f901e6004c1ca83a316562e1c5bc8b670656174c34582a317161d4c251889d0d690a8e00983a301f22de40798b870d16174c10483330796170c1fe8221057e4a74830423b89ae2c9c5bb8b61248e1d7c367889d100642b40a68b1507920ff422a8b7b0a2e25c416d420984120ec41dc823b09ae1dec00983e90e9203e4079839506c655b4110920700da0ffc30884d302c60a8c5998b9d248e0cac2e9906e854716a43438bc505464bcc5e08805126222fc4d08b8e8b531b3c37a8fb1116a0ef44508bc5248e2d22269c2cd058a2d245998b2f126250ec3128b4487ff2c9c5bd8b7716c2491c19585d30d961a1c1de889d114a227c85687e710d61ca412a86470de90826199813b0666004c1f48fcf07620ee411d84d701f2296c00983a123fa02048fc80ef01ee0ccc10783e907620ee411d84d7099603e407986ab072a0e8cab6913d0506082481e85050b8e260a151c3bd0c4a4bcc46290908477004c1f480f901020e8c11d898713120a8c2698b468547004c1b183a301f21d241dc823b072a2e7c3bd8bc707fe1f840798bc316f20fa419982cd0656174c09d806d04aa0884ab6423b8ef6004c3a480f3072a0e8c199823b16ce2e945d385a905462cd22d4c01307460e5411d896912ce0fa404084d3a3f203dc077903d2ad908ee3bd801307d20fc4269956d066604dc00983a3135226ac5c5833301ee03bc11d903d05822f445aa863f1726189c1668ebc89a70ee41d8877b00260fa43a48363077a1b44251889d09a61ca445f880502c64bca269c0f300260e8c315862509a629745c88931179d134e00983a3066629cc4988fcf1661128e40190ad09450ee6199801306c60e8c1ca83a101e603e43a483e90ef60f041dc8ac915962b3434386cf077a134c44e90ad0e5226843128ab912622b1a269cac91406134c55443b987720ccc009836307460e541d080f301f21d241f4877b078213545868afb1622298c1a4889d0ba22ad4269cfcf0776134a1a4c6d1077a200c85683490e522b5431289311615135636786110dea298c3438af887730ccc009836307460e541d080f301f21d243bd83c1116a22bc45b88a11006222c1dc823f09aa1744367924706922b4c49889850b511746009874901f203cc1d083a3161a297457d45a9859a491c3088b09161e189433444d59592491c56543b9915e42b4199801306c60e8c1ca83a101e603e43a483e90ef60f041dc8ab516223f3c1de86d10e52189458543b9915e200c199801306c60e8c1ca83a101e603e43a4877b07820ee445790ad0666004c1b183a3072a0e8407980f90e920fa43bd83c11f9e0eec26a8b09161e0ef4312909089ab22d4450868709a72bcc35943c1957a2ba45758ae115ce18443658a630dea22d4450924715560eec56f43b9a0222ada1a4c3b906910a8e16685d30656297444e88a50fda1f9c1518b8d12622e8c113929d04a90a8e166862b044a0f0415144a380260e8c1b183bd0da20534979941b0e5204fc27d86b9163624c43128b2087ff1b4440190ad029a4bcca0d83ff163d0eee042813a87630ec400983f107420ccc09b813b05e60eec8fe834c88ab4bcca0d83ff827e13ec35c43b186660ec409b40eb8d2203aa1d8c0130322)) (q (ReplayFast.packedGroup 6 0x197c793472b915a23c42a7425181ca011c2c4843481cb084412880e50e561df445b47cd8f9a05dc0bd817319151fd61b488a28e57185c2c48251042227ec2e9932f14a113663f0904b0c71094600a800f0c2e2314128446389064c7c8b4425181ca22b4026804b0b121ba42b68f850a5609448fd8dda84a333946468ceb0956059624184d922d1039607288ad009a012c2c4856d19ba379490041398efe0ec2072c8ad042601342c48617091a1fd499794350e1e03942318f3b2b3e2dbc5cd83791751039630b87f5027250d402688ad091a084c023804b002a00b42b6840b104e20843d9883d0e56375c30b80150096011c0268213027222b424687f5286a162401682510ada102c41387b3104220f4395816501ca056c66c916118a50596456804d091a084459c85c902c91cae39584830a762ed2395c8bf16de2e6c5da8bb91752198c29683b706f21caa3fac04d115a12341088b3f0b32118c45d87f5117123c600a800f0c2e231622486d7097e4f2a3fac047115a01340258015005a185c2b6840b104e20843d9883d0fea22fc6eb48c389824f2a45fcc8917de447428094651fda37623fac48302cb011c2b6802d0816209c3d9881d105222b4025861719b2314c324947322c24dbc7c48f5502b6059479e87f521ea4f2a45dc48d1eda373424188b99672174c5db48b7916e27ea456c015001e161430b86a3115922de2e98a50916b138c2769276915b3dfc224435d9e8e0a2c79342c793ea0b1c50441398daa084c026804b002a003c2c286170d4615b49e58139089212a426288ad06ba3dfc824871d0752056c025802d0c2e15b49008cd919b6338c29785ec915b1c3c386877503423f341b481bf240232c2451c2e107763c223fac00f001a107c23a9222827304e4224472b8eb60c6c1f2881710261fd485682e90cde1caa44dd355218521560189312909f42bc48246e7867a1b9a423cc8502ea3312422d51b004a54d23e6cdbf0f9a333206ad54304ad017604e805d01a920c62619154902b213c6ae48119e4a01e603c8d5e90130f241e380c084770b9c11d8fbe900f1d9416883e4879f1704335422f82920f3c11748058b9a07fc0e442eb82520baa335c627288a4a2c3354801896e13d23fbd21d08451fb66c0941119351f9e0858800847308e418b47e5a15e54423f0c639047218f23e6c17502f6321a3dec0390522028a3c4d1110b72101401547638bf618e2390c53d0e411c5e24391168df343ac7bf84a48def111425246e7845a0b02251c03b2761050638c940509460502368c2f3075d1b063268f268d73455c8954691891e20ea0b2c16502fe38e2222c4b9088a1f8a329c4c5279518c6190894c8c571bec38390ea840700d410145f786220c2c14045ed8c3a186c374856d1e89146e28d93aa8bd708a43188fb48ba317ec99740b588a202d43de94568b97209c048881d1fae35822e2c4ab2415170e26181528b5300d402a80730b9251ca2c7cfff107e51922c3c81d14fe13e22b1d4830bd5158612c82de8ab7142c14d87230c79155e25e80d124ed151621a93c48a4f03440c2804916d9141623a8519099112d69b881b3096a03240a1c1430f6d13e640e8821263220f42958c1c89af126421144d5897e11221dec587077a1872269c2cf13a1128e221920f249d125e2a28c3288ab1a3c2ad444780a646543dc93588837405c0e343e9806a0fa21ffc05323ad0fa68bc933e87cf4d8409b43c18bf650121dfc43527050ef638186828777271c16889d087731dc47fe43b186761b021aec3cb223d0d261e9918685830f4ca9b42a38d260df41734295874e414a141c6a111e1097e35083350601094680e901b0d361e2211dc8710fed04b6086846d01c6125c3e6812c846b1a7c81c422f873e0d72104c19726950406080810505e6067a0e8c1291375072e0649228829f1734528414d8be6117441b413b903e522a07bc15f034e2712079c067296903be45190d681030ad4060407f80a64d8a03dc519223d004e90380130666544c009807b07d2020435583a3066603ac192904300fd03ae2028441047501fe1998081131a03bc07b802b0ac63c2c075801300f64d5c03f83f107420e541d185c5046640644bd81cb069a074203fc013074247f203dc0130666544c03d407d8dce43aa03dc3330102263407780f71e1601ec07580f30d56004c1d08395074601fc1f3813b00fa17b4ab69043046a111c30e825080fb004c1ca833307460e8404086ab01e603ac03d898d1e1603dc077807f00fa0b6c0a78447029a08ea0a7c02100520b0209dc013072a0e841998081131a03bc1d186ab01e603ac03d8f0b01ee01fc09d807d05b64a0c35583a3088e053430e858e829b0f9c192892282770f9c582898c80ff13e41fe831107920f2c1e3828328a21c5c03f8191027601f4030904b167e14143b181cb1f4d04ee188829480ff0c4403f807d04bd01fe2f6855f0b2a4a649f6913480f70204355801307460ccc10791f900fe021403d822f01de03e42eb827507fa04ec2ca861d25c2111a09dc3c900260e841d180eb1e1613e42e1846b0d022afc293814e81f30efc09e40eb80260e841d1833301f2082407583bb029a04ea14ac28304bf4b84015413b89ee04ea117c31104be0ff20a6c14d010203ac8fc80ef01ee083c3558013088a10fc81e85950ac6) (q (ReplayFast.packedGroup 6 0xbd62028029002a100c17a821c89f351bc15b4377876a240c131878701d608b400e825507aa247415990fd1ed2240c131914b08820054805861d06ee09ac94a819e86ef10fc013837702ae3d0c8988611123513464a085c10b8e26521dac4691206098c075822d08ce0b2412a8441078e1dec31c82b485931014200880681d71104164863d0a26240c48388db11f61d344d088c110f62284a2288f706ea23fc2e3926f11be083c35580ea86eb17842ea42c985920f2c3ac873906ea1ddc48183b511cd0dd6164840508060f2c3ac87330d061cdc481868f11b50b2612a890304c60b243bd877904c61d2400e9019087e00a400a802711b64c8c47f86870b72144c1ba88fb09f61cc431382290b8e1acc44e889f114e21dc435886d288a16842d188f70ce2134447585e31ae249ac27c92fd0de513461318749080a100c2a0868309a2248a2dcc441080a1004118c63b046216e42bcc5dd11d50dd634382630e92469c471851311f6171c359889d10060dd446b4513880a100446242c99206098c12a84410052005400e802711ce236c1648513076a15e43bb863b11f611a499186271e3a14d479943b591b60b241da82630e921104202840111fe1a1c193869f0c7608c42dc85bf0bba175c35a93430bcd1a7e193868704c61d248d388e306d620641f288f7102e3f0445088fb0b8e1ad2289c2630a2623aa347c8e70592098c12a843f0052005400e80270f1a4c8c2bc869f11f613c4476862709a23cba289d0e3003a009c200842d085e1a3c89e80850a2e144c09148078bba16e2347c40108d21e342f2842c8d130c3c18a8280821b038c086466d86424dec9cd44a78806100409084a68cd701b421946138d261a1c4b041198232235a306c7590e92240c47d88ff11ee239c46b8687064e184c2ac86b510d215fa2eac441080a1a7430e858c86470c8c4a3895886471844307899684ab0954481832304ea175445645e78b7e098c3a48405080223dc2f3860d0b7a188c33445d58b7e098c3a482bf08be119c2f185e50bba23dc47f88fb0c1a19ac33688db11120b5445088e7064e1a22191c40106465704a7c43238802101412a908711f6099c19185c70b8223fc49c88f68647020c4818441002a235c805861d0c2203b467843058c1a23da12ac2bf11a6240c182822591fe100492385d3113a42b4112825500da22b42338323086508961318749080a10041838225044e201c46d88fb120e3f0c31190908647491c4549051114a222c2e986870656098c3a4845f08d2119c943866d0a8e188c30688f70baa22fc3bd91a711ce0c8c471430584c61d2415f83050b7e094c456845f08d2119c3c187770bb2239c483893b11f5094e2df88d3002a0074036808b0bbe176447b88fb0d1e183412981fb11ad094e96c8252860b005400e8401060a231c46f88d30052005400e840108ce10cc043901b0d3a23dc10d9140900f10142008225044e236c7e288fa8b2b1014342868f0d0e16544ca42558656095482e924686470c8c1d9836b100d24ee36583b7254124e6202893880fb0f2c03e492d8d3a253a26ac40309a90c7e18f908c8e97117c3a541138076102a06dc11301b50dd61ba9044923f0124a8b425d855e097209cc69b0271146e23a851a85730f2c15c42638dd2098a256c43709591ab618586ac8213115c084475f861e56e23a5c60723c11b0e0ba8d9c8d6f110c89745db82f6543a2bcc4050802176a1b8c90304c73bbc3af875906761d2c202840104c624b41fc831107960f144a690eb23a625944b585bd0d0a1a741b8897f2136247a131c75906761d2c220836311d61adc84d85d90bbe474c36185790c321a1448f826318ee22dc65381f983f2250c49f81ff1275247e4a5899f13322594306831d047707f411d4377923e246c1bb8950923f0e2c1ba891e8eb3255c473474b8eb2240c3a58eee80fb110421f83c500f91d667778029002a256c3ac91d312ba409456e894912f925763a68eee9293426c2ec821b0e46110431c8eef0e9a265c4b18949133a07f43128e988eb31d343ac898e92b7255c777874d12e9255e4ab89028d6f1adc971471b8d360c6a1cec6a70db60e7438d49578eca3bba4a7c4050b1a16542f094b28af300a400a833b0af1253622084fd878e13f24a3c60d12a922e63528106845708ac45c4305a9ce53e212bc2cd11ad094e12b830504a507e64a781f903f625724a2d0830c3525064cd85cd13250c6e36a90ea85470c6c151474b8e9623fa49cc69d0b2524ce34e86189263177c475492d888210fc19d8e5507f124ae3ad89068ebf23fc3af8902925306bc9084925a10e23ea491c6a911d9245e93381e2920b42fc90c81d5231123d67eb8829217923c62e385c9128d231611885bc917f23ec312890691773dec9398f809173250c2e98994916f005480546098076182490d40d586560352456c401085e23aa3cccfd921ad1ade00a801d28010dfe04d84c126d50cb6125837e821b043419687990d6d1fd618790a686fb2bc41b2837d15d11cae04e84bd24451b66246847a8423084490a465382064c5407f42518b123372109c0352929084606c93ca81cb03941288617115a1b643878213009a0844025800f270e1f340d187f50ca640da072c58901ca011c21942518db21e0412846d98e56094623482508ca71b6432948a38cc6) (ReplayFast.packedGroup 6 0x1a4c15193450de9008e89d8f3a803b0a7c01d91e6802b1b3c1d9834a80270054777807d0026239c00e876b0e3623fa00ec0151dde01f449588e6802b0054009840508061d243be8773022200740118327004e1a9c014810d120e0edc07883e50d061b6c099410d8b3210142df88f109a2083c2c940f1902642b440b88a102220edc0118327003a1d2435a866f0c4a1ca2013c01500261dcc4838111044a237c08883b700460c9c00e87490b8e043449e4023802a004c3be88fe803b0054009877d11fe008c00e88fb004e03c4088801500261dcc48388df11a60edc969810d86f2235a078c02702221d242eb88df11ee235c1bc8804805308940884027802a004c3b981110d4e101420186830db6055c36487490802009c44e90ad120e0d3c39492bf11b5009e00986a7080a100c34186fd02220c9c3a486b50d164084476401d802a004c3b9801c8047005400987730b7e007601188fa802b01f44738029002a0074013932301e2004c08c876d021903c6777801301e21bf438490ea81e30054805807d0026101420180f1057e239c0ee869b04563bbc3b88469120e0edc341862b0dfe1b2436d88e30462237c19a82fd05c209a413394f883bb00a40138015003a4c8c03e88e7057e004c47f876d1dde077446f86a706361e2a0eec07d11ce23fc3b68013273622a482881d710de233c471822f03ba232a118c36510de3cec7a188130c8a507a0abc3b7076625aa078c0f102ae08ae08c88f282af004c20284031dde1bfc0788013080a100c0ab86db0d05055e0888157044b0b3c46b41579e1204ce46b836711c503c6009869b01e223fc4798eef00fa1db447340f181e204cc00986a711bd04ce009870b03461a6c47f80dd00261d24351868500fa4e6c3368321113e1fcc174813312aa0de44b7413383fe235a088c07d11cd03c60788029004e005400e9323022204647778013080a100c37f411980fa239c009875d0636241a088c07d11ce004c385876f1ddd03c6009843f004e49dc89888ca80fb004c03e88ed0d4a03c44658111002a02a4202840302321a0c382902082331014201811907f5044600a80f1015201f40098405080604441f888ed11961a9408cc683087e009c36d86fd02ae44c2088c01302221a9418d8118822301f447640f1802601f420188ed0d4a13bc2454023880a100401185b480fb004c2028029002a100c00e802700fa3bbc09986d501e24c8c3b48683021b1a6c47f40f1802604cc07888cf260623bc08883cb00fa3ff427d86d5021a08fc20284030d061a8c34d822b10a223fa099c07d02333bbc00989070ea650d447f407d821a004c0148015003a009c3ba87810efe241c99188ff0ba60cac345807d1fea1d5446d88e3078e0e6203ec07d0265043600984050052005400e802711a6043415c8513120e23ec45f81190e921e043bf932311fe1a2c2e386b3113a21dc856822511ee1a8c47585e30c561632112c51311f6004c15c8907003a17ac97c88db060e0b541e382bb0e5a01f405e411980263bbc3a988ff20fe1794475410d91a6110408680230af218e2086c94d021a0cdc009877507f90436220840508020b5411840ebaa8a3c92042cda91a4501f627d84ff094e23ba009c07d01d6231c0098257010a240c12988ac80fb095c11d401380261d64233825701d60954220861d00fa1e1c52f83231e4901f6009875908d2095c04287770449004e22080eb002618741ca8027087e0e840ab88b704ae0954481810d119633240af8e1e802703ac197808504aa101420083f506260c4403e894d00261aac35085bd0bd20462075c0eb04af021412b88d281d703ac11dc085044b234c1128902843700ec92941f98d1a19b208cc085002a007404392e308ce53e2075c08501d6046434e8015003a022c04385df20350466075811908ce177c9714119926253e2075c11906c603aa099c503119d03ae0428029002a086c220861904aa402c19180ea8233021412a84410c3a52cc4968119064611a40fc8e7102661e0c1b8402388820054011801d004e10043f087890c7104ce46982d111cd04660428015003a1004456808b085a177c48185d911a6237c47b830511f60c74349823a821b184446b40eb81d6235a042c255010a110430e88b7023103ae7a18e67269a4d9a042c90304c61d24202840103e602141ba820f11fe235c46f8387039216fc2e38924810b110430c808504aa5522042c0eb045a119c16483b50802021421985bf0bc6179408681f30c1904362338401010a10cc2f288ff01d608b412a808504f20c64481846704c6100421985e50882178c30c8595076a1e1c1ea85bf229611a42a3845f0e921ad4452888b021a40843a38623060a199a086c0eb045a095404282790662240c2338263080210cc2f285e3076a1e1c1ea840508061abc341872f056902161da8401080611a448182630a8e127c075822d08ce0b248a5845f0e920954036842b010a0bd413d830b06320cfc19887870c260ddc09994ab216a181c3a3862311fe04349638666821b171c4c5895f13020434488437781d608b412a846708560bd413d833f0592240c220861909a20c147ca42f588ce021421583b501d608b4164890304c6452c23482550882101400a801d004e13e44c886390e5e24743bb83770156187417a820f20660ebca5181010335)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa622580cb0a7635f4a47883b1072207c7eb882905d202c402c9285116602d47ed8057264e2bb40d281ad0452144c2da8ffb17ea00a49678c6a85d3032ca47883b103e54b41748ffb1856523c225845f085e140a174d48f107a1e8c41c88291076207c29d82bf05d2188c6048055006a2b6ca3980730f4e102a174c45f095e002c73140cbaa5a0afc0658059250a3a441748c1d092a15ec3228ffb0bae31942c38c5e8baf4a5c0ea807e892b016494282e9183a14fc020844b18c612543cf881d23fe51d4204840b024e07542be927f24561ee44168aec81973a442eb8d5908960ab48af805100c6032c60e8f871ff6207441484130b3218fca66873723b24332065c83b103e3fec0658c628baf117c2eb86451ded175e7d4800b1acd16d65f38c15259e2fe2289c03515b64edc42d939c895f34a43228d2685d320ec253881f1ff6318a073c0e71dca0ba4041931d291e20e425785fb07363202257d48f107220a47eb883b103e020c98e844b194616e40208571081232042578ce085d3039c77282e9196d12be04a8059250a3f6c02b932715da224431784af0ff90ba61748fef0ada175c7f7856d023e117c217844b1afa523c2dc85030a250ba62f0844b256e117c6be85b51aba3e5c1748c568bc3112c22f948f085e308c281c83d0f46015401a91d50a05175e74a85b9a91e0104a4245b5801640146fa451397b22f9c45993f517f1140e41d8839103e20a42058d19082513fe0948dd689f30edc2a041fd80824cfca3a81fd03f6077c0ed8392892b3f5c41488f51fb6015c9938aed04521252253c03500aa112c41d8839107a207c41487a3276e102c984947523fe15f48d2430588be002c77b429d85364d4213bc17b0e41039e2ca84a704ee0c14a4788430fba21043f7883b103e203429d8d7d0bf6188c6618ca719120104022840b081215f42b8847d08fe0a74640809b00b6039c1b184f90b6a326227cc85f0a76181c22581630962025c26e86cd0f3a22bc33286f481cf15b46538cc3199605ec1ee93d5050a0694060829b05a6039c3104305a91e20e4414853b0bf6117c2178a4b0a9a155439a86390b3251cc5e942778a7635f422f82772266064498e8555091a364c2178bb522da144c5f74277a91e20ec40f8d7d0c46117c13b8e95085a010420584091e46376c14e84f909fe357213bc30504ee523c41d881f10be20e429d8d7d0bf616e4020840b081215b423e86190736140a2dcc39b1a450c16a47883b103e217c2fd85d7095214ec76085b902f60c122ebc0990bab17ec1ca45b9806a010460844a78b2a129c66c45b581a2061c015953f261e3fe49289143018112d62d29054894f3e1404c85fb094e06449738fef0e2a1c0c2b685810a82532c60e883b103e102c020803f1b29129e2fd8f1f1d22129c13b8d5900b24a147c183230cca3e2a13bc31b04ed129e78f8f3d07ba0a1422f842f096a314c7f5824501961e9460e87ef2996129c16945959d6616363288eec819720f43d18055006a4754065457987ba436225ac45f0aaa0fec8698c1d175620f41ee87a3096915067f883948a27523c3df8fea8a071ba404c8503074213446828cfb02f65182281c50309ba12a41ca450382f628f227fc043224d13e674a81910c46136c29d948f107620f442f881f0f46102c2048feb0ada0a746208be102f611c425484dd0dd24b0226dc27d048e27ea268c91f22160ccca1b429da91e20e44148fd700b24a1405a8fdb264e0a745764097812e4aa2087c10f0f1d12d67848feb187d12b66098d95025251d2253c29b21e1017638192e68027004c02e437f80260dfa252c0132391127e00994688917004c8c243e780260f9a238c01309491126009920c888b004c80644418026382221fc0130fc5101600992388807004c9f94401802651321f2c013277d0ede00986d6876b004c97643b380264bfa1d7c01324810e860098fec8733004c7e4439580261122015c01300550e2638c8376870b11f42958af486ef123c41d8c1d0a5621d21bac589275246ec1b8d2dd24ed0d7e00984a5088a4b721a7c5770522086a1a5d131227d0d2626f8406866b21cc8db43318e1a3c9a195c5871ff50a769ce829d10fa3ed2193c48309b50c8e2fd810886431bbc29c8fb6863b004c9ec927b00b6010c86d80bf013202ac70481c7061e045c1318daa8637004c86d84a5029647f213bc01321ce49ec02190db017e02648fe819d244e09dc926856906910c66372835e862712ac29684dc860f11e49e54263802617ec25280991c12098c22285a50c3246c499a8762860b102c26e82fd8ada46a217ac82b194a20ba06fc033107620e441e881f0f46102c204807303ea037a0b3c16709690ba604a844b107620e441e881f1fae20a43d18fdb28e612b431787c085ab1704a3942c9a1c2443caa340cb806a01b422f883b1072207c414840b019651ca15dc4b725a10ae6a45915724110a8e20588f51039098e00985fb01361bdc8e242578cf6132212ac70d10e9094e3548470847712c444a423190661c64a8e422f87120e1450e422b8026447c5ca8742844b2cf48258b3e83bb057c70c4161a4f23cc4127824b1cdd055e0bc89288267112c60e92af082503562e980d4823308b431d41119e9a3772086cc5901e304a46ee407d9afe05846de4029980e318c4598be2804f) (ReplayFast.packedGroup 6 0x1e604f840f00f1098616a86491b0900a6055840f09b604ec802809f0052098416a8d771fca3612130c40f013e00a426d813b200a098416a8d8284c3103c04f802909b604ec2569005013211047b98d79006204a4130865f1c9d136e98e8bfb027704ec18ec0ab0577103c04f8655005104ee26d84ad0d3e04ec18e80c902ba16a4036881111060cd43dc882d27d62bb432f8f031df63c1424982ba8b531a7c09d831d05aa30aa18ec685027716a409d931d0d3e117c18e86a10d4a002c16a8c2c8d4b0b5498e831d17b51a8698e84ad0132047c2208fef0ada0b54a938bde8b5304ec34f84ad200a117c2d486a10d4a002c6d746a58c923422350d31d0132047c2208fef17ae34142b683848b531a7c98e84ad200a220c3dc87a3105a4fac32f86a10b522fda350cf731b6104ee22f813b2a910c7601f831c827702ac09d431d91061edc3dc881f105a479209dc4db0d4212b434f900501321a9426d84ad0d3e026401f813b063a192475e431d81320c742208d1d1a7e18be2bb94da8277220c317813b0f6d1a966c580410c9215dc6dc94db0d491a8634f80ab0d411a962208db68d43136c80286a10d4a0b5461c46a5a00a136c35084ad01320b54605803f0c9215dc61d94db088230d2350cbeb0572362a34fc40f013e02ac03c468f89b63aca2dac0350659136e055840f013e198c01444ad8156027c207832b200a1a3c25684db0b6a192416a931d200a16d432a86a10d3d0b5602a91ff02521e7c9b1882905a91a86631811f18c91a7e6928bdd0aee557a2dacd030c9219546f4811f1bcd136e04f840f06561924347809f081e0cac2df90050b6a198c32f8f2f1e4e44cc0ce91fd09b512b6347809f081e0cac80284ad1b02380c01f832d263a300a256d00511061edc3dc881f0f46522c98e84ac8d27198c736468f813e103c195900508964adc6be883b254e207ca45931d17cd1a2e6b2808318c1161e2fd858723451a168028dac8ce349e470e433580b20cd2337d31d17e119b632e8c2a8c5f016494286491cde1104739462b8cc630a2313c66518f1184e3328c2e8c23161c9948c348c1b0a241428f428c07092c5b945eb8cc63c922f3c5fb0735175e3248fa91d3e522c99485871f4116e63318f1e8b6b198c32a8f2c89b7103c22f84310156136a2d2c5a524f9168626083948a270f5c94c41099de2042477c44f781063562253c4c10c060e521c2c03529b50cae03c80ab196d0b2604b84b124d10a8e0948c8883fb026c2208da8835b026c2204079996e00a601481fd00f206b402c92851dcd06b603c81ad0656396a0d6c09908823baa03cc079035a181c22f95b5085a04f452641ad88be19740d687e91a6506b62d08d3c80f3188c26584a7059201e40d688150996188c03c81ad08be55240c982a2835b01cc29a8f8c80f3010422f851300f216840d6818d097a356c9bb883b103e102423e92db09ee154c3868d5e80f301041c28078835b010422f85a1038a356c29a937729b620ec2b6881f1abe17ec0d691b10aa6140c1fd82011639168613195488ae317ec8d845138c46132c03985351ab6098c7c742c9894e026422085131f2a026422082c900f1144e04c84412a590b2604c84410c46132c22f80731abe14fcaa48f9d017e476416444a79d2a3a5c1318d22870b0264220811f263a3fbc6a48bde8547010404c84410546010c5ac831d1ad635046838d4726ee0a141ee82e502e620ec3e9880d103e2a341c984091a2e1ba423e951e85472fcc5f08c6908e24ddc25e883b180a1f4c54641fdab3207f477542239bb6498471e41fd8052088c0fe83850b720a8c2b6931d1a8631721c2c0291d32010402c9285070a1c347c8939f254a11f40c684091c8248f440e4385870a14fc7cf41fd8446016494284cb0ae2144c25382a3183a15b447a862129721e7c40586e903fa3b02289c4cb0a2602146a1856d0bad15c674c83850a7e175c7cf856d1a850a8e02082a2870b016494280411fa6307409981ab107620e440f8fd7105210242058fdb15da15c4114c2291fa221f42d042239dd616d4111931d08be0e14257870d070a18842b6819300aa117c9b181291bbe002c680438598461c340c983848bc319447594385806617843d087a3103e20f49db840b070a30722f0c0551fd647fc6d945038af23c9c1ef8f088447088c17444af98b6002c5ed42e9a63a308a111c4cb0326088c25785028447132c27d84a7183a14fc17482228b734c7460845b588be348c74c8651001639aa290c0990769144e74d853f010912be22f84af0016144c29f85351add144e0208adb025233e2281c4cb095e140c29f86511e4d140e60e883d0f463fac36044af80e6125629f85351f5d01ce019805508962b6c0998c1d025220ec41c883d094e207c41487a329b64edc98480730afa2132174c4cb0896117c25384610a7e3c1c0058d3a84473c9c3288f06835b1c645ac802d0445039e29f85351d49021602a844b006a30740998adb107620e4094881f10524edc20584110d2a48ba014c0e7196e3bac7728029010a06b472d4085810a15ec2dc408588be02120d6c0590a7616e4020948f1fa604cc942883b107206ac40f8fd7105210247ed8aed10fe5112014c029035a3a54a47883b103e3fec77f41ad80523e12065c0d124b60eba05ac525294a148202bc12904c1)) (q (ReplayFast.packedGroup 6 0x2c304815b01621684014838906ee1c3409d80ed0c920c8c622817d02d62fdc2ab8c0086470ae405880ed007600a47f785870ada197c2dc8c6c8277168415c83770e1a0e240058029064604ec60b835d0cca193461d413b8052198c09d43238b420ae41bb870d0712002c01480730646305c1ae8665277a30da191c02900f1002e005952d0052243c15c400b8b4200a415c845f064610b425780ed001630b2257c42d00521924616442d85720ddc389870d0e0200a403985fb1fde464c2c286f917ca197c5f043238b4200a421684af064630ea257c2b906ee1c3401486510c4d10b62d0802918360ae41bb870d005201cc331866518e6473c5f2410f857201cc0f9921b2556043a1bac3751e4e197c79543758cc619947d34029857200a41c88eb30cba00a217ac17902e2375a014ceeb06ea0bd4014437586ea00a432884f686eb0c8c0144331a3c60e52191c2b906ee1944326833085eb0ae432490e483fb16249d1410982f205c46f3402983fa3bac15c869f02b600a408482f502ee057c15c838906ee155c71442f5821201cca3e8267008e0ae422f840f07120ddc38994e70036085482d93cc844b05dc33741098d3e00a40ad807304ce0ae408482250cb20dd472342258d3e00a4084815b057219a415c90e500e6117c207822482130ae40bc81711bd100a603982b9005217ec084947d280a12bc0bb8a7d0cbe0bd2084c07302b6099c15c845f081e05e40bb8171085a0c8c084865906ea4462084c059081e01cc2fd82b908be43949428109044b211413393e305e60892191c40f08be01cc15c817902e210b402c90e5250a378c32f83231bd510b60ad808304ce01b48648d030cb24f8c17988450d1608962c593d1085a1b14112469f80e6020c15c869f0d4251f430482b91ae20ddc32f870d1ae91a8634f82b90c12020c15c90731ad11a7e7f7856d24020ae2347c65f1e451a163328f4682ff41e40bf95b68cdf05c46e1466982f205dc7a545eb976640620feceeb0b4207f42df82b900e616241c483770e1a17ac60b835d1fde199475e45eb85720ddc389870100e617ac75e909d0df234f22f5c2b906ee1c342f586651f3d17ae15c83770e261c343808073213a1be415d44f789ee0ae22d0c2b920e63b92273c28b1d8507f62d081fd09ce3bfc2d081fd0bd6139e15c838906ee1c343348c1706ba199475c41fd8b4254b415c838906ee1c3433481fd1a823cd47848f27013611c42fd83fb093e139c281817715dd07f615c83770e1a07f43328fb283fb0ae41bb870d071200a422f84af14fa486c33287ab1ae620ec0fe93771f5919a615c83770e1a228a2dcd329022516862d082b920e63e122d0c2b920e616e2244c489249d0c960108325042915f623893c30ae112be2fd8347813a12f41ca432b951a3252194c5ff0b4101ce15c8e5b00e6112c01c92ac83ef0d1c6ac4109a6223cfa039c03900e60ca432f81f70656522c41387b3014612bc084811f1a6904262fd9329021112be14882f486571924225948b104e20843d9883d0f7a11842958ef70b7e0e2412a8d3683ef01cc19486632916209c3d987bd1e120e240fb432998ee54b217ac5fb1ee650147a341f780e607dc225803900524ab41a641f7807247a20a1c14324fd021625d839480e70ae419582bf0896117c1c880ed00e619bc02a810f24364d6c990800b2496021440f853f03b64cc4089866926ba22243cf884910523f2c9da410f88961ea43d688290f4620849da914528ea4cc408982270652156434a92d680e70cac076803b0126112c22f9073001612bc02a8cd305ea492c03992b508221eac40f85352662044c8cb857d03ee043c3cf44af8656117c076800b20e60e4487284af0f7a30a46128c2b06be0e2462244af8656117c076800b20e60e4487287ad0f56208441d8113183a4ddc2b6853f095e317c6318c6529be319a257c00b095e31bc638857118e512be05882bf10220d7c257466f8656439461145d79ae619346b8432b86563aca27bd0731e3d0cd6064833486570ae4014832b09ee41cc1a645a99d464e8c73c44f7865613dc22590b30a763a4227bc44b050e432c859432b8ca213dc74a832b06ee1c6438686651d5a0d741af8c171a5513de328828711261994a96856d089642cc29582551fde3e7a26dcda30c310cae32e8e96811b08fc16893e901190ae665b8029815a0ae40c68028860b063425e8fe309ea02bc93b42bb8cca358a15cc0ab05760cac2d484f70b521a7c2df84db06560aec22f840f057210c42eb811f0609175e2df813d0aee293215cc2b917b916a619585b90d3d136e748832b88960cac337869e8657175c15d9005013e112c207832b256e20ec40f85a90106136a2ebc44b0d3e175c337d53d256d175e802844b256e20ec40f91af05a916a68d78cf689b735f49538be6895b198c759431d8cc634f216ac6631b150aee0149005013e103c195831d0576175c2d4931d095a136c32482d518c916a604f840f06560c7415d85d700b200a48028449263a4a146f182d518bd0aee22592b71076207c324948b08964adc41d881f00b24a140149005235e0aea26dcde91fca19ba256c059250a192474e84491d410aee6cd8d990892365a130d0051b1104ee3248c3a80f3198c60d402981560aec05580290d1e136c09d900500f2384c130811f1a19) (ReplayFast.packedGroup 6 0x16fc18e4039848206b40008221052200e40e68441078201e675788d480730f0401c872b1d5e028c3d4807904910a461108291048109265f08c05272a3102110c24100024f940d6872b044217ec1248c370aee48040b594051e110926143813b112508865fe86631809073661a866318d106b60d6869f035a09042fd83e90b7e43141af85ab0ec626441f280170ff2108c0e68447053600cc2dc85fb0c4611bc47c88cd11c2088411685a311a2220412282490fce42dc63e44478b561d8c2fd899107ca005c01090c5053600cc2238cbb089a320402993591fae207441c840b08c215b4299857119c50fa60d6849307d23372249c1ad04824f943098cc71ee6199467a43e9849615dc1f48c7a835b09040d6835f0b7e00cc2fd80ed0a3d06b624982410b7206b4019844d07821a9429a9094835b124c12085b9035a147425a41ad87821a9486b87ad104252247b381ad01d9184e7b988a289270904249861287cb17ec1ca83e5019a15c2309c0330bf6147ea028eaf21ae1eb441086b2896b0004019851f096a0cb48f58d3e8a3f110421a88e88a3b026c22084b523d63ada25acf31050e1e542b685710cca3eb2249d3e50521111e86285ab05561d8c3af84230e763eec1538499210617a425a90d085230f0414880ec8483090472d431da93e03b2120c2411dc90aee15684711fc2147494c4241848200046114241848232dc15d8447063a114496644478576092c2df8cb700721aac00085fb088e4cfc3cf8fd71c6e0a6c31d85b32939111e1208d3285770aec37b8cb6857732dc12086ab0926147c86285ab05361d8c15d8e37088e1e6228fcd5d00a6473479142bb9ab61cd415d8d3c8a0f12648414493848203b465b42418d56000412085070dfa12ac29684930002315a283c241089a4b3465b4493889a019c2d5876308461c8c249850708c1090635580010482147c9f28c5518ae16ac3b187350c2630c228fc6ab196e09049f28ee700ce22ac37f85ab0ec6147c21146ff9156069403394c51d723844122866c8dfb4f9403c466d82da12b625890d484831aac9f284ac83eb15444ff40df8366037a0eec00117a506de14d86fd1ead06d60298156836706cc29692ba81bf00cc02980950a5a519495d883b107a037c0da81b7103e1e8c9db840b267e11fc124824103ea1e42000ced703ba000433686ff25ea198c74a46ff8b72077473f466d810639aa0eed31d000219b43558cb725ea020c04d81dd00721bfc8fa41dd807207742bb8f2283bb4804a6d81dd02be110470d441b883602f237ed4dd1eb919b600080830b7219b40208ecb25ea1bf4382834d26b61eb441091991f091c1602092c90dff1eb441091991dd11bf6661866319b91bde01c844d255900060008ed68c5f198c68e862f1a7d142e45994572a7a37ea000d31d00010d3e285829b0e464a62073d1331145000635586f70002039c1e092f50e56357437e8d0b069e343a37ec15f24023dcc2bb865f1a55039e64080018d561bdc97a8cb700023ba424b83c10522197c74d4001996e1aac37b872b25ea17ec0e280e71c960004466938709521bf40af88bd112a27140ca8dec8dfb4bd471e4001a5ea1cac725845114fa00048728f7326ee3eb43328f3081cf17eca02845105221bf40d3815f00023dcc07393728dfb11446fe8e0502ee06bc0009376852300ec7b982908def1aac97a86f70dfa34d401d92c90f5a348c6ae8821233118be020862e8dfb320437bc6ab25ea3b9487786f6869f05dc1a746f9808a12ba37bd4571076207c6a98ca68deb011492e84ae8de72c5c1678b1c811b023416946db8a7e14d47b546d78a7a069c91946cd861a0fd2364c5b91e191b1672b8ebf050a3ac2352ce570d4a32ca2c3c587099211d43584327a2d2218c1934291852247a2360ce1d1e6205b49cc930685230a4473a46b58a36108a359c13b08151aae2dc8eca8d53197c74246a585223afa350c5b91e9d1a7e2dc8cb2834306840df88c88d1717ec8a483948cdf188496e92b08cdb12f423846699eee015c6e7465d816203b2328c4bf0ca1196629b950c8ca3129c8418fee8c8b129c2a0462787c614f40f34611801a457a304c5f720f516e60058ed68b4352ac2c24587899215a423c802a8b0b2c8c264867b0b25155e06980d1099113de5918394895f0274068802a890b1dcc7fe446fa38618ea12bc3b704ae1c72225cd05236a2f7a216ccf7236a2f621c4d1af10463ffc3e4881d1faa120c01f9273120a355c2248d1286ef30347844323886227ea087c10f18410ae666c8483191103862bb80e082671cd42a38524821f49e478d824b1cd1038601a9293081501ce188904b132100a68da8dd080170ae43a5800b0572492c0058029057e043c15c8c7700160ae440f81130ada4cc434a87ab26b600bc02a85a10996024c03981f308964b7430d958d0be214ac3fe8adb026611bc0708fcb10961212014c0290016117c1c483232a92002c15c83890f564d6c2d083770e1a0d74332864d1d790e2692582b88647117caa482b9103e05f6089813b8ada3fba014c029057216841c48c7680530ae42d083892a59002e01482b9027631dc005817d0ca2191461c417d98ea197461d400b8572002c09d8c77005205f460b83231872183c3088112864700a4336417d857204ec63b80290caa198c61c413b8572))) (q (q (ReplayFast.packedGroup 6 0x91c3748449001a02a40ad81651a4a36549308e0281cf010408f816f01ce3a52124c7150c3d05be2dc804102de395a110c6e506b505be0b780df007105be0b78041000230220b7c0390132488c0b785ab00f21d8c0f78fef25ce088445841ef849207bc0b042498132488c033824906fd06162418d8882df000401c804102de3a543498001007201040b78e950132488c2548185053a14b43318256853b198c73742579e120a746c54185830a00e4000804102de3a549fa862f0cc6142a0c2c039000201040b7818504ad0a760c0885484af3a543e582d4830b00e40008099244606141f2416f8132488c254811f015a3fbc973815b0ada168437493f502ca0e1474e4165a20610b2020c039000216e4020819122660594224816f04ae31245f68c4d17fe14e4918425782de00e40208165036644cc2dc825711463b4212bc16f007201040b281b30bf602642248191000216e408f8fef09b210c422282571b8e38b49308d4e84af14ec52542478bf602641ca92e70e2a13e42d89369269d05be0b2803902de06ce2fd80990ca20e520b7c0390bf602640b28395094e010400092e70e2a15042d886390a3210d420e4165807201048998191000216e40d98e8702de31246258bed09563fbc973856d0dd205920d9c041226616e4019816f03663d7c7b2844d0a663fbc2b6935e848304a4029916a83bb3d9c71887d71b9506ce0b78039008216e40c88fef0ada0e140d9416f807201ac02040798bf616ac369406b8132488c89985fb1fde4b9c36987150b5616c42c94041808201e401c806b01bf17ec04c8395094e05ba035c06b008216e406f8ecc836f354495e8e2e81bf16e406f41b38f96372206fcd2f01be3b3a035c5b90082000460f85b900823b340d982450b7200e4020811f0d8a01ac75f8471097e026425384a9000217ec0ee90830c321ba412284fb02f60f7429d84dd10ca1fbc1698665036d077613e8322836716e4020811f1e1901ae2dc80410002307c2dc80411d9a17ec2dc8039008211c408f86c500d63ac412281b3095214ec0bd8245040615b430c86e909ba3ffc41f93771d9d06ce25480991e723cfc71082030a5a51942b69231107618646dd885f0dd2012426e815b036501ae2dc80410002311c020803908e2131426385b9023e1b1425485fb006601ac84186190dd20774120824507ba091c7af93770cca21047b287ef0e0e0b4c14e91c6848f0f740bd853b09ba219443387ef0fba0b4c88490f884833c3c788817b048107763748f390a761b0c9d68dbb08fa1342035c0410b72047c362800104fa10c47078f130aee0772020c3650072091c0358041000211240b08308848f0004020803904ae091c0b0806b061318ac61841618132488c2fd8160848f095c0208039048e07be04c9223098a131c2fd85ab0da6420c0f78618848f000412342919ed2508c1ad41ef8e0e07bc8e3425784ae00e404c922300ce0dfc00084352706146c45542578072000412382498132488c26284c721064b72123d4cb0a9a10d45254185830a0a420b7c68b069101ae020824906ca01ac01c8099244612a400085fb048e058413e843502de4cbc5a088a306ea3c0429c8753167611145a142478bf6026491184bf094e537439a86390fc216c41598683078e1c1c499878682df49e4123824b0ce20ddc793816f06423502035c3650492010401c8099244617ec0b085fb06ca092402080390132488c00085a10c320edc264847500d6003411bc435083d06ce1db82570992155c3838473061101ae04c92230bf601ac0b0d0c50b560dfc11b846e80d7026491185fb04fa168430c83b70b0e01ac237841913f649e4123824b0ce205840d98d4087cb02640248067017e22ac20d856909150d9601c809924460924033837f0bf60d9404c922300ce0dfc2d092dc86ff16ac3b184230dbe14121b2c37f063a0d2630d906729ed0c7601c8099244600042fd87350ec616c432287070c321a743c2850d077d0a460338291098a131c2618557009247bc2b3925d0cfd09262fd8249063a0aec01c80992446092402091c70abe026491184c30bf61314237831509421ac215dc5fb04920aec18ec6a30c390aee01c80010132488c26384c50492420c148c545238d092601c809925ba488a0f7c5b10ad607bc23741dd8066080ca6d8160808300e400081dd015a02642fd922329ee0edc30d86a30e3a1a2c0ad84a90c3615b4020824929b6317a124c53b0bd9077601c80ad02b6077401c42418b1e0c4a0eec0990bf6488ca7b83b70c361a8c38e868b03ba16142d588b10ec608862f1877505c107762fd861b0ada00cc205881d1fae026491194f7076e1a8c38e868b023e12a426291c72106157c31d829b03ba38dc69a41dd8066102c4118fff0dd20d24189847d090613446f6832d1a09073615682bb1fc24a641eb8ffc835b471c911416b941628341b28a0e807300e476b41138dde176c1ef81a50cea0e3a01cc5b9007239fc01c8ca70482044c2d587630bf626441f2801708463dcc7f792e70e02141c7fe41138072000460880390482044c3098e9482274f941e0872b0bf64b9c7f787130ada164c08992010abe207431d8fd7053638dc685816b1a3d01e62dc8001188d00e600085b9035a311c01c81ad03b900e612085fb007216ac3b1899107ca0734a028078839b) (ReplayFast.packedGroup 6 0x273c4e8836b13bd045679d8f09035a0eea013c029000201342fd8fef03da009c073821500360454ad840e78bee0cdc08c402780023fbc014804d004e041c9e586fb076e1b5407394210575041e0698107086a11cc47484a4804f00a401381c305230dec19189d106f22732013c02900023fbc01185fb03e6181c3a4830906d2009a011c58b03da471c0114027804e3cec78481ad8cc6160a0aac09d0359004e1358047002654e414881cb02a9098e131876b0eb629da191ca0f2b422872190c9d113be0e044e441a1813a0682148c2910dc20d5c3f08316863b45b44ea416b853a05aa0a7c14f149905fe4f7817f191a060467243138396548a184cf6928460d6215dc3f711aa422415d42f987ae08aa16ac03b21310aee1ae8cb683eb15440fa8a410596285214ec29d06da4dd214eca2706f228ca131ca450ea6292212bc1cb2b3a0d5c14841c383863cea128c7e1056618f2123c78d0e5e46ca109cf2b198e1b046a041ef926e18f208cc68902320a020eec4af005644c44644027939a273c4ef89d106fa1b3c01341cb87ae0f4c31e41199f9e04620e1c6851e1105be66b8f7b23f63752014c0291dad059619c8086822b4084129823681cf039483383b701bf008410a406b893608da014c06b27ca00040f685fb2262067c08a80290b16037c0b2804704ce05bc8ee8215215e25cc82d80e70c8905be2fd80210c890596035819f22623fca06fc029022a01ac9f280de81cf242448981d31241037e0e2856d033e44c4000816f138a037c79f81af01cd00a608a93e5007201ac00092dd02ca00a40e1826504b212743af85290c6e1cd41fc82dc83870004a828620805300043108039215e070c83a8315042e00a4133843482cb07140cf9131299615341008aa2822b01ac00093e500720d640cf91311fde072c0ee8165000200e40e5804d215e1c9c90e83150ebe045408d80290202083c2029339125e24542e980ed04a107760e281648397013400c8025019e096410a82f1062e0a9c8ac41659192072c0b282f105c20ce499d41cb809a45bc0dbc317243a4f1c20f9259086901ae224806a82c3059417040f582c203d4043410f821e28a2011c0d1009a008c1089021020d06ce9008cef19d2084c5ea416584ca48741cc40e79a8a33ec8fd8c7e80d7000403581a301ce05bc310816520ea09948dd416f8b16083c82d82e082cb0dc431040e780d6068c3e68ec101bf272401c89cd070e0db44ef90ed139d01ae760809d27ca17ec00081ed009a03448b780df00d6018413394cb0082039c17c82f1004610148e3831702b603f4310866f0dd2069409091d10d061b5431e829b02ca1134230883b1072217c7eb8313268e07da0b2ccdb1f0643bc6ad40e78002099c02080610df2027402680d122de039c0b0404185560102073c00104ce07b42fd82170b16471c070815b013a12942b680d101cd05869c893cf2149039ea65847d20420a44ace81a5021e039c0f3410f87b22e5c9b240e78fb2207c20340e181a20134924810680d7000404e804d01a245bc0358ec081bf000404e804d01a245bc760806d00d700e403582f1243a10143378435005101ae21a806a80f328bc50a838706da29a48768a3680d72844515838706da294c8768a3480834a641e582d880730aac94c83cb05b900a601482ab0a2500a6a52921d083d008e068809d05f20bc48e3925b24ee4874202862080030104350803901ce00e404c9223004600048998078800300e401180010132488c014837f00ce0582014c0992446130c0f740018072026491180230b561d8c36f85fb00023fbc97383490eea22c4abe82e0804700040208c4f004600a4020803922663a3c0c88d911d12026491184a902ea14f442a4029808200a401c80410046064476d80390132488c00084a7097e03cc2d886830e2a53da014c0331a620cb476e4023808239640008023005201040878d3100a6038476e402381be0104014806b0002043c13e819d1db6008c18e850307f62ab206fc04100520004087827d01be0c7428183fb086a2cda06fc06b07ca00e2035c041057600a4000810f00d600cc698933f0f42207c76c8033235e0cb46e8406ba7ea00e2014c0410072047c0148e891a42037c0c8913300d636447478449025237fc29e81ca81bf00e402080291d12026497383b71fde488c06f8e8b0b0a4fd49398d90805300e408f804102ca06440b78033065a00a47bc41658072026497383b71fde488c06f85850072037c020811f1fde4b9c35185fb0132488c8e393f50b6218ec0b7805305364fd40b2845b016e1ee43d18053006619a47fb802882df01046aa838919fd05960198d57065a3df2020c00102ca16e46238041007206cc0b285b90bf65014131809908824cac7b981930db606dc0b781af257506ce2dc81651cae01041e080010b7200e402081650366077433181650d9107762dc81651da106ce04c8441023e4cac7b981930db6307c01981dd049606dc55d816f99fa1f5c688416580720104073c099244611042fd92e71ee644942d886d2808300e400085b9008205bc0c880e71d02303c6c7803102ca3a547f781b30ada52547414165a2661aa2073c03902de44cc04c922301ce01e60d9807881cf05bc899804100023a54073865f1831039e0738041007205bc0008099244612a40c892e700d6)) (q (ReplayFast.packedGroup 6 0x3e00b800f00263dcc0138012802f003c009801700720104386802280bb1f3c83a88dd1e8d01060098f730bf61864000858b0072003c35f90711e4e3c043318ee28073000400981ed0bf644949c38021897612e49e58618802f0f04009400f802e0184000804700261cac0f685fb0782020c1338fef25ce003c7b982d9038a162c38091250aa61a0c00f802100720a9c8ee812f022900e60238021042a0ccc48040278bf650141fd400f8bf60f047f784fd1ee6162c1fc8265001d008e28188e4802f005c7f7400f83da0cbc7bf9223001e037a00bc0010b16004c0f685fb086a23a47bf938680273fbc00b8001008e004c899802320261554073826704d600e41fe83cb0792009c2924039800244cc2c581ed0bf600e2011c001002e004c89985fb00460104133826b09fa0ff2020c0230bf613f40008013002e011c899802300c201040b283fc808300040099133002e011c1f5858b00460ec42a881ed02aa01b40f985fb057e4c7404183ed00ba4b9c0e2902f074a1f840db848d03622abc0f58b0315fe1d4c06a40238002004c8998551002e01840238041041e082c01180690232007c8ae9323119a075c47240698e060d4c1d540238002099c10591330aa217ec1f580230e0652840f7811880470004899907d0416096c1078267075641240728757013625b401189528083000400991330aa2005c2fd901307d6035c02081cb062601a40f6858b02aa3c9c10086f281af00040f6858b02aa036c03085fb25ce1c0ca5093cb0fc218f418b80d706c24c741708251126e11c4202847307524f3c0cd40db808e0c2c176834301b604c43818361075202ac0cd40e78bf6009c192938681cb488c372811881b708541d5802106c21b94911406b859e3c9a034c0690cc219947b840698d1e3c5200bcfef002e000421a88e9004e488a01cc64501ce2394a1f88fc804f12fc461402385660b0c793401b911e408c10b4017802e0004009913303da01747f792e70ada162c07283a5074604e42a881550d06463408381b1004627743b489d8802f004c899854b002e009c00080130bf6006c034861f0e0600e42fd80010c3e44cc9c3800f00420264850821d02d20e9c4644069802e00040099133004e006c2fd856d00d24b9c38180e509921b4c23c84730b66402c79380f505e6041481681f522420a62034c001002644cc2b680171e4e009c2fd938708e2008404c80f511ca23549e986090585009e000801303da17ec04e9223098a131c8e393cb0491006e00b8001002644cc2fd801b0c3e1c54381816f004e488c01cc4c908ea10d420f92f700d23d4c17685f7218d009e0078021092208642fb8ffc8037005c0008013226617ec013870300364f2c91184750da60efc00080e50bf6402c01c8caf06165284128403984c63ff431b85f70246084c09680da804f10d45298a4b0ece28fa00dd4210f9d005e00991330a9600040f68fef0b16055497386e9002644cc0e68017013246340c8922302b612a40d68027003600e47248deb1f461f5c633403989ba3ffc41f937328ca112a00bc00103da17ec7f7858b02aa4b9c009805d226605fc00b815b007218f4155836100d60ea4179816880d700040d08fee80733ff4824908b0081005e0008fef0ada004c02e93cb226606b401180d3000200e4170816104b2005c03541ad82fe00047f78013034301749e587cf244611e40b0c001007205820bfc0011fde162c00991330d7d05be44790ab042d05a60b48ca12822361a096c12d0a5e14e478c402980520b1a096cf290a663c5a091ce8d059a0b1a07ac02302d21fb465091fb1b0d036e53385d313fd00a616682c513ed004e00080ab0025009e890801b91763752009c0010036018401485fb01b63fbc000858b0036011c009901b00c216440434013804e000400d80471fde00a43e681a30026048c135820b01ea0f9a091c48d07760c72009c1a30f9a0184000804700da16e4043820f091a03d41cc801308ee27444e689ad13aa275c548812c8027082c2c581ed0bf6471c009411980c2011c0158307244503d6246809d037e24644908927059e45b2013c01b004e000401480610bf6036e27e804707ea43a4a6040278036018400080471fde162c013820f041a12bc043897701b60772013c00100363fbc01393d10b1607b42fd819f00c2011c37c80d10416095c07a402780023fbc2c5802903da17ec0aa830922620da40138f08822b126c0914023836605ba00dc0230035039e47282cf11a9008e00081ed1fde162c0aa819e803717ec0008fef0b1600a401181a1022a416c073811901ca12941db82152796006c23a8236823300040118fef0b16045482d85fb0052039c08c817f045e28c41c58a0a82ff27344e4838713bd046679d8f0902fe272416689c6822b00a401180011fde162c0f6811905fe083c185811502aa43b40d6411580463fbc08c8001041e0a0c01481150f9a0c8208ad4f70002070c08a87870e5e084208cc029004606840008fef0b1607b408c8291094a055418c429185223cec784802702ff198c0bf4119800200a40118fef0b1607b41b48f0902aa06fc013c4d31391008e0148001004e008c17885fb09fa0fd2011c0011fde009c10780290046046446c81ada2620d2c08a89cf06ce274208ccfef0002009c1078029004617ec184811506e6) (ReplayFast.packedGroup 6 0x3eb20a7c7ab103e486c20581770ada52e47a340e788be039c22f8553029e20ecac68443019a186a0a7d3771f25035e03f844f08be00040da40af80f2117c0738ce308be000467680350e1a081c230883b1072210c40f87dd0812102c23e856d236217c468d815b115606940f18129191234b4107407f8e1a0954295869108c101e665b845f0002125c7cc8eec80973fa4775401b9a6601e400d807700a6012c0c992851bb2014c9428035025249849c9807f0a5614fc2b682091a8602bc727404b80f2006c03b8053250a064c06b804b24ea053c9308e3a829f014c12840d780a64a1401a80d70252423c93093930f4214ac40f840908fa4b6c72682491c09035e02992851bde09246cb40af897a063493a801102a649dc0d284f50a564aea03ccd3300ee006c03c819301ae063405785c3034a4aec295830481af38349308da480f3006c73280770326114425b803500f2035c0789393240a4b0c29587a1034a207c204847d09e613c40cb90630a7e4db206bc077032604d4228803508be195406b804b27f249d41118269029e15b4205807f103a04a47eb925f1afd053e10b82830bd217bc2d5842e81af064c22880350492364c10c9261272601fc7008d390c1e063453d4079806a01e4204847d1bbe04a493093932ad2390203cc451103a209c4108fd7012220f485495792409006e03b845f003632dc63b80ed000201e406b821d26ee20ec3d5921b091e05dc38c8d4a81af117c00086491ad901e601a80530b96102c2b68d43250a117c00086490cbe3eba00dc07708be32dc63b80ed0002125c2df820b01da31dc24b845f000200d42e58649006a102c2b685b50b7e117c21a8e990036053a03bc22f04b6073412d800b044208bc06b80770d86402c0248da080ef035c03b8eeb2016012403c844f089a095a03cc0ad02b6402c02488ab25de0a9403390170132117c0ee818b037201e4a6341dd80ce405c455845f038e048420f84230a9a532c246906914ae091c28040d780ee002c06b8f5f201614d49bb80ad001a0124421815b1b8e1f74094891681af02ac97782a500ce405c455807708be035c1b18f87015a062c0e381ef0242107c21180e70a9a532c2ee9069142a29944ff81fb0b51035e97782a500ce405c45580770132117c0e581b922863bd4056807982960e5403c82d701e501e622f946707e60cbc1f5855100f2077203bc077043e08dc06b81ca846f1b0c00581911b41087e97782a500ce4a4422f807704da06441f68237043e03cc80a93050d0238543e58df6846f019c948807708be09b41f6819125de0a9410f80f3202a4c143408e150c9208da10fc067202e4a3ca334077a51e002c03b8f63201602b40068049202e4a44a62819d0c920fb4a338f6080ef02ac0339291202e4a3c136819107da087c7508de928ce04a47d2903b00ed087e033929107da405c9479467043d09b603394c50395096e005822f2b324f9432a87e91da1095e3618df081af002c44281bd1156035a117c22f1a6508de3618df2845f3b94110822f046d09469428dd8845f08bc02994cb26e64aec41d883d0a4e0802117c22f08a200d496781a50f6a42a409287b72536247a124c4510af63fec03f881d10423f5c41e958e848f118441d885f059108de3618da4845f22cc70640fd81fa1232110c45f044232dc0008c7684433fa465b8ee5044214ec0bc92cb259a48043d784370ada3ffca4884dc84433b947cd844f2599087e3248ef2843b192407642198252364a10ac1291b49084e6c992611c010846033809b087e1264ab39382841f336ca6c8c98841b0c54a9d420b8bae192432f8d74840f14d466d41f58a364c9421141ef9156019c04d81ee83871b8c0e141ef88360c5409084230b6e0b5c27b40db86b61b8c06d41eb80ce4bbc45582a5037238920e6d3e50016117c0e641dd88be039c7a341d580023baa0e6c0011eb1072e80580ad009206720e1c6e50729038617994bb030e03841b792d5238e0d4438a83ac82c7032401f84b102c60c9c8b4917d03aa40fa070c2f301c1046e179884527f6496c9e8811b062d06fe378857b250206fc412843b2a3106fe26f9280836f10a49ed80610de9000e2ba8002836b11347c841b38906288a0d6cfd9232106861468ec7197d063e2418da4830715cc10d417faa9200042ca8ed682df04a46d94169831e12f486f925b28fe54520b2c78d07961e120b0c45b005e06d20aac00b1d9505360948da08283002c6684139a4ae081a096c633084504ae25581790a624cb208cc02f274d0456ab28c4e820f117492f4101835e518c3dd865881eb345439f86df0729039e76b864d01cb000477640138dde004a06fc5fd0b790086221802081b708841ac809d072901ae3b2806a81af1b0c6e240278d1a009a00dd0130035035625f923a80d31a6418f405d8b020ef2020c03f120900e60268100804f04ac1754023832a050200bc0950299004e0c1919e801f19e433e871c800316e47658001001e004c2d587630daa17ec4c8858903da005c3af8735043e17a48e9869b244a135c34140178bf616ac4c887630b1243140f68ffd090a0ee43ba9255048e09b410f849b0fed004e00785fb0002162430c400f8026003c220800125ce1c34a1087190e5640dc3808713003e026c25b81ed0d06126491d84e9090e148c857884f00b9)))) (q (q (q (ReplayFast.packedGroup 6 0x601f807b02ce050c02b84491afe00d400085fb282608c40d382071bc2460c6eb853d086e467c37492e680f7059c0a18057007e01b42fd807b1911059e01f8053237e050c01f805700da17ec0b381d100f7026425384d50bf600044a2807a82cf11242fd852124c2326202bc0571b4903b622a946080af00fc0a1805702ce08a45ad91b901da014c2fd8f1f1c7202741ca91cd03f63a42076c5fb016246e40768e392396027474881fb0729059e01f805700a6050c2fd83472822486c3d48fd71faa02c41009217087238ea02bc03f02ce015c8da8f8282cf050c2fd8347280a3b0411b8cdb02ce326205cc39b008320740be403f9b4a050c00085fb007e112405c9411040e0102109c52b2461010622490c30f521eb43d78fd50f8e3ffc1098c5300823002109c21323720004a3b8f548427430c2f387a8840f027ca0288970332081a05cc143007e112405c81d1263a314c60081a70fa107462248cd90462326436b8ce28173050c039d113000100fe0a1803f00e602e40008257013e17ec86181710f521ebc7ff81d11f063d5c24191fb262e15b429584da83a320d47eb80010bf6084c13493171ea902e62fd8c5518a606bc2988175095602e40e8425784da095c66d426da1823b2a12bccd919a2109c12b40c99eae22f47154073984601cc0a1403f828600fc0648059113608a68dc8f82819301640648c5504da314a064c059263a336c15c926319b100fe02c8457007e17ec058834704020324a089210819302c42fd8347040249fc3db87d30452026411e8395180212a406442298656336a109cfd70a5617ec0d792a301720a6c2549299072a0274836890c83a3120c40e885d22d20bf427041439dd636940a182131dd2401c4138091211d06ae63b8f1e8287084c0a18483099607420a1c1430426032c88985bf09f6188ca418f5508ae00d4094908f25861e843cf81ab103e3f5c414840b08123f6c57693b50ade08a20e8c06d091a04d40e8415d87fe3ba20a1cda504263b9c02bc03500ad0326064815d034e050a109cc2304263692134c45b035e14c4255855b2545084e1348ecb111a0a0c775817124060a2c77490c30f5e3ffc0b8821308563b942419271243e3bba145c05911363b9a141c2690d5509d61ee86f1071d053e2bd814e84db120c93142699846096ea3b80ca84af14248bb4251aab60c641ca42478b56109420e8639267a46b203dc0990bf60e54055846708d2402c2198fef25ce003412384230c7226443b9807a846f08dc05642498bf6144428b8395126a4a62039c0010bf652048a5947725ce01cc7f742478d46157c2c942378bf6026411b8394847b17ec04c839523fa08de27281728463438c000407389b201cc7fe422f884a403a112c4d90e860734188904a844712f404e8395091208c2070c0e124b902e622d8fd7106a0d3c05c421d8a9e05ca052c1790149067e0cf913113a1040e10e81028443278c16889ea8343068450742138a86566a081c09d097a062406890df248a496c1d7835528fe1c5c10981032a3a15241ce421d8a86027410e421f822226ea10ec4a7042712f404e871722c908462a19316841f031401c40a5a0b20292105c27f0479058e213806102c508262658179108d02360bc83dd05164ff43d887af0fde1f6c046420788fa3b220fdc4c5098e28020f7d0831c29078e8f98f4683bb025c3db92b880bf51dc215805e83430afc0d041cd88861b4a0dfc30d29e906d626293a482e711a4000411388ce0002053c17b0225017602e861a8083120c020409588ba02542f9843d250101f614b80a6801732dc0d681b50016401403e41018c8e3baa03ec0cb263604d4a418ec1222608040e289af02e62fbc03e8dd90202452c6f04173825205cc6008c47066a31520dac00b2902032a0c6c3c70d9900b615b8363034e279c3f28a20801702ac699931d032611740059113035a402c016818d04023ba43018c2280174c740c98135086a002c4dc41ada63640143e2418d8426304208ac5431001017e802804304ea017ca46400b801604520c0c00b079d05fe005866681973b5c005c45f02fe002c04180cb1a65058e9f086f88197032c2f081630c9219720a0c1f10055032e065814082c72234005414182823baa08dc187023505561498483030206fa0a7c48302c50506acc800b02aa4bd4aab40f38f020b82073c05b017a070480c90fd1bf20ad2072c4c30729035e319839480ff1cd4878863f0886105c8c5400b9846002c03f952a81ab4e140d381ac80ff01fc61140cb88be039203fc07f001502be7c491b91bbd01fe22f80010b1901e6027802a80ef12f40c480ca8097409ca33401ba4da106a005ceb308be01dc00d804b032601e4005842f026a05344dc4079a636026c22f93e500ce4bbc455901724860a9403f80ad00f2071c0908fb9270641a46a19389015e18cc44c8394815f17741704079a016004405692ef0a4201e41088be90c4213bc06a407fa7ca399477640798c6603ca025c01b00ee00d422f804b000201e400580af103601fc36d846110761eac40f8409081611f42b6814124364e148618177297236ec4198e2080ff117c000881b001601fc66840af80f2117c00080af01ae039c0a78495036a117c00084611076123c3d5871924364e141128177080638a20a7c64d006a053c41d93770c92) (ReplayFast.packedGroup 6 0x6ec2b04001800234ca029c019001a03fa018c1bd1731005e01880168017002c78f800103ed00b60df91430372153c1328d7a803b019c80b88ab037e10949c181210095002e629864b019652047c2400180020074058800b00ad00060008ee4802f04a4074400180023bb4030931d00a6005c01684cb00c2014c8028ddd02221f0c62c402d89960184029813f005a032c80281a708ba188c04e80990162072c98e80ad00ba17c4234852b00be041c04b87b680bf48cc5f7405da81e186c30e83a505ba0b8415e822d04fe01742f184d50a9e11aa016ceb300be0f74029829f027e188c058802c80bf018402984b1034e46443db87d32302029a029c07b1d66027403084cb200a4c7409a848d00be014c6c98c11025206144dd405f8996123409a8d7f180204a428089ba80a7017c03090050996123498e809d1dc23b040468053145a2fba029c061200a0854029809d00c24014770808d015a056c98e8135013248844da89b303fe0e1c17289bd1382376430b80e4811b4f5c17d832f05c1017e03d809d00c2132c04a80af1d2e3c948028ee11bba023476082e500be043409a89ad136a03f410f405f813a3a5c3118061019651dc02f8f591d4e3e52057c623013a018406580af1cd63b8476086f10172017cadf40b9813a032c03090051b26132c60881350482086474989c121c61c7a057c0611dc23b04030900502aa369204ac09d00c2032c7008e3f200a140404a84ab1c76190c8718e4280f70a7c15f8061099638349fa807b1b49029e9748da48143130436e8394813b02ac030408d82f605d46de407d8086308a038c62d2769018600e8cb6802f12c42f9845d03ba005c00287d51b190076065809d1b4a02347068071003a01f4030802f00a6015c22e84c301a205e496592110f621ebc0d2880f0fb63ffc5cc93fb295e151c760834501b63bbc9bf80a70dde09dc1ef8bbb08fa0e340269114811b01c409f8061005e015c04680a080e33b9400e8c23003a01f42a180710f6e12dcac64071815e015c04e8da5044601c2059c3b70c0902be0578eeb00ae117414f828f01de0afc02b801d0c8e30c2046c7a91fae01c60838e0c80c300746114059a0ae189a00ec05701965204030805900e23f6c14d801d1dd20b6c2cd82671cb501c63dc882d22ce3ba2030c25b1d9500760658eb300023bb405980d500c2396c143864b003a383476581b71dd1018606a829f0166011405c800100e2018421393dd1c1a058c37c822323360384772852b011a3b02038c0d51c1a3b2c038801d02f2476c77284bd0235007e00f80d9238e0cc205cc05702023aca03ec07d184502deade8eea80fb3b9c03e80571dca00bc029845d02ad01f6773809d1b4a015c03e845d053e03bc14382bf01aa38348ed80b102d2396a03ec1af00f902ce04e8da480fb015c22e918302ee3b04311807d0f6e382c057cc771d65027604e93971845027612d809d01663c34059809d00b2226c75b80cb10b202ba059c0af21861ea4414800101963b2c02c889b0cba459c42c8f90815f02bc04e90c30f5220a4059805922ce46e432e8f1e816746e47aa40af80020374057409d80ae430c3d48fd71ea23b2a03ed0a91dfa11747c8407b81ba123400080b1056e06cc7724071996a3d4202bc0011dd9010632b8ee880070b94149824b000500fe09483e321fd008e04e9223098a131c06885fb009a07b49e591c70c321a9c45c400182860004011803f0892506409d9200807f050c03d8023007601f40ea80571f0e4b243d687a3290600fa011c001028601f40ea80570a8612dc8cd80232b1a1e840b9803f807631647ca8c77267e093c792402383aa084402b400180fa050c03d8023016e00ec02b8001016200fc0298041040250648c1921b08b61ea43d68e3b1f063f5c7ea87a301660a6c8628f8d23963a4c03881250171010602b85fb00fa075404e9223048e01047c691cb03f63a4a020d4631fae010201fcc55007e314a05bcc591f1e05847c34023828601ec03e81d500ae00040588103038a080405b85fb0192008c3d48fd702ba044c0b980f7119a13940e7415d9c76518c60040c9884a562411740b79f1e22f471f407b80fa01ec0ea407d8196032403e90e30cb63bba03ec143007603249d887a90196015c00080b1290601f477380b7084e040c2848ee481933acc1c88142816f383445e8ee680fb0574611407ba8ee015e02b81431d9600ec9098e0c80af015c2248eeb1d96050c06580570162000408184c301a200ec064807b051e128c0be87b1034a203ca5785c3068a056c77282751d8101ee00084c30076032402c845708923b040bb829700fa48443d887a9034a203c7eb8829295e02dc1a2807b03561bc41c781d70c2a060499340c980b2115c9fd81a51da6484202bc167028602c402b8201019249fc3db87ab03a2506490d41d18162080493f87b70f560004011d385243638fc0bb80231c45015e0b3814301960004058810303a200ec02b805908ae3e3c0ab8f868207027408184bd0ba9059e05881670402050c064927f0f6e1eac9c28e0c83a33d5c01f8f5482fb49fc26687b682cf000406586070162040c0a18ee502ce00fc7ab416788ae0164773803b02ad050e0009005196d02e604f8179112e11f41078d8c80f705dc7a040578bf602e201fc673106a3f5c2e285f104d1)) (q (ReplayFast.packedGroup 6 0x4041802d11565702016c0010372012c000834702ce007c0df80830b2e00b2025c167017500b600083472b820b5ca77401f800200ac0df8083023e11a4233801f02ce046c0dc8077005a012c2a78347297251e42fe82d704a65704a85842280ef00042638132805b0004041811b08d2059c016854f00ee00ac00f81bf023e0d1c16b84bd035a06e40d284670a56308cae0950b084642e41d788b502b601e412c862105c20f642b69201006a15b4151827103c901e6000809b010607ac03c402d8002046c015801f08ce047c0df80830866542c01681030a36108c834861a805b000423380830056007c219950b229603f408d81b902ce047c0df84430bfa0b5c21190b90942409c1d7867b005a164c0699005001e0c0c170901f0002020c09a8c2302d605d410a80fa82eb376c9398f8c82d713fc7c280fb81f617042e68a9c81f72a2454783791529034e000809b08ce542c0df81a301a603ec0b58ec0805b000408d8167005a11a208dc001115600ac00f80d98106570205dc54f08d1012e000811f0106046c12c8e5e8057000415481bb0181007e00094830ac602ec05e81b902ce11a40df8083062e3eec0ba804b01360d1c11185fd0bfe037c02781f10056036400f90830d7505d600080bb017a06e40df83171f76526c0b384692486012a05dc00100c606fc18b8fbb08d202ec0b3804b8096153a05dc0010136526c07e801902ce520c09c8469037e0d1c25e92c501be056427580bb036a0b7c21f90f682c708d43c6414f9d5256d42bb8eaa823b438c08e8ee50156058c0a78eee82c737740ba8e3e829f058c72d814f1b4906064db89f9048a08620bed153000105d6109846882c71bac6bf8e010a7a05d42bd8462823b003c1b1810d833a02b2073cc3d0001038600084c3020606f4719852901c2151c1e885f881732a0c54c81d7152501ae00080cb02fa058c1589333017211240b384c3037a040c070811d21e605640bd80e701b64fec09a810d1366270403589b6821b308c0b7810d0cb6400a0bec001037a03020bdc39f2381059e06581670002044c0b4416782ce05a6a62800082cf000426181bd0032018c0ac80c91f7644e407e41638b3e000204dc09b0001058624f861882bb109c6114157a9ae46720aac76120e208aa0a8c52b08d5050ea4180ca828300bc964817926a504ee80b83b3203104ce2ff8102823706fc387940f07e2397ca8485ff04fe0cfc8b84113aa16119a083c54904a9040e04d839481bf17ec06f41018892309a07ec0db03760f3406040b38166127a07bc0ad09da043a079c469037e026c03388ab0a2a144421182d7039d03be01a94e1082a451488684090816089c24040d38d02034c0a040e7878a0e5c06d40e5a43644a489540e18136110c31a80a10a51035618a80630bd503260e094f08173130c0de813280231d040e0801081634ff48009460815f44a499040a780da04d204cc5c90ba62ec2021c5c71dd1006e1ea822a801f003c2ff8099076e1872007c0cb001e000498d92432296006c041811f015a11a423381bf2016444c276800d0c4202f420d9069271204847dc82e10bc6570200dc001001e4c6c9218193014e010c02d823d01ce006a053c00f00024c6c8898f3f1e12452c7a39243015602641fd80af2906119c234809d0036029c032808123be06a411080bb024502762fd8471017e073424f809c815f003c000914b26360fec8898f091e8e02ac04c827d06ee02bc2fd847102e60734746849f0c6e4cbc3b040af800202ac007931b2296444c92180ae8037006c80c40af86ee09f478483fb015e140c59b40afaa16006c74640a79e12193c714400f801e3b0204bd2eb0e8e00461ea80c0801f0004065800f0bfa17ec2218191015a402c0c58011001a406405e80970836048423392650846029c36c81ee814f4c742194097801e0004065900b001a02f480c85fd0bf6025ca41930508461454234409781960004805800d001e02f4008931d0322110c23484670a2a1234219847b03dd003e0658099001e135404b8ec0813b4cdc30c40818bd6018c0e38080812f11a430e870f0a9d003e04c8395001e027479e400f813200041ca8097013a4c7425480ab015e520c234852b01623c2484186190dd2003c3a490e30efa078c26493f5014e116405c81bb029602a400690190bd643f462840b9817a03049f7801900a2549415a815123be056c2f4859927fe20ac2098f36801f00042349483263a02ac2a7871d001e144434d80c127de3f0c15a91df0bd102c623484670c3618742f180f320cd02be04c8001072a025c98e80af0162402c23381bf2b82003430d90690d6a22aa058c001013a3afc03381f5115502be20795c0814f370c62280951cf9027600080ad2016062c00684c90ffe02f204bc09900020e5408f8173012e02b4805818b001a132412480bc812f00040898173023e02641ca8097099213ec8718249088a078c1fd80bd0c72542c2ec8262812f000408f80ab07420c6c9fa8f3f026a025c30c908304fa0ddc6cf89b124e630fa04bc1351cee0e8405f811302e6047c04b84330a9e1c1c3b995610d05025ea4188ab04fa153c8a1877d0f020d0a04ac1750906468443087a30f8e00f601e824502524a2400b407b8d72401a030d15b29c9017e0c6820480bb026c1da4057855a457c06091d900c6) (ReplayFast.packedGroup 6 0x1ee03d80088137034404d4011802203d207ec0fd03c506ae8958008802b0dac00a4159a2460022044c05b0111022e02d808a810f016c0434157a902308a096c33701e50486078945f054502860df81dd02e20482033c4692906055c09d80670a2a04b409d87ff0355004605080108283143c28b8159018103b696587af1ffe1ea4049814101da446a08ec69500aa114c9da84110f821564259954e81cf039c08e40cd8886033423481b70c3107de0d681ec83eb18042d241f193ba18c44e641ef83720cec07d40cf8a924acc38687108137006406781ce8103026c17c400190f20002001c003010200020e1c09b038503f607e800080230044000401b8136006a02fc00300bd07b600185eb000107aea5f80008227044c000405d80ba00020f4c09b06510276000809b013900c601880008203000c08080008143026c0504139827200020f1c09b04a10776001820883af38d400041d5800608120b7c00302dd03d604d80f483a3548400041cf883600020e6c35f0001072e2be80008393000c28141c781361912075c00301d5071641880008383000c87e41bf8006211a0dec0030fe906ee04d84a48373202400041b78136127a0dac09b09a906ce04d848a835f000c1a641ad88e200020d5c09b270d06a69f78000834f000c793419f9c6600020cec00322d9045e08b8000831b1084000418ba02e00020c4c0032a4906163f5800082fb0974000417ba45a00020bbd24d000105d69c1800082d749440004167a28600020b0d50b0001057e7f0800082b3026c2004157a5de00020a9c00323b504f604d83b6827722ac00040bf817e000209ac09b0731030e061800080cb0194000413380063c92095c0031e4104860018db4823f026c1ca411b80060ad2086c0031c2d040e157800081f7000c1fa40f780060fea079c00307f90366001827a81af000c14040d5800609e202dc05b0001034e001827c8183030400040bd817a0002064d019000102ee0de800080cf019c00040b382e207a2054c0031e3d025e001824f1d6502467218f8b0476338a046c0031985021600183fb0af2067a029c00100a603fcaa980bc81070004ab885bb00ca406203cc341058101de000809b027501c6000800301a9015e0008065045a4062025c003061a0c441fe40338136000417c801b0181004e27f812902563762004ceb30007000406581bf00ae119c234811f0006020c01980010196012c064928f2226438c00080cb08d214ac0df80831846002401780031c1a3bbc7728fbb062e12c4009949b1d81012e06594830012000c70693850f5220a441a80010196015c234852b023e000c0418c231c1a3bb47738ecb009611640389558806710cc079803280eb000404d938308424bbc455851b01ad015e63b8008809700040418c23001200bc0af81568067000403388ab25de106c01981211f71002665b80cb00ae40140258009000601d47c74057813600040559005000611a400780ad201601d402b404b81360004065800309f632dc80280ab009611a400780ad2016015e1b1800d033a094404680bd22964e2407b404b80123baa019c09b20d20b5c0b0804a801332dc0658009000202ac8028607037e000c041846708d201d40198ec12636402c006901922be02f420d804b005a04847dc807700ae3a5409e820a80af000423384690006401403a80ab00663b0498d900b001a106c05e81212032457c0258fb900ee00b40418135184616fc2a7874907e2397c2f18057043202140e4807880af000418090650cee015a042ca9b0c1e2a2a03cca850c1e2a3a03bc00101064b7c21985e505c101d6889811c8067000c1b190050066043202bc0970f0d012e00092650aca2c8c08140338136000430383630106401423481350156308c8a58e9b0dda00cc27680b30c2202a2019c00101360f7c10c8033152e21e4115873d205d00ce000836304320f7c5508a970ea620241fc833b153d002606590051b4a00040418c2300064014234852b001204a408e8033015606fc7fd8823104e1f6c04880ad02b6402c00680bd034a00b40f283d905c208fc13f8075290601547654009a00a4c6c6d2800101060024611402d861e48da015c09b0e8e1b74042401f82b205ec0a9401d805e0182001c0cb003e3bac016914b1dca000401581670106308c00e8cb7200a3b840558ec11dce451c43287df1b4a000c72d401d800200ac0418c23003a0154016816725961ea43d688290f4653447fb804b1f22015c749404b800220a40418c230126114c88d93b50be23bb42cc817c80573ba4000802d00c600ac0df804b055a409c866404b872232dc000802d02ce018c01581bf0106401477080ab026a012c18b401d805a059c031807700f23b2c00080671216109400e4079a2963e141c88175200a337203bc167005a01e4320807680f300049f28eca80ef452c7c48f9100f249cc8028dde803b00040df93830842128400e914c80970fcc13986ac805b00b402587e90001012e00093e501b100b6016804b0002018c01580832052519a025c16701760004025802d00ee00ac0b38745003e020c61181ad2906034c7c78f9b19be3d6439292b5138637740c489e102ee07647a183ed1491034e321807987223382025c01f1f3a012c0d6839119c501de000802b00c606fc18b40638002018c0dc80bc805b))) (q (q (ReplayFast.packedGroup 6 0x4ad408e840880334b2c3d68821003a00bc23f91bd01da102a008c00f02c500363a4803f00920034973800900520024006801907c6004200cc0090e9200fc024800d25ce00a40008749019600cc02f800d8096003405586e9003600241f1802100b214f40bc9321004e046487f81a50f5e12a42588125017a03047ff801909c211f4000801f007235e200dc01b00430004772401b80b602f40d2800d0dd21d2429e817900b251ec0bc805b017a06943ed8fff29fa138423e8483003604940f281c9021a52ec6d2401b80b602f402380870042015c0b3810c801b000401f800d035e006c02d80bd034a0024025805982f2016490d404b801a32da00dc001001a032c004803f0e920124019801b0202021438a80750012032c01f8049027a1d24019846700ce19ac04186170096098c7f3815501e9012e025812d00e6026606f85e8810706d44a240758bf6071c31c855f1fdd006e000803f00921d2410e8001007e00340d7853d00120f8c3a4801b005306e4025812d023600a200dc0010e92153c520400d800200fc024813d0e92402c056800f001a006c14a83630192470414e4073867607fa008c0cb0e92291c3a6801114910196acb807480bf153c02f8a49148e1d3c520405f80be29e43b38a6a80bf1d443ae8a6880bb000403a81b0807f017401f8a1e80bb032c3a4803380660046008814108d100fe3a687530eb6287450d9435141d009e29e803e80370e9407b40018036032c013815b00be01cc02e8197032a32dc90d87ad0f460004a4180708003002432d80090036009c0ad805d032e32dc90d87af0fb61eb43d1819500e6017c065800101e20194a3a85371eb23e3c21293b280bb0004004805d00be03dc0e481a080e73ba402f8009000201cca2f86611f39020620885f52a9d01ce02e8cb680e3400ca3a8f5c80db169c0c640659bba02cc7ce4027804e006c08b929d067a06dc0048001009245fc507405fa296032a013c06500be272400d8009019607640ed8a0f142a06e42a4812d01e627d419d832f012e091450d8027141501964d9805f8002012202ec00102c5006e06581570035010e11984af16bd006e02d80bd08d2150c2a4806d0036020c021401b88d202242a18549003601b402d80bd0002012402e834709b218e40e7802d222206f436381b304c6011c0a78a1680bb11a42a1854900b602f40448633008700040248a190102010c50d402b942a26cc0ef8a0e8043011c03e4003808a021a000c00300020d8c0f14003821e000438c92e7000600ac06580090e92000438c80710042017409681d5005101763a4911300661d8407a91d303120eaa015c0cb0e92444c01980010e320c340d4804b041a1d8476f94788043032c889874900021c64015804b01f9000e06581071ddd0006065800301ce00042a1805d00e607a49d9923f022a048c24480650332058407081d7038a017c73d400188d2036c01081c901ee0604001860709961b1c000846702c200cc064818b019a057404e9571013207044fc409981323ba2066c0d7148a292452389f90d0e033492340db83020c3c1868467005705840e784bd03ed0086001854900421e140b292e700550086001818101f215240e58021023e064c2ff80da81f3188434e80f88327008481a84f08303019400184670bbe1882073c00308ce02ac0c99113229603dc0e480e700ca055c2f280a70301039e00780fd05d2400c05380e68247150c91f8115091208d40cf819881eb119c2f28122800303d43b083d707aa000439e815f0bf606b411292e481fb119c01981610ec203242e881550d8d036e185833b2355000e0658469039a138c0d684ed0e261c3408f81bb01fa3f9c186830b01b61adc00141cd8a86032a07ec13900ca1c347f7861b0e26154c276846701fa01c40b086b7039d04e623480ca80cb0194087c467019503363658b4a80cb032c8a5842500ca11a42a18139019a1c4c27184e9037617a402b81f700321e6a066c1cd0a8603dc00087610392290c52486251f3d019606680cb084a07347e185bd00ca0322066c5fd0196033408f40818092020444786bf0d8e0cfc19d945b0d3a50a4185802d28e2036c08782171e863d1cada8b8316d61d445c041ff837203ca096c1b90259078e0078cb683bb002c7c441d1847e0494aa840d780ae035a0b1c0cb1dd6058c0ab800903a2001c055865b1d3507460b1815700123bac00381d1236a02ac1304181830200220e8d14b1dc9058e77580410011039e00483dd136d0256098807d82e6021a024c163019602ac00480490512396a024c163201601f40048049015a02ac7308dad0c1a065c77a80e7012a3bea0e1c03b228a4f242054163996e058c147800882c7058c09941bf80b604c403b4163a80e32da084c1c303d502fe03180bf062d033ea2f810880bf150c067870d00be058a0dbc339253902d60e8873524fa110c05a4155861a0c2c08d408b808e0554acb808a8113016c064407580b6011405e80c901161b9c044406d82ba01d2027c06d009d035e03680d681ab01b406a40d380da034a044c0891845022e0458c22810f021c611408f811e308a097c12f184504c60988c2282e709ac611415584de308a022c0451845011e0238c2280b7016c61140efa37a03ba076c17901d9027604e817281eb1d240aa40b182f202c2072c0e50011) (ReplayFast.packedGroup 6 0x140f3404d800a0e4a025c005141d010e00080a8807f00047c1403980021c7a01bc46b019500d600282d28063003476a402d80023a42012c00d1d3500862a380ca80330064010402380021eac40f935b0816010c2734019801a3bbc0658eeb0032002499087ad104200d401180971dd209341228243047e1ebc3ed87b3005e102c998847f004a1094765402581960014006856d02f2024c23581510bde43fc0f387830efa1ddc0858baf175a0f0c26784550ff620dc443862902fd008e002800926421eb401187b10fde0b4c14d87af0fb61e8c01281a5018601448674025800a05e40f381e10a5614c40a68f570cda00c471540238196001400493210f621fbc169829b0f5e1f6c0af81a500463ba421281512aed008e002800926421ec43f782d30536057c0d287ad10421ebc3ed91eb235e192c33680050196057c0d2817903ce14ac29884651b4a05ec03f81ad1c763a4c0a58022803300040048055005e027c0498eeb00424b2c3d487ad10521e8c4108159237a4ad4a3a80ef08161024092812708da15b434a847d003236947e8885710a621c42bf855d0ab21e4c9ef80c50f2e04fc01c8fef1d31001600280ca802b009402991ef231d0046022812f037d0016002804b0011001600a8037000a034c0084005800a0046026803e800b00342df8037002a0d8c00b800501ba015c06a86bd05de0cf40278631136a077c0ec81d3002207c401689e8809f00dc00a805701aa0cf400282ef06c6005c06e89bf03be07640e9801113ba27c4016c547030e00b2026c2cf001100fe8bf8008806f0014032805b017a062c0028045002a005c026803f030e00dc0278086806f016c05e8057006e0362026c08905de0134030800300ae0362030c05b017a062c027403f800200fc02d80bd031600140228089002e194c098804d009f438c5de404d808a009a01fc005008a0bdc01f80d1030e018c0df80fe807f001417b80170e1619dc02d83d903d60eaa00ac0050322005465b4037a1c600b2013c05b031600da00ac3d9000a005c00a82f3009a009c02d8089012a062c01f804f006f02fc01b404f809a438c0bc805b017a062c024809b177a041423e82d4807f009c002808b07b2005c00a8049009e441c01ec0011f0d00560fe81130029009e00282f3007a012402c802102f23b2c02494830276009c77481a5012e00fa02fc0011ea901669ad87ad10421e8c017947522a210240e88794809f0004779401585e61c3c36881870029012e1ee8ec0807f00047c3889708fa52ec2568e3e807b005c387800507b21b4415093a2806b000401a856d1dca05e4900403582a64e8c024402b8162182c88d401d801a00047c5800d00764b240bc87ad1f3a3d743d188212406004c0458ee8802f0034777401582120eaa009c02f003a102ca3a81d1081100465338a2f001a18c40fc85bf03e6034a002c0010022005400283d9091a029c00985471b4a085465b8171002e02e454080bb0335005e0008011002632dc00a8da5256a00142a3801707b2067424183dd1e7a3d54212806d02ea063424c849d0b5e1672009c001002a123401a8017002232dc0158013033a044414780a30f5a1e8c10a9475031e0004a418f548027000401e816f01e20a3c009403d814e00f40008f8701520a3c543403d806a4c840bc80610f5a369409587a30f8e03a416892888057005c00a8005005600241ee8da500124c843d687c70f4605e42418383007a3cfc0fe8e928057000400b8011002a001401583dd015100ae0008dd71e7a4ad40fe8f55009e10940368184802f3ba40088015000a00241ee8017054600ac01a81ab0f42207c01f91b50816321c021c56d274500fe0008cb880570004151807b19ce46d46474017800200540048011002e033c09080e4802f000400a800907ba001417a80e5240215b409493a31b79004600483dd00210056174800100b602f40d28005002a11a4295802b007e0ae40ce83dd002e48042b6818f00163e24972870f1e79005e00087cd03b21c3c9738016807f32dc851802b800200ac16780a1112e0232015c001059e067200ac0490002123402d80bd011200543738a1313ea0b440ce401780020ae405281dc802b000400a819b0362272200ac00d0002005c246805b017a04fc50989b3143606740ec944107ba272444e889f0346052440187f3141a00540348a1d074e282a00bc01700b602f40448005007e000412f848d07b201245058a13033a0f744d9802b03b2038c3be89c9188636f201fcb5f00f100a638586ae802f0004246801700c6011c0448049006e00fc01480a103b2010c4dd813705a20cf44fe404380020bd415c403f80021234031808b00b602f40c58089028e284c0ce82d113ea04d40b98a17047228642e08ee8806f016c0c581ed0382010c0434029800212344ea819d00b6062c1ec83bb02e602fa00bc001033606c402489c8800b00340d383dd0052003401f8f93013e001402d80bd02d206946d28001001a0242002c00d034e00cc99087ad0f8e1e8c0bc803b07b60f741f08da5090604a4002801705964a22002c00d034e4c843d687c70f4605e401d8483212e04a401e8017006e0014063869700de0b9c12187f0807f00cc1c1800d1b6100ce00680011df100a60088cb6804f060c774401f80023e2200ec0af2289006e414802f0126)) (q (ReplayFast.packedGroup 5 0x1c010800100460094037806d00ba01940078051005203ac206400f800e009403780290026003c00b801b0042001c011802500da019c02e921b0f621fbc5de8019011d00ae0008048804b0004011801b1dd2009401e8e3f026605b490d92010f621fbc02485cf006900960008049004615cc01240298046000405b4025809e086a011ccb70043058c000c00705d232dc0008043003a04e429580208003007409c852b000200860bc932120ae0012000c0070002001c00b801d007601a409c852b035a008c3ec80051dd2013c8f581fb0059007e024804a803b0694007401b85360032009c0090315003e00480bc801b001c044400980b6001e01980130062004c00d8009000e46f4012400780660024007801b213e1eb400387a300260032003c009001e006c1478013000e181c00e8fdd0072287200ec01300360bcc019800f0c0e0072009c013003e0022009c00f0c0e058c65b80210012003c84f87ad10421e8c0178007005200fc9469475081608540158e9305e6004a015c009001e427c3d4828f012600ac003403f80663b2a014c00702f200cc004800f213e1ebc7ff87a9051e024c8a78893005202c48a3860b22363cda014c0330012003c84f87ad10421e8c3d8880f051e001c7ab8f3f1d26070c37882e3009900860078607007e058c65b8009051e01ac030803f0e6a014c01081f50012003c3038163196e427c3d68821051e001c0208177006e14942219331112649f40e3847d031e15b42ec82f70051014e2d681030c7d010635e93c0807f014c03a8cb70012003c84f87ad10420a3c0038ffb21461e5423f803f00660024007909f0f52024c0038f5b028a3d5a01fc007007e03b47c8403f8012191c00740338012050c00f40078012001c00fc041001d006e03a8cb6800f050c02f80731dd200cc00d803f001e181c0b18cb7001e006c00480070042015484f828f256a428c3d487ad1126454434a88290f4615b411f94751b4a049c02c922b05e2538420a801f0b3205f47a980b4800f003c00480070059006e007860702c60024007845300aa32dc84f828f256a428c3d487ad11261a5441488210ade020400d4075801e181c0b140738012195c0074019847e00d2007ceeb003232dc00783630156002403a81391cb60914142820300e615b42bb81b903de1e0407d8ee90c320c3419b8143013101ce039800880eb0d8c01280f700e70a14025407180a6005a032c0650195007600e80ca801b0034038400180020772037c08b019501b6acb80ca80d3055c065400b8002002a033d21f01950186000834a80af00043e64053a1c6032a028c0010339013e0009418800b) (q (ReplayFast.packedGroup 2 0x6011800502f2001c002815b0016000c006801900460084000801700ae4fdc0b583ef003d000e00780190012001c0098071008a12bc068801100ee000c9868014800b006c00e8023000e00a4012921b0f5e1f6c3d887ef006a0014842852b1dd201b401b402580020124000802301d6086a00cc063001f) (ReplayFast.packedGroup 0 0xe0004023802b000601f419c804a800700340078007004d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30179 : (runProg 6 (evenMask 217) (s30179,get4 s30179 0) p30179).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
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
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h56 h72 h80 h85 h86 h98 h102 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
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
  have u25 := (R (R (R (R Z6421 u21 21) u44 44) u85 85) u108 108)
  have u89 := (R (R (R (R Z6422 u21 21) u44 44) u85 85) u108 108)
  have u59 := (R (R (R (R Z6423 u21 21) u44 44) u85 85) u108 108)
  have u123 := (R (R (R (R Z6424 u21 21) u44 44) u85 85) u108 108)
  have u16 := (R (R (R (R (R Z7416 u21 21) u44 44) u80 80) u85 85) u108 108)
  have u34 := (R (R (R (R (R Z7590 u21 21) u44 44) u85 85) u98 98) u108 108)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s30179 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3579,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z905,(R (R Z4793 u8 8) u72 72),Z905,Z905⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6772 u44 44) u108 108),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 Z2738 101),(R (R Z7313 u44 44) u108 108),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z182,Z3792,Z182,Z182⟩,⟨Z1040,Z4912,Z1040,Z1040⟩,⟨(R u34 Z2134 34),(R (R Z6894 u44 44) u108 108),(R u34 Z2134 34),(R u34 Z2134 34)⟩,⟨(R u121 Z2942 121),Z7533,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z507,(R (R Z4042 u8 8) u72 72),Z507,Z507⟩,⟨(R Z1357 u89 89),Z5176,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2389,(R (R Z7046 u44 44) u108 108),Z2389,Z2389⟩,⟨Z3192,(R (R Z7629 u21 21) u85 85),Z3192,Z3192⟩⟩,⟨⟨Z690,Z4604,Z690,Z690⟩,⟨Z1515,(R Z5497 u86 86),Z1515,Z1515⟩,⟨Z2568,Z7182,Z2568,Z2568⟩,⟨Z3306,Z7811,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3635,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z936,(R (R Z4815 u8 8) u72 72),Z936,Z936⟩,⟨(R Z1814 u103 103),(R (R Z6810 u21 21) u85 85),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),Z7344,(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3860,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1167,Z5056,Z1167,Z1167⟩,⟨(R (R Z2219 u108 108) u123 123),Z6931,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨(R u121 Z2976 121),Z7555,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4146,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1398 27),Z5305,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2429 u103 103),Z7087,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3210,(R (R Z7668 u44 44) u108 108),Z3210,Z3210⟩⟩,⟨⟨Z722,Z4722,Z722,Z722⟩,⟨Z1538,Z5693,Z1538,Z1538⟩,⟨(R Z2616 u59 59),(R (R Z7218 u21 21) u85 85),(R Z2616 u59 59),(R Z2616 u59 59)⟩,⟨Z3352,Z7834,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3694,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z992,(R (R Z4852 u8 8) u72 72),Z992,Z992⟩,⟨(R u101 Z1899 101),Z6835,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u56 Z2860 56),(R (R Z7381 u44 44) u108 108),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3883,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1202,(R Z5093 u86 86),Z1202,Z1202⟩,⟨(R u101 Z2316 101),(R (R Z6970 u21 21) u85 85),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3100 u123 123),(R (R (R (R Z7581 u21 21) u44 44) u85 85) u108 108),(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩,⟨⟨Z621,Z4280,Z621,Z621⟩,⟨(R u91 Z1430 91),(R Z5379 u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2456 u44 44),Z7114,(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨(R Z3259 u123 123),(R (R Z7714 u44 44) u108 108),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨Z770,(R (R Z4749 u8 8) u72 72),Z770,Z770⟩,⟨(R u27 Z1571 27),Z5808,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u56 Z2648 56),Z7244,(R u56 Z2648 56),(R u56 Z2648 56)⟩,Z3410⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3745,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1022,(R (R Z4877 u8 8) u72 72),Z1022,Z1022⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6870,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u56 Z2877 56),(R (R Z7498 u21 21) u85 85),(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨Z472,(R (R Z4002 u8 8) u72 72),Z472,Z472⟩,⟨(R (R (R Z1253 u72 72) u86 86) u120 120),Z5129,(R (R (R Z1253 u72 72) u86 86) u120 120),(R (R (R Z1253 u72 72) u86 86) u120 120)⟩,⟨(R Z2355 u38 38),(R (R Z7020 u44 44) u108 108),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z3144 121),(R (R Z7610 u21 21) u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u16 Z674 16),Z4460,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R (R Z1499 u85 85) u89 89),(R Z5445 u86 86),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨(R u121 Z2519 121),(R (R Z7156 u44 44) u108 108),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3277,Z7783,Z3277,Z3277⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R (R Z4767 u8 8) u72 72),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u16 Z1623 16),Z6744,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2688,(R (R Z7277 u44 44) u108 108),Z2688,Z2688⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3596,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z911,(R (R (R Z4799 u8 8) u72 72) u86 86),Z911,Z911⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R Z6793 u21 21) u85 85),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38)⟩,⟨(R u56 Z2754 56),(R (R Z7321 u21 21) u85 85),(R u56 Z2754 56),(R u56 Z2754 56)⟩⟩,⟨⟨(R Z189 u72 72),Z3828,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1108,(R Z4960 u86 86),Z1108,Z1108⟩,⟨Z2162,(R (R Z6910 u44 44) u108 108),Z2162,Z2162⟩,⟨(R u57 Z2948 57),Z7540,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z511,Z4050,Z511,Z511⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5184,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2404,Z7051,Z2404,Z2404⟩,⟨Z3196,(R (R Z7636 u44 44) u108 108),Z3196,Z3196⟩⟩,⟨⟨Z704,Z4616,Z704,Z704⟩,⟨Z1519,(R Z5507 u86 86),Z1519,Z1519⟩,⟨Z2580,(R (R Z7202 u21 21) u85 85),Z2580,Z2580⟩,⟨(R Z3314 u120 120),(R (R Z7821 u44 44) u108 108),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3642,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z954 27),(R (R Z4827 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1854,(R (R Z6814 u21 21) u85 85),Z1854,Z1854⟩,⟨(R u56 Z2814 56),Z7351,(R u56 Z2814 56),(R u56 Z2814 56)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3864,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1182,(R Z5073 u86 86),Z1182,Z1182⟩,⟨Z2276,Z6953,Z2276,Z2276⟩,⟨(R u121 Z2980 121),Z7563,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u16 Z576 16),Z4156,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u27 Z1402 27),(R Z5324 u86 86),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2434 u103 103),Z7093,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨(R Z3233 u59 59),Z7673,(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩,⟨⟨(R u16 Z728 16),Z4730,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R Z1547 u86 86),(R Z5708 u36 36),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2624,(R (R Z7222 u21 21) u85 85),Z2624,Z2624⟩,⟨Z3372,Z7840,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3710,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1003,(R (R Z4858 u8 8) u72 72),Z1003,Z1003⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z6850,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R u56 Z2865 56),Z7387,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z3978 u8 8) u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u56 Z1210 56),(R Z5099 u86 86),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2325,Z6979,Z2325,Z2325⟩,⟨Z3105,(R (R Z7586 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨Z647,Z4308,Z647,Z647⟩,⟨(R (R Z1469 u21 21) u25 25),Z5389,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨Z2475,Z7125,Z2475,Z2475⟩,⟨Z3264,Z7719,Z3264,Z3264⟩⟩,⟨⟨(R Z774 u80 80),(R (R (R Z4753 u8 8) u72 72) u86 86),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u91 Z1585 91),Z5854,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u56 Z2654 56),Z7260,(R u56 Z2654 56),(R u56 Z2654 56)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3750,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1028,(R (R Z4887 u8 8) u72 72),Z1028,Z1028⟩,⟨(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),Z6874,(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120)⟩,⟨(R u56 Z2881 56),Z7504,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z481,(R (R (R Z4010 u8 8) u36 36) u72 72),Z481,Z481⟩,⟨(R Z1330 u25 25),Z5136,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2367,Z7026,Z2367,Z2367⟩,⟨Z3158,(R (R (R (R Z7614 u21 21) u44 44) u85 85) u108 108),Z3158,Z3158⟩⟩,⟨⟨Z678,Z4508,Z678,Z678⟩,⟨Z1503,(R Z5453 u86 86),Z1503,Z1503⟩,⟨(R u121 Z2532 121),Z7161,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨(R u56 Z3281 56),Z7789,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R (R Z4771 u8 8) u72 72),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1636,(R (R Z6751 u21 21) u85 85),Z1636,Z1636⟩,⟨(R Z2695 u120 120),Z7281,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z925,(R (R (R (R Z4803 u8 8) u36 36) u72 72) u86 86),Z925,Z925⟩,⟨(R (R Z1787 u33 33) u36 36),(R (R Z6799 u44 44) u108 108),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u56 Z2768 56),(R (R Z7328 u21 21) u85 85),(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨(R Z193 u72 72),Z3835,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1112,Z4988,Z1112,Z1112⟩,⟨(R (R Z2169 u98 98) u108 108),Z6916,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u57 Z2952 57),(R (R Z7546 u44 44) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4104,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1387 91),Z5192,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2412,Z7059,Z2412,Z2412⟩,⟨Z3200,Z7655,Z3200,Z3200⟩⟩,⟨⟨Z714,Z4670,Z714,Z714⟩,⟨Z1525,Z5584,Z1525,Z1525⟩,⟨(R Z2590 u98 98),Z7207,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3319,(R (R Z7825 u44 44) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3661,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z971 91),(R (R Z4836 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1867 u98 98),(R (R Z6822 u44 44) u108 108),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2824,Z7366,Z2824,Z2824⟩⟩,⟨⟨Z300,Z3874,Z300,Z300⟩,⟨Z1194,Z5083,Z1194,Z1194⟩,⟨(R u37 Z2285 37),(R (R Z6960 u21 21) u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3052,(R (R Z7569 u21 21) u85 85),Z3052,Z3052⟩⟩,⟨⟨Z605,Z4180,Z605,Z605⟩,⟨(R u91 Z1422 91),Z5338,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u16 Z2439 16),(R (R Z7099 u21 21) u85 85),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3240,Z7678,Z3240,Z3240⟩⟩,⟨⟨Z737,(R (R Z4735 u8 8) u72 72),Z737,Z737⟩,⟨Z1553,Z5744,Z1553,Z1553⟩,⟨Z2632,(R (R Z7226 u21 21) u85 85),Z2632,Z2632⟩,⟨Z3378,Z7850,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z88,Z3716,Z88,Z88⟩,⟨Z1011,(R (R (R Z4865 u8 8) u36 36) u72 72),Z1011,Z1011⟩,⟨(R u37 Z1962 37),Z6860,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u56 Z2869 56),Z7392,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z3986 u8 8) u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u56 Z1219 56),Z5109,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2341,(R (R Z7002 u44 44) u108 108),Z2341,Z2341⟩,⟨(R u57 Z3118 57),(R (R Z7601 u21 21) u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z665,(R Z4324 u86 86),Z665,Z665⟩,⟨Z1476,Z5410,Z1476,Z1476⟩,⟨(R Z2485 u80 80),Z7140,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3268,Z7771,Z3268,Z3268⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4757 u8 8) u72 72),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u91 Z1592 91),Z5868,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2662,Z7268,Z2662,Z2662⟩,Z3441⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3776,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1032,(R (R Z4895 u8 8) u72 72),Z1032,Z1032⟩,⟨(R u121 Z2093 121),Z6879,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2923 57),Z7509,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z496,(R (R Z4022 u8 8) u72 72),Z496,Z496⟩,⟨Z1347,Z5146,Z1347,Z1347⟩,⟨(R Z2376 u102 102),Z7031,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3178,(R (R Z7618 u21 21) u85 85),Z3178,Z3178⟩⟩,⟨⟨(R u16 Z682 16),Z4542,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1507,(R (R Z5467 u36 36) u86 86),Z1507,Z1507⟩,⟨(R u34 Z2551 34),Z7168,(R u34 Z2551 34),(R u34 Z2551 34)⟩,⟨Z3291,(R (R Z7799 u44 44) u108 108),Z3291,Z3291⟩⟩,⟨⟨(R (R Z878 u85 85) u89 89),(R (R Z4781 u8 8) u72 72),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1647,Z6758,Z1647,Z1647⟩,⟨Z2700,Z7285,Z2700,Z2700⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z932 u86 86),(R (R (R Z4808 u8 8) u72 72) u86 86),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1801,Z6805,Z1801,Z1801⟩,⟨(R (R Z2800 u102 102) u120 120),Z7337,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3841,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1117 u21 21),Z5022,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨Z2207,(R (R Z6925 u44 44) u108 108),Z2207,Z2207⟩,⟨(R u57 Z2956 57),(R (R Z7550 u44 44) u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4130 u86 86),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1394,(R Z5219 u86 86),Z1394,Z1394⟩,⟨Z2420,Z7065,Z2420,Z2420⟩,⟨Z3204,Z7662,Z3204,Z3204⟩⟩,⟨⟨(R Z718 u80 80),Z4692,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1530,Z5606,Z1530,Z1530⟩,⟨Z2594,Z7212,Z2594,Z2594⟩,⟨Z3337,(R (R Z7829 u44 44) u108 108),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3689,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z980 91),(R (R Z4843 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1881 37),Z6826,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R (R Z2853 u103 103) u120 120),(R (R Z7377 u44 44) u108 108),(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨(R Z324 u8 8),Z3879,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1198 u85 85),(R Z5088 u86 86),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z2307 101),(R (R Z6965 u21 21) u85 85),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R (R Z3076 u44 44) u59 59),(R (R Z7574 u21 21) u85 85),(R (R Z3076 u44 44) u59 59),(R (R Z3076 u44 44) u59 59)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4254 u86 86),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1426 91),(R Z5373 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2449,(R (R Z7104 u21 21) u85 85),Z2449,Z2449⟩,⟨Z3247,Z7699,Z3247,Z3247⟩⟩,⟨⟨Z761,(R (R (R Z4741 u8 8) u36 36) u72 72),Z761,Z761⟩,⟨(R u27 Z1564 27),(R Z5760 u36 36),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2644 u123 123),Z7236,(R Z2644 u123 123),(R Z2644 u123 123)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3722,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1016,(R (R Z4870 u8 8) u72 72),Z1016,Z1016⟩,⟨(R u37 Z1972 37),(R (R Z6866 u44 44) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u56 Z2873 56),(R (R Z7493 u21 21) u85 85),(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z3994 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1249 u86 86) u120 120),Z5116,(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨(R Z2350 u38 38),(R (R Z7016 u44 44) u108 108),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3137 121),(R (R Z7606 u21 21) u85 85),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z670,(R Z4364 u86 86),Z670,Z670⟩,⟨(R (R Z1494 u85 85) u89 89),(R Z5431 u86 86),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R u57 Z2490 57),(R (R Z7152 u44 44) u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u56 Z3272 56),(R (R Z7779 u44 44) u108 108),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨(R u16 Z789 16),(R (R Z4761 u8 8) u72 72),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1606,Z6734,Z1606,Z1606⟩,⟨Z2681,(R (R Z7273 u44 44) u108 108),Z2681,Z2681⟩,Z3470⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3786,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1036,(R (R Z4903 u8 8) u72 72),Z1036,Z1036⟩,⟨(R u121 Z2109 121),Z6883,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2932 121),Z7516,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z501,(R (R Z4030 u8 8) u72 72),Z501,Z501⟩,⟨Z1353,Z5162,Z1353,Z1353⟩,⟨(R Z2381 u102 102),(R (R Z7040 u21 21) u85 85),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3183,(R (R Z7622 u21 21) u85 85),Z3183,Z3183⟩⟩,⟨⟨(R u16 Z686 16),(R Z4568 u36 36),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1511,(R Z5479 u86 86),Z1511,Z1511⟩,⟨(R u34 Z2558 34),(R (R Z7175 u21 21) u85 85),(R u34 Z2558 34),(R u34 Z2558 34)⟩,⟨Z3297,Z7804,Z3297,Z3297⟩⟩,⟨⟨Z894,(R (R Z4788 u8 8) u72 72),Z894,Z894⟩,⟨(R Z1655 u80 80),Z6765,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u37 Z2714 37),(R (R Z7307 u21 21) u85 85),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3589,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z906,(R (R Z4794 u8 8) u72 72),Z906,Z906⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6773,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 Z2740 101),Z7314,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z183,Z3816,Z183,Z183⟩,⟨Z1041,Z4928,Z1041,Z1041⟩,⟨(R u34 Z2135 34),Z6901,(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),Z7534,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z508,(R (R Z4044 u8 8) u72 72),Z508,Z508⟩,⟨(R Z1358 u89 89),Z5177,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2392,Z7047,Z2392,Z2392⟩,⟨Z3193,(R (R Z7630 u21 21) u85 85),Z3193,Z3193⟩⟩,⟨⟨Z691,Z4610,Z691,Z691⟩,⟨Z1516,(R Z5498 u86 86),Z1516,Z1516⟩,⟨Z2571,Z7185,Z2571,Z2571⟩,⟨Z3309,(R (R Z7818 u44 44) u108 108),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3637,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u27 Z938 27),(R (R Z4817 u8 8) u72 72),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R Z1817 u103 103),(R (R (R (R Z6811 u21 21) u44 44) u85 85) u108 108),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2806,(R (R Z7346 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3861,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1170 u21 21),Z5066,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R Z2220 u108 108) u123 123),(R (R Z6946 u21 21) u85 85),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,⟨(R u121 Z2977 121),Z7556,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z560,(R Z4150 u36 36),Z560,Z560⟩,⟨(R u27 Z1399 27),Z5312,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2430 u103 103),(R (R Z7088 u44 44) u108 108),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3211,(R (R Z7669 u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R Z723 u80 80),Z4724,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1539,Z5700,Z1539,Z1539⟩,⟨(R Z2619 u59 59),(R (R Z7219 u21 21) u85 85),(R Z2619 u59 59),(R Z2619 u59 59)⟩,⟨Z3353,Z7836,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3696,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z995,(R (R Z4854 u8 8) u72 72),Z995,Z995⟩,⟨(R u101 Z1901 101),Z6836,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u56 Z2861 56),(R (R Z7382 u44 44) u108 108),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R Z352 u103 103),Z3884,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1203,(R Z5095 u86 86),Z1203,Z1203⟩,⟨(R u101 Z2317 101),(R (R Z6975 u44 44) u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R (R Z3101 u108 108) u123 123),(R (R Z7582 u21 21) u85 85),(R (R Z3101 u108 108) u123 123),(R (R Z3101 u108 108) u123 123)⟩⟩,⟨⟨Z640,Z4292,Z640,Z640⟩,⟨Z1446,(R Z5381 u36 36),Z1446,Z1446⟩,⟨Z2463,(R (R Z7121 u44 44) u108 108),Z2463,Z2463⟩,⟨(R Z3260 u123 123),(R (R Z7715 u44 44) u108 108),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4750 u8 8) u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u27 Z1572 27),Z5814,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2649,Z7246,Z2649,Z2649⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3746,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1025,(R (R Z4882 u8 8) u72 72),Z1025,Z1025⟩,⟨(R (R (R Z2058 u102 102) u103 103) u120 120),Z6871,(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R (R Z2058 u102 102) u103 103) u120 120)⟩,⟨(R u56 Z2878 56),(R (R Z7499 u21 21) u85 85),(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨Z475,(R (R Z4004 u8 8) u72 72),Z475,Z475⟩,⟨Z1307,Z5131,Z1307,Z1307⟩,⟨Z2358,(R (R Z7021 u44 44) u108 108),Z2358,Z2358⟩,⟨(R u121 Z3149 121),(R (R Z7611 u21 21) u85 85),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u16 Z675 16),Z4464,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1500,(R Z5446 u86 86),Z1500,Z1500⟩,⟨(R u121 Z2523 121),(R (R Z7157 u44 44) u108 108),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R u56 Z3278 56),Z7785,(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R (R Z4768 u8 8) u72 72),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u16 Z1626 16),Z6745,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2689,Z7278,Z2689,Z2689⟩,Z3509⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3598,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z913,(R (R (R Z4800 u8 8) u72 72) u86 86),Z913,Z913⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),Z6794,(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,⟨Z2758,(R (R Z7324 u21 21) u85 85),Z2758,Z2758⟩⟩,⟨⟨(R Z190 u72 72),Z3829,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1109,(R Z4963 u86 86),Z1109,Z1109⟩,⟨(R (R Z2164 u98 98) u108 108),Z6911,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u57 Z2949 57),Z7541,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4054,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1379 91),Z5185,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2406,Z7054,Z2406,Z2406⟩,⟨Z3197,Z7640,Z3197,Z3197⟩⟩,⟨⟨Z705,Z4632,Z705,Z705⟩,⟨Z1520,(R Z5508 u86 86),Z1520,Z1520⟩,⟨Z2585,Z7203,Z2585,Z2585⟩,⟨(R Z3315 u120 120),(R (R Z7822 u44 44) u108 108),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z964 91),(R (R (R Z4828 u8 8) u36 36) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1863,(R (R Z6815 u21 21) u85 85),Z1863,Z1863⟩,⟨(R u56 Z2815 56),(R (R Z7363 u44 44) u108 108),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z3866,(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1183,Z5076,Z1183,Z1183⟩,⟨(R u37 Z2278 37),Z6955,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2981 121),Z7565,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u16 Z582 16),Z4168,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u27 Z1403 27),(R Z5325 u86 86),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2435,Z7094,Z2435,Z2435⟩,⟨(R Z3234 u59 59),Z7674,(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨(R u16 Z729 16),Z4732,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R Z1548 u86 86),(R Z5710 u36 36),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2626,(R (R Z7223 u21 21) u85 85),Z2626,Z2626⟩,⟨Z3373,Z7843,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3712,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1005,(R (R (R Z4861 u8 8) u36 36) u72 72),Z1005,Z1005⟩,⟨(R u37 Z1959 37),Z6851,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u56 Z2866 56),Z7388,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z3980 u8 8) u72 72),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1212,(R Z5100 u86 86),Z1212,Z1212⟩,⟨Z2329,(R (R Z6985 u44 44) u108 108),Z2329,Z2329⟩,⟨(R u57 Z3106 57),(R (R (R (R Z7598 u21 21) u44 44) u85 85) u108 108),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z648,Z4312,Z648,Z648⟩,⟨(R Z1470 u25 25),Z5403,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R Z2482 u108 108),Z7126,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3265,Z7721,Z3265,Z3265⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4754 u8 8) u72 72),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u91 Z1586 91),Z5855,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2656,Z7261,Z2656,Z2656⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1029,(R (R Z4888 u8 8) u72 72),Z1029,Z1029⟩,⟨(R (R (R Z2063 u72 72) u102 102) u120 120),Z6875,(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R (R Z2063 u72 72) u102 102) u120 120)⟩,⟨(R u56 Z2884 56),(R (R Z7505 u44 44) u108 108),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z485,(R (R (R Z4012 u8 8) u36 36) u72 72),Z485,Z485⟩,⟨(R Z1331 u25 25),Z5137,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨Z2368,Z7027,Z2368,Z2368⟩,⟨Z3172,(R (R (R (R Z7615 u21 21) u44 44) u85 85) u108 108),Z3172,Z3172⟩⟩,⟨⟨Z679,Z4512,Z679,Z679⟩,⟨Z1504,(R Z5458 u86 86),Z1504,Z1504⟩,⟨Z2537,Z7163,Z2537,Z2537⟩,⟨(R u56 Z3282 56),Z7790,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z4773 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1641,Z6752,Z1641,Z1641⟩,⟨(R Z2696 u120 120),Z7282,(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z929,(R (R (R Z4804 u8 8) u72 72) u86 86),Z929,Z929⟩,⟨(R (R Z1788 u33 33) u36 36),Z6800,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2771,(R (R Z7329 u21 21) u85 85),Z2771,Z2771⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3837,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1113,Z5003,Z1113,Z1113⟩,⟨Z2170,Z6918,Z2170,Z2170⟩,⟨(R u57 Z2953 57),(R (R Z7547 u44 44) u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4122,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1388 91),(R Z5193 u86 86),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2414,Z7060,Z2414,Z2414⟩,⟨Z3201,Z7656,Z3201,Z3201⟩⟩,⟨⟨Z715,Z4676,Z715,Z715⟩,⟨Z1526,Z5586,Z1526,Z1526⟩,⟨(R Z2591 u98 98),(R (R Z7208 u44 44) u108 108),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3321,(R (R Z7826 u44 44) u108 108),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3663,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z973 91),(R (R Z4838 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z1868 u98 98) u108 108),Z6823,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2845,Z7371,Z2845,Z2845⟩⟩,⟨⟨(R Z321 u8 8),Z3875,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1195 u85 85),Z5085,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z2290 37),(R (R Z6962 u21 21) u85 85),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R (R Z3073 u44 44) u59 59),(R (R (R (R Z7571 u21 21) u44 44) u85 85) u108 108),(R (R Z3073 u44 44) u59 59),(R (R Z3073 u44 44) u59 59)⟩⟩,⟨⟨(R Z612 u80 80),Z4184,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u91 Z1423 91),Z5354,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2443,(R (R (R (R Z7100 u21 21) u44 44) u85 85) u108 108),Z2443,Z2443⟩,⟨Z3241,Z7680,Z3241,Z3241⟩⟩,⟨⟨Z739,(R (R (R Z4736 u8 8) u72 72) u86 86),Z739,Z739⟩,⟨(R u27 Z1554 27),Z5750,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2639,(R (R Z7231 u44 44) u108 108),Z2639,Z2639⟩,⟨Z3380,Z7851,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3718,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1012,(R (R (R Z4866 u8 8) u36 36) u72 72),Z1012,Z1012⟩,⟨(R u37 Z1969 37),(R (R Z6863 u44 44) u108 108),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u56 Z2870 56),(R (R Z7489 u21 21) u85 85),(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z3988 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1222 u8 8),Z5112,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2342,(R (R Z7009 u44 44) u108 108),Z2342,Z2342⟩,⟨(R u57 Z3124 57),(R (R Z7603 u21 21) u85 85),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z666,(R Z4342 u86 86),Z666,Z666⟩,⟨Z1477,Z5411,Z1477,Z1477⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z7145 u44 44) u108 108),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨(R u56 Z3269 56),Z7774,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨(R u16 Z783 16),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u91 Z1596 91),(R (R Z6724 u44 44) u108 108),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u56 Z2665 56),Z7270,(R u56 Z2665 56),(R u56 Z2665 56)⟩,Z3443⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3778,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1033,(R (R Z4896 u8 8) u72 72),Z1033,Z1033⟩,⟨(R u121 Z2096 121),Z6880,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2926 57),Z7510,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z497,(R (R Z4024 u8 8) u72 72),Z497,Z497⟩,⟨Z1350,(R Z5152 u36 36),Z1350,Z1350⟩,⟨(R Z2377 u102 102),Z7032,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3179,(R (R Z7619 u21 21) u85 85),Z3179,Z3179⟩⟩,⟨⟨(R u16 Z683 16),Z4546,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1508,(R (R Z5470 u36 36) u86 86),Z1508,Z1508⟩,⟨(R u34 Z2553 34),Z7169,(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3293,(R (R Z7800 u44 44) u108 108),Z3293,Z3293⟩⟩,⟨⟨Z883,(R (R Z4783 u8 8) u72 72),Z883,Z883⟩,⟨Z1650,Z6760,Z1650,Z1650⟩,⟨(R u37 Z2703 37),Z7287,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z933,(R (R (R Z4810 u8 8) u72 72) u86 86),Z933,Z933⟩,⟨Z1811,(R (R Z6806 u21 21) u85 85),Z1811,Z1811⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z7338,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3854,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1148,Z5044,Z1148,Z1148⟩,⟨Z2211,Z6926,Z2211,Z2211⟩,⟨(R u121 Z2973 121),(R (R Z7551 u44 44) u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4132 u86 86),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1395 27),Z5233,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2421,(R (R Z7082 u21 21) u85 85),Z2421,Z2421⟩,⟨Z3206,Z7663,Z3206,Z3206⟩⟩,⟨⟨(R Z719 u80 80),Z4700,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1532,(R Z5608 u36 36),Z1532,Z1532⟩,⟨Z2600,Z7213,Z2600,Z2600⟩,⟨Z3339,(R (R Z7830 u44 44) u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3690,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u91 Z982 91),(R (R Z4846 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1885 37),Z6827,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R Z7378 u44 44) u108 108),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z343,Z3880,Z343,Z343⟩,⟨Z1199,(R Z5089 u86 86),Z1199,Z1199⟩,⟨(R u101 Z2310 101),(R (R Z6966 u21 21) u85 85),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3093,(R (R Z7575 u21 21) u85 85),Z3093,Z3093⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4256 u86 86),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u91 Z1427 91),(R Z5375 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u16 Z2450 16),(R (R Z7106 u21 21) u85 85),(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3251,(R (R Z7705 u44 44) u108 108),Z3251,Z3251⟩⟩,⟨⟨Z764,(R (R Z4742 u8 8) u72 72),Z764,Z764⟩,⟨(R u27 Z1565 27),(R Z5774 u36 36),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2645 u123 123),Z7239,(R Z2645 u123 123),(R Z2645 u123 123)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3724,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1018,(R (R Z4871 u8 8) u72 72),Z1018,Z1018⟩,⟨(R u37 Z1973 37),(R (R Z6867 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u56 Z2874 56),(R (R (R (R Z7494 u21 21) u44 44) u85 85) u108 108),(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨(R Z455 u89 89),(R (R Z3996 u8 8) u72 72),(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u120 120),(R Z5117 u36 36),(R (R (R Z1250 u72 72) u86 86) u120 120),(R (R (R Z1250 u72 72) u86 86) u120 120)⟩,⟨(R Z2351 u38 38),(R (R Z7017 u44 44) u108 108),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3138 121),(R (R Z7607 u21 21) u85 85),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z671,Z4412,Z671,Z671⟩,⟨(R (R Z1495 u85 85) u89 89),(R Z5432 u86 86),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R u57 Z2493 57),(R (R Z7153 u44 44) u108 108),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨(R u56 Z3273 56),(R (R Z7780 u44 44) u108 108),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨(R u16 Z790 16),(R (R Z4762 u8 8) u72 72),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u16 Z1614 16),(R (R Z6741 u44 44) u108 108),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2682,(R (R Z7274 u44 44) u108 108),Z2682,Z2682⟩,Z3472⟩⟩,⟨⟨⟨Z175,Z3787,Z175,Z175⟩,⟨Z1037,(R Z4906 u86 86),Z1037,Z1037⟩,⟨Z2112,(R (R Z6888 u21 21) u85 85),Z2112,Z2112⟩,⟨(R u121 Z2933 121),Z7519,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z502,(R (R Z4032 u8 8) u72 72),Z502,Z502⟩,⟨(R Z1354 u89 89),Z5163,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2382,Z7042,Z2382,Z2382⟩,⟨Z3186,(R (R Z7624 u21 21) u85 85),Z3186,Z3186⟩⟩,⟨⟨(R u16 Z687 16),(R Z4572 u36 36),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1512,(R Z5480 u86 86),Z1512,Z1512⟩,⟨(R u34 Z2560 34),Z7177,(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3300,Z7807,Z3300,Z3300⟩⟩,⟨⟨Z896,(R (R (R Z4789 u8 8) u36 36) u72 72),Z896,Z896⟩,⟨(R Z1656 u80 80),(R (R Z6766 u21 21) u85 85),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u101 Z2729 101),Z7308,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3591,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z908,(R (R Z4796 u8 8) u72 72),Z908,Z908⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6775,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2748 u85 85),Z7315,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z187,Z3823,Z187,Z187⟩,⟨Z1106,(R Z4953 u86 86),Z1106,Z1106⟩,⟨(R Z2140 u44 44),Z6905,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2946,Z7538,Z2946,Z2946⟩⟩,⟨⟨Z509,(R (R Z4046 u8 8) u72 72),Z509,Z509⟩,⟨(R u27 Z1364 27),Z5178,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2401,Z7048,Z2401,Z2401⟩,⟨Z3194,(R (R Z7631 u21 21) u85 85),Z3194,Z3194⟩⟩,⟨⟨Z702,Z4612,Z702,Z702⟩,⟨Z1517,(R Z5500 u86 86),Z1517,Z1517⟩,⟨Z2574,Z7186,Z2574,Z2574⟩,⟨(R Z3311 u120 120),(R (R Z7819 u44 44) u108 108),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3639,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z941 27),(R (R Z4824 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1850,(R (R Z6812 u21 21) u85 85),Z1850,Z1850⟩,⟨(R u56 Z2811 56),Z7347,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3862,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1180,Z5067,Z1180,Z1180⟩,⟨(R (R Z2221 u108 108) u123 123),Z6951,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,⟨(R u121 Z2978 121),Z7560,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z565,(R Z4152 u36 36),Z565,Z565⟩,⟨(R u27 Z1400 27),(R Z5315 u86 86),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2432 u103 103),Z7089,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3219,(R (R Z7670 u44 44) u108 108),Z3219,Z3219⟩⟩,⟨⟨Z724,Z4726,Z724,Z724⟩,⟨Z1542,Z5705,Z1542,Z1542⟩,⟨Z2621,(R (R (R (R Z7220 u21 21) u44 44) u85 85) u108 108),Z2621,Z2621⟩,⟨Z3357,Z7838,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3707,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1001,(R (R Z4856 u8 8) u72 72),Z1001,Z1001⟩,⟨(R u101 Z1902 101),Z6837,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u56 Z2862 56),Z7384,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z406,Z3886,Z406,Z406⟩,⟨(R u56 Z1205 56),(R Z5096 u86 86),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u101 Z2320 101),Z6976,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R (R Z3102 u108 108) u123 123),(R (R Z7584 u21 21) u85 85),(R (R Z3102 u108 108) u123 123),(R (R Z3102 u108 108) u123 123)⟩⟩,⟨⟨Z642,Z4296,Z642,Z642⟩,⟨Z1447,Z5385,Z1447,Z1447⟩,⟨Z2464,Z7122,Z2464,Z2464⟩,⟨(R Z3262 u123 123),(R (R Z7716 u44 44) u108 108),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4751 u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u91 Z1580 91),Z5815,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2651,(R (R Z7258 u44 44) u108 108),Z2651,Z2651⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3747,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1026,(R (R Z4883 u8 8) u72 72),Z1026,Z1026⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z6872,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨(R u56 Z2879 56),(R (R Z7500 u21 21) u85 85),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z478,(R (R Z4006 u8 8) u72 72),Z478,Z478⟩,⟨Z1324,Z5132,Z1324,Z1324⟩,⟨Z2359,Z7023,Z2359,Z2359⟩,⟨(R u121 Z3150 121),(R (R (R (R Z7612 u21 21) u44 44) u85 85) u108 108),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z676,Z4468,Z676,Z676⟩,⟨Z1501,(R Z5451 u86 86),Z1501,Z1501⟩,⟨(R u121 Z2525 121),Z7159,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u56 Z3279 56),Z7786,(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩,⟨⟨(R u16 Z800 16),(R (R (R Z4769 u8 8) u72 72) u86 86),(R u16 Z800 16),(R u16 Z800 16)⟩,⟨Z1628,Z6747,Z1628,Z1628⟩,⟨Z2693,Z7279,Z2693,Z2693⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3599,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z918,(R (R (R Z4801 u8 8) u72 72) u86 86),Z918,Z918⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z6795,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨(R u56 Z2764 56),(R (R (R (R Z7325 u21 21) u44 44) u85 85) u108 108),(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨Z191,Z3830,Z191,Z191⟩,⟨Z1110,(R Z4981 u36 36),Z1110,Z1110⟩,⟨(R (R Z2165 u98 98) u108 108),Z6913,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u57 Z2950 57),Z7543,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4078,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1380 91),Z5190,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2409,(R (R Z7055 u21 21) u85 85),Z2409,Z2409⟩,⟨Z3198,(R (R Z7653 u44 44) u108 108),Z3198,Z3198⟩⟩,⟨⟨Z706,Z4662,Z706,Z706⟩,⟨Z1523,Z5530,Z1523,Z1523⟩,⟨(R Z2588 u98 98),Z7204,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨(R Z3316 u120 120),(R (R Z7823 u44 44) u108 108),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨Z35,Z3645,Z35,Z35⟩,⟨(R u91 Z967 91),(R (R Z4829 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1865 u98 98) u108 108),(R (R Z6816 u21 21) u85 85),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2817,Z7364,Z2817,Z2817⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),Z3868,(R (R (R Z297 u72 72) u86 86) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨Z1184,Z5077,Z1184,Z1184⟩,⟨(R u37 Z2281 37),Z6956,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2982 121),Z7566,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z589 u44 44),Z4172,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1404 27),(R Z5326 u86 86),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2437,(R (R Z7096 u21 21) u85 85),Z2437,Z2437⟩,⟨(R Z3236 u59 59),Z7675,(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z4733 u8 8) u72 72),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R Z1551 u86 86),(R Z5715 u36 36),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2627,(R (R Z7224 u21 21) u85 85),Z2627,Z2627⟩,⟨Z3375,Z7845,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3713,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1006,(R (R (R Z4862 u8 8) u36 36) u72 72),Z1006,Z1006⟩,⟨(R u37 Z1960 37),Z6855,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 Z2867 56),Z7389,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨(R Z429 u25 25),(R (R Z3982 u8 8) u72 72),(R Z429 u25 25),(R Z429 u25 25)⟩,⟨(R u56 Z1214 56),(R Z5101 u86 86),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2330,Z6986,Z2330,Z2330⟩,⟨(R u57 Z3110 57),(R (R Z7599 u21 21) u85 85),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z656,(R Z4314 u86 86),Z656,Z656⟩,⟨(R (R Z1472 u21 21) u25 25),Z5405,(R (R Z1472 u21 21) u25 25),(R (R Z1472 u21 21) u25 25)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z7138 u44 44) u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨(R u56 Z3266 56),Z7728,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨Z776,(R (R Z4755 u8 8) u72 72),Z776,Z776⟩,⟨(R u91 Z1590 91),Z5856,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u56 Z2658 56),(R (R Z7265 u44 44) u108 108),(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3432⟩⟩,⟨⟨⟨Z141,Z3762,Z141,Z141⟩,⟨Z1030,(R (R Z4891 u8 8) u72 72),Z1030,Z1030⟩,⟨(R u57 Z2067 57),Z6877,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u56 Z2885 56),Z7506,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z486,(R (R Z4016 u8 8) u72 72),Z486,Z486⟩,⟨Z1344,Z5139,Z1344,Z1344⟩,⟨Z2371,Z7029,Z2371,Z2371⟩,⟨Z3173,(R (R (R (R Z7616 u21 21) u44 44) u85 85) u108 108),Z3173,Z3173⟩⟩,⟨⟨Z680,Z4526,Z680,Z680⟩,⟨Z1505,(R Z5462 u86 86),Z1505,Z1505⟩,⟨Z2541,Z7165,Z2541,Z2541⟩,⟨Z3283,(R (R Z7797 u44 44) u108 108),Z3283,Z3283⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4776 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1643,Z6755,Z1643,Z1643⟩,⟨(R Z2698 u120 120),Z7283,(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z930 u86 86),(R (R (R Z4806 u8 8) u72 72) u86 86),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R (R Z1789 u33 33) u36 36),Z6801,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R Z2778 u38 38),(R (R Z7330 u21 21) u85 85),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3839,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1114,Z5006,Z1114,Z1114⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z6919 u21 21) u85 85),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨(R u57 Z2954 57),(R (R Z7548 u44 44) u108 108),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4126,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1390 91),(R Z5213 u86 86),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2415,(R (R Z7061 u44 44) u108 108),Z2415,Z2415⟩,⟨Z3202,(R (R Z7660 u44 44) u108 108),Z3202,Z3202⟩⟩,⟨⟨Z716,Z4684,Z716,Z716⟩,⟨Z1527,Z5587,Z1527,Z1527⟩,⟨(R Z2592 u98 98),Z7209,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3322,(R (R Z7827 u44 44) u108 108),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3665,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u91 Z977 91),(R (R (R Z4839 u8 8) u36 36) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1870 u98 98) u108 108),Z6824,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z2847,Z7372,Z2847,Z2847⟩⟩,⟨⟨(R Z322 u8 8),Z3876,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1196 u85 85),Z5086,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z2291 37),(R (R Z6963 u21 21) u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3074 u59 59),(R (R Z7572 u21 21) u85 85),(R Z3074 u59 59),(R Z3074 u59 59)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4210,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u91 Z1424 91),Z5361,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u16 Z2444 16),(R (R Z7101 u21 21) u85 85),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3245,Z7683,Z3245,Z3245⟩⟩,⟨⟨Z742,(R (R Z4738 u8 8) u72 72),Z742,Z742⟩,⟨(R u27 Z1558 27),(R Z5754 u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2641 u123 123),Z7232,(R Z2641 u123 123),(R Z2641 u123 123)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3719,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1014,(R (R (R Z4867 u8 8) u36 36) u72 72),Z1014,Z1014⟩,⟨(R u37 Z1970 37),(R (R Z6864 u44 44) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u56 Z2871 56),(R (R Z7490 u21 21) u85 85),(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R u65 Z443 65),(R (R (R Z3990 u8 8) u72 72) u86 86),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1232,Z5113,Z1232,Z1232⟩,⟨Z2345,Z7012,Z2345,Z2345⟩,⟨(R u121 Z3132 121),(R (R Z7604 u21 21) u85 85),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z668,(R Z4348 u86 86),Z668,Z668⟩,⟨Z1483,Z5417,Z1483,Z1483⟩,⟨(R (R Z2487 u80 80) u108 108),Z7146,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3270,(R (R Z7776 u44 44) u108 108),Z3270,Z3270⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4759 u8 8) u72 72),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u91 Z1597 91),Z6730,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2676,Z7271,Z2676,Z2676⟩,Z3449⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3780,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1034,(R (R Z4901 u8 8) u72 72),Z1034,Z1034⟩,⟨(R u121 Z2102 121),Z6881,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z7513,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z498,(R (R Z4026 u8 8) u72 72),Z498,Z498⟩,⟨Z1351,(R Z5154 u36 36),Z1351,Z1351⟩,⟨(R Z2379 u102 102),Z7033,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3180,(R (R Z7620 u21 21) u85 85),Z3180,Z3180⟩⟩,⟨⟨(R u16 Z684 16),Z4548,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1509,(R Z5474 u86 86),Z1509,Z1509⟩,⟨Z2554,Z7172,Z2554,Z2554⟩,⟨Z3294,(R (R Z7802 u44 44) u108 108),Z3294,Z3294⟩⟩,⟨⟨Z887,(R (R (R Z4784 u8 8) u72 72) u86 86),Z887,Z887⟩,⟨(R Z1653 u80 80),Z6761,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u37 Z2708 37),Z7288,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3632,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z934 u86 86),(R (R (R Z4811 u8 8) u72 72) u86 86),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R Z1812 u103 103),(R (R Z6807 u21 21) u85 85),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),Z7339,(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3858,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1154,Z5048,Z1154,Z1154⟩,⟨Z2214,Z6928,Z2214,Z2214⟩,⟨(R u121 Z2974 121),Z7552,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4136,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1396 27),Z5261,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2424,Z7083,Z2424,Z2424⟩,⟨Z3207,Z7665,Z3207,Z3207⟩⟩,⟨⟨(R Z720 u80 80),Z4704,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1533,Z5677,Z1533,Z1533⟩,⟨Z2606,Z7214,Z2606,Z2606⟩,⟨Z3341,(R (R Z7831 u44 44) u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3691,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z985,(R (R Z4847 u8 8) u72 72),Z985,Z985⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R Z6832 u44 44) u108 108),(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨(R (R Z2856 u103 103) u120 120),(R (R Z7379 u44 44) u108 108),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3881,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1200 u85 85),(R Z5090 u86 86),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z2311 101),(R (R Z6967 u21 21) u85 85),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3096,(R (R Z7576 u21 21) u85 85),Z3096,Z3096⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4258,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u91 Z1428 91),(R Z5376 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u16 Z2451 16),(R (R Z7111 u44 44) u108 108),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3252,(R (R Z7712 u44 44) u108 108),Z3252,Z3252⟩⟩,⟨⟨Z765,(R (R Z4745 u8 8) u72 72),Z765,Z765⟩,⟨(R u27 Z1566 27),(R Z5776 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2646 u123 123),(R (R Z7241 u44 44) u108 108),(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3742,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1019,(R (R Z4874 u8 8) u72 72),Z1019,Z1019⟩,⟨(R u37 Z1974 37),(R (R Z6868 u44 44) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u56 Z2875 56),(R (R Z7495 u21 21) u85 85),(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨Z459,(R (R Z3998 u8 8) u72 72),Z459,Z459⟩,⟨(R (R (R Z1251 u72 72) u86 86) u120 120),Z5127,(R (R (R Z1251 u72 72) u86 86) u120 120),(R (R (R Z1251 u72 72) u86 86) u120 120)⟩,⟨(R Z2353 u38 38),(R (R Z7018 u44 44) u108 108),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3142 121),(R (R Z7608 u21 21) u85 85),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u16 Z672 16),Z4448,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R Z1496 u89 89),(R Z5441 u86 86),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R u57 Z2497 57),(R (R Z7154 u44 44) u108 108),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3274,(R (R Z7781 u44 44) u108 108),Z3274,Z3274⟩⟩,⟨⟨(R u16 Z793 16),(R (R Z4765 u8 8) u72 72),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u16 Z1620 16),Z6742,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2683,(R (R Z7275 u44 44) u108 108),Z2683,Z2683⟩,Z3475⟩⟩,⟨⟨⟨Z176,Z3789,Z176,Z176⟩,⟨Z1038,Z4910,Z1038,Z1038⟩,⟨Z2117,Z6889,Z2117,Z2117⟩,⟨(R u121 Z2939 121),Z7520,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z504,(R (R Z4038 u8 8) u72 72),Z504,Z504⟩,⟨(R Z1355 u89 89),Z5170,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2386,Z7044,Z2386,Z2386⟩,⟨Z3187,(R (R Z7625 u21 21) u85 85),Z3187,Z3187⟩⟩,⟨⟨Z688,(R Z4584 u36 36),Z688,Z688⟩,⟨Z1513,(R Z5485 u86 86),Z1513,Z1513⟩,⟨(R u34 Z2561 34),Z7180,(R u34 Z2561 34),(R u34 Z2561 34)⟩,⟨Z3302,Z7808,Z3302,Z3302⟩⟩,⟨⟨Z898,(R (R Z4790 u8 8) u72 72),Z898,Z898⟩,⟨(R Z1657 u80 80),Z6767,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u101 Z2732 101),Z7309,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3593,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z909,(R (R Z4797 u8 8) u72 72),Z909,Z909⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),Z6776,(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨Z2753,Z7317,Z2753,Z2753⟩⟩,⟨⟨(R Z188 u72 72),Z3826,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1107,(R Z4957 u86 86),Z1107,Z1107⟩,⟨Z2150,Z6906,Z2150,Z2150⟩,⟨(R u57 Z2947 57),(R (R Z7539 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z510,(R (R Z4048 u8 8) u72 72),Z510,Z510⟩,⟨(R u27 Z1371 27),Z5181,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2403,Z7049,Z2403,Z2403⟩,⟨Z3195,(R (R Z7632 u21 21) u85 85),Z3195,Z3195⟩⟩,⟨⟨Z703,Z4614,Z703,Z703⟩,⟨Z1518,(R Z5506 u86 86),Z1518,Z1518⟩,⟨Z2578,Z7187,Z2578,Z2578⟩,⟨(R Z3312 u120 120),(R (R Z7820 u44 44) u108 108),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z945 27),(R (R Z4826 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1851,(R (R Z6813 u21 21) u85 85),Z1851,Z1851⟩,⟨(R u56 Z2813 56),Z7349,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R Z272 u38 38),Z3863,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1181,Z5071,Z1181,Z1181⟩,⟨(R Z2222 u123 123),(R (R Z6952 u44 44) u108 108),(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R u121 Z2979 121),Z7562,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u16 Z570 16),Z4154,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u27 Z1401 27),(R Z5318 u86 86),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2433 u103 103),Z7092,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R Z3232 u59 59),(R (R Z7672 u44 44) u108 108),(R Z3232 u59 59),(R Z3232 u59 59)⟩⟩,⟨⟨(R u16 Z726 16),Z4728,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1545,Z5707,Z1545,Z1545⟩,⟨Z2623,(R (R Z7221 u21 21) u85 85),Z2623,Z2623⟩,⟨Z3359,Z7839,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3708,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1002,(R (R Z4857 u8 8) u72 72),Z1002,Z1002⟩,⟨(R u101 Z1903 101),(R (R Z6849 u44 44) u108 108),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u56 Z2863 56),Z7386,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z3974 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u56 Z1208 56),(R Z5097 u86 86),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u101 Z2322 101),Z6978,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R (R Z3103 u108 108) u123 123),(R (R Z7585 u21 21) u85 85),(R (R Z3103 u108 108) u123 123),(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨Z645,Z4304,Z645,Z645⟩,⟨Z1457,Z5388,Z1457,Z1457⟩,⟨Z2469,Z7124,Z2469,Z2469⟩,⟨(R Z3263 u123 123),(R (R Z7717 u44 44) u108 108),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4752 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1584 91),Z5816,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u56 Z2652 56),Z7259,(R u56 Z2652 56),(R u56 Z2652 56)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3749,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1027,(R (R Z4886 u8 8) u72 72),Z1027,Z1027⟩,⟨(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),Z6873,(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120)⟩,⟨(R u56 Z2880 56),Z7501,(R u56 Z2880 56),(R u56 Z2880 56)⟩⟩,⟨⟨Z480,(R (R Z4008 u8 8) u72 72),Z480,Z480⟩,⟨(R Z1329 u25 25),Z5135,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2365,Z7024,Z2365,Z2365⟩,⟨Z3155,(R (R (R (R Z7613 u21 21) u44 44) u85 85) u108 108),Z3155,Z3155⟩⟩,⟨⟨Z677,Z4506,Z677,Z677⟩,⟨Z1502,(R Z5452 u86 86),Z1502,Z1502⟩,⟨(R u121 Z2529 121),Z7160,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3280,Z7787,Z3280,Z3280⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R (R Z4770 u8 8) u72 72),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1634,Z6750,Z1634,Z1634⟩,⟨(R Z2694 u120 120),Z7280,(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3603,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z924,(R (R (R Z4802 u8 8) u72 72) u86 86),Z924,Z924⟩,⟨Z1765,Z6797,Z1765,Z1765⟩,⟨(R u56 Z2766 56),(R (R Z7326 u21 21) u85 85),(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨(R Z192 u72 72),Z3833,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1111,Z4985,Z1111,Z1111⟩,⟨(R (R Z2167 u98 98) u108 108),Z6914,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u57 Z2951 57),Z7545,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u27 Z528 27),Z4094,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1381 91),Z5191,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2411,Z7057,Z2411,Z2411⟩,⟨Z3199,Z7654,Z3199,Z3199⟩⟩,⟨⟨Z707,Z4668,Z707,Z707⟩,⟨Z1524,Z5556,Z1524,Z1524⟩,⟨Z2589,Z7206,Z2589,Z2589⟩,⟨Z3317,(R (R Z7824 u44 44) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3651,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z970 91),(R (R Z4831 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R Z1866 u98 98) u108 108),(R (R Z6817 u21 21) u85 85),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨Z2819,Z7365,Z2819,Z2819⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3873,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1193,Z5081,Z1193,Z1193⟩,⟨(R u37 Z2284 37),(R (R Z6959 u21 21) u85 85),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z2998,(R (R Z7567 u21 21) u85 85),Z2998,Z2998⟩⟩,⟨⟨Z593,Z4178,Z593,Z593⟩,⟨(R u91 Z1421 91),Z5331,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2438,(R (R Z7098 u21 21) u85 85),Z2438,Z2438⟩,⟨Z3239,Z7676,Z3239,Z3239⟩⟩,⟨⟨(R u16 Z733 16),(R (R Z4734 u8 8) u72 72),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R Z1552 u86 86),(R Z5716 u36 36),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2630,(R (R Z7225 u21 21) u85 85),Z2630,Z2630⟩,⟨Z3376,Z7848,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3715,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1008,(R (R (R Z4863 u8 8) u36 36) u72 72),Z1008,Z1008⟩,⟨(R u37 Z1961 37),(R (R Z6856 u44 44) u108 108),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u56 Z2868 56),Z7391,(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z3984 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u56 Z1216 56),Z5103,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2335,Z6988,Z2335,Z2335⟩,⟨(R u57 Z3112 57),(R (R Z7600 u21 21) u85 85),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z660,(R Z4320 u86 86),Z660,Z660⟩,⟨(R (R Z1473 u21 21) u25 25),Z5409,(R (R Z1473 u21 21) u25 25),(R (R Z1473 u21 21) u25 25)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7139,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3267,(R (R Z7769 u44 44) u108 108),Z3267,Z3267⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4756 u8 8) u72 72),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u91 Z1591 91),Z5866,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u56 Z2660 56),Z7266,(R u56 Z2660 56),(R u56 Z2660 56)⟩,Z3437⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3763,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1031,(R (R Z4892 u8 8) u72 72),Z1031,Z1031⟩,⟨(R u57 Z2070 57),Z6878,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2915 57),Z7507,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z488,(R (R Z4020 u8 8) u72 72),Z488,Z488⟩,⟨Z1345,Z5141,Z1345,Z1345⟩,⟨Z2374,Z7030,Z2374,Z2374⟩,⟨Z3174,(R (R (R (R Z7617 u21 21) u44 44) u85 85) u108 108),Z3174,Z3174⟩⟩,⟨⟨Z681,Z4532,Z681,Z681⟩,⟨Z1506,(R (R Z5464 u36 36) u86 86),Z1506,Z1506⟩,⟨(R u34 Z2547 34),Z7166,(R u34 Z2547 34),(R u34 Z2547 34)⟩,⟨(R u56 Z3284 56),(R (R Z7798 u44 44) u108 108),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩,⟨⟨(R u65 Z872 65),(R (R Z4777 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1645,(R (R Z6757 u44 44) u108 108),Z1645,Z1645⟩,⟨(R Z2699 u120 120),Z7284,(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3616,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z931 u86 86),(R (R (R Z4807 u8 8) u72 72) u86 86),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1799,Z6803,Z1799,Z1799⟩,⟨Z2784,(R (R Z7336 u44 44) u108 108),Z2784,Z2784⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3840,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1115,Z5010,Z1115,Z1115⟩,⟨(R (R Z2194 u44 44) u59 59),Z6921,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨(R u57 Z2955 57),(R (R Z7549 u44 44) u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4128,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R Z5215 u86 86),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2418,Z7064,Z2418,Z2418⟩,⟨Z3203,Z7661,Z3203,Z3203⟩⟩,⟨⟨Z717,Z4688,Z717,Z717⟩,⟨Z1529,Z5596,Z1529,Z1529⟩,⟨(R Z2593 u98 98),Z7210,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3323,(R (R Z7828 u44 44) u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3670,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z979 91),(R (R Z4842 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1879 37),Z6825,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2850,Z7373,Z2850,Z2850⟩⟩,⟨⟨(R Z323 u8 8),Z3877,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1197 u85 85),Z5087,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z2304 101),(R (R (R (R Z6964 u21 21) u44 44) u85 85) u108 108),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R (R Z3075 u44 44) u59 59),(R (R Z7573 u21 21) u85 85),(R (R Z3075 u44 44) u59 59),(R (R Z3075 u44 44) u59 59)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4226,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u91 Z1425 91),(R Z5363 u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u16 Z2445 16),(R (R Z7103 u21 21) u85 85),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3246,(R (R Z7698 u44 44) u108 108),Z3246,Z3246⟩⟩,⟨⟨Z744,(R (R Z4740 u8 8) u72 72),Z744,Z744⟩,⟨(R u27 Z1560 27),(R Z5758 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2642 u123 123),Z7233,(R Z2642 u123 123),(R Z2642 u123 123)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3721,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1015,(R (R Z4869 u8 8) u72 72),Z1015,Z1015⟩,⟨(R u37 Z1971 37),(R (R Z6865 u44 44) u108 108),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u56 Z2872 56),(R (R Z7492 u21 21) u85 85),(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z3992 u8 8) u72 72) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1248 u72 72) u86 86),Z5115,(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨Z2348,Z7015,Z2348,Z2348⟩,⟨(R u121 Z3136 121),(R (R (R (R Z7605 u21 21) u44 44) u85 85) u108 108),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z669,(R Z4360 u86 86),Z669,Z669⟩,⟨Z1489,(R Z5428 u86 86),Z1489,Z1489⟩,⟨Z2488,Z7147,Z2488,Z2488⟩,⟨Z3271,(R (R Z7777 u44 44) u108 108),Z3271,Z3271⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4760 u8 8) u72 72),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u91 Z1598 91),Z6731,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2677,(R (R Z7272 u44 44) u108 108),Z2677,Z2677⟩,Z3469⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3784,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1035,(R (R Z4902 u8 8) u72 72),Z1035,Z1035⟩,⟨(R u121 Z2106 121),Z6882,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2931 121),(R (R Z7515 u44 44) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z499,(R (R Z4028 u8 8) u72 72),Z499,Z499⟩,⟨Z1352,Z5158,Z1352,Z1352⟩,⟨(R Z2380 u102 102),Z7039,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3181,(R (R Z7621 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨(R u16 Z685 16),Z4550,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1510,(R Z5478 u86 86),Z1510,Z1510⟩,⟨(R u34 Z2557 34),Z7174,(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3296,Z7803,Z3296,Z3296⟩⟩,⟨⟨Z890,(R (R Z4785 u8 8) u72 72),Z890,Z890⟩,⟨Z1654,Z6762,Z1654,Z1654⟩,⟨(R u37 Z2712 37),Z7290,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3633,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z935 u86 86),(R (R (R Z4812 u8 8) u72 72) u86 86),(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R Z1813 u103 103),(R (R Z6809 u21 21) u85 85),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R Z2804 u86 86) u102 102),Z7340,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z247,Z3859,Z247,Z247⟩,⟨Z1158,Z5054,Z1158,Z1158⟩,⟨(R (R Z2217 u108 108) u123 123),Z6929,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,⟨(R u121 Z2975 121),Z7554,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4144,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1397 27),Z5283,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2427,Z7084,Z2427,Z2427⟩,⟨Z3208,(R (R Z7667 u44 44) u108 108),Z3208,Z3208⟩⟩,⟨⟨(R Z721 u80 80),Z4708,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1536,Z5678,Z1536,Z1536⟩,⟨Z2613,(R (R Z7216 u21 21) u85 85),Z2613,Z2613⟩,⟨Z3351,(R (R Z7832 u44 44) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3692,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z989,(R (R (R Z4849 u8 8) u36 36) u72 72),Z989,Z989⟩,⟨(R u101 Z1898 101),Z6833,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R Z2857 u103 103) u120 120),(R (R Z7380 u44 44) u108 108),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3882,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1201,(R Z5091 u86 86),Z1201,Z1201⟩,⟨(R u101 Z2313 101),(R (R Z6968 u21 21) u85 85),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R (R Z3099 u108 108) u123 123),(R (R Z7579 u21 21) u85 85),(R (R Z3099 u108 108) u123 123),(R (R Z3099 u108 108) u123 123)⟩⟩,⟨⟨Z618,Z4264,Z618,Z618⟩,⟨(R u91 Z1429 91),(R Z5377 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u16 Z2455 16),Z7113,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R Z3258 u123 123),(R (R Z7713 u44 44) u108 108),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z768,(R (R Z4748 u8 8) u72 72),Z768,Z768⟩,⟨(R u27 Z1570 27),(R Z5780 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2647,Z7242,Z2647,Z2647⟩,Z3403⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3743,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1021,(R (R Z4876 u8 8) u72 72),Z1021,Z1021⟩,⟨Z2011,Z6869,Z2011,Z2011⟩,⟨(R u56 Z2876 56),(R (R Z7497 u21 21) u85 85),(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨Z463,(R (R Z4000 u8 8) u72 72),Z463,Z463⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z5128 u36 36),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R Z2354 u38 38),(R (R Z7019 u44 44) u108 108),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3143 121),(R (R Z7609 u21 21) u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u16 Z673 16),Z4452,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R (R Z1498 u85 85) u89 89),(R Z5443 u86 86),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨(R u121 Z2516 121),(R (R Z7155 u44 44) u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u56 Z3275 56),Z7782,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z4766 u8 8) u72 72),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u16 Z1622 16),Z6743,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2687,(R (R Z7276 u44 44) u108 108),Z2687,Z2687⟩,Z3495⟩⟩,⟨⟨⟨Z181,Z3791,Z181,Z181⟩,⟨Z1039,(R Z4911 u36 36),Z1039,Z1039⟩,⟨(R u34 Z2122 34),Z6890,(R u34 Z2122 34),(R u34 Z2122 34)⟩,⟨(R u121 Z2940 121),(R (R Z7532 u44 44) u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z506,(R (R Z4040 u8 8) u72 72),Z506,Z506⟩,⟨(R Z1356 u89 89),Z5175,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2388,Z7045,Z2388,Z2388⟩,⟨Z3188,(R (R Z7627 u21 21) u85 85),Z3188,Z3188⟩⟩,⟨⟨Z689,(R Z4588 u36 36),Z689,Z689⟩,⟨Z1514,(R Z5492 u86 86),Z1514,Z1514⟩,⟨Z2563,(R (R Z7181 u44 44) u108 108),Z2563,Z2563⟩,⟨Z3303,Z7810,Z3303,Z3303⟩⟩,⟨⟨Z901,(R (R Z4792 u8 8) u72 72),Z901,Z901⟩,⟨(R Z1658 u80 80),Z6770,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u101 Z2734 101),Z7312,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3578⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30179 ok30179)
