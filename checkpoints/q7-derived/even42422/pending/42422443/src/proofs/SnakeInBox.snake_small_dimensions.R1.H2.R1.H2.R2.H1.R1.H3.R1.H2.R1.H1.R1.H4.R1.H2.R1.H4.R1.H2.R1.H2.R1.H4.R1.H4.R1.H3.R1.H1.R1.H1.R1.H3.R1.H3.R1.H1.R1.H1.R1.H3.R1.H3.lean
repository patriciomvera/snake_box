import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s32904 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224686305) (lf 1153009474127659040) (lf 57349)) (node (lf 101716705222821) (lf 16107765955) (lf 101716705222821) (lf 101716705222821)) (node (lf 9445602263833815416992) (lf 1144046259633373248) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 132506789404901) (lf 8560081958509419560968) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 13758734477) (lf 3391797) (lf 8560289146082511536176) (lf 13758734477)) (node (lf 16040452263) (lf 7896017195049270280216) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 806241099718197260) (lf 1728595) (lf 1728595)) (node (lf 9298240007367613317292) (lf 9445453618654073847820) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 120409073901723) (lf 3408231) (lf 120409073901723) (lf 120409073901723)) (node (lf 2023575) (lf 1080989265364287516) (lf 2023575) (lf 2023575)) (node (lf 12839492374438441861204) (lf 1071944679626792992) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 7852433461) (lf 122056528871456) (lf 7852433461) (lf 7852433461))) (node (node (lf 123705863954589) (lf 109964250300446) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557138589) (lf 9298275998224501112872) (lf 106115557138589) (lf 106115557138589)) (node (lf 6510223393) (lf 1153057309192093790) (lf 6510223393) (lf 6510223393)) (node (lf 141304224768189) (lf 8707583863400931000346) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 1597587) (lf 3416479) (lf 7305703376888051138596) (lf 1597587)) (node (lf 128655344124076) (lf 1144031966183538774) (lf 128655344124076) (lf 128655344124076)) (node (lf 7896134315035445444742) (lf 9150593983432754987092) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803273) (lf 8191345235418162102280) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11879587981) (lf 3522875) (lf 1153030364848586822) (lf 11879587981)) (node (lf 132504104607919) (lf 9150539907251877609496) (lf 132504104607919) (lf 132504104607919)) (node (lf 134155184283858) (lf 11811577904) (lf 134155184283858) (lf 134155184283858)) (node (lf 9372026984762366017742) (lf 8781442889593360089100) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 51131384569869) (lf 3252619) (lf 51131384569869) (lf 51131384569869)) (node (lf 16711622837) (lf 6862999530218191224862) (lf 16711622837) (lf 16711622837)) (node (lf 9298167940976811278492) (lf 1153019921904435236) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2089207) (lf 108863462883376) (lf 2089207) (lf 2089207))) (node (node (lf 1335331) (lf 878300894926897196) (lf 1335331) (lf 1335331)) (node (lf 4362592287) (lf 9372080991117006307372) (lf 4362592287) (lf 4362592287)) (node (lf 1876069) (lf 8559919828922833928200) (lf 1876069) (lf 1876069)) (node (lf 9445872513900345000124) (lf 891797393983979546) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4764803079) (lf 3326221) (lf 9445624768634053771300) (lf 4764803079)) (node (lf 11879686285) (lf 139654084452478) (lf 11879686285) (lf 11879686285)) (node (lf 1794253) (lf 1135043461646352504) (lf 1794253) (lf 1794253)) (node (lf 16846266603) (lf 87970325725196) (lf 16846266603) (lf 16846266603))) (node (node (lf 14429659287) (lf 3162439) (lf 999920069864292432) (lf 14429659287)) (node (lf 417811) (lf 8412426952121298173980) (lf 417811) (lf 417811)) (node (lf 5839167513) (lf 16577822828) (lf 5839167513) (lf 5839167513)) (node (lf 1085498367919587504) (lf 1152998479011381260) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 990895282853224588) (lf 3539327) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1548349) (lf 9150620975343705309214) (lf 1548349) (lf 1548349)) (node (lf 123710025162911) (lf 1112510067527876678) (lf 123710025162911) (lf 123710025162911)) (node (lf 2056315) (lf 13288210502) (lf 2056315) (lf 2056315))) (node (node (lf 99517413531813) (lf 878304193998700596) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325167) (lf 7896071253637961613364) (lf 17114325167) (lf 17114325167)) (node (lf 134706081079461) (lf 140746616209416) (lf 134706081079461) (lf 134706081079461)) (node (lf 9445881521099734106302) (lf 8781650062872800903194) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 10268778631) (lf 3227941) (lf 8781695104366632828964) (lf 10268778631)) (node (lf 130304812884109) (lf 9297870665461944008728) (lf 130304812884109) (lf 130304812884109)) (node (lf 7449747535) (lf 846751500763291656) (lf 7449747535) (lf 7449747535)) (node (lf 132507057873125) (lf 693631313797922828) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 101165338640520) (lf 3178845) (lf 8781650099156684619868) (lf 101165338640520)) (node (lf 516147) (lf 7084360458003596869660) (lf 516147) (lf 516147)) (node (lf 14967087323) (lf 999883785980239898) (lf 14967087323) (lf 14967087323)) (node (lf 2023651) (lf 90170288537626) (lf 2023651) (lf 2023651))) (node (node (lf 8191210140627843104918) (lf 1144021517937393688) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723570745373) (lf 9371810772940340330536) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332690051153) (lf 129754385449040) (lf 53332690051153) (lf 53332690051153)) (node (lf 68727732019293) (lf 140752253354076) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 15503515811) (lf 1144021520219095098) (lf 15503515811) (lf 15503515811)) (node (lf 106115691421857) (lf 1080987068354265146) (lf 106115691421857) (lf 106115691421857)) (node (lf 131407277777063) (lf 8781370829800298774536) (lf 131407277777063) (lf 131407277777063)) (node (lf 14167680482238421270592) (lf 8781442900588476366880) (lf 14167680482238421270592) (lf 14167680482238421270592))))) (node (node (node (node (lf 155655) (lf 141303956250817) (lf 8781641058972081029152) (lf 155655)) (node (lf 128104447385737) (lf 963886881576763476) (lf 128104447385737) (lf 128104447385737)) (node (lf 21744091220) (lf 1135023667752697940) (lf 21744091220) (lf 21744091220)) (node (lf 136905372803303) (lf 8781496930589865377800) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1433759) (lf 3522869) (lf 8191246184813662093372) (lf 1433759)) (node (lf 35737416622125) (lf 9150395792063801491480) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698602707) (lf 76973800554508) (lf 14698602707) (lf 14698602707)) (node (lf 13503516619794991923246) (lf 738667310071709708) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 981886983818403986) (lf 3178861) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 3825639465) (lf 1117024659453181980) (lf 3825639465) (lf 3825639465)) (node (lf 139103322218715) (lf 1112497970618089508) (lf 139103322218715) (lf 139103322218715)) (node (lf 16712114357) (lf 140748226822176) (lf 16712114357) (lf 16712114357))) (node (node (lf 15100813471) (lf 1144021518340046878) (lf 15100813471) (lf 15100813471)) (node (lf 139101174472861) (lf 9371756731943835041836) (lf 139101174472861) (lf 139101174472861)) (node (lf 123710025212065) (lf 1153057309863182440) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304224719085) (lf 8117306067439661121562) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 872488965) (lf 3424519) (lf 8707655926492527198244) (lf 872488965)) (node (lf 33538393350181) (lf 1117015865977405536) (lf 33538393350181) (lf 33538393350181)) (node (lf 15570903238) (lf 1080990369439334496) (lf 15570903238) (lf 15570903238)) (node (lf 9150666052579048063144) (lf 9445723832432693313544) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1812127763) (lf 3326269) (lf 8781641079862801956934) (lf 1812127763)) (node (lf 12953460909) (lf 9150548914451132366872) (lf 12953460909) (lf 12953460909)) (node (lf 1761367) (lf 12617932860) (lf 1761367) (lf 1761367)) (node (lf 9372026984762097385646) (lf 891789697402585100) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 103914654638235) (lf 3449251) (lf 103914654638235) (lf 103914654638235)) (node (lf 12416524441) (lf 9150395795362336374814) (lf 12416524441) (lf 12416524441)) (node (lf 69825498701911) (lf 135801497845808) (lf 69825498701911) (lf 69825498701911)) (node (lf 8121131113) (lf 127555160834096) (lf 8121131113) (lf 8121131113))) (node (node (lf 1368227) (lf 954870334929666092) (lf 1368227) (lf 1368227)) (node (lf 8523341883) (lf 8265006131814288850990) (lf 8523341883) (lf 8523341883)) (node (lf 7315726437) (lf 84671522357256) (lf 7315726437) (lf 7315726437)) (node (lf 2089087) (lf 8781541976481743814682) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10134560903) (lf 3244315) (lf 1071946878650286116) (lf 10134560903)) (node (lf 15906218149) (lf 5829873772398985314328) (lf 15906218149) (lf 15906218149)) (node (lf 1925327) (lf 135800021213210) (lf 1925327) (lf 1925327)) (node (lf 1958123) (lf 108861046964236) (lf 1958123) (lf 1958123))) (node (node (lf 1253401) (lf 3342663) (lf 1153042459476590672) (lf 1253401)) (node (lf 1466515) (lf 7084306414808068325404) (lf 1466515) (lf 1466515)) (node (lf 8120967253) (lf 17181335680) (lf 8120967253) (lf 8120967253)) (node (lf 974965) (lf 8781641047976964751372) (lf 974965) (lf 974965))) (node (node (lf 52231030448159) (lf 878287699444989976) (lf 52231030448159) (lf 52231030448159)) (node (lf 68723839311931) (lf 8264916056523206393896) (lf 68723839311931) (lf 68723839311931)) (node (lf 122610245099679) (lf 1153057307581481030) (lf 122610245099679) (lf 122610245099679)) (node (lf 8523833403) (lf 130855172161606) (lf 8523833403) (lf 8523833403))) (node (node (lf 6641602578041397330052) (lf 1008913530995081268) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738356260897) (lf 954873084245606452) (lf 35738356260897) (lf 35738356260897)) (node (lf 1099008066820260004) (lf 6936669400828223897608) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 2105473) (lf 738678305187987488) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13490135177) (lf 3457321) (lf 891809488611885104) (lf 13490135177)) (node (lf 1360121175547961382) (lf 900812294651707416) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 14966972615) (lf 1071931485487259656) (lf 14966972615) (lf 14966972615)) (node (lf 139104396091621) (lf 8707556834106585333772) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 32437673631771) (lf 3342685) (lf 8707908159957497610334) (lf 32437673631771)) (node (lf 1515699) (lf 1080962877084827676) (lf 1515699) (lf 1515699)) (node (lf 14967070931) (lf 738678303241830432) (lf 14967070931) (lf 14967070931)) (node (lf 1859795) (lf 10335420442) (lf 1859795) (lf 1859795))) (node (node (lf 53328528793629) (lf 878304192388087836) (lf 53328528793629) (lf 53328528793629)) (node (lf 95509714816837451367415836) (lf 1144024267790204968) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 8657838175) (lf 135805658841168) (lf 8657838175) (lf 8657838175)) (node (lf 70926889492541) (lf 129757942218856) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 22542605918217) (lf 1008913531800387648) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115557171377) (lf 9150620990736868098106) (lf 106115557171377) (lf 106115557171377)) (node (lf 9076870068535266394278) (lf 7305649318299359805448) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141304359002353) (lf 891800692518862880) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 1106053) (lf 9482770506747171700928) (lf 8781650066171335786528) (lf 1106053)) (node (lf 8560118005452542083208) (lf 131955624009812) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1630279) (lf 131956697792612) (lf 1630279) (lf 1630279)) (node (lf 136904835915945) (lf 8781541966586139164680) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1155209) (lf 3473719) (lf 8560280145480326545468) (lf 1155209)) (node (lf 1369121227842879528) (lf 8486340027006813945880) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1744981) (lf 1071955127001006092) (lf 1744981) (lf 1744981)) (node (lf 140203907735787) (lf 8707601870102859120652) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 33537319477275) (lf 3309933) (lf 33537319477275) (lf 33537319477275)) (node (lf 4362543129) (lf 6346436652957855711262) (lf 4362543129) (lf 4362543129)) (node (lf 123709890928797) (lf 135800692539428) (lf 123709890928797) (lf 123709890928797)) (node (lf 16443547861) (lf 11006509092) (lf 16443547861) (lf 16443547861))) (node (node (lf 12953329821) (lf 109964250382376) (lf 12953329821) (lf 12953329821)) (node (lf 139100905906333) (lf 1080969475228434476) (lf 139100905906333) (lf 139100905906333)) (node (lf 123709958095008) (lf 5682227753418909384712) (lf 123709958095008) (lf 123709958095008)) (node (lf 141304224653501) (lf 7305703371390492999706) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 106501) (lf 3260681) (lf 8707709969688055742500) (lf 106501)) (node (lf 59927477755949) (lf 1117018065000661092) (lf 59927477755949) (lf 59927477755949)) (node (lf 15570903176) (lf 1135039062526099552) (lf 15570903176) (lf 15570903176)) (node (lf 1925227) (lf 9445732839631948070920) (lf 1925227) (lf 1925227))) (node (node (lf 14161240211) (lf 3522881) (lf 8781650087062056714310) (lf 14161240211)) (node (lf 132504104607913) (lf 9371954879332323426328) (lf 132504104607913) (lf 132504104607913)) (node (lf 122609976533143) (lf 2023504) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507192107185) (lf 8707754992490189996044) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 121508719730843) (lf 3375485) (lf 121508719730843) (lf 121508719730843)) (node (lf 11585104751533025091634) (lf 9150422816960100646942) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 69825364418591) (lf 1112519961656279088) (lf 69825364418591) (lf 69825364418591)) (node (lf 141303956283577) (lf 108864268189756) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 55528357437477) (lf 131954482970668) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575611) (lf 9371954891426951331886) (lf 12953575611) (lf 12953575611)) (node (lf 7315693605) (lf 103363220307976) (lf 7315693605) (lf 7315693605)) (node (lf 115457138711704186634616894) (lf 1062934181703188506) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1368199) (lf 3490079) (lf 8707854084876131860516) (lf 1368199)) (node (lf 103915728511141) (lf 8486204919017992585240) (lf 103915728511141) (lf 103915728511141)) (node (lf 1053962173398220994) (lf 1112466082901360648) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 59930565189677) (lf 127552744914956) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 31338296188937) (lf 3178833) (lf 1153043558988234832) (lf 31338296188937)) (node (lf 11363716797751741530148) (lf 8486258964412544385052) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1549291054145634328) (lf 792718200235491354) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 1007667) (lf 8781650055176219508748) (lf 1007667) (lf 1007667))) (node (node (lf 10805829787) (lf 109964250251288) (lf 10805829787) (lf 10805829787)) (node (lf 68723570860061) (lf 8264952085320225423400) (lf 68723570860061) (lf 68723570860061)) (node (lf 9371954918371161194702) (lf 135804450734160) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 16980598971) (lf 15570108496) (lf 16980598971) (lf 16980598971))) (node (node (lf 8412526040113556504708) (lf 1135014320561684532) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 70922862567473) (lf 9150620987438333214772) (lf 70922862567473) (lf 70922862567473)) (node (lf 61029808365639) (lf 8707556831907562078216) (lf 61029808365639) (lf 61029808365639)) (node (lf 70927023808609) (lf 8707601881097975398432) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 221195) (lf 3440943) (lf 8781541988576371720240) (lf 221195)) (node (lf 12819243183) (lf 7084324427007554584600) (lf 12819243183) (lf 12819243183)) (node (lf 1827023) (lf 9395658764) (lf 1827023) (lf 1827023)) (node (lf 139104127590605) (lf 6936696424625011425292) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 85232590957989897477251082) (lf 3277151) (lf 9445795942803289505896) (lf 85232590957989897477251082)) (node (lf 2023609) (lf 8486367050803601473564) (lf 2023609) (lf 2023609)) (node (lf 16846119067) (lf 87966299349024) (lf 16846119067) (lf 16846119067)) (node (lf 8121131109) (lf 130852219371546) (lf 8121131109) (lf 8121131109))) (node (node (lf 53330676293657) (lf 963877533110681628) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557187741) (lf 9298167911833444024360) (lf 106115557187741) (lf 106115557187741)) (node (lf 70925010329633) (lf 140754065293392) (lf 70925010329633) (lf 70925010329633)) (node (lf 114852675792889672658419804) (lf 140753327095916) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 57727112224777) (lf 1116999922857476160) (lf 57727112224777) (lf 57727112224777)) (node (lf 141300197728417) (lf 9298122889031309770816) (lf 141300197728417) (lf 141300197728417)) (node (lf 1908841) (lf 8560027915313891016712) (lf 1908841) (lf 1908841)) (node (lf 141304358969569) (lf 8707755003485306273824) (lf 141304358969569) (lf 141304358969569))))) (node (node (node (node (lf 1204359) (lf 3162371) (lf 9445777888822361391136) (lf 1204359)) (node (lf 15772115117) (lf 1008923977362178134) (lf 15772115117) (lf 15772115117)) (node (lf 1468229558850871302) (lf 139654084493438) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 132506789388457) (lf 1044909887320621064) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1450121) (lf 3391803) (lf 999907975236288582) (lf 1450121)) (node (lf 11879702701) (lf 954873082366558232) (lf 11879702701) (lf 11879702701)) (node (lf 958549) (lf 12013797408) (lf 958549) (lf 958549)) (node (lf 140203907735759) (lf 792710505600253964) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 51131384569883) (lf 3359091) (lf 51131384569883) (lf 51131384569883)) (node (lf 8120639513) (lf 7084324430306089467934) (lf 8120639513) (lf 8120639513)) (node (lf 121510330736797) (lf 999897534573559844) (lf 121510330736797) (lf 121510330736797)) (node (lf 1040503) (lf 129753378816036) (lf 1040503) (lf 1040503))) (node (node (lf 15100813465) (lf 131954482937896) (lf 15100813465) (lf 15100813465)) (node (lf 9298023808193998979228) (lf 1080987067414741036) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6913040483) (lf 7305541231908302716936) (lf 6913040483) (lf 6913040483)) (node (lf 139104664395965) (lf 8560081968405024210970) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 90169349832837) (lf 3195149) (lf 8191246171619522560036) (lf 90169349832837)) (node (lf 59926403915789) (lf 1117019164512288870) (lf 59926403915789) (lf 59926403915789)) (node (lf 876635) (lf 9150621013826612281444) (lf 876635) (lf 876635)) (node (lf 7449960547) (lf 8781713103371979554824) (lf 7449960547) (lf 7449960547))) (node (node (lf 5838675991) (lf 3227973) (lf 9445777909713082318918) (lf 5838675991)) (node (lf 1466419) (lf 1117024659184746520) (lf 1466419) (lf 1466419)) (node (lf 1108007568553853078) (lf 15570108467) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303419347177) (lf 999876089399083020) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 846764701413228684) (lf 3539325) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 16845873339) (lf 1080987066475216926) (lf 16845873339) (lf 16845873339)) (node (lf 105785658228184424395685918) (lf 1112519962461585468) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 9445854497302812360888) (lf 127555966140476) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 88255274378863047984037892) (lf 109964250431534) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819325103) (lf 900822192135553076) (lf 12819325103) (lf 12819325103)) (node (lf 130307497681061) (lf 122054918258696) (lf 130307497681061) (lf 130307497681061)) (node (lf 140204578824415) (lf 8707854079378573721626) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1188963496369373188) (lf 3277089) (lf 8707863092075386617892) (lf 1188963496369373188)) (node (lf 130304007577741) (lf 6346391613663047041048) (lf 130304007577741) (lf 130304007577741)) (node (lf 129757137707148) (lf 720650710592782344) (lf 129757137707148) (lf 129757137707148)) (node (lf 1639370194860933164) (lf 5903651734897633214476) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 10330428900450345598984) (lf 3293521) (lf 1153051255569743952) (lf 10330428900450345598984)) (node (lf 9002857885867424759972) (lf 7084324429206577840156) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6241869851) (lf 84667764465690) (lf 6241869851) (lf 6241869851)) (node (lf 2007267) (lf 9445777877827245113356) (lf 2007267) (lf 2007267))) (node (node (lf 12819095707) (lf 1026927927625547800) (lf 12819095707) (lf 12819095707)) (node (lf 68723839311917) (lf 9150422822457658785832) (lf 68723839311917) (lf 68723839311917)) (node (lf 9371954918370892693662) (lf 127550328799283) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 16846119099) (lf 122060555403356) (lf 16846119099) (lf 16846119099))) (node (node (lf 6912548903) (lf 1008913531397734458) (lf 6912548903) (lf 6912548903)) (node (lf 96716463925156082222497824) (lf 131954818629690) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 108203214782563297027211302) (lf 8117288043145546956808) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 70926889590849) (lf 792721500716531744) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1206988891270258698) (lf 3244337) (lf 1071953475720052784) (lf 1206988891270258698)) (node (lf 1433767) (lf 1080958478769815576) (lf 1433767) (lf 1433767)) (node (lf 22549241934) (lf 806229005090111500) (lf 22549241934) (lf 22549241934)) (node (lf 9298240007368016167084) (lf 8191075021639542636556) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 120407194837147) (lf 3375461) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564839) (lf 8486511165991677591580) (lf 1564839) (lf 1564839)) (node (lf 68725987057749) (lf 990879885126164512) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389566549) (lf 103364830920736) (lf 8389566549) (lf 8389566549))) (node (node (lf 10625756967207516225560) (lf 1116999920441557020) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 103916399599773) (lf 1080990365681238056) (lf 103916399599773) (lf 103916399599773)) (node (lf 70925010313297) (lf 1071977664975962163) (lf 70925010313297) (lf 70925010313297)) (node (lf 114852565098911132447113276) (lf 7305631313796454940698) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 89464347826474012186542088) (lf 117661167542358) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 9445602264933595545776) (lf 9371954901322555981888) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 66527500738601) (lf 7305703361494888349704) (lf 66527500738601) (lf 66527500738601)) (node (lf 141304358772929) (lf 999887084515360800) (lf 141304358772929) (lf 141304358772929)))))) (node (node (node (node (node (lf 90117) (lf 141304224686273) (lf 8191345248612301635616) (lf 90117)) (node (lf 128104984289445) (lf 136352865214584) (lf 128104984289445) (lf 128104984289445)) (node (lf 1630403) (lf 1008922878186094676) (lf 1630403) (lf 1630403)) (node (lf 136904835916005) (lf 7305757404690416893960) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 918828892453707908) (lf 3424565) (lf 8781650074967428808752) (lf 918828892453707908)) (node (lf 16040583343) (lf 8264952076524132401176) (lf 16040583343) (lf 16040583343)) (node (lf 5839167571) (lf 891811141905858572) (lf 5839167571) (lf 5839167571)) (node (lf 1957999) (lf 6493992581253686394892) (lf 1957999) (lf 1957999))) (node (node (lf 837756402579759250) (lf 3457383) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9076653869361316282518) (lf 9150611967044938924060) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12839366271999406669852) (lf 846766893926080548) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980582645) (lf 127554087092256) (lf 16980582645) (lf 16980582645))) (node (node (lf 106113677910169) (lf 1008913529518686238) (lf 106113677910169) (lf 106113677910169)) (node (lf 139101174472885) (lf 9372080988917983051816) (lf 139101174472885) (lf 139101174472885)) (node (lf 8657838113) (lf 1071984262045827123) (lf 8657838113) (lf 8657838113)) (node (lf 139105067180253) (lf 6493992588950267789338) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1597603) (lf 3514795) (lf 792723699739787300) (lf 1597603)) (node (lf 128655344107682) (lf 1026943873429831776) (lf 128655344107682) (lf 128655344107682)) (node (lf 8486430125394151096454) (lf 1080987070233313366) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803241) (lf 8560280116893024223240) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11879587977) (lf 3178813) (lf 8191345269503022563398) (lf 11879587977)) (node (lf 16174686383) (lf 8265105198911463276568) (lf 16174686383) (lf 16174686383)) (node (lf 16376307922) (lf 12013928496) (lf 16376307922) (lf 16376307922)) (node (lf 9372026984762366017710) (lf 7305757406889440149516) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10478164998020239958042) (lf 3375481) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12953526441) (lf 7084360459103108497438) (lf 12953526441) (lf 12953526441)) (node (lf 9298154428528259072156) (lf 1153057305299779620) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 2023655) (lf 11811815472) (lf 2023655) (lf 2023655))) (node (node (lf 11208532131) (lf 878304193461829676) (lf 11208532131) (lf 11208532131)) (node (lf 8523358271) (lf 8486313017503677579310) (lf 8523358271) (lf 8523358271)) (node (lf 57731139264549) (lf 8707493781512778776584) (lf 57731139264549) (lf 57731139264549)) (node (lf 9445872513899808129212) (lf 8117459189826991996954) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4765048839) (lf 3490073) (lf 990882084149657636) (lf 4765048839)) (node (lf 15906250925) (lf 1135043458626453624) (lf 15906250925) (lf 15906250925)) (node (lf 1925325) (lf 1144050660901109880) (lf 1925325) (lf 1925325)) (node (lf 1941739) (lf 90169349013516) (lf 1941739) (lf 1941739))) (node (node (lf 10671546515) (lf 3211591) (lf 1044956066809086032) (lf 10671546515)) (node (lf 1482931) (lf 9150296715071022415900) (lf 1482931) (lf 1482931)) (node (lf 8120967255) (lf 15972810803) (lf 8120967255) (lf 8120967255)) (node (lf 1153054011731837104) (lf 8191345237617185357836) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1302559) (lf 3211649) (lf 1302559) (lf 1302559)) (node (lf 35738222026805) (lf 9298194927933650157598) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202833862863) (lf 1112516664597741638) (lf 140202833862863) (lf 140202833862863)) (node (lf 8523849851) (lf 120959567364166) (lf 8523849851) (lf 8523849851))) (node (node (lf 125906229469349) (lf 878307492533633076) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325151) (lf 8265006135112823734324) (lf 17114325151) (lf 17114325151)) (node (lf 1099008067021611234) (lf 5903651732698609958920) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 9445881521099733975230) (lf 8781713113267584204826) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11342520455) (lf 3309861) (lf 9445777891021384646692) (lf 11342520455)) (node (lf 8707709976289488437388) (lf 6346436649659320827928) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6375989319) (lf 846751504722788360) (lf 6375989319) (lf 6375989319)) (node (lf 139104396091627) (lf 8117261023746805940236) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 828750302635278472) (lf 3195229) (lf 9445732885811436437596) (lf 828750302635278472)) (node (lf 417831) (lf 7896017197248293535772) (lf 417831) (lf 417831)) (node (lf 14832853203) (lf 1044919782925033498) (lf 14832853203) (lf 14832853203)) (node (lf 2023635) (lf 96767358402586) (lf 2023635) (lf 2023635))) (node (node (lf 1318945) (lf 878288799225069596) (lf 1318945) (lf 1318945)) (node (lf 95507501207548606221221916) (lf 1008916278968844328) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 70925010329693) (lf 129750358917200) (lf 70925010329693) (lf 70925010329693)) (node (lf 68727732019261) (lf 127558247841886) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 15503581351) (lf 109964250579008) (lf 15503581351) (lf 15503581351)) (node (lf 106115691323553) (lf 9298167921729048674362) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108608413863) (lf 9445453616455050592264) (lf 128108608413863) (lf 128108608413863)) (node (lf 14167680482238152835136) (lf 7305757417884556427296) (lf 14167680482238152835136) (lf 14167680482238152835136))))) (node (node (node (node (lf 286727) (lf 141303956119745) (lf 9445723845626832846880) (lf 286727)) (node (lf 128105521225897) (lf 1008922877850550356) (lf 128105521225897) (lf 128105521225897)) (node (lf 21743960068) (lf 1144030867007455316) (lf 21743960068) (lf 21743960068)) (node (lf 132506789404873) (lf 8117459179931387346952) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1695903) (lf 3359031) (lf 8560181066288524214332) (lf 1695903)) (node (lf 35737416622121) (lf 7896044216647034552344) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430134419) (lf 1112510063635562508) (lf 14430134419) (lf 14430134419)) (node (lf 13503584176538449985582) (lf 8117306059743079727116) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 981886983952621714) (lf 3195245) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 3825639449) (lf 1144046257217454108) (lf 3825639449) (lf 3825639449)) (node (lf 123709890977949) (lf 90165322604580) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980549861) (lf 96768029491236) (lf 16980549861) (lf 16980549861))) (node (node (lf 123708011454623) (lf 878296496611885096) (lf 123708011454623) (lf 123708011454623)) (node (lf 103915996946589) (lf 1080966176693501996) (lf 103915996946589) (lf 103915996946589)) (node (lf 141302345490593) (lf 1071986465699643500) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304224719069) (lf 8191093043734633545754) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 2483101701) (lf 3178761) (lf 8781442902787499622436) (lf 2483101701)) (node (lf 26941055082509) (lf 1135030264486920288) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490503816) (lf 9150621011627589025888) (lf 13490503816) (lf 13490503816)) (node (lf 8855486620552901755048) (lf 8560289124092278980616) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5570256915) (lf 3350935) (lf 9445723866517553774662) (lf 5570256915)) (node (lf 132504104607917) (lf 8486511163792654336024) (lf 132504104607917) (lf 132504104607917)) (node (lf 6376054855) (lf 655411) (lf 6376054855) (lf 6376054855)) (node (lf 9372022478413690945710) (lf 8117459182130410602508) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 121506840682651) (lf 3539321) (lf 121506840682651) (lf 121506840682651)) (node (lf 16711622825) (lf 9297969747952281223198) (lf 16711622825) (lf 16711622825)) (node (lf 53332690001951) (lf 990888681219186736) (lf 53332690001951) (lf 53332690001951)) (node (lf 8658034793) (lf 129754184122416) (lf 8658034793) (lf 8658034793))) (node (node (lf 1859747) (lf 963877534184423468) (lf 1859747) (lf 1859747)) (node (lf 4228243487) (lf 8486511175887282241582) (lf 4228243487) (lf 4228243487)) (node (lf 59930430971941) (lf 87970057289736) (lf 59930430971941) (lf 59930430971941)) (node (lf 70927023726687) (lf 990876586591518746) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 11208302727) (lf 3490077) (lf 1153011673150914596) (lf 11208302727)) (node (lf 12684992653) (lf 6198808653873847435288) (lf 12684992653) (lf 12684992653)) (node (lf 1794243) (lf 135800423866400) (lf 1794243) (lf 1794243)) (node (lf 1925347) (lf 9395896332) (lf 1925347) (lf 1925347))) (node (node (lf 18143619768329) (lf 3162443) (lf 1044957166320730192) (lf 18143619768329)) (node (lf 1482805) (lf 900812294920142876) (lf 1482805) (lf 1482805)) (node (lf 6510256153) (lf 17181892736) (lf 6510256153) (lf 6510256153)) (node (lf 1007733) (lf 9445723834631716569100) (lf 1007733) (lf 1007733))) (node (node (lf 86441664369572614550798358) (lf 878296495538143256) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 33539064504365) (lf 6641611585233067819048) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202699612319) (lf 120952453726259) (lf 140202699612319) (lf 140202699612319)) (node (lf 17114833147) (lf 140750776959046) (lf 17114833147) (lf 17114833147))) (node (node (lf 8412526040113757855906) (lf 1026927929504596020) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 35738356162593) (lf 131954818580532) (lf 35738356162593) (lf 35738356162593)) (node (lf 1099008067021611172) (lf 7305604282303086018568) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 70927023841401) (lf 8117306070738196004896) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 13490266249) (lf 3522857) (lf 8117459201921619902512) (lf 13490266249)) (node (lf 11142328850567662002214) (lf 8264898033328603856920) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16040714439) (lf 1071955126732570632) (lf 16040714439) (lf 16040714439)) (node (lf 132507057823917) (lf 8781343810401557757964) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 50029859676187) (lf 3162463) (lf 8781695136252470034526) (lf 50029859676187)) (node (lf 1564857) (lf 7084387479601361141788) (lf 1564857) (lf 1564857)) (node (lf 16846151899) (lf 792721498770374688) (lf 16846151899) (lf 16846151899)) (node (lf 1728691) (lf 120956614574106) (lf 1728691) (lf 1728691))) (node (node (lf 35736342749209) (lf 878307490923020316) (lf 35736342749209) (lf 35736342749209)) (node (lf 95509714830349899516968988) (lf 8412724196293774934056) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 6510338081) (lf 140746078945331) (lf 6510338081) (lf 6510338081)) (node (lf 70926889361469) (lf 130857453863016) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 26940786663433) (lf 1026927930309902400) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115557171361) (lf 954873085050912832) (lf 106115557171361) (lf 106115557171361)) (node (lf 9076843046387410583718) (lf 738665111048454152) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 141304359002337) (lf 8117459193125526880288) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 1204357) (lf 9482770506746634698944) (lf 9445732852826087604256) (lf 1204357)) (node (lf 8560118009301034123400) (lf 1117009268907638868) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 56630687948871) (lf 131956832010342) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608430249) (lf 9445624753240890982408) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1319053) (lf 3506487) (lf 8781641074365243818044) (lf 1319053)) (node (lf 1369129474381430828) (lf 9150422813661565763608) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 696403) (lf 1071933685114978316) (lf 696403) (lf 696403)) (node (lf 132507192090799) (lf 8781388846397831544844) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 51129505521691) (lf 3285391) (lf 51129505521691) (lf 51129505521691)) (node (lf 8120705081) (lf 900812295054360606) (lf 8120705081) (lf 8120705081)) (node (lf 139103322218701) (lf 990882084149420068) (lf 139103322218701) (lf 139103322218701)) (node (lf 16443547829) (lf 120957285662756) (lf 16443547829) (lf 16443547829))) (node (node (lf 15100813469) (lf 954870334661230632) (lf 15100813469) (lf 15100813469)) (node (lf 7084401006900703232156) (lf 9298023798844391161900) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1153045214564941984) (lf 5903588682303826657288) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304224522429) (lf 792718202181648410) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 303109) (lf 3293449) (lf 8781496945983028166692) (lf 303109)) (node (lf 59926672416781) (lf 1135032463510175844) (lf 59926672416781) (lf 59926672416781)) (node (lf 745551) (lf 1144046261780856928) (lf 745551) (lf 745551)) (node (lf 7449976939) (lf 8707908112678497615880) (lf 7449976939) (lf 7449976939))) (node (node (lf 945853788618670227) (lf 3547567) (lf 9445732873716808532038) (lf 945853788618670227)) (node (lf 16174686377) (lf 8486529178191163850776) (lf 16174686377) (lf 16174686377)) (node (lf 1108007568553951430) (lf 14764703795) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303419363561) (lf 8781541968785162420236) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 121506840682637) (lf 3391869) (lf 121506840682637) (lf 121506840682637)) (node (lf 94905178124558541550665754) (lf 1080969474288910366) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 105785658228184424664186958) (lf 990895278289027123) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 136905641238713) (lf 12617121852) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 55528894308389) (lf 1116999921515298860) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575599) (lf 8486529190285791756334) (lf 12953575599) (lf 12953575599)) (node (lf 107598678076773038304280612) (lf 108860778528776) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141304358985967) (lf 1071941381092147226) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1630343) (lf 3178785) (lf 8781641061171104284708) (lf 1630343)) (node (lf 97318390243469) (lf 1080949682676662296) (lf 97318390243469) (lf 97318390243469)) (node (lf 15906611405) (lf 9127223304) (lf 15906611405) (lf 15906611405)) (node (lf 68726792478765) (lf 129751768203276) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 2214797321) (lf 3211601) (lf 1062977062656868432) (lf 2214797321)) (node (lf 103916265447589) (lf 1080956280014962716) (lf 103916265447589) (lf 103916265447589)) (node (lf 1549304248956272664) (lf 792718204798894106) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 111830139851395718072385586) (lf 9445732841830971326476) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12819112095) (lf 954870333587488792) (lf 12819112095) (lf 12819112095)) (node (lf 35738221977645) (lf 8486313014205142695976) (lf 35738221977645) (lf 35738221977645)) (node (lf 8265145767599913156766) (lf 122052099571763) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 17114816747) (lf 15838576720) (lf 17114816747) (lf 17114816747))) (node (node (lf 8412526040113757855876) (lf 1144021519816441908) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 70922862567457) (lf 8265006138411358617658) (lf 70922862567457) (lf 70922862567457)) (node (lf 108203214782563847118798886) (lf 6936696422425988169736) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 70927023808577) (lf 8781388857392947822624) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1155085) (lf 3457327) (lf 990888681219424304) (lf 1155085)) (node (lf 1450159) (lf 900814493674995736) (lf 1450159) (lf 1450159)) (node (lf 1958095) (lf 12013633548) (lf 1958095) (lf 1958095)) (node (lf 139104127590573) (lf 7305631306099873546252) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 85232590957988797898440714) (lf 3318163) (lf 9445804950002544263272) (lf 85232590957988797898440714)) (node (lf 1564851) (lf 1080969474154692636) (lf 1564851) (lf 1564851)) (node (lf 9224371956933029675162) (lf 98417028759584) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8121131093) (lf 140747824168986) (lf 8121131093) (lf 8121131093))) (node (node (lf 10625612834976808796184) (lf 1008913529384468508) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 139101174472891) (lf 9371954888128416448552) (lf 139101174472891) (lf 139101174472891)) (node (lf 6510321745) (lf 999920069864292403) (lf 6510321745) (lf 6510321745)) (node (lf 114852675792889672658419772) (lf 140753461313646) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 31339370061833) (lf 1135014321366990912) (lf 31339370061833) (lf 31339370061833)) (node (lf 141300197695665) (lf 1080987068756918336) (lf 141300197695665) (lf 141300197695665)) (node (lf 66527500755045) (lf 8707601867903835865096) (lf 66527500755045) (lf 66527500755045)) (node (lf 141304358969537) (lf 8781541979780278698016) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 1335431) (lf 3227907) (lf 8781713116566119088160) (lf 1335431)) (node (lf 15772115119) (lf 131955758227542) (lf 15772115119) (lf 15772115119)) (node (lf 1468229559387742214) (lf 8265105231896812109908) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 136904835899593) (lf 1062924286098538504) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1450145) (lf 3440955) (lf 1044943972181082182) (lf 1450145)) (node (lf 132503030849709) (lf 131954818351128) (lf 132503030849709) (lf 132503030849709)) (node (lf 7852499029) (lf 16577200160) (lf 7852499029) (lf 7852499029)) (node (lf 140203907735727) (lf 8117360102938608271372) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 33537319477261) (lf 3391859) (lf 33537319477261) (lf 33537319477261)) (node (lf 12953526453) (lf 9371720695450234617886) (lf 12953526453) (lf 12953526453)) (node (lf 9298167940976811344076) (lf 1112516662316040228) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 974951) (lf 130852890460196) (lf 974951) (lf 974951))) (node (node (lf 123708011454617) (lf 1116999921246863400) (lf 123708011454617) (lf 123708011454617)) (node (lf 1564735) (lf 9298167914032467279916) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 630578719991365640) (lf 15504023779) (lf 15504023779)) (node (lf 139104127525053) (lf 8117414153830718210074) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1105927) (lf 3244301) (lf 8560181053094384680996) (lf 1105927)) (node (lf 59927477723149) (lf 1135033563021803622) (lf 59927477723149) (lf 59927477723149)) (node (lf 1486246157188972554) (lf 1117024664285020260) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 8255299691) (lf 9445795890026731372552) (lf 8255299691) (lf 8255299691))) (node (node (lf 2080563219) (lf 3260741) (lf 8781713137456840015942) (lf 2080563219)) (node (lf 434227) (lf 6641539521041959993372) (lf 434227) (lf 434227)) (node (lf 9076798001593970114710) (lf 15838576691) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 132507057856689) (lf 1044912086343876620) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 990879889489084556) (lf 3359103) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12819325083) (lf 9298167906335885885470) (lf 12819325083) (lf 12819325083)) (node (lf 140202833862875) (lf 108863664291910) (lf 140202833862875) (lf 140202833862875)) (node (lf 1153058410315284664) (lf 129754989428796) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 88255274414891845003001860) (lf 1008913530592428078) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819325087) (lf 8264979113515059462196) (lf 12819325087) (lf 12819325087)) (node (lf 134706081112293) (lf 127552476479496) (lf 134706081112293) (lf 134706081112293)) (node (lf 140204578824383) (lf 8781641055673546145818) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1188972292462395396) (lf 3293473) (lf 8781650068370359042084) (lf 1188972292462395396)) (node (lf 103915460010125) (lf 6641539518842936737816) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695823) (lf 738665109102297096) (lf 1695823) (lf 1695823)) (node (lf 1639378441399517228) (lf 6051225687487578062860) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 828750302635278472) (lf 3342673) (lf 1153052355081388112) (lf 828750302635278472)) (node (lf 1098981675520925874) (lf 900814493943431196) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 8255168603) (lf 98416626106394) (lf 8255168603) (lf 8255168603)) (node (lf 2007251) (lf 8781713105571002810380) (lf 2007251) (lf 2007251))) (node (node (lf 14966579355) (lf 131954482806808) (lf 14966579355) (lf 14966579355)) (node (lf 68723839311901) (lf 900825489865179176) (lf 68723839311901) (lf 68723839311901)) (node (lf 9371950412022486253726) (lf 127551335628880) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9372081034554964132026) (lf 127558113624156) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 6912598055) (lf 131954483085370) (lf 6912598055) (lf 6912598055)) (node (lf 96718788228421268288241712) (lf 1117002671233892410) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 131407277777123) (lf 8191075019440519381000) (lf 131407277777123) (lf 131407277777123)) (node (lf 70926889394241) (lf 8117360113933724549152) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 9887652997285959254020) (lf 3260721) (lf 8191345257408394657840) (lf 9887652997285959254020)) (node (lf 16040452263) (lf 9371720692151699734552) (lf 16040452263) (lf 16040452263)) (node (lf 184724396580942) (lf 738667308125552652) (lf 184724396580942) (lf 184724396580942)) (node (lf 8855504637150434525356) (lf 8560009903114404757516) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 102814874558611) (lf 3391845) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564823) (lf 9298167905236374257692) (lf 1564823) (lf 1564823)) (node (lf 53332555767837) (lf 999887084515123232) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389566517) (lf 108862389141536) (lf 8389566517) (lf 8389566517))) (node (node (lf 10625756967207516209176) (lf 1135014318951071772) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139100906021037) (lf 9150620980841263448104) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332555735073) (lf 1153042459476590643) (lf 53332555735073) (lf 53332555735073)) (node (lf 114852675792886373586534460) (lf 720660608143589402) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 92919941079177) (lf 123158725681248) (lf 92919941079177) (lf 92919941079177)) (node (lf 9445602264933595545760) (lf 9298194946625347829824) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1621361843598311524) (lf 792708306576998408) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 141304224751857) (lf 1044923081460154400) (lf 141304224751857) (lf 141304224751857)))))) (node (node (node (node (node (lf 155653) (lf 141304224555201) (lf 8560280130087163756576) (lf 155653)) (node (lf 101716168319113) (lf 138551888470140) (lf 101716168319113) (lf 101716168319113)) (node (lf 1728707) (lf 131955624050772) (lf 1728707) (lf 1728707)) (node (lf 128108608659657) (lf 8117414143935113560072) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1302663) (lf 3473717) (lf 8781695110963702595632) (lf 1302663)) (node (lf 1450033) (lf 8412526029114077249560) (lf 1450033) (lf 1450033)) (node (lf 14430150867) (lf 1112497969007476748) (lf 14430150867) (lf 14430150867)) (node (lf 69826438291503) (lf 6936714439023520940044) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 981871590655615122) (lf 3539303) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1515577) (lf 9150620974244193681436) (lf 1515577) (lf 1515577)) (node (lf 12839492374438441861148) (lf 1112492473059868708) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16712114405) (lf 129753110380576) (lf 16712114405) (lf 16712114405))) (node (node (lf 123705863954585) (lf 131954482855966) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115557073053) (lf 8264952087519248678956) (lf 106115557073053) (lf 106115557073053)) (node (lf 70925010214945) (lf 1112519965414375528) (lf 70925010214945) (lf 70925010214945)) (node (lf 139105067180221) (lf 6936714446720102334490) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 873787397950718084) (lf 3547567) (lf 8117360116132747804708) (lf 873787397950718084)) (node (lf 128655344124066) (lf 1035951072684589152) (lf 128655344124066) (lf 128655344124066)) (node (lf 8486466157489704943750) (lf 9150593984532266614870) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789159081) (lf 8707854069482969071624) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 96767761809544) (lf 3277117) (lf 8560280150977884684358) (lf 96767761809544)) (node (lf 106114751766697) (lf 8412679151501408124952) (lf 106114751766697) (lf 106114751766697)) (node (lf 134155184283858) (lf 16577331248) (lf 134155184283858) (lf 134155184283858)) (node (lf 8855513644349823500462) (lf 8117414146134136815628) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10478164998020239958028) (lf 3408249) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12953526425) (lf 8264952079822667284510) (lf 12953526425) (lf 12953526425)) (node (lf 9298167940976408625308) (lf 846773490995847216) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2023639) (lf 120958090969136) (lf 2023639) (lf 2023639))) (node (node (lf 1351843) (lf 878307491996762156) (lf 1351843) (lf 1351843)) (node (lf 4228341807) (lf 8264979110216524578862) (lf 4228341807) (lf 4228341807)) (node (lf 7315693667) (lf 8781280757807751200776) (lf 7315693667) (lf 7315693667)) (node (lf 9335178535360133824700) (lf 8560181047596826542106) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 9666409167489918369799) (lf 3162395) (lf 999889283538616356) (lf 9666409167489918369799)) (node (lf 12684992677) (lf 1144050657881211000) (lf 12684992677) (lf 12684992677)) (node (lf 1695939) (lf 1144052859924365436) (lf 1695939) (lf 1695939)) (node (lf 16040943843) (lf 96766418878476) (lf 16040943843) (lf 16040943843))) (node (node (lf 14429642899) (lf 3227975) (lf 1062970465587003472) (lf 14429642899)) (node (lf 1532083) (lf 9297870667660967264284) (lf 1532083) (lf 1532083)) (node (lf 6510272537) (lf 15972884590) (lf 6510272537) (lf 6510272537)) (node (lf 1153054011731804336) (lf 8560280119092047478796) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 52229017165851) (lf 3277185) (lf 52229017165851) (lf 52229017165851)) (node (lf 35738222026797) (lf 9298275992726942973982) (lf 35738222026797) (lf 35738222026797)) (node (lf 140202833862815) (lf 1112518863621029958) (lf 140202833862815) (lf 140202833862815)) (node (lf 8389615675) (lf 122059079008326) (lf 8389615675) (lf 8389615675))) (node (node (lf 125906229502117) (lf 109964250480692) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581121) (lf 1080969475765305396) (lf 1581121) (lf 1581121)) (node (lf 1062977070778040484) (lf 6051225685288554807304) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 9445881518900173848766) (lf 6493992592248802672672) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 13490004101) (lf 3375401) (lf 9445795905419894161444) (lf 13490004101)) (node (lf 1433647) (lf 6641584554839210524696) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 1112492471180820488) (lf 7449731143) (lf 7449731143)) (node (lf 139104127639781) (lf 8191048000041778364428) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 101165808427144) (lf 3244381) (lf 8781695135152958406748) (lf 101165808427144)) (node (lf 417815) (lf 8264952078723155656732) (lf 417815) (lf 417815)) (node (lf 16846135515) (lf 1071941381091909658) (lf 16846135515) (lf 16846135515)) (node (lf 2056419) (lf 103364428267546) (lf 2056419) (lf 2056419))) (node (node (lf 18144022470681) (lf 878294296783290396) (lf 18144022470681) (lf 18144022470681)) (node (lf 95509714830349899919687724) (lf 131954818482216) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 53332690051105) (lf 135805524607056) (lf 53332690051105) (lf 53332690051105)) (node (lf 70926889558109) (lf 129757271130206) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 8486285992611741450374) (lf 954870336271843392) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197744817) (lf 9371954898024021098554) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407143526599) (lf 6493992579054663139336) (lf 131407143526599) (lf 131407143526599)) (node (lf 14167680481138641207360) (lf 8117414157129253093408) (lf 14167680481138641207360) (lf 14167680481138641207360))))) (node (node (node (node (lf 286739) (lf 141303419248833) (lf 8560289137286418513952) (lf 286739)) (node (lf 6789194545579406164104) (lf 1026937276360065108) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 21744091140) (lf 1008923977697722454) (lf 21744091140) (lf 21744091140)) (node (lf 132506789404841) (lf 8191246156226359771144) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1695919) (lf 3408183) (lf 8707755018878469062716) (lf 1695919)) (node (lf 35737416605737) (lf 8264979098121896673304) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698569875) (lf 1112516660705427468) (lf 14698569875) (lf 14698569875)) (node (lf 13503584176538181550126) (lf 8191093036038052151308) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1286173) (lf 3244397) (lf 1286173) (lf 1286173)) (node (lf 8120639541) (lf 9298275991627431346204) (lf 8120639541) (lf 8120639541)) (node (lf 139103053766813) (lf 98417297195044) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980549845) (lf 103365099356196) (lf 16980549845) (lf 16980549845))) (node (node (lf 106113677893785) (lf 878300894658461736) (lf 106113677893785) (lf 106113677893785)) (node (lf 139100905971885) (lf 9371783753541599313964) (lf 139100905971885) (lf 139100905971885)) (node (lf 141302345474209) (lf 1153057310131617900) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304224719037) (lf 8781388854094412939290) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 73733) (lf 3211529) (lf 7305757420083579682852) (lf 73733)) (node (lf 59926672416805) (lf 1144037463741677664) (lf 59926672416805) (lf 59926672416805)) (node (lf 127556839325832) (lf 9298194964217533874272) (lf 127556839325832) (lf 127556839325832)) (node (lf 9150634525732254580904) (lf 8707863076682223829000) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10403111059) (lf 3408193) (lf 8560289158177139441734) (lf 10403111059)) (node (lf 16174686381) (lf 1080987066072563736) (lf 16174686381) (lf 16174686381)) (node (lf 52232641470535) (lf 1466448) (lf 52232641470535) (lf 52232641470535)) (node (lf 132507192107241) (lf 8191246158425383026700) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 103914386186381) (lf 3187075) (lf 103914386186381) (lf 103914386186381)) (node (lf 16711622809) (lf 7084387480700872769566) (lf 16711622809) (lf 16711622809)) (node (lf 69825498701855) (lf 999895880608145456) (lf 69825498701855) (lf 69825498701855)) (node (lf 113643749955258445950943288) (lf 130853695766576) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1351717) (lf 1008913530458210348) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 1080987067548958766) (lf 8523341871) (lf 8523341871)) (node (lf 7047258149) (lf 90169080578056) (lf 7047258149) (lf 7047258149)) (node (lf 70927023726655) (lf 999883785980477466) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 13355786375) (lf 3359007) (lf 8191345250811324891172) (lf 13355786375)) (node (lf 15906349229) (lf 6862891440528599253016) (lf 15906349229) (lf 15906349229)) (node (lf 1925315) (lf 135804450734131) (lf 1925315) (lf 1925315)) (node (lf 2056427) (lf 120955675049996) (lf 2056427) (lf 2056427))) (node (node (lf 2214797335) (lf 3195211) (lf 1062971565098647632) (lf 2214797335)) (node (lf 93091568025198314593337380) (lf 8264898035527627112476) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8120868889) (lf 720660606197432346) (lf 8120868889) (lf 8120868889)) (node (lf 958515) (lf 8560289126291302236172) (lf 958515) (lf 958515))) (node (node (lf 10551960982613844549654) (lf 878304192119652376) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 33539064504349) (lf 8264925063722461151272) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202699579551) (lf 120958292295760) (lf 140202699579551) (lf 140202699579551)) (node (lf 16980599019) (lf 14764703824) (lf 16980599019) (lf 16980599019))) (node (node (lf 8412490009117514285188) (lf 131954483036212) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738222010417) (lf 9298167918430513791028) (lf 35738222010417) (lf 35738222010417)) (node (lf 1892455) (lf 693629114774667272) (lf 1892455) (lf 1892455)) (node (lf 70927023841377) (lf 8191093047033168429088) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 7379454317793297612932) (lf 3359023) (lf 8191246178216592326704) (lf 7379454317793297612932)) (node (lf 11142328850567662002214) (lf 8486258962213521129496) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1695943) (lf 1153019920025387016) (lf 1695943) (lf 1695943)) (node (lf 139104396091565) (lf 6051252709085342334988) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 85231410240267290920763402) (lf 3211615) (lf 8781713150650979549278) (lf 85231410240267290920763402)) (node (lf 1515687) (lf 7896071240443822080028) (lf 1515687) (lf 1515687)) (node (lf 14967070875) (lf 846764694902824992) (lf 14967070875) (lf 14967070875)) (node (lf 9224480056518695862450) (lf 122056126218266) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 53330676293663) (lf 109964250284060) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557187765) (lf 8486511172588747358248) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010329681) (lf 140749501890640) (lf 70925010329681) (lf 70925010329681)) (node (lf 68727329366109) (lf 140753058660456) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 26940786647049) (lf 1035935129564659776) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115557105825) (lf 1008916280579457088) (lf 106115557105825) (lf 106115557105825)) (node (lf 9076870068535266164902) (lf 8117306057544056471560) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141304359002305) (lf 8191246169420499304480) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 1335429) (lf 9482770504547611443392) (lf 8707908125872637149216) (lf 1335429)) (node (lf 8560118009301034107016) (lf 1135023667417153620) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1468229559387799623) (lf 136355549610104) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 136905372803301) (lf 990866690986868744) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1450125) (lf 3522871) (lf 8781713131959281877052) (lf 1450125)) (node (lf 1369129474381414440) (lf 9297996766251510611992) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 6241820755) (lf 10335182874) (lf 6241820755) (lf 6241820755)) (node (lf 140203907735783) (lf 9445471633052583362572) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 33537051025421) (lf 3309935) (lf 33537051025421) (lf 33537051025421)) (node (lf 3825541145) (lf 8264898036627138740254) (lf 3825541145) (lf 3825541145)) (node (lf 123709890863261) (lf 990882085961695268) (lf 123709890863261) (lf 123709890863261)) (node (lf 16443416757) (lf 122056797306916) (lf 16443416757) (lf 16443416757))) (node (node (lf 123708011454621) (lf 1008913530189774888) (lf 123708011454621) (lf 123708011454621)) (node (lf 9298023808194401632412) (lf 9371810775139363586092) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 140752589668512) (lf 6051162634893771505672) (lf 140752589668512) (lf 140752589668512)) (node (lf 139104664527069) (lf 8117360110635189665818) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 11074084997) (lf 3326217) (lf 891802891542118436) (lf 11074084997)) (node (lf 33538124849165) (lf 1144039662764933220) (lf 33538124849165) (lf 33538124849165)) (node (lf 876623) (lf 9372063005305799114848) (lf 876623) (lf 876623)) (node (lf 7315742819) (lf 8781695088973470040072) (lf 7315742819) (lf 7315742819))) (node (node (lf 1237015) (lf 3178821) (lf 8707908146763358076998) (lf 1237015)) (node (lf 16174817457) (lf 9150620972045170425880) (lf 16174817457) (lf 16174817457)) (node (lf 1108007568553951382) (lf 14765416540) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 132507192074417) (lf 9445624755439914237964) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 121508719763613) (lf 3416479) (lf 121508719763613) (lf 121508719763613)) (node (lf 12819341499) (lf 8412724190796216795166) (lf 12819341499) (lf 12819341499)) (node (lf 105784551419033653416149022) (lf 999902477677985843) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141303956185273) (lf 120958896275516) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 55528894341157) (lf 1144021519279570988) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575583) (lf 9150620984139798331438) (lf 12953575583) (lf 12953575583)) (node (lf 130307766132963) (lf 9127460872) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304358887647) (lf 1153006175592775706) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 13355901063) (lf 3211553) (lf 9445723847825856102436) (lf 13355901063)) (node (lf 130304007577765) (lf 9297861658262689251352) (lf 130304007577765) (lf 130304007577765)) (node (lf 14832738445) (lf 9127780360) (lf 14832738445) (lf 14832738445)) (node (lf 68726792429613) (lf 130851279847436) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 3825475609) (lf 3244369) (lf 1153049056546455632) (lf 3825475609)) (node (lf 134702859460773) (lf 9150341751067296202780) (lf 134702859460773) (lf 134702859460773)) (node (lf 1794139) (lf 846761396367941658) (lf 1794139) (lf 1794139)) (node (lf 2023669) (lf 8707908114877520871436) (lf 2023669) (lf 2023669))) (node (node (lf 14966595743) (lf 963877532842246168) (lf 14966595743) (lf 14966595743)) (node (lf 35738221977629) (lf 9150395800859894513704) (lf 35738221977629) (lf 35738221977629)) (node (lf 9371954918371161194654) (lf 122057803939920) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 17114816731) (lf 15972810832) (lf 17114816731) (lf 17114816731))) (node (node (lf 1368103) (lf 878307492936286266) (lf 1368103) (lf 1368103)) (node (lf 70922862534689) (lf 1080969476167958586) (lf 70922862534689) (lf 70922862534689)) (node (lf 108203214755541699262988326) (lf 7305631303900850290696) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 70927023611969) (lf 9445471644047699640352) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1206980094170578948) (lf 3178801) (lf 1044931877553176624) (lf 1206980094170578948)) (node (lf 16040468655) (lf 8264916047727113371672) (lf 16040468655) (lf 16040468655)) (node (lf 184724396580942) (lf 9396215820) (lf 184724396580942) (lf 184724396580942)) (node (lf 139104127393965) (lf 720652911562194956) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 85232590957989897410068490) (lf 3342687) (lf 9445804952201567518828) (lf 85232590957989897410068490)) (node (lf 1466535) (lf 9298023790048298139676) (lf 1466535) (lf 1466535)) (node (lf 1810525) (lf 87968916832288) (lf 1810525) (lf 1810525)) (node (lf 8121131061) (lf 90170691190816) (lf 8121131061) (lf 8121131061))) (node (node (lf 10625756950164884652056) (lf 1026927927893983260) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 103916399665309) (lf 1080989266169593896) (lf 103916399665309) (lf 103916399665309)) (node (lf 8657838173) (lf 999920071542030428) (lf 8657838173) (lf 8657838173)) (node (lf 114852675792889672658288700) (lf 6051252716781923729434) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 57727649128457) (lf 1144021520621748288) (lf 57727649128457) (lf 57727649128457)) (node (lf 141300197695649) (lf 9150593972437638709312) (lf 141300197695649) (lf 141300197695649)) (node (lf 57731273498665) (lf 8781388844198808289288) (lf 57731273498665) (lf 57731273498665)) (node (lf 141304358904033) (lf 9445624766435030515744) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 9445804910420125663264) (lf 1597575)) (node (lf 102266259734690) (lf 1117010368419266646) (lf 102266259734690) (lf 102266259734690)) (node (lf 127008023060679) (lf 9150548947436481200212) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835899561) (lf 1071931485487497224) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10805682313) (lf 3473723) (lf 1062958370958999622) (lf 10805682313)) (node (lf 11879702697) (lf 7896161310237346398232) (lf 11879702697) (lf 11879702697)) (node (lf 134155184283858) (lf 11006271524) (lf 134155184283858) (lf 134155184283858)) (node (lf 132507191861423) (lf 8191147079233580695564) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 51129505521677) (lf 3473779) (lf 51129505521677) (lf 51129505521677)) (node (lf 12416622761) (lf 8264925058224903012382) (lf 12416622761) (lf 12416622761)) (node (lf 8265136760400524181660) (lf 1071946878650048548) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 974935) (lf 140748495257636) (lf 974935) (lf 974935))) (node (node (lf 15101075617) (lf 1135014319756378152) (lf 15101075617) (lf 15101075617)) (node (lf 4362592315) (lf 9371954890327439704108) (lf 4362592315) (lf 4362592315)) (node (lf 15504007331) (lf 8117197971152999383048) (lf 15504007331) (lf 15504007331)) (node (lf 9445872513900345131228) (lf 8560136011600552755226) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1543577607) (lf 3260685) (lf 8707755005684329529380) (lf 1543577607)) (node (lf 11879686309) (lf 136355549569144) (lf 11879686309) (lf 11879686309)) (node (lf 1695949) (lf 1117024664419237990) (lf 1695949) (lf 1695949)) (node (lf 16040960235) (lf 9445804897225986129928) (lf 16040960235) (lf 16040960235))) (node (node (lf 5838725143) (lf 3293509) (lf 9445795924111591833670) (lf 5838725143)) (node (lf 483379) (lf 6862900449926877265948) (lf 483379) (lf 483379)) (node (lf 6510272597) (lf 15839158380) (lf 6510272597) (lf 6510272597)) (node (lf 141303419347121) (lf 1062926485121794060) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 990895282853224602) (lf 3383707) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 16845856923) (lf 9371954882630858309662) (lf 16845856923) (lf 16845856923)) (node (lf 123710025195679) (lf 108859637760070) (lf 123710025195679) (lf 123710025195679)) (node (lf 1121531563521933496) (lf 130854501072956) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 88255274414894044026257412) (lf 1116999921649516590) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325179) (lf 1080966177230372916) (lf 17114325179) (lf 17114325179)) (node (lf 130307766132901) (lf 129751499767816) (lf 130307766132901) (lf 130307766132901)) (node (lf 140203773386943) (lf 9445723842328297963546) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1188972293469052934) (lf 3326241) (lf 9445732855025110859812) (lf 1188972293469052934)) (node (lf 130304812884133) (lf 8412426949922274918424) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436465223) (lf 806234502379896840) (lf 5436465223) (lf 5436465223)) (node (lf 13429788191944845590572) (lf 6936669403027247153164) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 87971199107208) (lf 3211609) (lf 8560289170271767347292) (lf 87971199107208)) (node (lf 1098979476296319140) (lf 9371720694350722990108) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6376087579) (lf 135800021450778) (lf 6376087579) (lf 6376087579)) (node (lf 2007219) (lf 9445804899425009385484) (lf 2007219) (lf 2007219))) (node (node (lf 14966579351) (lf 1116999920173121560) (lf 14966579351) (lf 14966579351)) (node (lf 68723570810925) (lf 8265006128515753967656) (lf 68723570810925) (lf 68723570810925)) (node (lf 1843297) (lf 135805256138832) (lf 1843297) (lf 1843297)) (node (lf 2072701) (lf 129757136912476) (lf 2072701) (lf 2072701))) (node (node (lf 11745435815) (lf 1116999922454822970) (lf 11745435815) (lf 11745435815)) (node (lf 96718788228421268288241696) (lf 8412724206189379584058) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 128108608643271) (lf 8560009900915381501960) (lf 128108608643271) (lf 128108608643271)) (node (lf 70926620958785) (lf 8191147090228696973344) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 10537246853) (lf 3309873) (lf 8560280138883256778800) (lf 10537246853)) (node (lf 1564847) (lf 6862972505321892069400) (lf 1564847) (lf 1564847)) (node (lf 184724396580942) (lf 806234502648332300) (lf 184724396580942) (lf 184724396580942)) (node (lf 9298240007368015970476) (lf 8707583855704349605900) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 102815008776339) (lf 3457381) (lf 102815008776339) (lf 102815008776339)) (node (lf 2023615) (lf 9371954881531346681884) (lf 2023615) (lf 2023615)) (node (lf 68725987057693) (lf 1044923081459916832) (lf 68725987057693) (lf 68725987057693)) (node (lf 7852564565) (lf 10738073632) (lf 7852564565) (lf 7852564565))) (node (node (lf 10805829789) (lf 1144021518205829148) (lf 10805829789) (lf 10805829789)) (node (lf 139100906021021) (lf 1117024660258488360) (lf 139100906021021) (lf 139100906021021)) (node (lf 70925010313249) (lf 1153057309057876060) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304224768237) (lf 8117288053041151606810) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 128104447402149) (lf 125357748936804) (lf 128104447402149) (lf 128104447402149)) (node (lf 9445602264933595480224) (lf 1117024661869101120) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1621353597059760168) (lf 8117360100739585015816) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 141304224751841) (lf 1062937480238071840) (lf 141304224751841) (lf 141304224751841)))))) (node (node (node (node (node (lf 90119) (lf 141303956250849) (lf 8707854082677108604960) (lf 90119)) (node (lf 128105521160357) (lf 139651400097918) (lf 128105521160357) (lf 128105521160357)) (node (lf 1859779) (lf 1117009269243183188) (lf 1859779) (lf 1859779)) (node (lf 128108608659625) (lf 8560136001704948105224) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1433735) (lf 3506485) (lf 8117459208518689669180) (lf 1433735)) (node (lf 26941189365801) (lf 8486313005409049673752) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295916691) (lf 98415686582284) (lf 14295916691) (lf 14295916691)) (node (lf 13503584176538450182222) (lf 7305649320498383061004) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 981886983952629915) (lf 3309929) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4362543157) (lf 9298194926834138529820) (lf 4362543157) (lf 4362543157)) (node (lf 12839492374438441811996) (lf 891811143516471332) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16712114389) (lf 130852622024736) (lf 16712114389) (lf 16712114389))) (node (node (lf 12953329823) (lf 1116999920575774750) (lf 12953329823) (lf 12953329823)) (node (lf 139101174472877) (lf 1080962878158569516) (lf 139101174472877) (lf 139101174472877)) (node (lf 141302345490653) (lf 1153049059969204328) (lf 141302345490653) (lf 141302345490653)) (node (lf 139105067049149) (lf 738675006653104154) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1089541) (lf 3383707) (lf 8191147092427720228900) (lf 1089541)) (node (lf 1417261) (lf 131956429316192) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 9150621006130030886998) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835670185) (lf 8781641045777941495816) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1204243) (lf 3309885) (lf 8707854103567829532742) (lf 1204243)) (node (lf 11879686313) (lf 1080981568514342936) (lf 11879686313) (lf 11879686313)) (node (lf 16376365269) (lf 12616958003) (lf 16376365269) (lf 16376365269)) (node (lf 9372026984762365821102) (lf 8781496932788888633356) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 88521223397517) (lf 3424633) (lf 88521223397517) (lf 88521223397517)) (node (lf 16711688377) (lf 8412526032412612132894) (lf 16711688377) (lf 16711688377)) (node (lf 1826911) (lf 96762392371248) (lf 1826911) (lf 1826911)) (node (lf 2039929) (lf 122057602613296) (lf 2039929) (lf 2039929))) (node (node (lf 15235063971) (lf 109964250415148) (lf 15235063971) (lf 15235063971)) (node (lf 4228341791) (lf 9150422825756193669166) (lf 4228341791) (lf 4228341791)) (node (lf 6778806309) (lf 9445363544462503018504) (lf 6778806309) (lf 6778806309)) (node (lf 9445872510601273245884) (lf 8707755000186771390490) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1122439) (lf 3195163) (lf 1062939679261327396) (lf 1122439)) (node (lf 11611185293) (lf 1144052856904466556) (lf 11611185293) (lf 11611185293)) (node (lf 1794255) (lf 135798813253640) (lf 1794255) (lf 1794255)) (node (lf 16846282987) (lf 103363488743436) (lf 16846282987) (lf 16846282987))) (node (node (lf 14429708439) (lf 3260743) (lf 1071977664975962192) (lf 14429708439)) (node (lf 1466531) (lf 6641584557038233780252) (lf 1466531) (lf 1466531)) (node (lf 8120885273) (lf 17180917811) (lf 8120885273) (lf 8120885273)) (node (lf 1153054011597586608) (lf 8707854071681992327180) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 52229017165847) (lf 3309953) (lf 52229017165847) (lf 52229017165847)) (node (lf 35738222026781) (lf 7084324435803647606824) (lf 35738222026781) (lf 35738222026781)) (node (lf 140202699612375) (lf 1112519963132674118) (lf 140202699612375) (lf 140202699612375)) (node (lf 8523833435) (lf 129755660517446) (lf 8523833435) (lf 8523833435))) (node (node (lf 125906229436549) (lf 954870335466537012) (lf 125906229436549) (lf 125906229436549)) (node (lf 35738356260913) (lf 9371810779537410097204) (lf 35738356260913) (lf 35738356260913)) (node (lf 1099005867797004452) (lf 6493947543058389352456) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 9408965512754617893054) (lf 7305649331493499338784) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11342651529) (lf 3408169) (lf 8707709976285125509168) (lf 11342651529)) (node (lf 61027123601455) (lf 6862945483724127797272) (lf 61027123601455) (lf 61027123601455)) (node (lf 7449862223) (lf 74774777298952) (lf 7449862223) (lf 7449862223)) (node (lf 139104127639725) (lf 8559982881516640485388) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1269787) (lf 3277149) (lf 8781713149551467921500) (lf 1269787)) (node (lf 93696104730989123072213014) (lf 8486313007608072929308) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14832853147) (lf 1153006175592538138) (lf 14832853147) (lf 14832853147)) (node (lf 2056403) (lf 108861986488346) (lf 2056403) (lf 2056403))) (node (node (lf 35736342749213) (lf 878300893853155356) (lf 35736342749213) (lf 35736342749213)) (node (lf 95509714830349899919622172) (lf 1135017068535447592) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 6510338129) (lf 130853897093200) (lf 6510338129) (lf 6510338129)) (node (lf 70926889492573) (lf 130856782774366) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1384489) (lf 963877535526600768) (lf 1384489) (lf 1384489)) (node (lf 141300197744801) (lf 9150611983537613340730) (lf 141300197744801) (lf 141300197744801)) (node (lf 9076870068535266394310) (lf 6936714436824497684488) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 141304359002361) (lf 8781496943784004911136) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 9518673074317735018500) (lf 9482770506747171700960) (lf 8707863089876363362336) (lf 9518673074317735018500)) (node (lf 8560081976655523119240) (lf 1035944475614822484) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 178127595274244) (lf 131956429357152) (lf 178127595274244) (lf 178127595274244)) (node (lf 136904835915977) (lf 8707754990291166740488) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 113261375897734) (lf 3424567) (lf 8781541995173441486908) (lf 113261375897734)) (node (lf 11215908654132681343016) (lf 8412553050711841521688) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8043744303020015894674) (lf 1071933684510515212) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507192090855) (lf 8560027917512914272268) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 18143888236557) (lf 3260781) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362543145) (lf 9372080982320913285148) (lf 4362543145) (lf 4362543145)) (node (lf 139103322218709) (lf 90167940087844) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980549813) (lf 108862657576996) (lf 16980549813) (lf 16980549813))) (node (node (lf 123705863938201) (lf 878307491728326696) (lf 123705863938201) (lf 123705863938201)) (node (lf 139100905971869) (lf 8265006130714777223212) (lf 139100905971869) (lf 139100905971869)) (node (lf 140752589668572) (lf 76974940848136) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304224653533) (lf 9445471640749164757018) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 2483134469) (lf 3227913) (lf 8117414159328276348964) (lf 2483134469)) (node (lf 33538393350157) (lf 131956697751652) (lf 33538393350157) (lf 33538393350157)) (node (lf 127556839325832) (lf 1117024664016584800) (lf 127556839325832) (lf 127556839325832)) (node (lf 9150666052578913616040) (lf 8781650052977196253192) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 14161207443) (lf 3440961) (lf 8707863110767084290118) (lf 14161207443)) (node (lf 12953460905) (lf 9150593950447406153752) (lf 12953460905) (lf 12953460905)) (node (lf 122609976631495) (lf 974928) (lf 122609976631495) (lf 122609976631495)) (node (lf 141303419363565) (lf 8560181039900245147660) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 121506572230797) (lf 3219847) (lf 121506572230797) (lf 121506572230797)) (node (lf 1531963) (lf 8412553054010376405022) (lf 1531963) (lf 1531963)) (node (lf 69825364451415) (lf 1071955129416925232) (lf 69825364451415) (lf 69825364451415)) (node (lf 141303956283625) (lf 140749300564016) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 29140078370853) (lf 1026927928967725100) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341855) (lf 9298167915131978907694) (lf 8523341855) (lf 8523341855)) (node (lf 7852630117) (lf 96766150443016) (lf 7852630117) (lf 7852630117)) (node (lf 115457138711704186634747966) (lf 1044919782925271066) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1237127) (lf 3440927) (lf 8560280132286187012132) (lf 1237127)) (node (lf 15906218125) (lf 7895909108658213191704) (lf 15906218125) (lf 15906218125)) (node (lf 1925339) (lf 806221308240166920) (lf 1925339) (lf 1925339)) (node (lf 1941613) (lf 122055186694156) (lf 1941613) (lf 1941613))) (node (node (lf 1677910025) (lf 3342667) (lf 1071978764487606352) (lf 1677910025)) (node (lf 11363716799950966136882) (lf 8412471988117571960860) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8120967193) (lf 738675004706947098) (lf 8120967193) (lf 8120967193)) (node (lf 1007715) (lf 8707863078881247084556) (lf 1007715) (lf 1007715))) (node (node (lf 88521357615255) (lf 878307490654584856) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723570860085) (lf 9150368779262130241576) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699514015) (lf 120954265763920) (lf 140202699514015) (lf 140202699514015)) (node (lf 16980599003) (lf 14898937936) (lf 16980599003) (lf 16980599003))) (node (node (lf 8412526037914533249156) (lf 1116999922052169780) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 35738221944865) (lf 9371954894725486215220) (lf 35738221944865) (lf 35738221944865)) (node (lf 61029942616135) (lf 8117261021547782684680) (lf 61029942616135) (lf 61029942616135)) (node (lf 70927023841345) (lf 8560027928508030550048) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 106507) (lf 3408175) (lf 8560181059691454447664) (lf 106507)) (node (lf 1360147564766552102) (lf 9150341748868272947224) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 16040845519) (lf 1153057303420731400) (lf 16040845519) (lf 16040845519)) (node (lf 132507057627309) (lf 6493974566855176880140) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 85232590831888008332066826) (lf 3244383) (lf 9445804944504986124382) (lf 85232590831888008332066826)) (node (lf 1515671) (lf 8265006121918684200988) (lf 1515671) (lf 1515671)) (node (lf 14698569883) (lf 1112497970349654048) (lf 14698569883) (lf 14698569883)) (node (lf 8389599349) (lf 129752707727386) (lf 8389599349) (lf 8389599349))) (node (node (lf 35736342732825) (lf 954870333855924252) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557187757) (lf 9150593959243499175976) (lf 106115557187757) (lf 106115557187757)) (node (lf 53332689952801) (lf 140746079264848) (lf 53332689952801) (lf 53332689952801)) (node (lf 68726792364093) (lf 130857722298476) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 57727649128485) (lf 131954483134528) (lf 57727649128485) (lf 57727649128485)) (node (lf 141300197728433) (lf 131954818678848) (lf 141300197728433) (lf 141300197728433)) (node (lf 9076870067985174806694) (lf 8191093033839028895752) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141304358969585) (lf 8560181050895361425440) (lf 141304358969585) (lf 141304358969585))))) (node (node (node (node (lf 1597573) (lf 9482761497348356702400) (lf 8781695102167609573408) (lf 1597573)) (node (lf 12550791341) (lf 1144030866671910996) (lf 12550791341) (lf 12550791341)) (node (lf 1468220762757849094) (lf 138554572865660) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 132506789388489) (lf 999873890375827464) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1319049) (lf 3359035) (lf 990900775847329862) (lf 1319049)) (node (lf 106114751783085) (lf 8265006119719660945432) (lf 106114751783085) (lf 106114751783085)) (node (lf 761941) (lf 10737836064) (lf 761941) (lf 761941)) (node (lf 132507192058031) (lf 7305703363693911605260) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 51129237069837) (lf 3482023) (lf 51129237069837) (lf 51129237069837)) (node (lf 8120639529) (lf 9150341752166807830558) (lf 8120639529) (lf 8120639529)) (node (lf 139103322218653) (lf 999889283538378788) (lf 139103322218653) (lf 139103322218653)) (node (lf 991351) (lf 127554355527716) (lf 991351) (lf 991351))) (node (node (lf 12953329817) (lf 1026927928699289640) (lf 12953329817) (lf 12953329817)) (node (lf 9298010295745849426076) (lf 954873083708735532) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 140752589652128) (lf 6936606350433440595976) (lf 140752589652128) (lf 140752589652128)) (node (lf 139104664527037) (lf 8191147086930162090010) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 11074117765) (lf 3178765) (lf 8117459195324550135844) (lf 11074117765)) (node (lf 59927477723173) (lf 131956831969382) (lf 59927477723173) (lf 59927477723173)) (node (lf 647179) (lf 1080990369707769956) (lf 647179) (lf 647179)) (node (lf 8255283307) (lf 9445777875628221857800) (lf 8255283307) (lf 8255283307))) (node (node (lf 2080579607) (lf 3195205) (lf 8781695123058330501190) (lf 2080579607)) (node (lf 8855301943827497320616) (lf 9298194924635115274264) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1108003719927611542) (lf 14898937907) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141303419363505) (lf 990868890010124300) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 121508719730829) (lf 3441021) (lf 121508719730829) (lf 121508719730829)) (node (lf 12685107355) (lf 8486511167091189219358) (lf 12685107355) (lf 12685107355)) (node (lf 105785658228184424664121374) (lf 1071960072789655603) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 1153058410315284712) (lf 122058407919676) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 88253503491431971867082756) (lf 878307492130979886) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114341567) (lf 9298194936729743179822) (lf 17114341567) (lf 17114341567)) (node (lf 128108474425509) (lf 120955406614536) (lf 128108474425509) (lf 128108474425509)) (node (lf 141304358887615) (lf 8560280126788628873242) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1122313) (lf 3244321) (lf 8560289139485441769508) (lf 1122313)) (node (lf 130304812916909) (lf 6198817661073102192664) (lf 130304812916909) (lf 130304812916909)) (node (lf 15906480269) (lf 16577003528) (lf 15906480269) (lf 15906480269)) (node (lf 1639378441399517284) (lf 140746884644876) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 3825410057) (lf 3260753) (lf 1071986461069115472) (lf 3825410057)) (node (lf 846777897163571364) (lf 9297915703657241051164) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 6376104027) (lf 846761400327438362) (lf 6376104027) (lf 6376104027)) (node (lf 2056437) (lf 8781695091172493295628) (lf 2056437) (lf 2056437))) (node (node (lf 10671579287) (lf 1008913529116033048) (lf 10671579287) (lf 10671579287)) (node (lf 68723839311925) (lf 8264979106917989695528) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371954918371161129118) (lf 135804584968272) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 17114816699) (lf 17180917840) (lf 17114816699) (lf 17114816699))) (node (node (lf 3154452519) (lf 109964250529850) (lf 3154452519) (lf 3154452519)) (node (lf 70922862469153) (lf 1008916280176803898) (lf 70922862469153) (lf 70922862469153)) (node (lf 108203214782563847118569510) (lf 720650712538939400) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 70926889590881) (lf 7305703374689027883040) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1206988890263601156) (lf 3211569) (lf 1062946276331094064) (lf 1206988890263601156)) (node (lf 16040468655) (lf 8486276976612030644248) (lf 16040468655) (lf 16040468655)) (node (lf 184724396580942) (lf 16577036300) (lf 184724396580942) (lf 184724396580942)) (node (lf 9298240007368016167116) (lf 8117288045344570212364) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 102815008792731) (lf 3514795) (lf 102815008792731) (lf 102815008792731)) (node (lf 1466519) (lf 9298122869240100470812) (lf 1466519) (lf 1466519)) (node (lf 51133398294557) (lf 135800424103968) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389566565) (lf 96767761055776) (lf 8389566565) (lf 8389566565))) (node (node (lf 10625756967207516225564) (lf 131954482839580) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139100906021045) (lf 9298185926231953539112) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510321697) (lf 1112516666074136668) (lf 6510321697) (lf 6510321697)) (node (lf 114852675792889672121417788) (lf 6936696432321592819738) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 89464347826477860678582308) (lf 116561655914580) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 7121298999747529801888) (lf 9298167925027583557696) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 66527500754985) (lf 9445471630853560107016) (lf 66527500754985) (lf 66527500754985)) (node (lf 141304358904001) (lf 990879885126402080) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 1335443) (lf 3318163) (lf 6936768495413189017636) (lf 1335443)) (node (lf 128654538801314) (lf 1135024766928781398) (lf 128654538801314) (lf 128654538801314)) (node (lf 8486466157489772093634) (lf 1080987070099095636) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 128108474212521) (lf 1152996279988125704) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11879424137) (lf 3506491) (lf 1071965570347958342) (lf 11879424137)) (node (lf 12953460911) (lf 8265096191712208519192) (lf 12953460911) (lf 12953460911)) (node (lf 14765695186) (lf 12013830180) (lf 14765695186) (lf 14765695186)) (node (lf 140203773452463) (lf 8560081960708442816524) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 51131384602653) (lf 3539315) (lf 51131384602653) (lf 51131384602653)) (node (lf 12416622745) (lf 9150368773764572102686) (lf 12416622745) (lf 12416622745)) (node (lf 9298167940976811344028) (lf 1071955128611618852) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2040055) (lf 103365904662576) (lf 2040055) (lf 2040055))) (node (node (lf 8265006124671624773784) (lf 1144021519011135528) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 4362592303) (lf 1144046258291195948) (lf 4362592303) (lf 4362592303)) (node (lf 8634112179769926238370) (lf 8190984947447971807240) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9445872513900345131196) (lf 8781496940485470027802) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 2617319431) (lf 3293453) (lf 8781541981979301953572) (lf 2617319431)) (node (lf 12685025453) (lf 138554572824700) (lf 12685025453) (lf 12685025453)) (node (lf 1679555) (lf 9298276032309361573990) (lf 1679555) (lf 1679555)) (node (lf 15906726115) (lf 84671790792716) (lf 15906726115) (lf 15906726115))) (node (node (lf 10671562903) (lf 3342661) (lf 9445804931310846591046) (lf 10671562903)) (node (lf 417827) (lf 8264852999531353325596) (lf 417827) (lf 417827)) (node (lf 8120885333) (lf 15838666860) (lf 8120885333) (lf 8120885333)) (node (lf 141303419314353) (lf 1071933684510752780) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 8117414157133615939724) (lf 3408255) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9224227824150620029082) (lf 9150611968144450551838) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202833862871) (lf 135802974240838) (lf 140202833862871) (lf 140202833862871)) (node (lf 1153058410315186360) (lf 140750105870396) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 125906229436579) (lf 1135014320159031342) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819226783) (lf 9150422829054728552500) (lf 12819226783) (lf 12819226783)) (node (lf 134705812644005) (lf 130851011411976) (lf 134705812644005) (lf 134705812644005)) (node (lf 9445881521099734106334) (lf 8560289133987883630618) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1188972293469052932) (lf 3195173) (lf 8707908128071660404772) (lf 1188972293469052932)) (node (lf 130303739076749) (lf 8486213926217247342616) (lf 130303739076749) (lf 130303739076749)) (node (lf 6376005711) (lf 738665113665699848) (lf 6376005711) (lf 6376005711)) (node (lf 1639378441399468076) (lf 7305604284502109274124) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 101165808427158) (lf 3227993) (lf 8707863122861712195676) (lf 101165808427158)) (node (lf 1098981675319574692) (lf 9297942725255005323292) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8255135771) (lf 990876586591281178) (lf 8255135771) (lf 8255135771)) (node (lf 2056439) (lf 87971265249306) (lf 2056439) (lf 2056439))) (node (node (lf 14966841503) (lf 1135014318682636312) (lf 14966841503) (lf 14966841503)) (node (lf 68723570810909) (lf 9150449844055423057960) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510338141) (lf 129749620490291) (lf 6510338141) (lf 6510338141)) (node (lf 70926889607277) (lf 130856648556636) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 15503532199) (lf 1135014320964337722) (lf 15503532199) (lf 15503532199)) (node (lf 96718788228421268019740704) (lf 8486511182484352008250) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 131407277777095) (lf 8707583853505326350344) (lf 131407277777095) (lf 131407277777095)) (node (lf 14167680482238421467200) (lf 8560081971703559094304) (lf 14167680482238421467200) (lf 14167680482238421467200)))) (node (node (node (lf 11611119757) (lf 3375413) (lf 8781641067768174051376) (lf 11611119757)) (node (lf 1958063) (lf 6862999526919656341528) (lf 1958063) (lf 1958063)) (node (lf 22549364817) (lf 738667312688955404) (lf 22549364817) (lf 22549364817)) (node (lf 9298226494919463764140) (lf 8781370831999322030092) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 120407194820755) (lf 3359079) (lf 120407194820755) (lf 120407194820755)) (node (lf 2023591) (lf 8486529180390187106332) (lf 2023591) (lf 2023591)) (node (lf 68725718556701) (lf 1112516662047604768) (lf 68725718556701) (lf 68725718556701)) (node (lf 7852564533) (lf 120957017227296) (lf 7852564533) (lf 7852564533))) (node (node (lf 106113677910173) (lf 878307491057238046) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557138605) (lf 1144046258022760488) (lf 106115557138605) (lf 106115557138605)) (node (lf 8657838161) (lf 1071978764487606323) (lf 8657838161) (lf 8657838161)) (node (lf 141304224768221) (lf 8560009910810986151962) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 128104984289447) (lf 126457260564582) (lf 128104984289447) (lf 128104984289447)) (node (lf 9445602264933327044768) (lf 1135039060378615872) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1621361843598311464) (lf 8191147077034557440008) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 141304224751809) (lf 1071944679627030560) (lf 141304224751809) (lf 141304224751809)))))))
set_option maxRecDepth 524288 in
private def p32904 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x89c933908d211e08b4932902ca4cf089c1148231207a42ec932c27f0c9245a2931ce730122375292fc58924bd49862c2847ea4bf115409984e10aae147429087b90e1a1e7a92ec11f0a09496e21a8f470cb6242c497925991a6494292bc029242949561b3832f24a7192411252518afe11fa920ceb1086e20e492080790236025c7f8524f823601e2926c4ed0209492e42088ab11b611fa923c517172701fc5c95089886a42bc9239088a49310d47f88fe3248f08c432d52458aae2fcc921d1ef0d85490641c890b086a196c7078eb1247f00a403b523d88fe0a5491dd20111b148e6469847ea42b10d490a52378e4a1c842ad5235886e157428f8491236d48ce0af83c1011d48c621b8433087e48be07780a7245b0694012522b8d6a1a92914c02d0b5a07c4483c9070819489e03a8837107224b44978845105a03bc004805aa44b055490347338e661bb2911c02900b5488619b8106a43f3fc49098e729ef305540ad8f78909f069413140bb81e203cc05d884f029948763da85568f1b1e043c686eca43707bc8a45219848a485e0d281cca37b2424488892d11e6211441f91bca42b483403b52138ede08ec09092118cb6444403c43f587ce0fd4181520f85920b1c012520da222196a905c1ed036d48262b985812005451e01481f5228d481e13f808ea40b079c14a52038eba196a900c8f310f947fe3da880ea3fb05542a951fba3f647f42b3857321c547f68fd90c90abe43428fdc5690afe15d486051f9802647de22b8082a25f114c89751f583b243e28f9c57b08fd47c647989108ab30ca407145558ab2111c2aa51ef8d321a4422851ed818a12d28bdc721077a45ea3e1c7210f8547ae1bd87510f3d47a61958212a3cf0b0c18f82daa3cb39bc08b8fdaa3c7162429048cf919e10ea8f0c03123bf11dc8eec40b23b722dc46951d98062475e03b91d588ee474e42088ab11b547461db83f8894f1c7c25351cf924220ba39fc71f064e188439f51cd8e3e1cfa8e5c92f1215447e38f911ea2fb45f416751c9865a447a8e1c6232385471e1db87f707fd3e5608e8f9486670af40748332a38b0af4199493b927a24ea8e1c71f06561ce28e0c2fb07fd46fe0c883fca36346c403b51bd80ea001407748b7925e22da8ddd15d081946e68898836a36f00c48d98074894f189c25351b5890a12da8d9c40b2363210445588bea35b23ac49688d0916322c44598938912f24f444b460d8c1a46b26e1c1171b8546be18e8212a35b077c2f540db85f6036a8d5c10f1de146a62da86ec8c3b1c7c30e8738955f0af41d380e90e2e0c6405b8aaea34f1c7c19587030c461ce28d2c3c10d49464e3859192a3470c8c1db82b107f144560fb82e7222a2192557c14b109f0b9c557884e9113048479c4825904a2222167c2bb059d4686390874b0f7d467e161838306361c3c16d4821904222641984869922e21a28cec66d0e79466e27d919981d23baa493c929124d0b7e16182dea32f185c363519585860c6c16d4ee5821e3b928c9c6690f3d46464408924a31f06bc77a518d855a1b1a8c5c839231324bc42a51879dca045c79a51858e1e1e828c1c82511613ede7db8ec5021e4012481c9171205460638f870522fe0bb439c49198e3e1c241908738904f209c48c86d2a2ff166c2f5517d915a220649a8880a2f71d5c3e1488b904e222c17348ff927a23fa2f6cf130af23c420f1c1e30d2e17b28bcc11d1dbd45de38982dc9087045c0878efe9047208c4215175858a1c843ab86ec85b30b0c16c42dd85860b728b9c3a522e31d14198c2bd066145be47f893d10c945b63a587c0a2d7190c8b4c1a5043d2d860d181e48f4f121425147a389ce041216bc2c305ad1cf63d386d70f45172e38687a48b8b1c7c39e44018e4607842ce85e881cb171436c85ca81bb039417780dc87fb100417583fc96bf2d845ae87d116bd459e17582f9042145965fe8c410f9e310a8b1c7110b854586194821287cb0fcc1f28302920f22f42fe881f903e241a8afd13d22824576486915b924222e28acc3270e7d237645b892f11b9455e136915585ce45464388aaf9252223a211c40308452aa638f84a786561cfa24fc49f0db6129a439c91710e508560ef85ec841f083c1768214954345445508aa9097a2aba8a9c32d0e7d1cf6196873ca2a3453c55184bf153d453e26184c9153945360f1859b0bd1452e063854d078612d437387c2a29300bc115914780ee0a448a2c839125e21da8a1c2750d4945062d4802d081944fe03b881d9076207445c840ca27b16a432c513b907a44e648988e6a26f16c420651358b6244ce019840ca26300ac0f8805aa25f190c228512d8c7a1142895c24f0cf544a645e886391e6218a893c4e90dd944962768450a21f00bc887807780de01da891c03303da4486020805aa23f1c0c39d511d806607bc2d681b8a2370c941ff5119926a246a460c92d1181445e173887f222b24f4445510b87861d2c8855113925a2112888c91111e620fa887c1b9107621864908860a21b13e437c8774a2171c842a287eb0f85442623786a8a20f0ef43ab833ea20b11cc0475103864a065c071469f8e421a7c61ec1e30bdd2df661e85f516f944060ef85e8a1ff030425a50fd841607fc1814c278e361c7461350fb873a0e7c5d3405580aa109287cc5990ba543de18383111511) (ReplayFast.packedGroup 6 0x493c438875d050a138456d909d1d523fa43b48e13079e428441f858711e6148443e829304ca116c052804724ba023a56dc28515b602947f883cf249e3ac4709883f11e621f41498265107224bc42a928308b6011c8444adb90e21da42308065249e1d74142845b014a011c77d8adb09c23ad4759858724ce49742904adb879e4a0c22d92b51c2501969278285014a019456d8fef9d523fa47d4c11b25112b6e927845f1fda3ab408d92b680cb110c927887108b610dc21a928300ca4274754876924623ea403c90a1107e1ed493388f301122444353913d0d66426a032c28525064acc05280470882493c438875d08b610dc0328ff11d620f3c03c9235107e20e4479892f10fa2154149817704ca050c047406588c20a1494192b3014a011c221924f10e21da47d49207028602240ad92811fde48bc01a806504c62b6a917c3cf008e110c927845b086a48ba959d24f021a4acc944c285014a011c22d8437256e3aa47f4909900f20f3c41f883911e624bc43e885505260994047814325114ade023845b086e117c7f692b71d594aee95c909f08ce426295cc46108be42c2959c10d050a0294023924f08b610dc959909d1fe23ac495bc3cf00f24ad641f883911e624bc43e885505260994844d089011d4ace0868285014a110c92792311f52011c903925d82b604e2917d25d0f6a48bc35386b3227a3e9292ec43724ba3ad2917c4350cb2110c21f845b086e10cc3da86a7227a16c4359903b1d5e01e441b892d108a48ba7f7c45b086a3fd489e87b51fde1acc353520788b6481a918c285014a011c22d8437086a10cc2308ea91fd201e41e7883f106e23cc496891110fa211432c82930b62099481a808f0286056c0d28fa1044a0cbc0784fa9850a0294023845b086a3fcc75983cf1c2620fc41b88f3125a244443e88450cb20a4c2d88265207e023c01a814302b648c47d452b189d6191c22852af83ea016a956c4ed020d4aae0d58224a43b162c90e52a98f7a155a953d0af2426428a952c437086a3ad485e921321554a8e21b84351b32383c9098e0aa5431ed4353529f8e061e92934c03724d14a7620386eca53713849395299848e45a294bc56b252b034c0bd5293864a0fda948c5630a094a3e21b84331212244449688f3108a20fc077800500f54a0621b8911250223cc72f883f00f14a3621b843521763acc90990a8a517004c08452898ad605da438c8711e814a1e123821ca507392408d8efaa4b7244c452524f846208bc758524191562102844c14324b5384e21b924e90e3384c22f887102aa3d12438c8711e613de61eb817690e31184846845f086e21c47f69089122223cc41f8f791c1a02449278eac9ef321c422f8fed2112243c48988e72482428c1e78461211a242c4978877052a21548578e130286495c0f68ead2072115401b8f79021a49a61238082a4c71acc3d986a69ef3034c0b9485992262162438c87108c24234709814302b649a47bc9283250e044493152878122372a942c8770525498e21a92630cb602447075263879e498a941c3cf1c26050c230908d050a4a0c08d81111cbd4a0e21b84352506397c9088fa6a50710dc21a92810cb63ac492ec07924ba20e2940c43708662424924c92d108a03c413f91bd865e213e3248225109e08827bcce13028610dc21992491baa3de40488e73022a46f293fc92f11c521c67098461211a10d4438865b1e8d3b9e35988838c921a9a438c15b0286242c487892f1226215443b88a51df60f3c149829503ae07cc0f6887102223b9a438c17306ce0dac06582bd074a1b26364892910e209ba364c88f11060b9c36482d0a4fb0cbc938c649044a008c228526b80364952934c461086a42ec7f98fa90cb60f3c088926392164976497885524b716040bb524188664972709cf3108c2423492d845f08b610dc21a9263012e49047078e131c16484c0498d98a483498c230908d08be49a492090af24ae024c756526988c2423492d809324d54906230908d24c6162c049846108b64904934892f0f6a20b42ab844f24e23ac4014927784fe023c353803b0d66016c0fa90b4a4e3116c21a865b24ae243449088b904fe1a9c35991411d5d49ae85e92571d6949a685d92571d65498e230908d24b6117c22d8435086649ac039809124d2498c7078e130cb649dc705526988be49c49349089121624bc93dc8d324f3160423f5269a4e21184846925b086a10cc9348f470cb6243c48988e724f249748555279886a11848468f470cb649e422d927b0f6a155c22783cf08b610cc485890f125e244c43b88e705260a5413281f50d4e1acc852925d8af6497293dc461211a10d42ae8f470cb6242c4979238a4f3118421a8433217642a432d92778af6047c48791390a0949a693883cf08c2423492d926b08b610d422a84e124d242fc85e865b121624bc43b829304ca49d6047801d24e71924228526988b649a43da8f48a4e31184846925b08be116c7fa8ff124923fb47f987b512162434497892111a622e493885570aba11fa938c45b08be3fb42308ff30f6a113c13f86a70d6645047f7526b850a116c93583cf248224bc43b829304ca49be047926d808e0292920c4351216196c9204e139c1a3844709926789c21ed4933526b88be118422d8437086a3fd47f68ff3243e1ed47f5926989c2499e2c38556a11b)) (q (ReplayFast.packedGroup 6 0x353c6a58eb722a23eaa349c06508ba11941378693050a116c13f926e90a323dc4284693886e10d486392131d7d104e21b84351ffa3fdc9098e7484df09bc7ff859500ca2ccc032826f1ffe4ad42ae845d08261a4c0ad92c28d27043411883cf09c2019422e845b086a48dc7ab87690cb6242c49789430fc21ea42ad92c30f4602c405684b6882701941378e131ffe0a141fe92b5079e138422a846508ba116c93e86930a8229c44b58af315da1144209868f15e129c622a845d08b6145c7ab876917fe27cc5f8845108261a3c5fd4693879e138414283fd08aa024491b8a7112d62bcc22892430d26191c2ad808f009e12dc36d84850f3e148a538c231079e03745388769248d29c670f80d300fe29c27ffc06504de161c95e4e138aba1174142845b1dfa0f3c9068ebd045e046c7ff8e12a41b1174232855d241a161c77e83cf050a116c21a8231250a050c0ad92750ed2196c4858911125e23cc42a883f1c2648bc730c1111cc14a161fe926f250a046c725528584fe49f686d86c30ed22bcc28b8bfea41b118c22e828508b63ae48668ff90466046c1e7928f1fff20fc41c88f3125e21f442a829302ee09940a1926e84df01947ff92bd04de2cca8dac2270452499482348a386ce03c488988a2966711747a9426f89c209bc22a828507fa117422d843504624ad41e791b50cb6242c487892f122621dc4528b3302b64b0c22e920ca48b119422e8f54a41b0f3c22a8285172249f43614b33850a4a0c2ab808f003a49149218b3297234b045c851b588ba1da47ab426f84de118c22e84351d72434486682330ed24834947426f88ca1174142845b09c23bf41e7826f1913357c6b18ebd045e384c41f88f310fa0a4c132926f0286056c8a88fb084df0f3c232845d086a08c48da814302b649d43b4865b1212242c4878911125a24bc48988f3108a21dc452883f1c260a541498c891cc20444054c1d708ca10dc219836706d60af418483a501de02a413752759d8235bc6b591511f6946d611883cf050a119422e845b086a49bc2ab8265236a1da432d890b125e4a128dac3fd21b635b434d92749fff0194232846308ba116c7ff8d5f1ac243346b190d71ffa1384933814302be056c7d891511d7a11548da877f067e4b128a8c111079e10dc219822f1c2620fc41b883911e624b4497887d108a2154149829501de03c40b981d7074a02a418a826f85ce45441374fff80ca4adc7ff846308ba3d3c22a84350462196c4878913114a242c497887708ca117422d84e1256a3d54933815b24f94b1613f9270a4fb4b0c1e7829304ca49f2961c1111dd149f622d927d06cd2cce5998b9102d24b0603f8af2a56b117477e4fff886a08c495b865b122223cc41f80651ffe4a3e231845d1d72384c7fc4fff80ca08c421a92b70cb62444479883f1ffe242c497887708ba0a1422d92b524ce1dfc0a1815f02b64a3c1e78e130526321c132833f109d4afe7098e4aa51f39d47bd8115251d3ffe232845d1ffe384c75f52b5a56a019295bd2b70eba019495e845508ca117422d91b51ea94ade95b8064a57b118c22e8f4ea56f1d74118846308ba0a1422d8437256a3ae47fc8031079e046c03b883f107223cc497887d10aa0a4c132926f028605cc0bb84cb236d4ad6118846508ba0a1422d8437086a10cc95a8e751d7e499c944814302b61acc7308ebb022216a489e8909121a24b44908845117203bc002840ca56b119422e828508b63d5494486b308ba08c421a803100ee20fc4798911227a3d42944c7b525114ace01885a9227d4abe2bb8502a54f034c02e52a5828a15ac951c0d302e93cc6219849708fe140c93f88d280cb0194798528d921624bc46952899026203c19383f702be0a0c2ab844f0d4d4a0e1328292a503124429151b5a4ce05748da52778062492c03b52759722098c13f8649034a089493786a702b6441a927c1f523c70f3c069829510f2017e490882f00bb017c000805ca37b125c8db5103a2060c9485ac2fb07ed423601884370a42146c0868491236601ea7f8c1a5039d2b6e45b885490e3101c325845080cb3d04032887108be2b6c84680931fe14236851876f215d3fc64388adb237a118484680650122478c7f890a7217642f470783cf0f6a493c85a86b308b6497613f8882a49f07d414a923b23e5478e3b78f42a11313848f14adb95b64222918c8ab10b92b6e230806510e21d7456d815d2462115422d8f491e9646d627085870f6a146c2a88fa38e4a46d256dc06509c22b6c22a845b04fe49d256dc4611e910196438845b086e10d4927806524ba3e8c230845f15b64a348de92a5250205543da921f012e113c951802900ee20e4497882d2506484c93b528388b609fc04786a700761acc95790a4a50310dc21a92a6a43f055490e51bd8ed21dac8534fa3a13a1dbc84b4adb90e2019492e924f050a116c21b843308c24a3490f83cf0236384c41f8837107223cc496892f10fa211442a829304ca2b6c937814302b648bc2bd8fa3237a03c292eceb10ede3aaa90fc437086a487c7f5522f879e05da032c87100ca48bc8448f40a46b089400d808ea45f3d04230922f24631da47a3522f88b605547a492671e95481e1fa83030e6a205a844c45f1e893fbe22181cf05960d8c7d4c32f0449019692780651fde2b6e927845f1fda3ea4756406580ca) (ReplayFast.packedGroup 6 0xf3c1494367907224bc41680a981a60162032c06501520d9a21bc2470827069411143cda4ce497a054c0a9012602a4032846308ba49141e6814302aa05447d686c91d7204541428437086601e4924883687cf192411043cd80ca02a4922846308ba025c1e6841307ce36d2209ce4b07eb04847a643e79e9e3d4c22d92671eae1b243b492571c950f36054809700ca117492286c908c610dc21a83cd1b36385c70d83e7242638521f3c45b012e10dc21a92671c3e1da490843cd879a019422e80a9248a1b24231841307ce430475c90cd0ede495a1f3c06501520f34209845d248a1b2422d843707ce35846b290c51d7a01e441f88f310fa229c1498265011e006c028804f24aa1dac86c83f5105d0f9e03280a9079a104c22e92450d92116c21a858b08ba1b2422d87690ede20bc6a690c907ce487c27684eb067e250a209c45d248a1b24231845b086e104c75c8d551aae433492b80790eba1da441f90d111e6163443e8293052a09940fa808f2196014402786b307ea204c3db92068827117492286c908b610dc2c484e124ce104c75e802900f220fc42088f3115621f445388bf05260a5413281e703da023c8238011003649543ae840d211a16847f7441388ba1b2422d84350826162e32d890b121e24bc4898877114a0a4c132926b011d104e020845d0d92116c21b875d0ed23b040148079107e20e4479892f10fa229c416908d227e016c14991230b42079c132904b011e004400d8fee879b02a404b806508ba49143648437086a104c1e68d9b1c2a484c70d43cd80ca02a4922845d0d92025c2098463086e10d434980650152491422e86c908b6025c20983c7079a0f441e2816308c610dc219882f0b16357c6b18ebd21b200a490f807909da20dc41c8fb1125a24bc5388845105a02ec0f591208b1702a4032845d08b610d432d890d124222e492b8ec10b161ed490f84eb10ba1e94381885b10292176409885b8d66450475d482f88ba10dc3ae885b0ede3af486c80290b161ed403c881310721acc497882f21a5216e22e84371d6e4324014858b0f6a01e440988390d6624bc861882f905a0daa209c3d108c6117422d84131c2e499c70f46c9846246d2209c46308ba3d3c02083c7079a0f440b1846308ba116c21b84330b12138493390d91d8235bc6b59257005201e43ae8349108220dc41c88ab125a24bc45f8845105a102c02d849103d6147c05d812b1f690dae0fa912086cf117479940a980ca11740548f3284df246c36940a980ca118c22e8f4f082609bc032846508ba0a1422d80a91aca431486b8ffd023e0f3c8da83670286056c7d8836b105e0cbc13f86490442089404882470356386c82381ed00fe0204962854b0d921aac35383fd0c1a2b22417c4370866228a1b5c06508ba02a4137841306ce056c7d8814308ca435c8da8ffd079e431408f845b0eba1dac86c87b506d61b266b28b9086d7117423290d71ffa0a1422d8437086603c404888451c3624b4364885303ea05dc869855d0d664a221b3c45d08ca435c8da8ffd079e431408f82850122386c1b384ed06d60ff439e90d90ed62e4c57a436b80820f3c22e846521ae116c3da85570ab6157425480d302f6478c42d885d03ea23cc45590d310fa23243598293083609942e6910886cf116c22e846521ae29c47fe80911c360f3c08f843304fe0dac1b388a9114a22ac48988e910f6141414a857d03ea436486987b51dcd0dae22d845d08ca435c5388ffd079e047c3b590d908ba119486b87b51f62116c0488e1b04fe1b240fa836a8d9310dc219829510ee21e44978921108e20bc079800522410dae77390d28153104c13780651222294c22e815b0152044408f8faa8153294c0ad81430462117421a924510ea196c484890b121e24b44978913108a215443b88a5079e0dac1b3846508ba0a4c14a817301221b2463380a91b991b2618483a503ae0aec06581ed0d9121d61e78231050a116c21b84330eba1da43b790c91f561ed45fd80f1108a24b443a885317e2430c35992890aba05da5fdcd5117230cbc13f864917212fc614a81f501223852529c45d15e2294a5c8c6ab0d4e089435981ab035217aa578c11f1e99294e1e7823108ca117421a8a5309da2fc4578865b1216243c497891310ee22941b3832f02160064941910495e31174232845b0122294c2768bf1079e08c421a87690ede2bc48648e150aba1ed4020855b01a6478c254817b03ce07d442a885d218624bc45586b3121623245c886590836202c2d085cd0c512fc61e7823108b610d4863876f0cb6242c487892f122621dc452829306ce0994197808f15db00640854a5388b60f3c118846508ba10d45f88aed08ba11945f8813d01220f3c11882850ed21dbc8648e1501a6478c0fa90c30d662e448818a5295e3024422e876f1c2a1da4864875d15e12fc622d8091079e08c421a90c71c3a1dbc32d890b121e24bc4898877114a0a4c14a836704ca07b4197808f2092006c9434aed8cb6243c48988a515d92cce00d81cc95e308c422e828508b64a24359924f21852bb61b38a71865e250e13f86492469244695a8064882709bc032846308ba10dc21a84130d27430475c92132199104e032845d04de104c1e78465050a116c644806508ba09bc2098465086a08c4349814302b6250c3b7865b122223cc41f92be9287))) (q (q (ReplayFast.packedGroup 6 0x4bfe1158076a5fb06ac2cf52fb8e124b6297cc4ab25e14bde3a8833ea5eb163429052f38b9a1092978c4650b9e1052976c03104564bb2977c6410c7f18fc37652df88a64b7a976d1b124914bae45b9244a5d306ac2e352e78d7a4b963c7867c919f490446752e39a961bb43208450a5c309fc11252df8cf619fc3c786c4916b119445a52dd89e20cf408452db848619ea8acc63d08d61ab48ac462f8b7a114c35d825504061a0431781cb0f2a1e3c96cc3210e754b5e00f81cca5ab18f47d852aba5563582969c32105b5499e9338058a5a309240e652cf89ca139c34952cd845607b4965d23f14a7294c91152c98c86090c10f52c7805207c49248fff24454b160a8808ea58713bc37652c194a601da95fc27f21914af62cc81d90ba61bf495dc90111d616ca95cc4530cee246e3ca87831a96246c37652b7a556243a95ac22b22464aae529923ea48f491c91f52a984fe4a1a94fc453251f1e3c33b52898eba19da943c17d011d1f1e1de87570f8d46a62dd91a88bd3166c2f452858b6623ec4485283887a112433d527d92062232430c861107601ea242c485096949d631e86b10cf549ae31e86ad0cf5499e7ff840aa4c709cc864525f89b203ca92ec4d70a05495e45f9255a48201d2927c83700e922d62d688b4a49316b42065247806235840d8840ca48b168420648b5881a173c45a88c10831490e1dc8692a46b230441551bb805a456c8e4514fa3761962497c6b3125e1ed48a752278eb20cfa90fc711094948761208d64883f177c20f512588de4492909c0b30049484601581ed00b54836255882b1182105a1e6c46f0799453e22786a0834f069c8a7520784de24028fec5cd083147d6236805304ca023a8f6c0312393125c20551bd89b203c28dbc8a1128146d632d91a7887214128d1c7b5102546262e78418a303079c02d517f91420cc28b7c02900e945b6018840aa2d711ac8acc5df0d49454e2358420a29f16dc2ed859ea1f311b4029808e83cb17840f24f7d8956105a798c5df08452fee02684031ef9250e2398942817701c405d4aaf8ae63cc24a3c45d08f1242e118890a928b01bc8de493d82ca2aba49ac06f236d24ce3239262925f11bc90e492d88de4aa2494c71b23e9248638a84a2923f133c8a7491d8e3643e22eac71b0ba9175e38d85d68bb31c6c2ec45d38e36174a396c7170e591ec638c87b08f5f1c643d740f580e203d2076c07101d903ce03880f281e301c407849178be63052077c07101dd0b3615d82cc85a30aec168407580de01d203cc06f00f101ee037807a922723dc5fd48fd88e6497247bc45d257122ce2379266914322cc450486b916621aa414c929105101164948044887724bc21d485f925e217a425c8f7109523ee48b88fc84df24d413748f3926a24ca475c93511f5226649a889890db24f4436484d927a213246fc8f3128d229e47988a6919b244c4a2400f9242003a465c92111bd231649088c4911f24b44474819925a2062449c92d11d51b4e48f86d291232474369443b919a10ea447c8cb08750b9e44982e6911b22441734829911e0b9a40dc88d05cd01164148044801f206c00748199032003a8a8c71f23911cfe404873e8c1b1c8c306514d891647b28a5c72122d91876195861c83c71c8c0f146038c0646028a2c72322fd44663fb91a2a2131c848a551078e3e454a881c71f22b14406391914c842b1c8c10a44258806109220fc403083d015620180548f7f1c843df50f7862643da3e3c7210f8d1f0639087c0891f101424747398e3e1ce239bc71f0e6d1f1639087c481670b24059473b8e3e1cea16dc2c305b517ae39185ea987b1c8c61e45ef8e4617ba2f3c7230bcd43fe39191008bd31c8c2f44421880610822cfc4070b3d434639290fe89671c9425944bb8e4a12ea25ac725096912e639284b8a19b1fec8d350c9849245aa613c717184d4316248851c91e3244c478508d847a45a27ffc8b710593fbe11e81cc9f6b080c0e64fb188d611426a5c4e51a953df601a922c9ef710f4223851c922b23cc48a4f778f561a2a773c47109c216248fe4e6388e6450a730c031047216c489f4e5d8ea2088a025c049009518ae2e6862a8097012c1814e1b8c661a2a709d16f03ed35be2608058915700c46b74835915620d26b7c0751083210445588db08f135ae09587a29acb192413a821e9ac71dbc2824d618082488a6afc0d30aee05ea6aac0410151354617386d3223222320e9c2070605072e0e980150395353e38587a49a9b055c1814d4b89c61bb2644c031227d319e10b808e97f74aec2318465219d2fc65f8811b1cc12fc673a81151ef5225617388b311292e4e409929f1029211e49788469723091c9324b8386460fda5c0c64b2555238e0bd918911c52b265648e711cba044c7524ac99592043c08e8f9a95933f9408b8f76921708cc4854a7183ea0172529c82d107324bc41c491b880a1142488c3d71e7d243e014836a9217089c11692651d09242611288e7858a441a45cc9e913ea1f444f848a991ce244c45d48a58eaa1f0a451c02903ea01dc8a2829490fb00a4913487997022dc43e88b8290eb4514149485d84fa0c0a42dc11b1c9d0cfe16283bb067d211617781608d931b2408d8111023e398a417c27f22091b26364812102323962364ce77022a3df2349c2c5067d12de39284b68b17) (ReplayFast.packedGroup 6 0x50e6a1c943b812a3952a1cc22708ba3d24029845f1ece116c219943b1e3608e40178f6f0136190c1398f07011e08840a1815b065e50e4778543da37201d2a1dc22708ba3d24029845f1ece116c219809b034a09cc783808f043a02640a1815b065e50c477880292873043c03a91b901e150de87e830326bb0fa415b515f8f2219e27b9c4e10b0e4d723b1c763286e36fa3b1c02900ee20e4469883b22b6473c41f920108ba3d24029845f1ece116c6618cc5081a46c48af8491092e12642498f071ebe05542c4808f08fe494404d826509963dcc796805d00b24fe4a1c829303e607ac01e8f3d1ede0f1c2d2921510361d8c1375439a362124424b8f5f09c2114c9ae527b907249eaa1bc0971e0e457e2c09276921b10d42d4915f227a50c4486915b081a00c4a198461286b024472a54338122392aa18cdb508c236fa7b3cf4f08c23d9a9bec12f26f9019e033855888fb15fc23e542f832e01a406e455189c211a42a8542d83ea3da2131cff104c550ae46b8476a8530a7c10f5427876a058417783faa84b117c8f04fb188063ec2a11c5991aa1508608793b6a83f014c2368420883f11ac20f541d818212daa0dc2fb05d6038aa0cd37100b1036e19280db07f5505e20c935b08f150560a19104a8270aa41fe541188ba503e2c0847680bf017c41d540d846a01eaa05c54528130f0c3e2540788aa04dc04143198e2e0c6405b8828a80b12d448f540384960e62025c04b0049500622f856727ff10348ed8476a7fb00b402c53fb806201da070c2e905ee03829fcc1350f26147a9fbc84100ed4fd62d4840ca7e71abc9ca53f18b424c229f7c5b51a954c260189308a7db186c48f53eb858e06ac6a55067834a00d40e7501f847608e480f5031a062419c11a9028a06308bc11590309dab3a3c2d88ed4a7d31e2c388851e877f0efc1dd9252a7cf23cc49f53e58ace4f8e22f847ca7c3476c23c4a4995862afc2678a48a7bf3984785533b8dea4cea525cacd099e292a536c4cf14d946c601891b108154f762278447184b1c8c39086a09843113c2208083183b00541114c1b822a01e255ec4e309452a865628abb069e2af248fcaa1123e306c26284c11841306e60e84cb1849247e266891f098e306a9edc63308c2223a9ecc143095214e29b3d36708f54f5e119865aa7ab135c22f843aa7a7136408992aea7a3474c9db53cf907620e48ad88d3081611dc248855d0a3d4f3646985258ace11da28fc51f088214929e5c57308ed4f260189374a78f21640ba53c5849e4f0e321822291df118c25588ee9153102c4548502a783110c2208337277f04249dec01f04454eee0208416a3bf15cc24b91dea773045c9dbc03100e94ed60ec85f503f14ece0e481cd0c2a24629d8c7c50f7e0bac340c6d70e7519e633c84430d011d363a6874f08a14ebe19680e2a75b0eb43d753ab8be62472026c427009a3cc2888c02f0b5644429d4c64921194e9e1d886928eeb1be427f8774a74b06541c083faa7471fa41e0869b22954e8638787510d260bac1dc90c905b14e7e3e783dd87460f729cec6950f891b8e36a86e309454e6e07b833ea733117c8d6c475235a14ca9cbc43511aa11e29cac63d0cf94c4e3a587c2a523135c9485137907620e48ad9137262610329c9c4e108de11429c8c6b108e61a92529c0770016294a9c7c46108f14e3611c85ab221d4e2e0209389a3124e1e9ad894684a7094c0415385823a4d649b25383a40e174a989c041105a230c02c805b08320c54989538190d222129bdc1f726f616ca9bfc44f0cf54df6273851ca6f723ac4335379a6ee474c9b2537780524dd608e8074a6e7473c6aa5371a6be11da9b7c4e702114db638f86288c7f1a0433d874d0c7d003e007883aa6d71e3c2c68521089e19da9b4c83926d2234c23b5369808220dc41d88c1239e105c2628058a6cf223c46853658af611da9b1c8d108e94d86015930d128e4d7e41a88daa6a74d4c20c535d8f1e146a9adc8c511a94d668e98074a22319648888076a6af251c8e98076a6ab136421d53538bea44829a8c5870a4144a6894840ca39300b48e4534f916e102a9a6c63d0d4d4cfe389933ea5c31924970534b881a06e645e88bf10c620d40dc800b00b54d060169340a6931d443495347892e4abc454840aa68b20d402d5341a682448a99ac4eb2669239695788e111ca444c8ad80ef000a102a9a1d27f255d47fe35b91fea68320b42d888b708194cfe0e282d8a67b102c454925ca6770c3439653398a421474386874d0dd90ef63ab83bd0f814cde4798772a66b193422853338482020a998c4d9255f125c957532f899a27c2996c5db25714cae229867a91bb031c25c44d188162374268532989c244ba477c10f09ba051429a88ed11de211c46280ef0012105a993c81d00f54c9608e8944a6470694968485d84f22172990c4c102e94c7e0ae815f060549762b2925ca45b100c029922ca41b3554020846324194c76257848e837f06fc01248a191421b4a98dc14509ba03ba98cc40108494c5e02780510605462623291889a9b05646a6531588da100c897531383b2384c4945311892224d296ac40325a94c3e31986589fdf06947f7530d83e24482985c0310b524c2640e8074a60f19248924f3188d63cc2980c45726014c1610f801501054c0e22b825f006e020a980c24f0105)) (q (ReplayFast.packedGroup 6 0x544e01680a8a41700ac9055191861a464260dc23b1835407e119901ea74b0c6c9d2539184ee4e42a88c0332491543e0159248a9c70924a7154e7849a539a0d1c035034552861d194a0a88317d4a2054458dea5112661c24519854fe62c693f8a7430ddc9d049298bea24a2919c4712465520622a9480a9570e048ca4383870652aaa18c64328614bf632592fc8c8b03047d141a78c8a069a8a6c72522991876382861caa1b112433e4c498572333c624944aa5ff00c497f550baa0e11e2a49c45329255426a7c8cd8aa0f476c20655058b5a06f60188235037a01daa81c46908064ca2a80c79b29d553fe321879b0cfd53eea7d8364a9fb1ae414994fb87a2331a97fd2ff045606f641f8863037953e620694f7a3b64e3aa79c6330d114ef619b93bd020553be11794eea373045c9dc91b929e553d613a9438a9e70b0415e925e801f0b0415f8031001e4eda8d2d1a50d4153c62cd860721fd06f615f82bb005e06f253ad16d14ea4eda905c2bf0576482aa77c2bd0576046ca7751518ffa4542a77c3cf06c54ff602093fca9db117453c54eb89ce04c429154e9847e0cd4138821ca9cf190c19a8220a9cb16b498454e3806a08240d285bd03995386196873aa90f4d948e99486a9bf00c48ef54dd88c2503aa6dc023043d53662348450a9af35bc20b46a98d5214da284c50908a146ee8dd883aa9ab190c995534588be4d12a69c4d70a095346228929d880a4a72a67c02d23bd533612f867ea99710cc23b54c98056531e0f694548e6f1c1c39b522b8c9248aaa62c4d708c6223aa61c6a50d460f0c32394c18a8a1f0aa5fc8d5281d52b60208f7ca857140c22f913928554e36321821ea6fb11549be52278202489a9a2c56f08ed46de248916c94a74d1445f4749a71a08e40178a528d530ea43a48331236e1eba351c6a908921a8a8c8d4ad23224cea7bec4631ef952f63e2917b076e0e529d4c275275122c63a188b1273d2b2637f82ce8d931b2456454bb8de217e4a5cc3170e5952de44b9170a96b225c43f53e7a7ce1dcaa59c1d703ed52c637d82ce916322c43b954af8c462aa2a56c6f5059952ae18d94a98e1e0b623ffc7ff064e447aa53c5170b2d52963a291c4a9470f043e254a18f9e1ec63a187b0a93f16240cf549d8a46526e2d08491081d52663c9852083870c7438981c305b9525e1da83fa86430c8438482d8a92b01ec1b4925ba4b620f28cac7152329524e3cd867ca923100c202941ca91f1f9c88f548d864e1fcc8e845c58e0e1712a45c38507f9522691d8292a90f047403c5485806a0b4c10281c8a9070a441878292a90304dc12d547f825e020aa3ec02f25fd51ee03b9479844e4992a3bc5e316c151d603b883911a64e3aa39c7990dd948862738131244151c6181885d066a0872a37c2d3040e072212dc03704b551b61258082a8d711343555469879e357a12dc25b01052bbe2c28aeea8cf235493c5465a6be11faa2ac04128aa251aa31c6490d55512602988d92892245421c8686a8c31c248f3545f876e11c43e24b3380222ccaa2ec01b0802108a986c02b2619516e2328a78a8b3166c2f35457843a007c0845455a6be016aa29c47926be488a91ac94726be35828abc39f22ad44860209121246a46220a7c0ad029e0412a28c11f245d3cc60298f30834707ec0d181c8a89f44ec03c544d84ba190c661544b8b8216e4376544988da23644688915112614dc29981430952023c21282650b9a1a32a23c189011d4f8e2b093e2a6ff11049bf5445861a0b42a21c2bd074e2252a20c1d90bab16642ea543f870e1cf2915c27724554d4e01688d311a2235445b88c1239e4d4c206543b88c211eaa1cc3370441352e2e085b91a9550c61248412a69f18cc31d9284a4ab18f42299393114a114290ad3e127e9481e2de845704be49aa8f1c3cf052946be26c811301dd431608f856509ae358a7b3c02d081533162cc85a90c6e481c48e4cc3834a2ae619b822294f7114c22786630a4529e6020841894ef08cc03b4a75821a4312539c2332429107620e8f5494c716f433c490d8c0244022ebc50524aa23a220ec45b08be11747b38f49080650e4796841d044e175c72a8233045e08ac7b78f3d1e3606943218223066e3bc49948f5f022e2aba2ebc091286250e479680931e0e10742c080d30bae11fc01b88d51e36473c3b1c1ed00b9175e01682270b02034c23f88d311aa236c45b91cf2462102c02e8497051a3d7c0bd8455021a020a20ec7631caa50e4796845d1e92117c7b38cc3198a024404994311e0e00b44868ab901ba16040698a7308fe29e453a841d0862235431285410a7e29dc2f891cf14c6296453d81d90bae02a40f983af120a00f444a4ab9921a1d8c72a80931e0e0244a18845d1e92014c22d842508422ae430580dd01a629e255cc5cd286200b4a1c8f2d1ed610040fa9229120e3c6c2d08037154f07340e881df235d24363b18e55012250c40498f0728723cb403f943b121a3dbc98182611e363cf40f691e2921b11747a4805308b6108421287631caa0244a18802d01263c1c4868f6b0c1e182c06e858101a62a9c23f8ab911a612fc9a7543b8ec63954040807f012250c401680931e0e11747a4840308be3d9c22d843509521604069847f09a2234c248849723963d7c27084510a461d74333865b1edd50e6a1c87632875) (q (ReplayFast.packedGroup 6 0x6f40078227006201dc41c88d3155d32566508243001d31660a187a90a6d312e238815b0532023a624c24d001d2e2e0188b8a970f224c2994861a90a21721b2c0310456218488e41bd8242312c676400f837a00c400785a106ca2e1c6938f33045e44fa5c3c365001e16840de8b8719410d961b28caa8a0f13c4961436586ca003c2d080310a0e4bfc62484530f3604d4844950b08c2117c68b92651afd312664a83648a0f0d9400785a1037a00c428384530f3604d484494011a59141e0de8365292a50da1b2c00f037a00c41b28cb90b4206f42838b87a5fe00c420688bf22b6490446a8077271e08bc69b92651a05141e2d08d252a4e33aa1b2c365001e16840de85071a4e33c45c3953319b1141e2d081bd00623284283881d006201d408685a125fe1e6c229840d22b6235423f855d0a42138c27084e51892043c62c45078b421e6c22980310262139ca75852109221574a4b840e86cb003c0de83651a66496c69985a10062141c9c8883b22b6103c27f93f086cb003c1b28ccd19be4fc21b2c365001d2e1e97f944d1a150d962d081bd00620d9497f881d289a344c9e48ce886cb34aca848cea801f06f49b6800f1942114c0188b87194e08bc03b883f114e35ec11782bd05761d743c7836906ca04541e88ce69967088c921821e970f06f40078cb319422e1c018812b09ce0544082801f0042331c1178077107e480411784530c8644bc10f867f08e609943c794fd0d89331e9b68ca699674db46594cb99a4e3ccc5c58cf0996706f46508031194e08bc03b883f114e325ea778c9698b34f9467d400f98b24db45c381bd0062328465991b9001e3354117932b00ee1dac41c8ce711a61abca8b8ce4801f01bc0a88ca7045e0484995800f0eba1dac01d8ce3198e023c04b86b904ca314c8a38cb8aa37117c8ef5505907233e292dcd271e6633c49e4925b29dd2abe2b98aaf08f54e46018807700ea4f241b08ceca6db4db49c854ff8816525e8ed847ea7234e4464ad495196646e464a5495825205449dec643277950de66891b91a554e4662c936d88a653fa6bdc6430cfd31665c38cab18b2325c6bcd3c9023a20e44698aaf26c933e646993e298b333e40188c5900ea20e446992611af61abc9c78d78970f06f433c875d170e53546598ca1194e4cae15e82bb00624caa283c2bd057600c4699850719d633b4995c22f02425252699c0311a6634ac67c8b8b845e53bc92d8076970f19e40de8b8b23722e1ca268c94970f3274650822b170d2e2e33c879b19652e1e15e82bb170e0ddc5c54507a79204742bd883d2272125c283512988c2537a6c1c4530f36148a6a9d1d500e9347600b802303913406238808e99fb0b4c0e54ce3887a112433f4c698dae1b942e34c5b8b2a148262cc11d1965313639280c70605311e3c8931295d31c8c9b642b98636525a108c5df272106f610886b1037a190c139821f0036498c04c803101362ba415c8ce3188e01d441d883922b6234c626938f2a4931366348d1d2a1e360a623c11b194d2ba66788cfd19d234041c1c5ad29f10ae616082bd0062043c03a88371072444c46980ed2636050c04784711afe4e3c6a94211857206f4931809b042233f4676950519d1084615c81bd0c8609cc10f81ab0036088493182bb04220adc1c185c70dae1c2c389867d087a114c5744383857619ec33c843d08a61d441c18ae884230ae40de864304e6087c0d481ab00360884931809904220c7462385a10b8e1c2c33e845318964c22623c2bb0cf619e421e84530ea22ba60478c4b27362ba215cc1bd24c60264018809b0572316467e8ce903e216b489442b9813609cc32194390442498c15c82b706e619e433e85a108a6337c98442b983ce0ae42d0953085730aec33d867908a6337ca9541bda86e1aec93182730c86026404d952d037a316c6858ce91a06118408d93792612344c2d0932a837b190c139821f0036498c35d809b2a5a088462382b9056e31342d081bd194d313615d867b0cf210f422987510706023c9cd8ae9189633b40908cf89897046c08e8d32988f33c4a8d8f328573079c01882b90b4244a215cd43708c209cc93186bb013654b4321821f0036088404c82b90cf619e421e84530ea2023c1dd833f02ae43f46238c4b26f23132a96c643044250e4a9785a12a5a0adc0f39531aa6254d2a96c2bb06e60dc41b6867d15d2114ca96553599d2333ca99c10f261154c60189128aa5f0aec33d867908a60ddc1be8ae92a5b337c666cccd237233e266fc11d021e337a894c2bf057644a2a1bc6bb24c6190c15c809b286e54b468e8d011a6e546e08d951aaa5b09cc10f81a9003608842398c2511fa441447383c302b6055c8bd90fd07ca0adaa1bc6bb04e6190c15c9439286e33948dc94931af150de13994e70d76190c10f81a9003608842399391184a23f4882943702ba45ec3c883ef0cf2181c15b552b86fa0ddc574552988a61e6c09a9088a25344a40dd4f7788ce3ddaa93c11b261154967998d592a0a498c68555238062541c4a35509823a4c22671c27324c650e46718ce5199e16b4a845521881a547e8ed93e2aa3b02fc06f551b806201d441f88a7057a0aec11a81bd06d21684a8cc75d0cf1545e9c78cd891631f3c45854bda34252f2a8ac45d26c94dae229936aa22308e488848b5806622d2497c46f125d) (ReplayFast.packedGroup 6 0x30e89e845d08f2236c91888d1112623649008005041200d40d685f1008e015c0d280c3019906fe14682891699033672382310199030e22e847911a2230446988b7048a51bc8b4821d039a072422682c5077616840df840d0186000418184190b9a2d822c5ce4f103238fa1d6d13d08ba11e446d923111a2224c46c9201000a06b42f8804700ae441407a890b019b16040a1845d18ea31c472383cf23c64c14149817903ae38fc06a80cd02b607e472788650956222c1d6853881fb08c42c5400581fa218474b8e9f08ba001474180332429218607e800510c230449b68e8708ba251c13f921511a23a4c00088c123113046430936d1d0e11744a3921511a200044608417083246242e68e9308e6192435286ab0d8e1ed42558e8c90c33a3c75783bfa26a11749f04005800a394407e8e4908ba251c90a88d1000223048c4827f1ca9001607e8429008e39442d483bf1ce600143608e7f1822173ca2c8c12800b069422e9265220a089c0a18947242a234c4688001000a23047be8e5902b639e21dfce510b5203f42148035008e44f422e8947242a234c4688001116e23048c48417083210242e68491077e1b042c08f7d098212fc24b8c0f1da22a6c60a8ec90b0e441a1dfc1a508e64994324910524a6091435286ab0d8e1fa43ab88e70fea1ed49cd8157077e147c43089faa27b03f47244ee581863b927d4c145260903d61229264800b472c42388b7227a4fd421c8631000a3ea407a40fd812203f472941a3806616b40d1840c81fb03f48fa8e6f1d06068c89a51f581fa47d4995536d8b5200cc1169215086a453a995ce6d25e744d401985b1045a456c9cb914ea3eb03f47ba4ff18c66453a7bad27917f7234c45b8bd9a26a390a07ec09101f9239624b84d9022623925e5d1db27c92a9e063816090c315bc90440fd81fa39120d1d15b28cd03f672980fd11b2068c9c792791cfd068e995936c81fb47c407e81a308da011c2138421095e00d4104806d0182108c2f881ad01be0cb4192831f17f606947f88f750392168430090f9044e085c60a8bef1796197c5ec87d9069246420d1c0fd084e2a9a07ed1f101fa218448a81a29087050c8fa41a39ca216a4201884308da011c72a81bd0c664c3c5fd81a5044e08c47239485034643e4132885d0d12031497941a3808e057c0ae830310ba07ec5b081a31a6d48860ad922090c347c472885a910c24db69f292791cf12186201884311a2393c72a81bd0c664c3c40c8bfb034a089c1188e3f1c8e02b443091b281fb03f4995ce410b0211fc46d923124ca09fc12290f91c8e050c0ad8e3f260b044491752ff82be0a0c87c40fd88da2fec13f81a521f2030c07e4d2588da3492971d14d0049140e26c8502a5b71ed435988fca5af115409b824b26094b0e09792688a07044c281528b803204bc04287a2a4bb1154a3f41e58352079292dc3d70ae205da8d9c1a52365490e6a6808916c1484e12381a501124a6410e864d2735482e03884d926ca07f69ed88d083a707f40e951b9825e139c29151b3866e091410e5179806e06949095147828a137429a412d84960cdc09693c118424a2c041513b9132206a88ec12f09ce041a40cc07110313dd60ad80b2954f014c2368421229a2fea2cdc247006e06949328aa70b3653c42e1871303910efe01280fd84fe494c93780fd077e05820d1c59b0bd2170c38981a29dcb0eec07e81609b03046c0bb42118c7a08426bfc11b1df9210e0238035241d071e42191791dd506fe0e381be9a6f004c96b4d35807646045994d3382363b92696c11b02423fda695d13b00f5349e0ad8aed95da4412220c441089e19f2692c7230e4a014c2124d1782a2041a681c4530cf229ec33f4cfd82363cd267dceff02423be2676cfe702424022675c1151b5133a6230847c99cf46cc03d4ce588c2117c8704ce188c211747084cdf8ac215e47184cd98ac215e46c04cb5892e32d266ac45d08be3832667c2570f3619e2666c03127ed331e32192da9973118422e8ff2996f15842bc9012994f1c8c2124ca184ae524a64ec45325c5325e08e925c992b114c33b844f0a35318621e950c989311949dd4b8b88ba2abe020935294c71af423882770c7a4a8249bd5072689213622f881989ba223a368c6bb14c508061008cfc8d9b1414172c4d909ae3eb2078c4dd028a03c2171c64304e60882170d4cb0a090b06321827328710afe16482c5021106f6230841c81e73f2c08b8f74808b15bc2c290e2801f312464a8cab001e089c0188077107e229c0de804501e61e3c3ae82bd057653ea079c00f044e00c403b883f10c60924681920b18c2025c0078227006201dc0de80450f1e3cfc41c88d324c233b2022c00f044e00c403b883911a601bc15f82c1106e2064889883f114e218c0de845309ea0b9436882e305c21b3415e82bb0c9e2abc0b18b8b194e0da41b183d10ee224dc498884d192e03cc1248ccf2416251c02240f381e603b426e814c992f04ac64e4b8b955e00c4007822700ee06f4229810d2112325c08a8c9d1716338264ed08909ce148c2908cb709221574a124c97955e06f42299089001e089c01880771a6a2e2e22f93ce955f003c113803100ee20fc4538c97194d06f664a81bd001e0924113803100ee20fc431809718a6482c64e41bd992a31240de8cf117163cca0dec2851a66))))) (q (q (q (ReplayFast.packedGroup 6 0x44c02c817500122d8442a42319dfa3d4c6da823103723c44633883311762164774812d1e660f3c5788d5f1e99319e01b845508e23ba40ad812f223a020c9458c66846336d41188f529a2b04440b94231837234541188f109a2b20cc45d913927a63d32419d1c91e9908c60698471005a115427094811e6608c41e781111066100c22886311a2a20b441891cb116e2164205817b09221574901851a9a2b1384238840300a652047998111079e034c073802d00ba079c68a88bb10b205cc0bd81430aba154c25784b122f13456a4a840c906700b441988bf106a35547a048339e660f3c118802d081a16847a08d55106648049029216837300b489a85b1045a07b40dc4525901a0ff21dfc4ab13f107ce1db87c4819b00149e783bf037a07cc68a85251eea03347e24f759eea503a292c1f30a49384e79388191dc5149677b8daf29de503a1dfcd1503e60efc7098fdd08be2e447e2913522b623542925213805a4852709c1f31a2a4a6c1df8b911c26117c7934e13805a384c49b85b11e15384e90990269a274d1483d4c59925207640688e12877f4a6c01684731a2a07cc5c883bf18b2344c1038fda9faf17349144c5998b21604a4b91351ece125c8124c59880611cc62c43bfa57a3f5c1df8fc4a57b4af489a915b11aa503c22e8f20a57b4e44810529b83e636ba909d13522b652fa6a2c31f10b9346e0a284dd0a6d34560f98f2a9a27100c62cc45525352e2e21084250bbe10c23ccd3711aa91b86020845d005a234c46888d5171622dc46091cf1ece103453c92bd00b5081e24b857329fd07ce10386e125e607cc77a4659928e166e22e88d311a2235445b88c1239e50947b34207840e11e45c881bc840f19640f988d3040e22dc8e48efe840f19640f987992902115401688d3116e10342d08053006e100c9078d2508da166c0d2921724d20094103921321f2217406280550c2610822cdc46d00a6166c421c43108451e663cc8947271e2e447f947999df600b446988b7081a1684a2c46e183e63c12133c4cd0bfd07ce32c81f30e460bc417f86d50dc21c7c692826725e653c410685c91a12251c5c58d1b085618b2133d3911a8907ce32c94f10f32316499a927911a622dc8e4802d11a622dc20685a51ece1bf48a088db246223548e788d9122a4804468841125e63454689904f29f6414c230863301a61604054849300ba210c003803d007e07cc81793db025a3e2426f88910da6240c44a944104ce1a22a7dc46d00a6177c212864904fe43e435286ab0d66442299ac65929e21e6462c92f3266a251c8f99036a66b1964a78879918b200b446988b711aa473c9798d55263b472481b4c59a4f223548e794fb11a622dc8e4905094b311cc13f88fd18b2023a3ccd2790cb253f497994f1005a234c46c88d111b622dc90092311ece1034248950908da034c2c088430f323c5406e8f0d08be092c0968ee110320514318865114b2022496b4799880611542708c9f1e1a4cd4438879890870f3c07e884302f11e662708455026e092c041852300261e6498e86ecaa13196446a91cf29fa4bcca78802d1aaa3c3aa7ed4f10cb249e446a91cf1e3253ee0f692a6a9e349e4a778658a8b35164a2a4cc580823312a77c02d11a622dc20685a111aa473c069945900b9134606984d0a99707ac95d54158076505232cc6591b55478e8f18556a47701c491d54678ac2376a9a8c4e126a1196632c8dbd25e636b2a1bc3d70f561f82905c5df084919666de8b9124f206f432c88d32416000ca1b91cb1b6236fc6db82310ede518e319865aa86f234c32c94370c6636faa1bc43b1b6e13640968da8a417234c46c8659240222dc20685a12416477ca318e04a41736dc6df812d241636a28f1c7a904ca1a2a32cc8d92402234c8e594670462478c07e81e704ca50dc32c94958b42485aa33d4811b61518e11891e328b3079c90bc037048e485aa1bc631253146d6118876f023e46d295dc5992576174a662c45d005a234c46888d5116e23048e78f67081a29e49dd805b0dfa07642418cc4a84b4eec26093fca7c3081c169946f0396009c922484d80e221329e7c005014909be137890112514e5e0f381cca6574cac9c75391805a4db64a3932ba6e62352002c09118ee0012940c4730e421c8c13f9462800b02440028e4aa47713649ed51f5898e286a8c4c8bd23e2197a7e7c5b10b523f3a268c49709a1453e3da8587102944f61ab91909fe316c47f84f7591a622dc89a8f0a815b02b40124e9d806616c4116914e9d1f0b0c16381ce8717117422f906c85af070418e838b05ad001604880049cb3118422e90ba98eb00cc8ef4c1188f248ec1484b61908e46ba485c047105d21864a38205a3b65442002c0051ca507ee10281fb06050eb689a915b11aa5042002c0051c89030e9a28e9c800b44f422e8005018639b4066d3e12269030e7ba80059c8200141048035227a117423c88d92402030c132827f034a03f422e847911b2245446988b711a2391c13288c108ba0914a3781cd03921684161840d10ba000400184171caa12a425586330d164f6c72787a909aa11c40ae855a818744f401a8047075a030c937843d088a111c2248471034a45a41128025044e091422e847911a2230446988b7239649fc72a8e471c9e18cc8628f7d1032196c72680011c7e1d7420580fb2501) (ReplayFast.packedGroup 6 0x3d842ef892f0aaa33240d346b380ca3dec85586b30f6a0fc440946c1a14e162c85e4215812e0854a3c803127ee117c7b2421582aa3fb20eec6e1000a00c40ee823325664fdc2308f6a83bb1b843608a75000a238c11781dd198a234c46a88b7239e45b424c8097086236f4a16816316ca017406b84cb099a303c60a819d15521fc43fe8bef183222c460b41dd9ed200143708a75012e36f4218815508e21b040fa8b65042a014c87c84210846077487f916123d21b6454d8c150f4e1334602421596ca00c4a2a80971cb242ec10a945329f2304c01d891718ce07748f448e38062214e0de93f68dc329d400280310dc2214c11992b325e6081c9fb9277209e117c2bf90570b16418a429c6e108e629d4002885311c6014c04b820f08623dd421185cd192608ac82f905904fe07d42b3944716c5238e370868314ea001404b88e290a71b843418a75000a025c0aa884911c51b8600280310dc208cc95993f708be3d8c53a80050dc208cc9598031040e4fdc9ab91b1092249dc2bf885300ca42949fc90b88dc3001453a923b08e61b8402980970862108c2e69479192700c403b93f7236249dc41f845f0992207c8748e2d03ea17fa370c6830062025c6af86e1192642bc41c88d327c948ee0028a7502aa025c7f6c8490062081c3418d5f0dc2429c64988b31072496485e4d2789da349a53ac005006229d453b883911a64e3c23f85811e0e001453a8233006229dc41c88d308fe15fc2c093f708be4d5c91d80731fda01340524fed9fda4b6c7fa528b88be159c8ec523b800a29d40188a771076456c9fa883911a649e47814a75800a29d491d8c8f84563c6253ac0052476089c64788d3107222dc53a4c8fa71e49949454a75806201d4117822722da323c24b916d092200c403a810d1e763bbc7ae84e72782488453a94eb0f261652945d279203548ee002803100ee20e446992791e0948d62c0845d23b1489643481f6a4473d3c40c8ee89a2f04ac2738d16a40b07d489052039a9a43e2496d049125a3e1a8f1c10f287a45fa31dc10f1e9e056c77444db8c76136c4474b018bf22c028d7c4e7021545fe087931aa2f31c2c2e4515d88c253ca89bc4611999447601892148dc31174a918947246a33340d886e0a1db117489b50c580ca3dec81b503da552147a7bdc1350a3d3dd66f992ed1c65238e7ba88e3207a07b4a3e822b229220ec6668265239e117c91190af0076319a7bace0f1be6386e4a391d328f935ae31c934e820f05440834d5f9c1e251c469883928f5345618d8302998b4e3c23c845f21d9324ea3e807728f240f2647c10f1e0903362e68414800b001404980cc925b18cc40cc467103103360668e4a8e671624270892c834f177c0d3858909c212c425785570f721a6c37685bf0e65319e2388155011d041e66183370252113c0834b6188e61924929821f048a239c47e860b0d550336002809301992bc623091de91c700b4a2a894703da1b8245dc573247611849b14831a7ca4d6c7be481b88c238ba2aac7250e4215523b0c5cf146d03360668e448b17055445940cd819a00b42c5846110361d841038ec88ec30334016858b08ba001422f881b1062081c3b04831840e3aaa40dc58b08c2395400280cd0b16117c230845d1176015c7598af11061162e2c580cd005a477c726476190a63b0a2c5ce53019a00144718c6716c2014c23c88d111b22454293846d0ec2099472a86330d121734212914d0796162a3b0c46d0a4e11e446988b71ece124446892f3288e1d8440d86330b15206e40d8e9283a7054409584e71ad6053c68b90f90026007c13e821703a607325b0ce4916c20332633c47918ce166c5784c6788e611e4468805716c239245c5856704fe149c8a683cb0952224c88281430a6a10e42c54b618b3611e2471ce53019a11e446c8915000a166c57888e316c2393c23681550b12138487c855704ca1ea470d8e5496c33ab4759847102aa1624270863323c6023a578c0531c91238e00280cd08f2166c02b88311177393c002885382aa212613f90f88e670c0c0e987330c5120c6239842b1d5a05542c484e1220a22cc2ab8eb50d3615fc607482191f616ca40dc8d3116e3d9c248876111a239ac6498c8f103218c466291691d660694122846d21f20894943833f0ea2147a3b0c15102563dec04740cd819a363a366c47124490f2e0a88d6a846323549f240cd812e001202cc3b307f1001600280cd00b24f3a068c0090151016602c8f22819710348ae865c80b3016477e40ab87a2400202cc2311b6a3d4c0dc8f1101a602ac79983cf1e9e01640658f4c80b302ac7998f4f079e034c22a80591062216406881451a29016622a8f331e9e0f3c069802d00b203469618ee880b3044402c40cb8aca431408f88e280b3051402c817300122154423931a815702ac0968ee8815752047a78341005a039c0a280cb105a20c493f8847116e21647a691af081610342b281130d9a32ac65780ab0936169407881770ec21b4c1e5917e819752047a7814501ce0d040168f4d0aca044c6558caf267a126c24a8af101a2032c40d805b001200fc42491ae903700b47a78113267a125424d8caf195615940a280e703ce07ac42480f1292a103445d8859227205dc36683cb0ec2208440d48499092444c8ad885311c210340bb86cd0b4a0f2c3b08d5095e3)) (q (ReplayFast.packedGroup 6 0x8560a1905b02b6034c2c082151f1908060fe803128ea398404d820127523c1a100c05308da3f4c13b86b50bbe44145c586a3251615347e641fd8be2089c6628203040207f413985b7272249947a445b7850a00c49c78a7711a621b484688b702861124206808f0b422cca0fec2030476089c13981fd0136499478341fd813600c40fe938f09aa234c41c88b722de1034205810d0b42124427b81cb14ee3f8c4298fea8403331410093a9050a17c4208827321f2050c436823b1e7a0a142f8841104e643e40a1886d00a6080ca3b8d25044e00c484681a5236616dc221844f043a53a41628d45107620e48ad88d3081a102c9f085a109220c0c62681cb1a6e11fc23c91f302ba123c1ba855d267233926a2d1ab22dd162e3fe92fa8403014c6928cc5040608ec113809b04e651dc87c82010b1649947f3458ba1f2014c23682031e0e1ad42ef82b717161a8c1f791088403080c04d864f006207f49c784d511a620e445b916f081a102c08685a1092213dc0e582011fca4234221864d0a46162c8cf879f0d7e0ada100c1cb058604341008d4d10a6071a662c273198a32fc6a0d3911cc23c3a662c4b1198933261f782b6998b0a142f8841121f2050c65f886d1cc23c6a436ce6100624e3c46988d911aa236c45b8915239e48c420680a9007e034c953858102f20c3c0fb886511fe21b42ea915d073e09a265fce6101363bd265dd1b109964762649c5811bc1323e16282c7044931261288200982723649c740cb8b62032a5b0d13720892aa62cd93e494ef166c9c74a758b6216a48304a738bca4bf2497c275047e0ada48bc6e70f3916de2db88e38bba4bf2444c8891eb522c62d885a91e2d217639086a28a03135c28041fd80de07f49c74853834a45a410e844306ee148a424c4971bd920ce24b8f42903316c48c491348fe316c43b4865e88eb117423a47639cc23c42399c57f24ed1b862d0913e8cb710d432d46c188ba537a359c4910ca3477423c45bf8062125c0908ce68b1716fc38781ca8b13125c8d844f9806243b2258c46b0bbe48aa1e3c05308410d8e087814524b50826018851b0a4212440868ce683a7125c77f41b98e321c6c343415589ce04c429040fd8082535a05dcd251a81001605d8f2b017600149ef80fd017600140dc81d3044e49940aa915b11aa4e3c79641558476089c01893f5081a45b41048ca519463cb479481bd1e3e194424b938f034a041c79288d10b364f847098f2102aa3b9c87c84b110b9074e0dc80fd0176001401891b100ee4a2ca3a849710723c9c7968f2511a6162c9288f2e8373001405d80fd037208ec113803100e60d8c0e980a486c749941404209a7ea0822140d15b11aa06f423c41d3a7ea074a104cdaf03a700d42068f291e3e16841049218837301cc0dc81d300ae02920e9c031256651d47968f29009a36ba0dccef7246a3c820d3c10f1f05067e087935881fb3c8c05dc19f1ea61acc0cf80bb1b6a06e478840bb833e1acc05d8473000a08cc07e81a703a6014c5c5914d23624acc24b8f511e9a3cc4916801504fe45341e58b6083a736d491f88371e822304a568f4e834f03f40aa819f0d6602ec2398005046600c453b92b31076456c6da88331ea232b465885890e663b9c25481d321f20a040d341d3806229dc41d915b106620dc4608233236212447a093bb00ca29cc3ae8f7a8177001427c80050d6603f40cf85a10b523d541198633017636d491f91b106c620dc24b8d251ea232b491181d31e9902ee319823302c600c4293847102aa0d8c87c826514ee46c441f88370922125c6da91f1240224548898cab195e3d349eb829129060a4c2c484e10eba07ac2ab851f1ef61ea4086812b1e661a2c7748349078e10cc05d4363846600c453b91b1106e20ec6da8f411182473c1b146b3812e03f202fc1ed00be51f207ec00501fa01cc0524363989201046b740fd833e001401880fd06c613e4823881d28f90d8e0cf83631ea5155625e932086c7067c07e85b11e2103f60028555046632240cf8efd000a00c42aa8a77107a216441f88a7240216841198035033e01cc3598209034a419c0e682cb048a3ccc08d83cf01fa0d8c132832f044a1124937814302e648bc26591b08d6716a47a84555833e3d4a27cc23319110856087817483bb1594a69419f800a00c40ee819f0466214a0cfc1dd000a067c64788e283bb001453a81dd033e00c410a823325e6081c8d8928b27ee4d5c93b849114e615742bf875d218a014c2ef8f1d09f21b8482644f982aa24ba10ac00514ea07740cf8c8f0062081c03b91b125164d5c93b883b0afe132c8e7821520b242bc02687631c5908560aa88490d81067e0ee8a75000a13e4113822f046617c410a8031033e331446988d1116e10348b686fd092606b47b78f65197632fc79d81071dde35ac40c419f8062081c04b81551b7a15540298d2521f21acc469938f08fe494484a8d8b21ce157487a81351dce0fc43c984b1033e35141cc46b3806220e445b807522da04347ae849102aa11c427085890a3e155c919914b27f23cea2aace5908f2166c7a344f9800a29d40ee88e3042b00c410a823314ee4fdc8d893571072117c539849111a61d7423f855d09f215fc04b85550d66014c7ac86e188e640f2359c0651ef6428a2aac47302aa1acc02985df25fe43e45c5892f0502) (ReplayFast.packedGroup 6 0x1162bd80449cbb15f48604e59823a3d3271ac23f043d0da61b48daa9107220c08e810f1b9d384e24888529be304747ae4de9881a102c6e2c5a10922340a6e1cd6f1269362e77a82351df135fe08e8f349adf125c7a64d5f8f1e163464a4c5b88a619e42208c5b0a41351601882069a830cdca2b4d3581a63c12695ce5d1965346612b88529a2b1aec5c54cdf99be38842b68e289a23090c33e4d0f806204846958d0b8ed64a42684c58523b1341e22e936899c3095c8af4cc58cee32fe22785228c5716843154c938352089262dc10d27e131360878fb8989306c49534b8b8b42331a5b0d007022e3e02599c83911a6503a138c27129cd2c3ea4b840c95bf54641704a7788a6331a53ac79b08a619fa497c75d072924b6197839491671aec453c6431941220e6e18dd890db1aec94148538f36340a3b1d2dd0f860572325cd7f1e6518ee1f982b68b6f04c4084837b29d5160e196951c89f316048ec448f8132013a1f4c64922850f26288849e86eb474c9e44369823636c21b3c11b023a381216acdab023a36da11cd11f0e761c1c291421d823a3c4a10ac2c31a2907f613a925280ab0d9c03a404f809e0154730930b256608ec79981fd021e3c4477482732365013e02a804f1ea101560278055042a08749598215006251d49d48e34843b013c02a8215256639846f84215843a36ec9d48214843b08e46d64055809e015410e92b3226e4ea47b5421d806201dc41c88d3050a44dc95984f91912398404d90611f9e40ec930934508d6418c82b86b702e71ed40aec27511050156027817304e64ea410a93a9043a3dac018938f05aa0a14018938f02ba23540a1805485ab4bac469421d813600c49d4908d0c62110c2278f030b52450498594f9117a456c08691f111aa195c23f875d09fa15742909008842b00c42d4921529f210720b9c23b1cc2013c1398f0d197e05cc87c8d4082e732fc113828502860854a1c8337089e192410e8173003e4c240868108847b359400d9104842b32fc1138e61050a00c40a182150c9235949408c8f035222c42069309126e456c087811d11aa3e2c7c49261263e3e3c1f486b70f26161c8d142159cc200c40b9840d2612456c08788d5271e3e320b9c5a914ea057653b886c809f05740278db480ab473c11e404f806208540278c890b4201dc41d91cf00aa05740b98273047b4234224823d04e634d4047417382e6080c0188077107e229c8d884911912168404d823d04e642340d2821d0396110c227864d065e0b2c16a8f332736046c1b4875d0ede148c7a642d5847a080c45982d482e7080c0188077106e444c8d88491191216840ad8527028608f4139908d034a08740e5844f0c9a0cbc19f863b06ea3ba442991bd1e99015610a8031009e01dc41d91cf1cc20574139817303ce07fc1058d6100aa43e481a417382ba085402782731cc200c403b883b239e05cc87c8d55206905ce0a182151cc205746878d0b0062013c03b883d10b220ec8e785f1050a123c799811b01a6544c9538173007a00fc18783c92229123e0ae8215009e09cc7308d111a1a08fc459904b091e11cc35a922b0c9223f449785e104420fa498f917a891f00c403b883f23e246c42488e612092518c2c1875d0ece2d8482185b72872110ca75404f9cc2057402782031e2101566888d0d00de050c6a6931f1f0e411408784dd10f9013e0ae823b1e66089c3b1804f27520152027c273211a0694224821d011e0b140088051009e51bc658947080ab057410a876304763ccc113809b04e622cc02a892d05ab42340d291b30886113c325864d29d208740b08ee50602031c16a81cb0b424c240878ee885ab0b1416a837506ee1bb462d848f038e4c42496c15f0a4e08ec7998227006242340d2864d043a18ec3e0930900ea168432a8837039623041ba837715be2c3c7a08f550d0a516a02ac22702ba08ec7998273042a1d8c04d8d2500a651dc496846d034a46cca74821d02c2031c1e380550c16181415b836d039524b629381a5043a18ec1629309263e168462445839cc200c42c148b38d7e33222dbcf87125a043c92745838286056c7c380d30b06043c0ba918b00e908560ae81fc840309cc87c41fd81363bf20aec15d0b6e080410a8e6103fa00c403b883911a64ea4a088de8842b07f401894750136338464991d883fb089c0fe821524ca08ec11c822700de379c6f4864908ba53d46e2810f115508560fe823b047200c46708dad04e6210410a45b782ba080425880310b6e51d46df45b79cc2026c018823b1b5a09cc10a883911a611e423f84611925085603a810f1b6246cc6d4420182ba07f604d8daa82bb07f4730803128ea0a142f8807709f2080410a883911a649849a2815d275200c403b82850be251d427c8f4882bb00c403b883b22b640fc81c827320821ad43da86a30bc20574459931c82bb1ad46838d0902be057418183e50e6a453c98e4215840200c40fe8077050a17c4a3a84f91cc2026c7e393a91fe508060fe8c890b4211b4692805304020854101827328ee43e42db86b50bbe2e2c3518629018e0f0c2a691090e6a12d437583028b6f16040de91d8842b00c40fe80771072234c100934500a63494236883d10b220ec465947519121684730827321f2085435a85df17161a8c25480c70786153468c80d30b0243f426987270c51))) (q (q (ReplayFast.packedGroup 6 0x104e12284128b7f08bc2df44658b9e18cc2328688a0630dc411143c18d360f043e0501fa03e40c2828c22b04664142890d165224231163e98c44a2431f2c5ff4c458fb23112453c031114d3b568908ed4914f229c03d440f8062495c20751218b5216b474851159076456c8f650ff8b4229d2876d24126e942563c792f4a07b158426b942a9ee744e481e4d2f812a001268fc24f088134062208520998311bc35586a50f6a1b1a65ec5a10cf113b6276840329b132a61309406993300a441c848a82e711bc0b94c918af64d94469927f239646d2647c2610f224fca2f5c4531ee516760238d0083c307842ce85ea8cbb469c32e4c83859e048c425888699030c9c382880b0e7531f63ec913c98d70b349c081f898c30c2c168426f8e3616641374c5d98c21a9a375c6eb0dba1272627c27f22b1150e020845d26a611e229dc5430a761142609c4530f1e4fca245c11700e9031622e93788167122c06280b284a700dc1294ae18e0e1cea211d38729d90bd6029846d0845084e17a82e918f22b842de82128fcb32f446587e48397095410185bd03952b8616382c304be4c0c03e81d08fcb2b8465e82c528621f9462e802d18e631f487693f708c219d468f47e5806631cc86287e5044e09946358c4f190207b433a8291192248046094c6ba7ee118464191490cea31aa641c6751a5d31e616382c3006e097c0e44c4b8c7a114c9c94ae1812e040a43ac09900090bde17a82f305d20bdc66047e58c86323a081c891050a040c0024675858e0b149704103a1d2040a09fd26d2209040e654810308ba224464c83cf058e190c162822504ca43b4a4484788207040c4488c99079e0b1c32182c5044a099487690951906046c43a80788207224464c83cf058e190c1628225050a0bcc17483f7212a022409f81030cea04e462581408ceb0b1416187e515c1040e16282c9021a046c088810318f104fe84a8891050a0bcc17483f70c86431464c83cf058e0b141128089080611b4164866d0cea114487f810315e6046c0888e3e81f303e409f50ff8a1a0502876c227218910ce21988a8a1d30934862c2c7058a4f0a84acc73212942ee1e789a4a12b224469bc2850009328e0fa945498d731ac0f68d1e98e70b1c16293c498e3093c1114c4b858a0b248d74af5907222dc41a9246870711741c148919122328c4658cbd091e31ca575c45325a921a62c0886891970b1c7c64891812a328a0fec2c7058a07f202ac02923c6043c0048054911f09dc239863d0d621a92434d1d522dd1f9657a834f15d51cae13091f68d0f139c15f463f80fe05022eac4530c7e1e5433c45afa44e43e22d2c5bb19390f1e029846d08060f1a02ec1f100b90f1e1e3945d25c514be39587e482f34ddc08e817889bf056c10044d382b638fa0dcc2a321f105e62bb883d10b205d4075c1430401013e0bc909501d6118404c802d009e485472840eb81d605e604c848f1b1d03ae84a82c101d602640278e4881d711843198099005a013c7dc847911a622dc20685af0b4a390c1018c71005a118423c88d3116e10342d088d9122a06e47b388db2462235446591cf11a2014c2f882850b02034ca89849300ba001c01f803d111e135485d810d09a6393c2978e3f01d6137c0bc8891061e4892297cc4b02b634dc08244d3911e06e426d8891120621a42ea81f70d0e0c5c29784d2a17705ec0ba830f074244526a0c273047e350284ac48f1c953e0601793569b870f4c3f04b3382362ccc03c4d8b8b764fba67cc4470a451e669ea8cf8858302543cc82c11c95341e8cf82b69167056c04748a79f0220ea160c2c10f32026402792631ea51e663cc80991166229c6c948b3a72239043ccc2c10f32026402792631b791e6601884650f32026402792631e090b061608f11013222cc6ca93911cd922ce23280991dea36b41c1c0310f310b0645983830582026445348b58b0e127a453d3911b1d0e0e72082c18066119404c804f05820e0c45a84f9046a36f46dd83750d7636dc4538db0916b00cc99542c1813236ac04c804f0066010445a8d071e0a0b047814d078066341a0aac45302a90b0611386bb1b1609cc1718f8d0c860b04197801b19423b7c0e38eff1b8645ba683cd0700ed419e3c78678a0c702646c7505988e24ca23ccc5810f31231e23284ab295a1eac46388f10a6522ce04a88b29b8720dc41d911322b646f420681430b4221b40474d158aca051429b48b391663bf47258e591b8522ce82c906300823d4c68a88b511663d4268ac4531c96192c82f93091a2a3d42831c0991b69417e015905ea0c3095c160505f83e2448282cc48f20b1350627381311a81416604a8e4aa0af4bbc53a504f907a16049e342e384860b8a824c115005e50320cfc19f268940f646b93e2a077393c118c23125f12316224843d25cd08c64628230a07311849fb8ff380024e224d7c9a1036626ba7f8c59518653fb6946930e9983330465e83029fd700cc1c14fc78b5a241a7dcd4f722693e3e0198ff09f1b09cc9644f81a2b6103a7bdc57b0ac239e27bac40b1ed7125c72648ef8ad623ba626c11d189903ce08e80f29e63143433f4eeba30e04540908eea9ddf043c7774dc5806220e445b8075081a102c0868dc49dcf031c212437586ea545267ec11d19f9354608e8f588b4f169c6a841558f360552772c78728e5) (ReplayFast.packedGroup 6 0x9d471a53bd8b4a44b282bc25d20ad4e9e272874d0a454e86925947ca7371684670539585a6512a9c3cc2f18621f645f9536b8b1a526284ad0950d724daa9b8d1d528f94db611993f6a6d7362c9b553698c860934a495363849a190c89785a514e94d6e46982271b894d4e35893948ce31e4435c86788ccb19943388450997f1e6c65f45a589c6111c2d2534f8f2209349f9534b889a10fc13093498f0a19f29a0c78504c22b4299ec02d2a153fce7f994f8a6771e1412e8ad087030e040e8477d8efa1e2494e47858f0a1e5c94e5339805a4d2a13cc1a904f24e325c1d1bd1705485e127864308e609fc9c682210036008c047922719dd0c7612784570c8619fc01b93032862069490b837d06394cde09b8852a66b115404146e180621e6ca498677044e1b82995c1db0d0a247298ec3a7238a052c985c851113d497e0eb828b03ed35ee1bc8d7aa20300ac9b648c58486231489750c584fe319a7f1c4890a8e13ca77fcd2b0cf933be321845708a132e63f987c088b71d14199441382624dba025c23300963c12169c64d0672104a025c22f0456089c0258ef51dfa190c8b48031218a168403994f92a461034984915b11aa11e422d845f19360b4c65c85bd257e014c8809011095e109265cd2bf19710b4ea18944b05a60ce42018fe29937349467742d38b721704a18944b193a0ce419e86c880974c2c11381a50096074401a8073014f0a14052404b80e6089c117931d1df2513476f94310c8645a41dc81c7218a0a1416993a115a20294a18832f034a00d49db883722263bfc92f8c9b014e012a18ec1d1063a4c8638782daa63b190c53a8ef8a2fb161c8be531ba71e4aeca76453588ba12ac2b38534a5cb1ae497252c1805e4b0498653118062045c26c88a8a61f10c4a0f530b84563bd2950c63d0b22165c289c46f0d5e4a82284c5130a114be63f3931295c30c9c4058ae080c3018405251858df60d5c1664381871e461215cc381057118fe0c9863ea5a71c2496951d386fa4d226b3d219234219f2680c261026e1e6c68048d791ae4f92463c569118d2d7e288849c8a1f143c24e484380a611b442142c7a5f22d7c1638f8d05ed33ce2368053283e182c2124b5fa5f22d7c04a809b009e33ca61ac5f523a52d7e33a8d670206026c97c487996be21e43e787d90fb630d297fc02924094be665687e525eb193c00252efa6823c5a975c54d0786031c3e186e709754b9e1d580b711154b8e2a388a49f7b043c7de52e1880a10fc29084a4a5bb1d6c94e52db8d8a16f43614cbf997e524a961c3b3053e0ffa95ec3b305420ffa959c3a5066149661db87c2a0a30edc3f983fe98bb18f462e4c4d838e31347264fb78eaa449a7bfcec70b623a2a626ce41022638fa5b0cc4d16c135de43a80a4845b08b481246558caa3d725bac72315d22dd46bb422da0a23b1c1168e8a9ccf08ac945406180c2023a581cfb71606399c08e8f7e96072c0c7db4e599cb23bf2581c113022e39ea568c43f089a19fa3d8c19b101a0ffa199c3a7066514b629683af0f6125b64b680248bf317e492c8b028bf317e456785f315a117e62fb85f915fd4aa6222946aa537007c112529189ce146a292c19b0a4933e622b8676887b10f467c52098ace482218fc197063d4a361a8926ea5070ed40b0526f8fae3cfa92dc43f08961472775ceeb24b6391a6eac2c11ba939ce73f82c11ce532fe2218cbe97e32fc479942158e420edc10a4b7d96fa28f218fc31f01bd49b62478f3aa4b73bac71f81191c993e160878f84a4b32c142fa8ad4a4af113461dc02304492df62fc899896eb2dd45be8c3aa49f13fc27e8a0a91331d449d3486f913221ba102c20527c943b687688e8a48f15ec08e8432a477097c0e65235a34a4c4a919c643049250c40d2867b0cfa17042dc8d2b0ea24a7437684ef08a148b6016881d247d48ae22a825928fe487600a921ca44b45ec351477784ea0f9a0e0c1c10eed488e287849e95930d3456452198ea61efa219c4970866477a8bec45309c21e3c2f58521092245f2906c71503a145568aa8268a25b11cc89651f78a2e0e2439e49258dea4cec99b8924a3db190c11051e98eb232ca8f1cbcd06862fda80ac54111b93f4637486e509e5197693f91cb0cb93f3e7e78fd12029032e01980caa3bb1b5c37285c8986f02fc5bcc54502c12dd661b8b750be62de261bc5f90bee30da7e8c5a90b5a3f428e9c1b31e2d46f617c82eb0419198e3c186630f2a53428bec10d1269459622f94cea29f0ddc33f419f8062067a890c02924193fb67f6943a978f01048a74283850644123bdc5f9036631f23bbc31d29511b2e3bb86cb0ef50c0e161831d06052f060e0832087bb0c1c8be83dc96472f1c5e08531164531168909165188a3002633c05318ce02928d9c1ed03ea3c5a890c7a922414256229909484f7058c160423d84fe08f20f2c27b03c946be12693bc996f15ec65b4c618e023182647c457191d338635e8ce0847f192411f46d184aa1b42679c10319e521f6038887ca357119ca2451a7889e4ce28d1c75308a114ae2958f36a31309fc0ad859ca30f00c49ab516d84564fda8b0c20508f1457e01985ad161d16962da85a4a2bb093c33f514f88ba50628a5c25f0cf5452635091a51149450e11391b0a27f0694695490d8d2e243289ec02d08ba477a11fc23f29e9)) (q (ReplayFast.packedGroup 6 0x43543b090da94b727e4a48895094af100c7a54a559b1a3b92528cc6f1c764cec6fb4a4f9416284c526c4050806133c2618953283a2822525c4971ec1292625f84cd12a925d64b589d506a227ca4b2c4712561036605b816b01b1253617791c0927b139c57543798046088a094c1291279042e010810506f2042a49ec151235d0cde19b824d277d24062de8e508dff00b4a9042c9859202c4a2540ad8dfe02b4466c11b023e393243dc573181d21de79f822f1e5d214694d8108909f36542478df28fbf1d2c38187e70f3d0ac619182b1238d1dd63e587430ee91f061c6829b1e3d065e0cb92928f73069412294848dff33ec72046cf8ea21e9234cc34706aa2ef22adc9bf0fb226f2056c0ad1afe4f3c75240ad99f639c2024c04901590e06202896b13e6512c1c040c1818202fc2ad41f9862a07e49c08c60803f1bec0d782cd2702007a348c517100246722e9c6731a9d0eee07b83bb23a507061c681c0854b0c8c15283f887d70c8c15283f6803f0a1ca5940198ba60064040801f07d61fdc1db8721058e197c34c945e8cdf03a498e465fa62e023a32dc30b2961092ea5a82ce829703a40a540818032092c04043a592ca259c0d9897481030ad43fb801f0032154c34d813e803f0e9434d8187076e0ad43fb83ff05de0b9c00c8387070a0dbc00f87c30a9615142a68d27010247bc29085f912e2252426289728bf331341308d2e810302043378d768a9f1bfc0d98c6a803f1a6c3aa87b9003d0e960c383b7056a1fdc1ff832705ce00641c3838503e61f04a0583a50a96153436b92e1123d007e0b08109003e494a1d2c7530eaa0ad43fb81f30a9e0e922e9c0190fee0ad434d8553849a1b0a1e6c30b059d0b9e0cb911a829702dc98e4019856a0edc3fb83f902961d543a986e7237e504c0c3801905de06741e681f305ce11c42a98451080612da1e6c7550d361a643ef9270874b1144173c66f0d85052e15a83b70fee0dfc88c91bf2826065c0c3801907f20c140ce8163291a0f143e183c10f82149c95686950fbe052c5488a510b4219ac8c9908905ce0f346158bd1160a2d0461f84fd074a1bec2a3c0e919050f361e6854706a20d3c57345479e7e3cec3b387d71f362cdc0748af8879b2c1c5a18bb717be2ada1d2c34d069e2c1a173cb6d16a62dec524865e82970ad41db87f706fe44648df9413032e061c00c83c10f821f7c3e183f9060a0674a46814b05ce19ac8c9919717b62ee41d28a8d149a0f3454a43a5899e2f5a173c68305ce0e945908b31165e24a40d98901110251121d2c1d90e361a0c1d28be7177e2a4c5d38929057602dc2a343a5874a2eec2678a7e874b076438d868305760e9405b84cf17ba2e944948547875649f21d2c1d90e361a0c5478a7d129a24a41d591ef120a151c44a80bd15150b9e5338b57099e2d62168c0330ca1052e15a83b70fee0dfc88c91bf2826065c0c3801907821f043ef86950d061f0c956852707f20c140ce8163291a1c843d482c7078a0e9432d82e70cd6052c94e91ef25fa3eda0a5c7c300320f043e087df0cda42240b18683074a1a4495682250cd619b40ec86950d06149c01191ef049e3bac2a385f905a2174c0a542e7878a0ad43d487f7076e0dfca469119237e504c0b1819d032e0fe418283c10f821f0c293818700324ab434183a50cb61f7c17343cd8fae0d7c79f414b82962a12173c1d90d064ab42378527076e1fdc1fc830502c652341bf8721058e2e044279271079a151c7db86c7287e17c416885d302962a0454184c31511052e1d382bd0e3602dc1738851029603a457184c515c9174e1d382bd0e3621dc05b889505ce20a448288511136174c0a586cf01d20cc41a78afb161a130c57b4877874e0af438d8877017a22541738829120a214444d85d302961b3c0748331069e295243bcaa3154a293c388919b15390b460ec871b12522414a2180b7017a0b4454047df810219bc42742d19252240444081b30dfe0b4232dc3a7057a1c6c113887b0fbe196c56a8b4f14de076c05b91171591196e2f98a4b069a03a479f8f1f1f3a0a54356887724023cec79991cb11b211fc23c87d70cb521ee5638a6516aa24f45a547df844e292479f8f1f052a21ec52b88cd15aa2dbc3ef80e909fa4f5252bc65f159a29ac5a6893d83b624f2524c34d069e2b5c8c98ace8cbf089c79f8f1f0fae0a5443b91cb0cbe3cec336866b16ed0e961d28b17162a133c52b43a59492296c52e8b1f167e2b0c1d29193069a2d1452f94b094bb1bd452e8abf166a2c741a69193074a2cec1678a5fa96e21fa52eca5d1582464c5628aa124dd29761a68f3f0fae133c52e919314c1296e5948b25164e2aec8c9928d1655292649489011102292452d8b29099e2c92524c6ff03660b341a68a4894a31f0434a87c3255a149c1e08a9114a22d0452f84cf166d29465288b6d14da2dea528ca8714a230e45598bb317be2bfa528c3a7057a29445da8b05156a075c1a680e9159202dc66b911694a32e8c5558a51069a3cfc2bf8f3297472e8c2678af8974724f40eb84cf17552a1e5d18bd115ce2a1c5efc1d712792a465488be9099e2f7a00cc75722f6239c1e087c1249a0064882437f86360dfc1fc53d58df60d7c64153d38c2e10a29e7c11f1c8d4f1e017823500ed4f1631e86ad0d41419e35c9066a7874ea495f8004a783) (q (ReplayFast.packedGroup 6 0x2a060c3808e8bcf1a542f34a7f8a7e12ca53ec5f5133129b6390874b25392976183918494af113422282b106464af4355494b929627f252ac5f714052946201806b0859292e13f821e936f280c50287cb140d156e2ad89b6906b20d44ce49ed880e008c00b93b313431c142e3494b8be6280a39cc61d03911b7617486dd0e71207640e8a3a906b263c3ec899a903b28e43ec89ec8ec3278c50187d9140919ee5208a3d0fa627ba2e7c99903662732217ca3f147a1f644f741c3944e28fc3eb8a3c80f329043e78a3e80ef29547b8842f1296070c3b080770d76029203bca5d006201e4226843f0cf6168440e8a5d0b9e3cbc217844d00f210fc33d85bd0cfa00c4a3e80771a42348c3c288768b9f008c7c6442f9296070c2178da71db2295c2a18ec0885f00c42178f2f0b9e3db44d088350d8d26863b08a5710ee292c9ab9000906b252c97682c70062295452b8079080a20d45688a510f0a328c6b84835a5da00c42d0840d117e20d41b58c6f272a37da2e7c42f14aa01e43b0844d087e173c80c8d871b1243c49a48a4a8b9f252c2178f2f0062295c03c844d087e173c33d867d0b42103445f9241106a4fec1b5887718de31b43c245cf929610bc7978a5514ae01e471d89a125fe499487a442f8b9e10bc50045cf885e295452b87610b9e43c435882c121e5173e201894b14aa295c2038a6d0d62179c4ff85cf21b6150c71e4a6da1b2150c71d442f8806252c2174a5594da123c52a4a6d94aa01e40e18023002e29b42d085a90b623b647da8e9494db070c4a58da7005a103445f88350386295c4a58da7005a1d846aa8e8094ab252c0e187610149252e201894b1e95292e43b8f2f00f21d845258f3e92973d5c52e803100f21d84081845d23be0264797894b009608cc43b94110b02234c8f08839116e12449db840d021a16847b08079089610fc20384050a46214c52a494b934e32ec034894a94970ff485d45b7940610de26189f885c325442678a0280f3070c72b8079089610fc01082e1228612442db8a4b22850b86779822727f620ec8ad91b7086e043c0e1876114da3d8453e80a505c23d5a53eca57044e4fec41c88d300f2112c21f8a7d0722146c2ae84751ead29f6225843f0a461e6c43a4a6d83861d8427a813b149625ba085c44b0215299e8ad951094c31c3c0e740798ec23d5c113840314ba01e48c38ff480f33d5c52e8f3f044e046c1708f2f1e7e0f3c08d8079107a216441f9201003a11141498265011e050c2c0922e85c3089c04c82ad00f220ec8ad8031081a123c2d080791072234c41e9139089a10fc2018a610af60dd41709289217929863b0810314ce4e446378a6094cf113420384450806352485e92b9215529862268407088a38ec95c8e2894bb395c0e1c1c31ead26961be82228c3f0a34500861f1331268607284031e5e083c4d28a5d1342265a52ec1f503de37da4d2ce3721724bbc87849a19162298221bc7611e11070e0e180951e5d0d161a289a50696270a1a2c345068626821bcc44d06f1070e14280050ec2070c21b80911bc510de3b0840303863fd422e847911aa473c01685430082448c02d90191faa079c52e4381898e279a0f1c143105d070e1428005002e4c040e181e308ba299c23c88d111821d841428a6d07fa3cfc1e789e3089a10fc03f89a504520e044f9867f06ba168430b89c32a16246438991e7000227c44a784c7082d0e0603f875d021a1d84081844d0046005c09e8ccb04460cf41c08f1c8387078c5338761050a29b41fe8f3f079e1134011843700fe04bc69589a508ba11e446888c113c6113421f89f30cfe0d742d086171386542c48c81c3000227c44c784190bee3db221bc0172601078e3b0828514ce29b41fe8f3f079e040c225843f088a100c6a484370cc6078c98185230a424104248855d006653fa0f1c9f3089a10fc201807f134a19fc114835d2082270c2de92991232070c85c81e313e2263c2fb89ec886f100c6a48761050a0ff479f83cf14ce040c226843f2156047c4b5807f134a08a4820843714fa1d4433f921725b529f6226843f0046005c202944b07021d74a664a6d8ec2040c2018ccb268216847a5845d2a1600b40488dc094cf1d840818d3714ce29b4665934a94cf1d8450084031fea117469b8479012223546f1842d239e448c5338fd494df10fc00b946c94db0a143b08f3f07fa0f3c4f74a67889a10fc2de914a8ec3024c20187610136008c00b8ec11d6a025c0028da70a863b6453385bd14da079c9684a6d8ec2100c75a8ec1012e369c016945494cf1d8420180971b4e00b404d8ec11d6a3cbca638e9494bb008c00b85bd24751d862018f4b01363cbc3b08031012e00143278a672096348c6908df708ba297411388770f0a2b44535c5a12a15299e04b809b1e5e4ad411591871c3d29962de933a94bb150c9fd8c8923624aac41b88390dfa07ac46088d326351d860118017080629948508d6d012e026c9e18e1f000a3cbc3b0824914ba16f49cb92aa94cb026c2018a6527f620e446993c3271e461c85f4a65800a3cbc1138877089a008c1118a6504661f9416984052896168410f8031089611149e1808925b6524c91b8d7d19b22c3a532c44d087e008c00b914f03a129862d6906494bf100c2144a5d9ae20a142028877272a4cea3b0c2850d8a100c20385e72142) (ReplayFast.packedGroup 6 0x179a06fc6210e6d02fe2fa81d90686153a030c0770fb6037c0308125017e2a7458283c10dae470c0c040bf824a037c03080bf02d6075457b89cb140e29fc1e086d70e821d5ca7091c3132227dc4fe895113f2275c4ff830f03b21be405c871d09060af41ce942283ab05ac03b8407080601e45088a2f14fe1a7c37c8a01143628dc253871d090629f42cc899925f6273415d81b314ba21fc442882711f61d7c2d9416b80ee1c14a70814d00f228444ad8a7f15ad049606f806100ee05ac0ea80bf048a049403c8af7140d04962268445080629fc560940b024a1d0413582690c060534352426b888a297c57b860f298509a63418a01132227dc4fe89f913ae1a5437c8483057a09bc4ff4245894e281c09286d7238628020eac0770fb607520c0c2450301075654e8b05295e09a40c0c1d5144605360a6818084d301dc58282458c4227ea0eac5a1132a008c00b89190bce073c4e48c35144902fe2028707017e25ec24e41818c3a18544f6416b803a1114047414d8cd62c5205fc4050a222b9a033c407080627fc306899080c301dc3ec83c5003a11144bc842f1522019c03089dd0eae0f04047406180ce01dc1e287d9089a008c1978745069202fc5448061061e0c1c41a89cf05ae088a030c07702d62a2c15e832f078a2a440c08987074210bc03094a30a7e287405e81d513660a6c198889b105205341eb85531e3d07562268023044e088a030c16b1516063c4c383a1078a10bc20384450806156c03089b305124acc44e887304d207540ed85ef103905ae545818f130e0e8454883c5085e111434186950d3620742ad81db00c226cc14492b310de09aa030c2ad00fe018205fc3490e8a0af41e280770fb22a2c548818100ce261c1d0842f062205ac05b80bf1052053434a869b103a076c2ad414d83aa01dc20384030bde20740ed855b2946149c0a6930b0661060603b842f080e100c38d871d103a287434a85ef0a7e0be43e240bf80ee1f64033898706920e8444d917080cf01dc5488a8b078a10bc3ec8403078606045478ac10a8a4bac9ce86830d36277450e881d184e156c87d82bd0e8a0d240ed832900ee0f142178a8b152215141e1939d103a076c12280bf01ce471444e806710e620d4145826c8653257418880b91052226c8b942458786061461b41258786530206fc077078a100c31380df048a10a43b040df80ee1f6424f80df163a273a06fc10d00ee2a2c5488b1f078a10bc1ad87d9080e101420182bb060e52c443f81251512191450e84a30e3a1b5c38883c11462156c1cf8b27106a1834194881d01be076c445412586b60c1ca588881115a221c4258077093e13d42488a91078a10bc202816f024a128c36b83c10ab60e7c1ec828923610916086807715162a4458f8721058e0d6c3ec844b087e148c50984ff1e6a29bc7268c4d0eca3c4c5328f5d01363c94119824513651d9672684031e8601dc1e2842f0fb21d947ae86bb1e4a386c7a64765835a01dc54883c5085e193c04d85b11e4a28c457d828b23ba0f042ad4627821a008c00b8b21093e4bec5988b370eca186c3108627145e073c50889cd133206cc27f8f128ecb17c497d810d1642127c1ad8077078a280430486230c2a2cec3b3876509fe271c5078993141a0c1ca588599036620844424b3b9e6a500c7264b37821a2c8424f8a5f166d2cc60868b21093e100c5988429166f01dc3ed89fb13ee281c8838a7f12a22cd626089f896634bec0868b21093e0d6c59884ff142218844fb4b31821a2c841e284031e863cd41cc8227230e3d32597c48f1eb92cae2028b298e2a129258ec10d089610fc2028b1c81bf02d405e80df030a261a593c39f0e3a0c1c15d81b303ae0a2c52e887f1102222c45680b5017a0f644c3816307862de2592c49f14252bfe57f89ee84730ba411c4b21889610fc2028ae30a452c1651f87db144d22e658288b8958711340118ac2963f112c010810915820412548ca910fb21f4c5234b1d9242148a58bc70d080a127258ac4070e0a18542e147398046005c39c81d0961b0a8c10f4b07944e1f7451e4b05960a28b43e98a28960b1f743ea8a4495ff29043ea8a2695f710bc41a8afb14661f645184afb8c32039257cc9fd15ef100c310842895d713344a74a7f880a100c53f49a58722008c4d247138e261722573c70709392b9620387050b9125ee03b844b087e10144bd85230fb225e4571c70709452b5e2608a1a95ab28f452087cb147d2b3e38684a2959b112c38392e094c3008c00b870b14c12b260118d64958f10fc00b82a901052aee34d86c285570aac55d4ac5889a536a550c43f002e2a82561c69b04492b062a2917a957f0aac226802315770a8410f45e7880e100c2f34ab796fa28ba55ac077089a008c10f822325861a6c1b9832715672acc55a8a2d0f9628aa55ac7d10fae291a559ca43148a1f345144aab86da088a0a5c98312e627640a58956954b100c2154aa3947a256c2668a109543064404149cb880e100c34b8c3c935f26bc0d781b113952a7654e8a470faa28aa54ec7db0f9e28b2545ca8b14861f7451549a1889a10fc203867d0cee09744d04a958046005c2de81ce952745d4111450f8e1a143a548ca450f9e290a547c07715161f643e7940b14892a3625f89e495171f643ed8a28951325743ec894e950f2794542c4bf13cd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e60ce80b700b2112c2028445080602e417d82f3076e0ed41d881f707c228b44f089890aae1c2425d89d314420d3c29540b9818202dc19383f9029602e405b836f018201642268023044a093439f8abb140d02e605b80c1154205345688059089a112c21f80230446060c1b880b90e7214844be8a2d136a274c51a84fd036a08b20a5c0c1016e0c9c1fc844d089610fc011814b04460dc4290844d00462aac226843f0cfa02dc39c8ae5159a26c44bb8a2f249e19520a5c0c1016e0c9c1fc844b087e0dbc1c28521159a061c010844b0212289c4ed89771422466c4c240c180b22afc52083e3016e0c9c0608681197103062268ac9052e30ec02c8abf1482008c1de82a91ac902de03b814b018201dc05b87d700c227a40c48061016e01dc3eb89e9030a253c0ca805900c227d48bd853f0701061603b80b70fae01844f4805913ea052c0b1844d004606140c78b1f0246239c9e083bc829701dc05b87d700b201840a589f513d206bc8bd853f13ce131c0cc894e835f01dc05b87d700c2052c4f4818900c2052c03b80b70fae27a40cac1630326048e030897f13aa1d144b58975066603a444f884b024613d427f849f13c9052e03b80b70fae058c2258021031a04340ce8ab303860edc00c818705ce26b44c1810512ae0d840c589d9057a1d141d3845b0296226c293831903e64e7434d8a2503b626ea0c6c19d032225ca0c5c0b911cd060e1d8831b06da0fe205bc05900c2113401189f1148a0edc05b831b03060dfc55583f8830701844f8807701830ad40ce81c2816f01844f889cf0df602dc1f6819112f22b1c1af82b512f2273c02c8a4500c227c40b180770386062c0cd8b1f130e25744738eeb0616277427a8546816f273c03089f1016e0d7c0c140b780c227c44e7819d016e030432d895c830706444bc40c180ee070c514806113e2016452283b7089610fc0108325030606341fc8987020a25e429084fd017246644ee40b9889a008c05c40b780ee01844f88059148a06740e183b7089a008c43f8897016e25741928183031a0fe44c3897908b6277405cc75706de0f0410f40b780c227c40ce8a29089610fc0c8852109962c9202cc06100ee1ea402c8ab315aa03043e589f1016e067403b87cb056a1d0c05c83b1139e1bec21f8023002e0ff41ff834106de0dc419189b3010625e44cd81c9032a06bc4128f0b1dea390c49c811d04661de205cc0770f96273c3a18719089a112c011802113ba0ea415a83fd06f20e144bc81090172266c19192bd044902e64a6834f0df60c240fc89bd03ae02e41ff83b5130e0916125833281730aec175832512ba52c443f92e70172222a0fcc309069e0aec1d989cb257a28e419281d912ba52c443f889711160ccc05cc0b9130e28742a08160832b0c1419182cd035e266a05bc05900c201dc06087cb13e21ea456a8ab3089a008c18d80b7257a08940c0c31b07620db41fd40b7863601dc3e5844d0046058c0c5819b032a261c4ae8979016e06044ee83b106da0aac1fc41818e86101420183510cde149c29884b31439030603b80590f522acc03089f3148606040fc8a15018213344af40c1889611140cd831f018216520fcc05900c227cc03b87a915aa0ad43d4807700b20b1c03089f303021c540fb8ab3063602fa0fbc44d08960bf41d892dc83671014490418180b201dc3d48ad5030206cc31289b6836701dc02c87a90365060602c80770f5206040d9ca5f136d06064ce80591486274437a830d00c227cc03b87a915aa100c2f88181146606cc4db860b147610ac2cc8057276a219443388ff11d64cac49485b3137e1a0c32782a10d85060602c80770f522b5430b89b6824b0be417682b5017f06741ff405980ee008c00b807900b202fc0b58a1125f606044e88701220632042f881251409060603b8059017e05ac50886f900f2008c00b9103190217c45008125894e183c0e78077147e1ea4222844d0d421c643a189cd145e266451b82bb061206cc2cc81d9024a524450d8483104e21fc47c82cd0ed216ca092c9cd06120aec38c895b18c207e478d887f0f5a033c44540bf947e1f34513405980f21cfc502814d15f201e439f8059016b05ac4fb405980ee1f3403c83270e32101420189fb220617c4304862313fe26440ec92fb138a0aec18481b300b227e425b9491202a02d44a8898118c20ebc88b405983660c240ec80770f9a27ec37b874309060164412886b09820b340fb895106820a1429240598b321c6448286d326560aec15e89b9138a275c150836d00b101e603089ef15ee278a030c07700c21ea43e78a9100f22bdc5024061878a01dc0308a47024a10bc5218181146602fc2f885f30bce207205fc061148e01dc0928a8b078a290c189818114661d8453f8a1f085e101420180bf0d3609142ad890510d612fc2148a150c4a248441a89d10366497a05fc061148e01dc0928a8b078a290c189818114661d8453f8a1f085e101420183bd13be12fc2158429142a015c30586251242207441a80bf13a1091621786830d361a542ad881d03b624720c0c077078a04940c0876083ab18042f34181824a01dc1e2842f08064f4a092c061024a281430d8a5e824b01840928a3e82d71014571412580c204943108a04824b018452381251476246450284a713a228cc0118017133a073c61a41258c12) (ReplayFast.packedGroup 6 0x52c1db87ed05ce0b1c1948a6c829702e403389fb140e280440180770fa21ffc50140df853e037a079c29f029502e6502801f01721fdc50040b9940a007c03389fb04de16dc4048a00816b0a748464067940202d44c88067051a280c05c87c9101a20043fa89e3140a281c3a181c50c32096c12580f3137102e605a8991051a280c1638077003e281405c89e30fa6281c536870d07650a3640394ae84b7007c3e486ef080e101449f88f3075627dc388849d22c613d4327877081e7101420180f329410716189801f0f921c9c202840313fa252c191892311fe24ec99594a1137203ce29384b3011227e429889808173200420384030c1a0acc0ce83fd0b2e295c3cd86c2816b02d450180b9050a03cc0e28a05100201dc12d89e3033a0ff42cb879b0009096e3e9828b140e4e8c4dc41c5816a280c4fe84050806007c3e4880d0fea52ec4f18a0712460a2c47f893b137252844e5852713fe12cc1df944081e703cc502801f0dde1f2440687f513c6281c145828d0e860e8c4dc89a7139619ac4ff81c50bee2714a5c8357124a31f44918e9d127618cc3d740b9816a280c18b8023002e007401080b901e6281400f880d0fea278c503825b12da0ecc1adc4050e222d7a12dc3a30e86007c3e486ef080e0d6c1ed88af115a249c479872d0eea1dcc2f889f70c9e458a079c2c7087e2004385866906a201dc5368a070fa6278c15a819d01e635dc12d83fc817302d450189fd078202e416b8a0481730c5c0118017003a008400f87c9101a1fd4a5d89e3140e24ac3bd83a3230627141ed80b906b625b21e0c0b514060ece4fb83ab897e133452d40b5880a100c40380b5003e28148a8911f12a20bbc25b8b34874f19a430b85c287431c0c53682e9291d0e76161870f0dd90e061a989a286ff0bc4990426984de2c5c13443798d9e088a1b0c9b3135212fc4d54351880e19a42e44337960e27ba198c44d13490ca6386870304590c2e20384050f1a0c2c37643238de217cc396431f8e3e1c8445c43199dd625ba186c2f105fa0fda185c44b00421d443bf81090d910bb63818a6c85af101428742cd8e1a29b2150c4030d7210a20e2c1c505410aee8e880588337066c88d42b98d3e0892158c031264d0aae4d8835d13990a862038712832b065450d422d949e08b426684cb145108b64ab822d12b909a6150895504d2254a150c2a104d2131450542a19432132c504429b90121fdc14bc26f04d70a5c1358a19099e287214bc95712ba130c4aa426f889610142228403096612dc063855684db101420180c7097509ae26384c5145109a626084bd12ad092e34293ac80c3018400f89f280b3007c02c8a46816f01bc05b41f7876e07da116c4c9149907e6321833683ab04d49b541c984c24cda0e1c3250f6106be38f8b748333115ca664125901a04920c7c0310819062e3e6852c82ff0e44348410b82fe0ae2079c80523ed007e3ae801e810b021492140c18886469a05bc45d1155013e0b1804e810313d4079407988ce136a00fc07900ee030400f81c3056a020403b80c1003e070c5598079016e113401183fd156a0ef4111408180f201dc060801f1566070c05b8080803f042c00f818588060606034842a8217063c03c80b700b2008c00b818b030a258415a83fd021626d40cc83b103020dc41ff89d312fa0c8c0b2899f0392463a0ccc059016e01e40c5818512c2063c15a837902170ff40a1948b06de042c4be819913c106160c78079016e020405b8079031e0614562418b831e01e405b818b035e0ad458f83fd030a0dc492b41af831602dc02c898902b616520c5c18f018201e405b8059031629144b08989076a0ad44a681610a82131c510418b831e01e405b818b030a495a0ccc16501d23b7a0c7c01f080610ac0c7895b00d2007a0c7c18f00b2290453f91f4832b131c4ad418f818228f20a5c44d0046037e154821e803f28040608079016e01dc00f82b1136d007e0608079016e037c0a5899103aa280c4ff831714aa0ad400c91c707fa06144d3831b068226e400f89c4830b113401183c10eae0204111414b818226dc03b40df80b2281c0a58017003a01e405b80df064a01b400c80a515a234ba0a5cabf00f1030603c80b700b20c9c0608af7140e037e15a91c6818301e419380b700b203041fd83b71481030603c8327016e016422680230e761b5c52083b720a24f0465c40bd935e265c4c681b5131501e603c807700c202dc4f887d713d21654030807713e21f5c4f480c113860c3415d805913ea14fc2a289e712fe02f44ea8745069e037a091c4c7129d02f605e806113e21c5c03b842f00b227d420384050eae45d41de83c10d061a542ad881d0756076c4468903275612fc4f5871113c9037e030805913ea01dc4f887d713d214fc4f3854501be0f2454640df80c225fc4f880c113860c3437d824512d5030603092fb13e203044f381b315190306202840700b201844fa80df22ea4bec4f880770fae27a4060896b080614fc97590d112fe048c0b2894e81bf018405b92fb13e201dc3eb89e90182112c21f87150a46165a060c06100b227d405c89e513e229fc54240b9880a144459440b780c202dc05c80c113d227bc06f832d13c618848e640df93de253c06f84cb13c9037e06f89e2818302e403080b702d601644fa8a7f13ce06644f284c1129d)) (q (ReplayFast.packedGroup 6 0x1dc3c0877f1dd6020c1208ee31e3e0464792416f851a019c911816d0ea21d0436b80ad017200740b78af70572091415f818904a23bdc77181131e4a1e0c0024251855a0acc1c98d1d06a209420b7d22302dd0a36033922302da1d443a080b9003a05bc033922302da1d443a080ad017200744008af700ee0ae412282bf03120a3419483d71df21e1c2fc8392848b09144f889c313aa253c379834d066652d41e64245865243dc12287d3099a2582122c9cf13ba1c0412242bf930e25fc3e9898882df008c00b8a4113b627344f7839d12b628443808307059e05bc1ee887f0f9219ec44b84a714be186c1998317039e26140c48ef482db0b1c0b6418b912232b49798c9e82db019c201842b017200740b8818b00ee19ec145816d015a019c225843f002e111403588750cda19a404181c50726347405e8eeb1a0a198a15cca1714261f4c4f2428d95d627c2128c023002e073c0e280bd1e19062e033844d088a20040c58c250efa08e643a8aa48317019c201818b05fe1df443a842a8317101c20185ef02e205b405c818b0e1608e43c8839304a2172211cc70b253a1b8c39285a102e205b405680b90aba08e41138673051a0ca47998d391fda3cea11cc44d004632ca0c5c8010532019a0b6c0ad003a019c22684070046111420182c502e205b403b8801031608e4353821f06f61a4c17e82f9253a17bc3858299880610a4215806b0c5108e61dc86930f2200120c5c2c50172007403380a304e61134011821f1c6a08e2051c403014610aa0b6c2c502e202e400e844d004619ec0b682ad161905b600e82c502e202e433d87c9015a019c225844502da062c56283b90d2600143c2879b246e163a0c5c2170cda0a620b6c44d00460cfc1bd816c815b02e400e80670896008415f8109020a1d440c481710316085c1bd8239015a093c0024299861e1b0c30592a8815b00746bb866d0cf601dc4bb878f015908e60b8844d087e005c20182ad054e090c84693330cf6089403b8977015a1e2c94e8ae90851062e2258021020a1134011816c82e31c7c381929c817311342258023004206744028171017204241b9821f053e0ff205cc19d100a05c405c818b0f36165a0c5c19d100a05c422680231a5505c61c3941281730674033843f002e100c0418d77013210aa00ec01d02e202e4002844d0046062a0e2c34513aa0e044e0417187420074390874b049602e468e822502e20c2422684070046100c0e28628844b101c8bc417182e2007605c83090e421d2c1258067089a112c21f8023003a0b1c31287e90c2e4e8c15682cd0d86023c11282390e7a0c4c28e42398e421d2c12582ad011e29ba112c0170e421d2c12582ad15860dec131408f802e0e4403f8262803b02e42268023003a111411c8005053208941dd808e84730ae411c87e70fd6019c20182f30e1a10ac034822c86530c8c4b3834713810c8e1aa834312d10bce3f580b90e96112c21f84050f4a128c28e42b984721f9c3f5872100ce101c20284030f1a1e4c21580690dd632d44a98a13099e282a11cc0b90e96112c21f82b90e061f7c536879d072208e215cc07701720c243a58067089a101c011840306520c8c034806b07460dec1c38391066e442c179879d0e160ae431442f38e42101c2028ee505e632b4989949f02050e8e390874b049611342038023002e100c3cf873d0e1a1c2c31482630d3e01fc112925b163e239a194c07700ce0a14154889106520cda1cec69913dd0ca63908299089a101c0118405080610ac05185971dca145c189cb1f121102e6184843f06260a1435d88910172331a189c06708060c4c035842a86472a940334313861211342038023080a0c4c2dd867315250c4e18987210e96092c05e866d062f173c51743138e421d2c1258309152a193c3d4875d089a10fc203844506261df43c2891b00ee3c442018f0d1e1e17b478583d108ba11dc46c88df0fc10c4e3f28d0c8613113401183090fd24e8c10f830f8cda4632184c7210e96019c201842d00d2294418482c7059a4a7453080b9156e0c4c1878f68862702e4390874b04964a745308309156e3c5c05e87890f2a1e1403b8313074a3d6c79c8889023e394404e8f02862701fc31f814103220cda187c8b1141a28c4266895886131c0c3f386dd14d90bb622680230efa1d446bb82e185320892128c2510009096e1b7825a853b0bf4179877c83ef0bcc0fb428d950e27c2145c97d12f21f4c4b5426f866e205403b426d8612153a12dc371010502fe05f80608497101c202839c838b1a7c10f418b853a087a0c1c0190fee0ad422680230306088a0b8c44d00464e8c10f414b8326529a05cc70b14d9019e03389fb017228040b8814b038905b6044821e8297278c1258a070faa0e8c0b6807706821fec502818b06b20d5c4a089a7138a460c5e0814b13220c3c1ef424b858e096a0b8ca01058e02e403381710496096e3f782ed00c1092e03381c513f505c64f189fb140e05c40e2ca0305c227ec20184c913ee191421b41718faa01dc3fd8a0502da0d041ac83570692269c4e289d7178226441458217137105b63ea80770ff628140c58941230624fc4798743221a27dc0e2939f02c605b40b889810b0625420e2c30f062226444a886230b89062ea50818b0a4e14a44c0826d13f1052e0b8946112a102e603380b901e6) (ReplayFast.packedGroup 6 0x42600b863d08e6114c9de92b8820b2e2ca8540f38db613ca074c04b27ed037e2de831c817f0b0477d40bd813237546f040b9868232ca05ac1df0c0e4512056c0171189028e02593fa813b125c7924083a6b2498203fc017077a312c8bd406b855e2e0a033c017114a468c3e14065816a3fba030c45d282d01660f78dac8047008c0878f948047479476f402189ce214200fc01f0c66444481c9022803f40a47c09076803b46cc84081f503e2409a00cc21f22d24ba200bc01d087e113400c80170cee08e403340178806019c214801d002e018435f86b90009006600c801f0c2e019a00fc019003e019400e801700c2019c40b8a3d030a29fc0ca401f8032007400b806100ca204200cc4030852019a00bc0170032007c033806b030a0a6a00bc01d00d60084225843f002e148424f4017887e113400e8021013a1c4433b806b0106006400f8059101e0edc01180172852008c00b8191089a40c4201819700ee3e8c13540178322005c154838500fe0fac131409d80421014251405982d6008200cc01d013a290c51f801d00421c1c0fb83270e3e0b1c15a8809253a01641ff82bb0eae00640c88183072d027600e806b1456101420180a3143e507404e40a380d600742618a2a813b133c4af4083889610fca558521165501ae01081b3003a019c20184290856015c0358083139a00740108ae100ce100c214842b00ae01ac041809d015a028c15482aa815b28f400f87c9080610a42f8842b00d610148c884a30e220c5a051c01d00422b840338403085210ac02b806b010602740c2819d06820d7c1ae80771f46028c00e844d087e25e44d9835b00fe19dc6bb40a3893e14440518948813b100c0c28ae1080a290c4af84c7143e29fc25988b500b1020e2f8819d056a2034092860b0c2e25341fe801f00b228ec5198215068226740ec826d13a1008600e8021076e020c079809d0ff2066c53f801f143e290c263895e813b020c116942f00cd020e010801d089a008c06f87f3003e285419383b7017e0b9c041408f876e0c9c3f983fa8107257c2658a2a8043008400e8067030a0164406880b154500860338185003a112c21f851b004208b203bc2ef2169008600e805908062a9401080770e5e10a203bc01d00b22a94404806b00ee026400b83270e3e1134225802303ee0fdc04180b91aee073c047875b253a062c17b408f887e005c12d4083889a10fc4d0861b0ced008602c844b004202741f88191030e04147758319031a132c4a440778e3e113422582c30e124a743ad836d25a5019630d8066803b008c00b840300ce00740328109010601dc45c8aff063e4334310814d02460b1c2168919061e073c05e81c510ea1e14786408380ca00740338aa500d2020c3c782688107019c00e8065015a04241378aa500d6023c00b870301723a3c0b8877f010502e6203861b0b85023e032801d021202b4137812300ce2a9403580e901721134011832104460894226802305c2023a091c2c50ea205c2074c331017102b603382a1015a019c03280690ff603a2084c0b907120644091828507fa0c340a5829d02121df20a5cd37024702e41c48191112203cc1fe830d0efa0012084c2e911220a141fb40b980ca101405c8acf24b503a600e82968173019c201818100ca007413440ad880610b435f80048147131c4b8408380d209a2032c067015a0b0c387858b01060e3403282db05e21df405c80a3000902e605c80ad0b16020c1c6870f05be10fc934844b004202e405680670b16020c1c6870f05ae061416d82f104961d4408480650efe0b0c185814b063102e603280ad0b16020c161819300fe02e417882ed049502e6056858b010601fc28b838d0326019440081c10e1e0b0c00b840305b24cfc55b80b90efa3fbc6bb40d99ce63afc13d8ea8817306bc5748cff1aba350c1ba8c8c80cb02b42c58083071a4c8403b80ad00ce162c041838d044e0b5c38781850aba0074226844b087e1014222802108060bbc178831b04960ae433d875102fe0c3c156866d02120a2c30586c305be1aac93484b70172019406c83d1149227c206ccf3323b2391a05cc7c11c8a0454771408380ce007405680d9024602e40108185002e0b5c8cf843f01061c3c225867b00ee03a416d82f104961d443bf810906323bac0a5c949099a25e2074c0ad00420364033801705ae467c00e8123017219ec03b843f01061c3c161844b080e10141bb87910f261e3408487250e460a642d085c301d2028c1b0861f194903a6626930918ed02e60108017233e10fc041870f0586112c2038023080a200457b814b00ee0a2c0b680b9039a0b7c16e837705e204247728c4d03120afc0b787d313ba26cc0748a3082df27844da8a3501d303a40d88ee0824702b4033818505ae467c387894f13ca048c96c932e82db1894528414b880e0e9a091c185233e1c3c1618407080a100c3fe89f10246279c39284b70f1a0bbc16d40d9829602b43878517071e1134011837905860dfc3be40b9933e266c3e9898e815b019c201842b015a145c0c98067080601ac2148597100202e404881408173101c20283910f2234741128ae9017a1e340818d0c815b019c0c28403017205b40568751244625bc4b3896b12921c041918307079a221c4118aa500ae03642608963202a25c2056c16d015a10fc00b828d02de))) (q (q (ReplayFast.packedGroup 6 0x1a8a1c0c4eb048905b6016842328aa07b40b6433388e222ca185c09501be0012143c2871751060616793c30665016e16783331722394416783332752016c18582cf06662e4422e82c51c8a324407ac0f51c8d016e162830b059e0ccc5c88683035a0e040c0805b1b450e0600282cf257e0cca09fc265027d0c2e16783331722393202dd51511aa473c46888c111a622dc2bd8041061600b47b394ed081a016c24d94ca86f70e0400241d9805a24da0b6c02d08ba51540ec816c86670b141c78333059e0dec327835b0af606b4a8a800510ea234c46888d5050a369445b88c1239e0c2a1c7c2cf06f639321c6c11f28d10cce1629391059e0dec1998e51071a0b04a7180a4871b538c6d2437b86f6025497a42dd8132389a0ccd27f2606043416e84d90c6214143ae819886f70b14048837b070f4e446dd437b858a4e4406f8332859f0b14167819706f6001a1c2c1430f5214e21bfc47304f90426239810886f7504446988b717b239449c8810306fe0dea1c0c28506150dfe2398875021318f43568c2502110dee6d18c5102110d461168874800f0b140cb800717f650421a2cd8b04b507e627381f880d3139c12d4007858a0b3c0cb800706a20cc472a8197058a160416080a50066504446988b708160d142d082cf0c860d8472881b10b2a0ff419c8bf300d22fb21bcc5a106c10db62c2856f1da50d86321824d14e907e609881f886a34e44270847104b60cca198c35b1db5001e22e8e911d2631fc63d829b1d1a49e4255883111a2000400388c1082a1744a85865100f212642499284832f0b3c19882c5032e4e441a84197820602540cb8004869b18f494741978c7a1ab40cb847318490cc619882c5069a193c1ad434d875a3c6a1a3c09f1b590cc61678331068e0d34199435f812236f21adc2c100090d1e1988f18866721d41868004866311541628643049e0d1c198878f25ca19f435e858106a2519419941f788ba07da1a8c0911b750d3688082c486630b149c8829b06610d1e9c88334868b00cca83941086730bfc79783d31e3d0cde000841709563c5219ac0911b590cce8918f2886630cc42c2856f012238c2198c033049e190c22a847511a6236445b88df064610342d0867f0eba02446df8331012a3cbc6ff8f1f0f56370a198cdb9286e3702194c75d23710c8e3cd8261195204dc0138de8863f16142b7905c85ef08dc3b7811f0cb90b3e16782f684df09bc79b42f790ea0bda18cc2770329078e01d81e285ef0b1417b951511a622dc9c88dad226a36f2186c2c11c710c2e020802d178e53b402d8c5908190bde16282f72822234c45b9391226a3892167c2cf01320b1418b82cf06160c3416786bb062e0c2c22e82c52a2a10ac18c8c751b290c2e162830b0d76115c22e82c52a2a10ac18c8dad17160c7a18cc8d5239e0104016918106310c7ea8a80332a0d0c5e1678317013e393218cc8d311a222dc460840d0c56106218bc2c5272236da176c46f04d60bb2189c5a106110c3e0a1890a861b3c5c8808da086173c5c8808dba8613115c321912a859f0b3c22e8309012231d4721430988ba02447458f6b05a101a6310806917ea133454b42cf858a11741678c75272236b2167c2f7282223548e782cf1b6d0bfe1e7891085ef4e446f642f3a4625142176c46f184a449c12242e9914245c2173c7910d7219f2170c11f0226372216ec07126a90b5e12791ec859f448c79242cd9d363a2c8918d9c858b02f477d42c389ae2962111c2431825012619c8222802f005c02442bf802e259215dc01726c50ae600b86648567005c9d342ab802e1422150c01719dd0a7600b912c8537005c82c4299802e14ea14bc01719390a3600b93288517005c92a427d802e49ca137c017260d09b600b920e84d7005c3a64269802e4e4a131c0172249096e00b912e848b005c2284025802e0092110c33504fa0882119c017049a4d3c31e8473225a09fca7383e7271a0ce40d581e10dda1aac27480668367005c31e804708e644b413f882f244e494c0f086a50d561abc1e1854b00cd02f605e8245091e02f4122918704663bda05ec0bd013206ca0a6ccb7201502f678282450382053405e425584fe50e20a6c14d04971e6c11cc239044e461a11ccdc511a6251a0c2ccbd26110536018814d042902f611c824504964ea40c280bc84a33514802424b8062053477b42458382390211cc245038206147208ef5013208e2122c1c11c823bd40189357029a08d478f4109802e1ab431e8453225a04242d286d90bb64fac2cf42399ba608d48c3422d802e312a112c5ad046a0ac210acfdb1a8a39ba0b9c6b702e507de019950a839f1b7c65941cda3d2088a0e5c4d70ac23dcc28241c5892e15cc45441c1812206ce0c28daa83631ae494f4087802e00dc8649431034a0c74046808719de00943ac848d289506be2e68e628337190c77f4197802e18f422b912d0d5a11cc62581090b4a176c67c929f246a4f120cac72310b906364618af51191062e31e86bb08e6223c61285db0211061632c8efa817f02fc7834183a63e197a0c0c25503961b4435d820304ee341a0bfc42b0c5d05c622e950b0ca2251c2a1842328aa166437e88d503b2473c9bd831527f905be1e8829482db542c32886fd257505ae9f18fdc829b012c9ab414baa223ffc9864125a6be4f8a091c1211ac5) (ReplayFast.packedGroup 6 0x314162809b1e15078e00f8029019a328c208938b075608c41c182c5066a078c04d822d2049078e002841103c6007a19ac411003e03341d5802919460e0c1628aa90136409a118c4112056078e1c181a781360b1200fc3ab0746007a06fc4530c7a1ac413a8243198e4e349a98c130e1607840d582ce803f1b0400f4061822a3cda00fc3ab019a104400f8061034e40946f689471216025c13f88db02860b1495092310b02078c826918901be3e2482a810f1ef1078e2f884110a4e12ac46e84291819069e22983ab019a17c4208894711a2224c14e822d09aa069c6f7824b0365069e41881e30a69018600f83ab019a104403090531bda4e3c9c488d3000220e403a8097043a0b12030c3ab05363c5406683ab04623c6a00fc3ab003e21d46f2401f803e0eac1e080cd075617c422e936d0002018441885cd0c9209fc19a401f8756033420883c91bca4094815938f2712007c11888d30002407c813883900ea025c91081a705890f261d58f1b019a0eac22e938900024db41e0c8751be50eae43080cc868b16840c742cf84ea1ddc176922483170784352417188023e32066c411019a0eac167410588a60412066c0cd050a123c1a2818b006205c20c5c3451e2e03342478099050a22442088df307560b1416083751bea062c6f64345806211741a28041031a166c20b8475098a12f49334345806211748ef80cd091e0264142889108220eac16282c1282213e4469823510724edca1083448757026c06643459b520d141d58e27047e0d9a1d5cdbd0212092c704435f9ed2092c79c43459c0e38cc8308da8859b02d433c41cf88e207fc105818282db0d14a6a40cd819a09bc0668f0b02da03340e786c11e49073e22e82390f361e3c78f8f2f046a15fc8ec416d819a398479540cd86be052c066803325e60d7c003845d02da251c46a91cf0756073c16643bf8f524d320e7c0071b4636840e78da4875b477c76441f7a3be3a92066c03306be07dc2d08005019a089c1148411059e117432883ad0922001c723813510a50336003835f000a117423c88d5239e00cc20882cf07560334166d1df05990336a6480071b42117423c88d11182236446f92010066194424881f70b4210441c3829b06c2369c6cf8d970f5615b41e882950fc6079c393842b0c5a12fc06643ad88ba19440038f6a87570d7c2088097059d0e1e35c8d5e86bf117401891df06be0e1c1d58e1b08ba00c49b6816d1bd90eae70d838706be461c117822708ba00c49b680b72a4605b4328810d0b42379c7098df2870f0d7c20883871c36461c113822f10ea025c162837520a640bc31e827f28723e2408780b687234154338902e870f0d7c70d8f1710ea114c11c879b230e548c113822f0b4249ac819435f88ba00c4037847927ee02dca918651044e08ac117835f000a003c1c883870b3637b21c3c6fd08ba44f424a84fb09ee317c1c3439188ba00c432884912a46168405b810d10a6166c6f3435f88ba00c49fb822b1e2e0d7c22e91df1e250e1e6b5936686bf117401893f710ea11e446c88df0ca21244a9185a1016e04341178227082208e483388530eba21dc14d8f370ada50dc18b4337800e395218bc09705890c2e017916c84df001c72241cf8c9e1f940844199906e224c52c406d802a01b20a5c0071c85037e31e851280b7363c003c095000d016690e9332800f066402c805b01be04bc0398411000a4c0c04982c50296001a02cc09100b6037c097845524d2066402d80df025e139c22a8073082234dc04980070be2083c02c86c50f1e148429193510aba124423f88d11182117443083370ca1016620885f1085a01645b2419980b6037c273845506fd016e048831700e6104404981810756024402d412781f6009202dc095062e01cc22e841125ea1f9409382c500b615ec23b8005155e315c0434127862e0664093930325ea44f46de4197825a09ba06fc09506be037c0e7819717223cb49c5830a832f058c0398411032e4d84785435f812a0d7a185c30b1e510d7e0e780911b5d037e20882c501be193c050800481bf025404880de82ff16b449b414b9e1600cc7f585ad1e5a24dc0bf40df839e3cac0cc80df029652041c8417f845a3c9a0a5c1cf1b5e052c78540df83320d7c06f809f02fe4e446de417f8822058c03982cf013e05fc1c340df800a02441af8163082201cc16781cf01be4e44700435f88220b140cc8133039e0eb40508f2a80b307d402c41cf839e0a1497a41cf86be073c69b435f86be024c20880730a86065a0e7c1990126520408181ce876718f4798829c86bf024c0818199076652040e7835e876701cc22e8411032e02448b08dac875b06644a391db0759066e321949303350eb69808015004e093c3218de9064634aa1d5cb911b6e4e2c7af43a78af60b1219accc11e2906660cc80730822024c19a8180874b0df46bd43358a8602446db4199812a02442088093058a11749b288d3116e01cc0c083352712000420685a1155e15ec18b8da90332001219ac09100e610440498181062e0b1422e9365155e2e446df4317866a01cc2088093062d0cd6039841101260604162845d26ca234c55788b72a220cd21d1c0991b590e860d2819a873b45847ad4393845a4202123c247034a4a640e6808d04890e463f281cf84be021c32181a5039d0e3e13a877711ce)) (q (ReplayFast.packedGroup 6 0x7ae0f58238835b0dac0d642cd88e618f413f88fd049a1a94a738c4705990f2615f91a924d50e8e273829c86d707ac000836b077e3a621b5c1eb07460dac1dfc63d04fe4b5c90b436b88a6000431e8e891b36321c015810904d23aec75c836b08c620ac4608a790757173403fc4730c7a09fc35586a50d5e01fc14583c312850e8e0f58091000210446438381821206ce23984530c7a06cc13f824d269e0d84a73827905164514355419b8266114c1279301002a066a1bdc79b1b8a230a198c6ad088e4f7435684530c7a09f43528d8b265907ae0f58097066207ac0d6845300020a741a884e7257e3f2482288ef1f0d0cc6198947d1076456ca8880011ea206b433a810883d70cc40008db500824b34000837b035a00040f58f510002243c95b882d044e08bc6e2879b1e6507ae0208453000218f432786830be21ab43708f33045e4fec955922d236220dc41d81eb0dfa23048e792bb27fa130420d437ba57e37aa1b6c89306b506b60008f4d035a00041b68db500023c8c95a92bf1e210db60008f23035a0db47888375a22a51f21b6d4e303150cde00a93008627158c76041ad866e0db411c818b0d5a00047918db500023c440f68041062606b21b6c00128650d7e8d4830886b711cc0a18089077e14da19bc18b0002481c725418b8002062c7a6433589164dd476f41e1a78e08fc799418b8316193c0f083310002026c72c894486630004791430f822e3ba20c5c30f0c9e078400084110662430c0c5858886631044187864f03c2000495f818b0b124bb4821418b88e618f4113827f03164e32187c30f00023d42187d2bf0d5e193c0f0863d00020cd495b8331012e0c3a19ac227045608bc82590431e6615d424b931104fe50e47c34331a5da37aa187d2ed2096410c7e493c9023a15f41eb883d10b20c3c0bb429998d23f4427986db0b8d019e14c806681e709ac07987a0861b16b40f893388557118c68a41e185560782055c0ab1e6508ce119830d1c3102ae19c80ab1fb10aae1558238861b08cc6fd81ef1bd50aae90b84110497098409342398002392a119d1b320ea07c481141e180023d4a0d6c02d14a61032093c457053a18f4239827f0cea485c9408a4b046650e400d81e10db61b5c279882f0a961aaa05bcdb1024236da00fd3451c59001e229863d182611cc8a4829c800319640008007003e001424783a301360c3200fc127016e001c1c08daf0002461c155800104721e3c007824b0062001c00f81ad08ba08bc43b8c631c1233a4864829b0ca2548c46c82651e6e1bf448a856d1eee1eac6b58439095a4e62155c00104721e3c22e85f1199a1b1415540b7816e0cd41988b2f00010cc605b8127a4c6007a05bc659016e0004003845d29be37f40938e04816f4bd405b83310cb2001c6db4331803e00040038117227a0cc219ac6c100010cc66de828fa89a36a205bc001276e20ec8e788371182001c49a803108ba03f44a28db6800f026497a8099000a026400f94e3016e001c3418001006208e43c786c5230e0a3ca7c42abaa460a3e11381e38b42535205bc0b70002007c208831702c633f4a2681c6816f02dc00040078132001a09fc11d1ebd03d608e811b2125001e002801f29c6001a062c22f1665001e003800500021044229824b04721e3c06280f5210a3c7c797809708e60a7431e82c507fa0aac286833902362bba07ac41101ea0c5a093c22f230d03d600082390f1e000422e835f1eda08bc68440c5800208e43c7875d049611742088947199a236443b88df062e0ce42c2852e800f1044003831680b7058ca2883cf028604fc1474007800a0e0400083751ebd00061ed80010c9e0f240f18163003e06b4003845d06b6001476880c50ade4d14909837a80030f2400381e307b60f641e4800703c6058c1988001066a4e4402d4001800e251c46888c1024e000407a8ecd295a368207ac94711a22304003854325e212ac6cf4001808e007c01a80f5000e078c1e4841108520cdc3c7812707be0d84000433782c60db42ca86c5181d049e1e483368003251c46988b701ea078c00f80071ca2393c9c4856f075600040d29431049238fc0938de887bf007c00385a11fe624021eec4532a010f6e1ed864f0792078c00383d900090f6e1e480f503c6058c003829b06610f660b1939101890dee46988d111aa22dc46091cf06f50f2600f93a907910f363e4859487930e0400243c1845a393a1d5c14511b648c472293051c8d09be271944a8303097453a40f5800e393420881e302c6060400380f52716395400f93a903c6058c02b8007014903d60f18163000e03d4062826f0822078c0b18181000e363c1d5903b1ca90eae0f1845d26ca236448a80071ca6395423288bb04ca134c2ce426f84de078c0b18591000e10440c0857b0be210a424f8f6b1805031616080c484df001c72280070822078c0b181810a4e193c2bd85f10852127c7b58c0518061b14403880d0fea20043e48c0717d6302c6048729079e52843a193e681eb001c831838104de11740f1936511a6472c93f857b003e001c72991b501e90e8e9d4801e869b114c357834c870715842804381a57e007a19ad4e3003d078e32c81e2846319041c041e388220b1404b805a8297139c72d401f8756007c0a540cd849a50e2062c0991b49007e066801f0052328c1d5841103c6) (q (ReplayFast.packedGroup 6 0x4134198845f199a089c12a40c99a8a3f2a061c06d006e3a1c32787e501923c5c08480c3206d05ae6bc82c4819317c406181b3206d030e6bc8316813f026474180c31f06027c1169027012e067c7e2409f813200c47c19025022e027a061c099012e02847e28d79204901b6048816b00da030c064804d0132097c01781a30b5a3e6408794210b0220e421988d320fa4d141c941a382c64c2449b8023021e08b47cb40c9818600bc036804d0132032404b822d042a51f441d915b24920942064c0c3005e01b4064947d045620ec8ad9249009a025c945900c819303240364199805e3f1a064c04d0132025c7ee82051fbd030e036804d02d60324061822d0332068c76241998066058c0cc40c3819201b4026816b1ca20aac02685ad2a2222f440f80c303de0c041d585fc8187456c46a80c2855700cc0b1804d09ea06662bd83b7160610ca064c0c9012e08b41be8e76819301b40268033012e39ec1ed8e7880db05ac01b8097058a0b94036835104be0264162803320d6008c2bd843280db025c16282e5006605ac32787e5006e0664a3e822b1076456c924806d01920424851845f0555032694590ac80db00cca3e883b22b6492441e8859106e224c0238473006e18f4341857b023a0bc4356827f121623f43528143078605d416180c9059a093462386791496181403642f1823a15ec019947d1076456c924883d10b220dc4499113215a3e9422f84dd028a03c41b18fa90d51066604c8097058a0b940b5864f0fca00dc7c881992842042441d8a6720dd0b960198097058a05ac01b8e5f05e20d441728eaa85e300cc32787e51d5a117c8b08eaf0212477c755416ba31200cc0b580a105e20134179838b07ce4374762845f07050f9e31e857b07ce51f441e883910b2234c9f1827f121603340a194511e6d0f9e02680332a363b321c5c04d01323a7c83e838f21010bce01985ad249222fc8ad924111aa0bcc976893723e63b0a179c0991a264dd4061c09901850bc60b580a1008e026401b863d07ce0664178947d106e20f4449885904fe242c06681430586428c843856f052d0b0e2bd945121163cdc356845f05850bc60b580a1033200dc04c83e7008e18f47578ead1d561ab422f856f09ae09fc4858a59019a050c47a82f31d45066601b809907ce011c835906f20da0e2c178857b0d5a06621f3c0330b5a492445f924105e24bb449b8eac85e341ac9e48e968333135c0cc416b8142462404b82c5009a026417882510066492445f915b24822354051816b1fb50bc61788e7687c73e1c0878e8887c311ac111c22303d50f7e26c934687b716b4a0043d991a6044c9a143b78af6457a1bec033040d09ae22b82610e5618f47d8846b05324dfc33f826b06fa13cc24484250d2e47b21d9c03127ee542c11390fe8747012c94542ed80660bb21c7c45f27090e0e2b7809923b208ac83e43318662234c9a28f37209a046c1124331907222dc9db9511023640ba180ce8b1d8a3b0c0bfc03302fd0bf6a8293b685e300cc73c8e7b05db547c92442e58af6044c21942cfa0da00cc49b42b18b0a15bc85942ab89f23aaa14bc3cf1b0109b62d08ade84d300dc790425f8b024e820d0c1ef0b5a08ac88781a1049a2ae212cd2ed1e4508f61bc950a84733c2c1178f0c83fb04846a941eb8d62090c3bb917b02b9079e0f09021045e40b20f0c23504563c7a0e2c0371c91062e1a68c130b42089c158413391a649fc1c140ab8b5a0ac2024c24d0091028622983a2813f13640e24037806e4ea401b82851122104404f80df0315027e0998457006e09649a986b124ea1c2c14288910c7a16d4176809f0002104421580ab1942323c0508591093e47ec6b78c02815707f40998457006e09649a986b124ea1c2c14288910c7a16d417680ab0b220004799809f082210ac16f849f01ba35bc5cb8c0317922a641a98beb0ffe133c60340ab8266115c01b825926a61ac493a870b050a224431e85b50822304c91580aa826700dc9d48133047106360f08fc92792410a099c037026608fc01b863d0d6204cc650818b04ae0a1444881fd04ee11cc4478099032a4d342f081eb006e18f43588ca103ce06320fec09b006d07ae3de81cf26ba060a0f3c7a904ae00040188335106e20ec44991cf22b607ac6b081e7031e0adc2d083b7188e19e20f5c2e51b9a375c1558e16835b1ac42398277269a095c17182cd199245ea0c6c001208638540c681ea826706b40c58133006e0a1444881fd0427056c121823c83fb1ac413a8243259206543bb801b035223f4417917b1a9a082c31d41eb806e00048608e1508c601048fe888e835b114c1d18133806e1044099818b00c71ac413a8243071e1ddc473815d18ba018c4364133806e0a14448841101be00dc20884530d6218f466381fd04ea0cc412185bb0b6a02b49a980ab8eee0b3c13a8063913202d415b4037800206b40f59303240e115c12f80370316497403180ab19ba0eca055c1ad03d6018c9819207031604cc01b825f280e304c1fe8001015618f422b826924ba0bc414b4063806e31e4109806304d90bc6799872506020bc417e86d50dbe1c8467b8d5702c20b6c349814516462c641a58b2c852f06b40f59207052e062a1d9c29d1a960eca1b5c5c10dd90a5e01b825f280e497422b863d253206941d08cb30d3a1b9c36b86e5052d) (ReplayFast.packedGroup 6 0x3fea003c037007e3c3c01f8e4308d600bc32787e50c7a013401f80231b5a00bc01f805b0052193c3f2863d045a001c357801d0f3601741138a751b8a1684469950b08be494482e405d805248fc8d893f71072124422f88d3204e417413f847f24c243e42ae80c902fa147a00ec22d047200a491f93f7107e117c9009027003a3cdc0b7905c800f08b4692846b08a618f402e85a1031e22fc92093fb044e19f400385e51235016e011803a807f00bc32787e50212008c01b803f00b6366401780631bf251f441c88d3045a4f94706406380c6016e011805b007e363a04fc3d10ada48f2040c22d0445016e017803f004600ec1168db908be0c2c6d7403f80b600dc01f8e4880b700bc32787e50c7a11ac026805a80bf1c1443c405b80b6117c01f91611ca1016e01f83c1005d00fe017864f0fca042401f802f006e020422f802b00b6017c8b6906e810300fc0178037045a3d12031c02f00bf193c3f280de809b1ab42ef93c5234a18f43568c2508a609141458d8b069900fe017803f00be013202ecd2508d618f402e405f88be00ac31e928b044e07845358a7480bb29cc95c404d805e08b432787e5021200fc00e822d1ec601fc2e68198807f08b41f0403b88d61ac449e845304ee084401f809b21f24d341e18161018e4c3a017c023005e36b40178f13005e00ec721403d878a24ba01dc029040d00be011803b00c6013401e802e807f1ac4235805c805f00fc0179249117e4904a3e8dfd0b5a4c249e38e05047e026c441403f807e388471182111cce37f201fc46b1c46177c9e287b51c5215fc10893a11bf900f601e803f00b72f2ca87403f8076018c026803d007e313c733907c807f117c293802f08d61ac413b8211013643e49a69005078615bc49b91d90b42089c11a8679188e424201ec063009a00ec01180370d06016c040809f03e235cc6ba907b28fa08ac90d93a100be4b3441f88a3001600f401f881f06220e7c88788950b46241426785d90bfd0206011803b00c60134040409f8076008c862408180b6431462790dc80b7016c0f8802f2a1e16b496388bd22b64ce4984800b10c62354113823503760b2c928810d08d6020413b809b14c643e4805815b1f790206358863d1e6e438c0ae822107de311c1cc405d84ee0a7487c854b2699016e23586b104ee084487c934d01564372026c0630076008c040804d013e158422f863d005e475c23b830b044e0784469883904fe50e42458dc6809b020426b856108be00ec031802f00461a0c06280c3061607c4026805b08ee00f401f820f11a6235441c91cf0916017413f90f9014a06240c38151169a2d746688cd30622455a062c45f00a611ac2ef93c5084a1ea425491ac818700ec0318081013e008c13f90f9014a05442b0845f005e475c23b822b11a632647cc408180c600bc01d8023018a030c04090c506ea37fa040c6b10422026c0408ddc8187031401d806300460334862827f004643e48ac80a50286054400e80c31f7d04962a68424819b084404d80cd0af615e48068a632031033613b90f90286026c108802f019a056c9258334819b00bc8069375023a20f442c92a2818b15cc8af40c3822e136443e406380c600ec062820500c600ec06180c5989e3b12061c0631d86008c6ce803b218a3f5c447406380c600ac10340ab8a9a4c3a050c4a90a65027e26b856108be1ac413b90f906b623c446b40638046363a01dc1c5013e00dc0118e0b00c641ac73390a328fa20ec8e7822b03da4a9c96582c500761b32031c0bb08e6193c3f2863d0d6209dc44786a70b9a028485187bd245242942f081cf030601b410980628143149c22f80a123b215bc0d340a1846a06b4843409f806e008c0e2809f014202ac13481ed04564b2c01d80c30d9a0292061c0371e8902ae017863d08be15849f191d711a6079c115883904fe03349dc8f90814300dc1ba8df8813f00bc358809b058a02062bd9375023a20f441c93092272234c121826c80db095c9ae405b89ae158422f82770d62013401d93e3220a0db4468404d824a44c2011c09100da030c01180a1045a03140d1804d1f0e0f8c8229421107a21641b1818b2095013606280c30346008c116809f01420134036822b00b63eb4865810f0155016e06280c3034651f441e88591076456c01880230142027c026806d25da3ebc1b190d5248a0d32011c0c302c601b4062803100b6008c8218f8701020f7a011c0c5018601b404f805b004601340d092ed2185068606280c300da027c02d802328fa20f489c804d023a06849988fae8343047411580aa804700c40b1809920e63e4c01183de80b7031406181a3013e01b47888f4d009a026402d91891e9d016ea3e883d10b220fc900822b0c7a15947a881ef0342016a0d1c06d01323c8a062c06d1c95016e02d8f32818701b404b8efc813f01b401b8d3b070201b401b90351d5200bc84b80971fd24dd408e883d2272027c9988fa0813f00dc754809f2312426204fc037005e425c04b8fe926ea20f489c811d09ae4aba036c09100da18f404f80c3014208b404b8e43019203147c5810f2842062c41c831f24710316018845f0ade354c06283b31f0903261d18fcc818701b4061863d034606cc04b80c91af23e24128d27b284106ce7458e5b09b2025c73683d923e5068e0268f17012e390c06491891af2))))) (q (q (q (ReplayFast.packedGroup 6 0xec47998007077a08bc0d082a50492025c5bf8f1103da36d20c6c12b0d0e1e6c1ee86e309461c4438385d506de3112061c04d08a6049c0d681530f92001c0618f33030606343e287c703e61efc8d082eb0365063679983d10f5630040ce85691865030e9b4804d835a054c0c68f3307a2030c09387ab0f92001c049804d0b1e068a0c6c0c302a6049c04987c9009a1eac0c640c3824e06b40a987ab0f92001c0c98f3307a206443e287c703e61efc8d082eb0dae0b6c06141919e660fd40c841b38dae0b64061419196160644600419382523d343d587c9000e158c321824d04421f146198193061e2c2a0c6c0070c86093411087c5031906b60a9809b1e45054e3e48007035a1f140f991a12946025c0a990f9276210ac60a8c170fb22fba0d6c1270ada1eac61981b3012e06b20d9c56d00a611b4a23826508fe028623680530ada119c3d588d911a246ac48a88930b9a3ddc2128439014106b62158c188343359c5cf418b834630cc1e291a127624e1a093c199024e001c0c5856d08be06840498e54834311ec469883927f608bc79e418b824e117c2b680070126062c01981a108be15b49b880330759062e9b480070ada117c049818b1d92459404b8da48317062ca6f9052831700c4083818a824f001c093809b20f1049e003856d08be06b4093809b036607848ec4127835a049c003809b2056001c22988911a62000483881bb88da48ca093c007013641fc78f81270367024c75041278ed6049a0d6d369000e026c0498ea10062546c83f41ab8f8a528ca7341a3986607cc5f941a188a61e6c09a94ff2a1612442d08cc48333001c7aa416d848605b2084c76b0211065e2bc81fc831f08d4687418d8b1e30ca022c045031a1f743ea8c42831b011460087d117f9062e6a98f5f022e3bc20c4c643049219f20c3cd252405060e12483a0810f31cc04340f581ea33b20bec45325c905be22781cc8093193402440bd882202f20a8c4531235053600392de827743a415d41338ae610ca093c4d700621584084c1210bad03ee0df828716b9037e1628fe8819b41a42b6906c81870f44061402b8056033406f8e5d1ff1031e61780c71861038601680311b1d037e2b885631fed03362c28cb70ada400a064ccc3027500ae0158f56818f1f2c61940c5804a03eca1840c397aa2f141a78bfe816b00c42eb40b381660092003d2bf000d02ae0188ce680ff056414140678e4a329a031c06323c62f8a031c06306ae0d3c5e9406397760d245e1405d834a09240e8404d9d6e0c4c75c4045986630bc3e98bf2807f2b4c5808b08806f00dc01f8bcd06a62fda01fc35d06b22f0a01bcb8517360d5c5c7402b808a0532003c037000e00ac7a0403b80460bac1d891770731008e1cb8395063645da003c007077e001c22b92d508d6008c31e803f0d5a177c9e291a5009a0984647926b00764b8c03385bb00fe13a420f84a101c24fb2026c007007e31cc026403f80c6014c003803f191e0984015802300ba08cc107845725aa18f4525827f105e00540d591ed0e5609ac1dd83a506e2152c29e85c70e0a21e47ab4063800e04b401f405d812a001a015c007077e00dc0158f0f000e00fc64782610c9e1f9422b92d500ba01fc01d405d8056008c6d6802b1e26193c003802b0fca025401f80931e2e323c692845725aa0984011863d00ba11fc03188d9057e13a440f88431e1617342f291b30bfa1bb42d087970cfd018e003803f191e024c2c9802b00ba0254011820f04c218f478591b31692292c13f801523da06fc395837116b901762bc857b1fa9013602e804c8057018c003864f0fca00fc130802b00fe049a040c7970dd9018e32787e5007e00ac003826100c601fe22b863d08de091427486ad184a0f22031c023000e00fc01584570c7a11bc12284e9057e098432787e500a6349442185e50dda1e5c33e869721f2152421891528057008c01b802b1b66008c0158db70046001c01f802b191e115c96a803b19be018c1768dba80c7457c715402b806e00ac7a1802b000e00fc031803704c2025422b926b0b421ab4647863d08e60a7404981c12292164c65b80b50c0a0b3c0f68b6280c700ac003824b007d00ae003803f191e115c96a803b0056024c031845f0739018e87190dd200616148af402b800e024c003803f191e115c96a803b0046164c015403b88d618f435685df229100ae031820f191e32dc031845725aa00ac1a0863d00fe07b401d85a105321bfc0cb403b84c232dc5a484570cfe2dac3ae81b500762d440868377184101fe58785ad1e51018e2358c8f03d5017e09993e2809b115c96a846b0c7a177c02693c50036239c638405d88ae4b5427784f108d618f43568c2506bd016e08f8daa809b11ac2ef93c5084a1d547f1403fa42e001a01dccb703962c3c2d68f62803b15eca33401987864c4a003c019000e3c4200cc007006e3d04627846b000e008c00e803b0102083c2358d9b1d76020474c81f1007e089c1148c131e663b0431e949306c21e6c029807f04fe20bc34a8019014a061c0c4805e807f0c346cd403b800e008c00e803b04b2001c7a8401d800e392c00e8023000e36d200ec01d000e00fca8788bf248251f4791403fa18641d4017c22b237648fa00ec0070066026c00e85ad2a1e22fc9849241031a0cd47fb810f1f55007604d90c3264a) (ReplayFast.packedGroup 6 0x64e22b824d0c860c2433f87910319005e0d29431006a0cf400b82c903f64c8a0c8c13506c207549fc93e91579063e1179474831b1b1c00386c4831316a458740b3884251740594183a7a24e3a001c11d0ade117ca438d530396194c001415580023c82093c47300a6177c87c84250d460f0c553412388d6482a085c5610ade401a001c0030f3104160008e4882070484a278122819303240a040f78432085c2d7824481b7487c90684a4818f00b410340b581ba2ab2030c22b09f1013605a8f4f01b601843e4804d0106031c2c28182818f036c0418061016a01343e485930b0a115c3e4818d04c23c9c1eb8bf30c8619f41c48373183a1caa041c0b51e9e02d407b8001018e041427381031e6e020c98a8eac820b02d403080f7018e00042c2804d0f92040c79b83fd067206340418e651d5a04442368af30a16096a041c11b0105040e9b480c681ef013403080b5000e39e48088fdd009644da075c6672571018604a806081b702d40268f0080c302d47a780db016a01343e4806101d6040c79b885b016a03ac0418e4e81d7036c05a804d000e39e4808803108c20412030c0db016a013400380610b0a03dc79b83d301d6042c08d81111cc9042e2308f3707a6161404180991b3e11dc46d92312529020e018808281d73b447e09421000220f4858885901d6360207bd36901b5018673c90111dbe11842bf8031024e01846a940db812a036a07ac461299d036e05a8f4f018f02d472780b5018e00c46a88082818f013405a80071cf240447fc91292005030e127808b825e139c8fc87a301160a8205ac0c3009a03d405a80c703324da43e483390f5615c40038595034503661b1918b2841031e04a8243016a013406180f502aa139c0038f55018e4c5406c40c788a61f240038d6705821eac9b48f3307a615c4007811b01b6031c085815903122e5456e93a50a2e03dc5c48ba1069e2e320c4c4e71e6608d412d926308da40d2085c1891635031e6b380c717f22bf459e80f702162f941a58bce81b73ccc22987c905821eac1e985710292051c2ca80da83133ccc11a9263040240d206dc143000e359c04c828517f2036c55882af053e2dcc5d890f903ae0c5469e915482ab090c9b480071e663d5416087ab07a6114c2b887c9079a001c6b38bf9284e2cf40a282011f41040e2ca8154816b03d42b8804d0f92164c081818d012a03d406181031e660f4c02680b51d6e046c04c8e15276e20f442c9296816b02d423387ab0ae2001c26b811f1a16238444985370286062410080d88313026408f8d0b11d249040c7937724c637aa05ac571000e431c75f84d7023e1dac05a4103818603d402687c90b26001c0cc87ab0ae206ac61940f5809a030c77e40c79ace2e72061c04d0f92001c07a80c30206031c142856d009a1f240c481838b2a060a0c5cd251a8d060e0c1818c8313030c08183d7018e0a142b6804d0f92001c2c9818d17e6253409692831672051477841038ada013416281910205054e90c87bf0eaa0912081c04d000e3c1a063c0c30ada0134003815308a6062c000934511a6236441c88b711be031c05094370eba040c32181890cee3a1c2d091328207114c01893fb276e089c086867908825272063d34511a620e414283d708be15b408187c9000e064c2ca87c9034606345f987a90f3605540638e6b064e05141ff83b51671064e000845326e24fec9b4822f211e34e40dd90328317117c2b682c50316064473f418ba3aa028a0a9c0c3009a1f24003859302a64d140c588d30f5620e472a93c91ebd054e2b682c502a60646050847e82a7117c2b690091cfe012c9b88d0f17323f4c12e8fe6818701343e48007018603d40038f2c8187025406140f58f5616540c540c381ea030c0268152831715b43e4818a82a7090c3e4856d000e39543d5845302a5060e2298d0081eb030c2b6804d0f92001c2c980f503063cb20c6c3fd06722fca07ac56d0f9203d40c1c7ab031503d604c8dbf08be00b404a83ac8187030c2b680f4814311b402987ab08be15b405040f588be00c407a91d88143234405091ab112609942e690f927b210920a9cd671fe1049e12b803108f6354c469810d116e333ca4d8cbe81eb089c0f1950a818715b402687c9000e164c06187ab1866068c3e287c70f7e4684a5182fb05f20e6c1e18be10dce1b946188bad16720af41a490f9058a12ec2f783d5028e05146118c29294a1c740ed913a818701340038031018641fc1c78fe08187117c2b68007018603d48ea93b68187001c78380c305ba01548308fba818700c41c740b19af23d7a026c04d1e9e030c058804d09ce000412d846d1e8902c6061804d0162066c72740b18186013400381271e6e02c41e8822f000200c49fd883f24020a4c13294751f8242c408a805308da2a049438af281633cdc22980b108c2054c0c680991f2e060c81390491072234c23e418d813637fa0a9cce911a6063441c811522dd049e9b480c3809a3d3c049804d1c9e001c02680c3025201340938f4e81873cdc0a9822f006251d406141539e6e02c40a9809b20f5063604d8f9682a711840188196824f013409380931c9d049e02687c923f611fc46988391eb24ee477640c38b124382058c09b21050136061804d08a6049c0d681530f561f2400380930796345c05883bd031a3ccc1e88c011c96)) (q (ReplayFast.packedGroup 6 0x93c681415380fa020c22980ef000e0554236815300da049c797809308f2236c91881c101ba1654793856715621eac1098fe080fb01b40008f2100da001c0778127010605540ba847911a622dc35c8f292a2201f49818f0a80fb01b404180ef02aa05d435c8007086201f41e34175800e049c0ba84911ece456c46a84770ace3c9a0bac78f08a600b418485a1081a456c46a84770aba347c28d4171830a04340ba415580da05c40aa418982361e6c78f4185805a16343c786b30a3d05c603680a500da001c796806d01de020c0b882071e5d05d642093b682e3001c093802d0d661e3c2c6851f021a001c093802d1c8a3c9c2b38d5281df0a6c04140c789ba03ba041c0c70105049e230845f210502160de91de81073c94036c09500da00b44488085000e0a6c0b88001024e244c05d82b108ee234c41c88b70816103424885a1030a05d49db8083021a046c35d8d192116423c7f592632059061600080071d663ad404186bb045905d641c88b7276e102c206810d023612442d08d191e7d05c609381a682d7118422f90ee824f049c0af416181423a020afc00702c1049e2368d2502d90216036808502d600040af8127215e3ac402a93451f4e234c41c93b70236078a093c001091e013c7568eb3024e07620afc06d010a05ac0af8e531eca4d144698839276e046c79d8d411ddd057e247815f02e2117c9098e5082e3123c727415f891e014c727845f268a15bc468889302be09dc35a81230bbe43e425483850d45057e027848f1ca902160b5800102be02147a38001091e013c9d48eb2810b057c0b5808502ea06140c4816301ba34d4218817102b606e454d4171a75205c20c4c1251edd061626f84611dde21a20bac0851ca505c61288fc2810b057c0b5848f009e02120afc16b000205c40af8f4682e305ac100814302b605c40ba8eef03a905d67298171805a123c0278e55024a05cc76a840d22b623549308e5682bf0004247821702e6057c2c28eb482d7026c085cf05091e390205dc453034102a60038e54810b4ea472a406d812a01b203fc4d5054101b6036807f091e09dc042809b0176001c01680a92a36403a05dc06d00fe021404d8277017601b403f8085000e026c0858277091e43e40ad8b61261235e49d48fce821709dc09280bb858a02a608e80a8810b001c247809b010a042c22f90de810b123c0038001214e026c803827721f2056c5b080a880ff01b44488007005a02ec03f809b1ef602140b8816b1d9d05c60168189000e00b4766816baa424ea476a408582d6026c042416b8002001c0168ead2a423ac4093c5b1033502167bd8473005a014c2ef84250952021401684d0810b546c73c407f800209dc003802d0136322c7638e771d563b0c02990f908be24dc90a85a11efe3b1410186b50bbe049c042916b0c521a8c03f86470e6a1f0a05dc00104ee001c04d80bb02d63ac473e90f90286056c4728e6882d702ec0b5809b000205c4162821d1d5d05c605d816b04ee43e4421800708b210c4a0f85410a923ec4347887a82d7000400381251d62049404d83a702bf000401693a91d0e16c4587412588e609dc029812521f102ee04d800108e609dc003802d1d8e39dc755805321f204947628843242645042d485cd086a22f458791f1103e15742c286570bf63b2c3ae872723fd01b610c8891044202ec0af806d013605c40b5406d80da026c0ba406d8d760004230937901360b1464d806d0106061435d8273048609e40c3820b056e0fcc784418588c24de4162802d066a3b7c41c811711a64c249f185a120260804171824319c2088a0afc0bb005a03d404d9247203502ee0f9809b02be402405d90e5030a16b49319052830b04fc98440bba4c602ec67281848177000405d90a882bf00047a1817108c2026c0af9263030b1aec0418243005a48248ec847711a6235441c88b7239e4edc20685a1030a046c6248390830b3f2c805823519c23f920afc001017702ec036c6bb04e60804171824304f2056c0af931f039e01b436492f7030907ce00090e7214e118404d81f30217401c085847711a620e46f893b683e7401c26f81f28443088407a8e54845b3abc7f592631d0d088e97b867884433b2404d8e7708c200b4a0788d3116e3dd210cc48f0432395210ed14123b647ca10cc48f005a118402791df013639da10bc0011d663ee47434213821a04dc19c817a84230694124943104b604ec0b7833b259d081e9c780a11e4d058604d81eb2a060582102c7a7084107f61608db283f7117c71741ad835a3692054c581005202a48b741d581a607520f9cb6110d107be273837e82c311b402982011f1a418413884011dce05820f5c46d04020b8c913825a83c7350479d416d8d7605b20e6c1cd102506863c786bd034103be2b78145022203ba0ead04f22dd074610e8fca839b1f1ca5e87910729042e08590de838b02849304119823e046476f41c181a63bda0dfc0011c2106ee0008db28007000c79b41b39dbe013c6e841ad9b46013c6c941ab89ea0b520d1c0071b7d016e02d8db08343190c68841759e0e4ddc41c88d3037a4f2a077c0d302ea034642a8857108e473c06880ee815320ec8e7883d10b2034c054941502e906760268f3e820708ec081419ba7523a1a0ccd3a91c8505c60b88842824b1ad42ef81250d45065e126864305cd) (ReplayFast.packedGroup 6 0x540c04281d900aa16841b0825b09ce3e7a05cc06d00fa08ac117822700be11b4692801f050a193c3f280070536021422f847902e2234c6e2879b2066067410886c4810b3cdc82d836104b60b4c137407d80da01cc14280a500da48fc41c88d31076473c8d88491245a168402f801f000e0a6c666847f08be15fc265816b14e20e1c875405f803e01b4142802d271e51d44698227045e37143cd878f10ee0284a818f36803f019c039806d050a0294036938f11aa473c46c881f08c24cf401694750ca2017c00f80f500fa10c417a85cd1eb607d41338a7080fb236448a86fd0b4208ac11388d308c2014c236800f00de193c2f886710b1e47ec249803f04ca0a2454080fb17e618945f6405f80be019e00380659ebe00b4003808480bf01cc036828518ce09940168461271e51d499e865111a6236446a822b122a207c8e7805f0be207d453888430b9a099a02fc6fd001e01bc3278059892600fe01f8d6b08761a2c34487470b324a1201fc7190e361a3200fc06d005a001c00f802d08c251d411791df1e69007e0428f5e80370334001807d00da006c00f8059007e367c6c9856f00bd00fe01f80599b1e1e6c12b8059000e37144699345271e38ba02cc79b04ae376c22f8dc52799007e00d80cd000601f40368059003e066a02fc45f02a606b200fc06d00fa000c066801b00b204246bc801e80b3164402c8d931b3a125c6cf80071b4a095c0e2805f207a369c3ae810d07de1af40e640598062001c02c80671c42389c0e2806480cf00c49c2811d08c202e2032ce211c524e6c49b40599bb22bc46f0401b80fa01b400d95031b1e00fe2478dbc803701b4066801a803f00fc6ce401b803636dc0d58d8e803703840998db68023122c6db400380da06ec001801f08aa01f400d812f00b22244036807d019a000c00d801f0022115409782531bce3824999801500ca3ee479d401188aa04bc1299333004e00546d58065002236f41a38fb90b6224dc717401189ce115409782532666004c9b78241002211a4276887100ce18c410d8dbd0196161c9a8937d01821e2c2578185084a10c430980c681970d1c11b8fb901961da471e40c78b0e4d4435f80c1056e12bc3f6855080cb139ca8180ad25920a8c0268dc0803f000403e806d00ca001c07f8065000e006c066807d00da03e425882752752014c19980c70206001c08d93b71072234c247801e818f001c6c98ddb1bbe044422f911c80cb0004066806d00ca380c0008d99058a04540df40658006033403e806d00ca031c0728f370ade38242308d9700620da46a940e580da01f4066800300ca031c0f581ad01ca046c9db883911a6013c00f41158236060a063cd93091e07ac6ef40658036137c03e401b80fa025400080cd00fa01b400d80c700ca0b146e58d991c1a380c66a8115006215bc6a94065800e03e49e184b100ca364c081cd9f1b4205fc6ca40658962001c032884e818f001c00080c701ff36642478e0e818f001c09280f9000e4f0c063884e81f349b46cb40c780ca05d46d1406599d6123c1128e328037000400180cd00fa01b40328db3018e06b469993b71072234c00d40c7aa06031a032c06d00fa033400180c700ca374a063c001018e0b146e58d99033e3832063c1eb035a031c0d080e5891e38e2063c06f1bc2374c76f8ddf1bb6118431984dd119e306a032c003019a01f4036829b035a33ac9db883911a601f403680cd035a006e2478e3929ba377a001c07d012a033403e806d0006367400d8007007f123c712401b9b3a376471383670305000e06380cd00fa01b44488001023215ec00d800727861924239845904c609f401f8d9700063cea01fc4d5023e00fc6cc81031c1d00fe26a84732502192413982010962056408080f901fe03943bb8b8119260a9c1568507030e1d8c398803f1b42040c719401b823205cc00d8d971c120d9c230806482e700040d693c902e60804a82815b1c5e013c7164173837e013c707401b84e63e3400d833302e611840fd41738232047c032c1190c8615ec23b88d3107222dc9db80648233364c6e982c5024208040ad81188213123c6ef40c780da033403e80c7012a0422088cddd09620b12084c109022205ca0d0c1b3009e067c716417382e6066e6ce8d9f035a3dec22f815282e7123c9db8e252a0a38b2088c00705c60cbc08841199b260bf46ed41118222234c08c8dd9268a388208cc01d27c6206c23b41119072211c9db8d911b3e03c46c94109821238146ec81111b9d042608c82e11ba5031e03e8095019a01f403680c70212365c6d18d9302ea365402793a91b490426018848f1c4a3cec6e88ddf09b215ec9c2810908c238ec0b98e38818f1b246c78007018d0616234820482eb08dc7c791351b4a22f40b991f10fe2369a0aac09500f9054e6d1847711a622dc89a93a9109d03be11b8818819b026c03e4065892e477c2048027006616840328d94818f060c6df40b99b4a00c40998e26810700c43c7847926b64fda03ecdaf00db01b4002815500da001c07781270106114c000802d00fa3cbc23c8651267a236424885a111be072478f8093017241b483882c5019a1eac19c80c70fc20ca47c840b980fa00b4036800701de049c797804d0ca212440418155267a16840e48f1f08a611b40a98a7b0566091427381750cda4cd400a80b882eb))) (q (q (ReplayFast.packedGroup 6 0x4edc01f8f13038e513479a402788c200740088031050a01b200bc0310006025c07440118006025c0458065004e0244008938f11a649fc00080030122027c0238035007e193c3f29431219206941dc80251ed6005c71f85031c99019600e8001050a009c001809100c9027e6928c8480cb31dc0328e48804f000c0488026813b3a1c742846d1f52052c12d408b8006025c0488e4080cb11b4024c03f00fa00fc32787e5034a019412d804904dd0076230801d0026020c2c08087013a4782043c0030122006a041c013003a1184040801b00eb00c401f858109f211dc11388d3107237140c4807481030244001401d8026007203fc03f000e000c04b8fe080e34fdc025821480db00fca7c93f70b42089c321814c80c300fc0038061207d019e0008067007d017e0b1803f0b02542c2d081b107fa0ce42ca8bec80b700c401f80070b0213e4a7f950b1aa6089c24885a1021a046c429903280b31e6c8164055807e001c945917d202100fe43a8002804f39447f58e42803b000c04b8ef680373914009c099000500462b985811ced003e1b08012801311b407b4003800634dc0aa80031a6e0004004801b1b6500260018d3700d9000e0008003001236ca001c007000600246df4003801e118400880031952009c11e400388da000c142801108c2003c004864f0fca01f402c85a12a1600cc6d64011801236dc01f80090022003c049801d08fe234444988d3108e49fc1a08461025a36ac6298db918aa36a42818071022621340788d1b0936125403c81cb0c720ea41744011801e11b402a8010807f193c3f2800f007e0a1402d8d2504c2115c2348231000e0204150827909d246a42f4884280b70154234800f001236dc008c0090ae6016c008847f11a649fc03f92ae80ab024c007403f82aa003a008c0091b55003e00d8285014a003c00481a2801f4e3c0048011001e54a402a8d9f18a204d432787e5000e11b40508da7212a00fc42140558022003c3cd801e807f09341b0813b04f217a200fc031271e4d6ca3a400f8012363c00d8011001e00c40378461050a002432787e5271e51d4041800b2a16194446988d9044e08aca81819d18ca168437e89151b8a379c0c688e30f2a1e0c86485f10dda0994240803e802300440048d8e8023006c9c788d310721184018865128ea08ac00f800910920044147401f80124e3c46988391b1e02dc9db400b8062063a004c087013e0024036801f00aa017c230933d0b4200b4328849103921684162845300020a14321829b049e0c74005808b0f2a1e3c69582df07fa0bfc1588015266a145c5c78bc3036a3c3a04fc009003e041202fc0930002001c7598461267a16841b0800700023acc230933d0b423214751809f1d0e004e321807d0492111c671913f02560f2c0a7801300bd027e00380011d664e3c46c920108c200b43288491267a16840f68feb04523abc14a838707a23ad202ac00900a9021e004800100cf001c7a4400b8c864572004c00b000e019c00482810645002600480a880cf019c2368d25001601b4142864f0fca093c02c825b011605bc6c5801500a611b400384310165019e005846d00ce01f6a1890c904b60ee49674067803e00240038ea7001601b474981ed04524ce42d085ad1dae001c321829b03623b4404f8edc8013118499e85a100160d84036800b0012193c3f2828508c24cf42d0805988da34942298643049e0162004c46d1a4a01b4230933d0b42002c142800900cb190c1248211029900262368d2500da118499e85a10016114c142864f0fca0024113864300b3053433f88e302a10026029846d00da4e3c46a91cf11b24804469885f108e00b4230865109224cf42d0800b003e002414d80a71d1a028474a858d0f1e0e1c28f91b300b24a1a004c06d050a02940048e468017001c032807d00ce3494005806d0152021c0038f1b04523cf2054c01f0151019e230933d0b42019c18e806d001603d479a82291e25019e230802d0ca2007c7b5400b8016019a042c0071ebd002e005807d80da118499e85a1003e0a1432787e500fa0294040c643049a11b4692845703260a84184867f11c633cc3a784890101002e005806d271e23649008461267a168400f8285005a0214060846d21f202e405240c184ca0a440f691df1d4a0c7481740b9849e0a8491391ec810b118404981f6801701b49c788d92402118499e85a1010a002c23680070c86029c22b831d049e0a84184867f017203041328291052607b48d983d1079e1ae47ea40c1a1f204048f640b98e9e014c236816f09e603cc24486b9263101661328c10801700b400f846100b10026029846d03da484414a8c110016002413281b721f24b141aa83430126050c0768e3e810b00b4036801f00fa4e3c46c920108c21944029846d03a63dac1e78457052608c4132833321f20cfc16b407d88c200b402cc65101263daa00fc01f00da0004016800700fa02141178059211e0d8414d85a11226542a02cc22b044e003c0378001050a00b43278461271e4cf432888d311b2168437e8dc5122a1e6c0f386432192053413285f100b1021600f8007010a244c6664085853601f600f80558002001c02a8f4880bf0924a1890c92646017413c83b90605015601684610ca20004419401f80da01f4115822f00be11b4692801f0c9e1f9400380b90096) (ReplayFast.packedGroup 6 0xb4c012947100aa0604057836a80270244001800110ea190c06f8013025e08bc0188097029601ec41e8859107e237c229829b0016038407280330eba1e3c0b080cc806710f428f81750aba3ea40534013800221d4019809708a61e6c0a183dd0a46022c04e8edf0266139427183612896004a019c0df0122026404b80e7010a21d40a6803d00661e6c21e851f02a6508441b9113019603941269369027603c40c6880d125900f600580a3106e20f488988592272039412680f1028a15940ee832f007a05da0a6c8750002050e2708d828027004c04f40df8132004205cc11f0aca03ca042c00b0006043c053403381be02e2009c16300e600cc009814d021e0264042947d1076456c0a140138026029a021c043092612642d34143800e000492283608027001c0098467083904fe27a811a810f02841608086827b03fc033800705820382038c48f0231013e02780708237001c00040ab823602aa06fc6830001015637486d90b72415a024c0550092037c82f808080db18d431b9382802715ac0a293b7106e20f44498859228e155449a40018026000404a806c822f04fc1608104820f047c095804f025901b6000809b00da000c04c80170132041c0a88178820f026c00540bd82864184097406d817e01b405e80c1825a0b0402f406d813201b205ec02926ee20ec9b9806680db07f405e402f81da030413d806c8003004c0178005022e002c08381290002127c2bb80dd02a22a7c2cb813d032e115c001413d88622a6208bd3250015041e0088107022e04a60488002822f002c0978117002d0486127813d066e05ba08bc38d15b64722083c0110b7e04ba017c013000a0614090802f020e045c053402f8022048404b8017005e045e08b8944805f04a4017809e8243024c0018013025e04844a241858126000a051d3c90145060e36d891682ff08ec0b8417589ce091207ac56b0aee03d2077c76901de06620b9c5ab22620bdc4164171847e04ba0b6d05f010d05ae465816c82c315c4a1b41558a4e01320a9c097001505460698016800300046b7414f800208ca0a6c00117e1052e000864a82870004696413f8002435a09ac0011ab504ce0008cdc825f0004799412d80023afa095c0011d79049e0008cf0824b000467a411f800239d208cc0011d8104560008f50822700046b441118002434a084c001208d0416000909c8207000486c410180023ff207fc0011ea503ee0008d2881f3000475b40f78002430a07ac001218103ce0008eb881db00047fc40e9800232ba072c0011e9d03860008f54819b00047ab40cb800232c2063c0011955030600090ce817b000470e40b98002431a05bc00121b502ce0008fae8163000480040a980023fda053c0011dd102860008fb2813f00047c3409d8002336a045c0011f59021e0008fa0810b00047c940838002432a040c0011ff501fe0008d5880eb00046ae40718002427a036c0012131019e0008f4080cb000481a40618002426a02fc0011d51016e0008d3e80b3000485040558002375a025c001208901260008fc8807f0004821402780023c4200fc0011d1100760008e988037000475d4017800236d2009c0011e9900460008f228017000477e40039c96000600d803100060004005803f000e04fc09980010016021401f40038006025c00d8001001600fc0038d452011000600e800b0b0200440098003084e0bd42ee846d007e001c00d80010316114c32787e50c86096c0a88d8b0cfe089c93b4013803a004c00d80010016004401f80070006005c47b94e300c10076009801b0006025c005803f000e012c02a87332039006e0058026802700fc0058087002601fc14d80748017006c018801f08c200749c280030022002c04b803f29c601249b881d11aa501262c0801f803600c4001800b0132025c039846100e1002e005801700060044213801b009200c404c8461007e190c11e805e8017020c00d804900021184008803f00061604005801f26e2538c02c404980b6012400d8003012e0e8a02dc0490006004404c8097058a109ca0f84a908da02f464d801b08c200fc32787e50c86538c12d813b1f8a13542738d8b1e3e3b7c0d890491e5e20dc3d5856d170d01260018099012e006c018803f0092012ca3a404985363f7200dc08100361184008803f0006538c7b582d11c85006e00180910092000c2308011002e006c082842708da000c04c858108f6236c9188001013e004401f864329c604ec02f8033013a3a32024c003012e004401f864f0fca02f41628c9b08da0244321829b04b639e46c593e503620582008c03f000e000c008805b012e405c0408ed70062012492390e48093019402d8011007e001c0408ed7000602648428001216e11b46c2822b00923c5a032c03f000e004402d8003012e405c2c0808124ee3b5a02dc01100ca016c01f800700060264058806c80b7019c2368011007e001c0328003013200040c5804900b501d601f8007024e01d202dc003013201b4018803f000e005c2c0805b0b5a4bb409393fe80b701b401f800720b6117c02d40678022019a036c003012e00fc0038fe10096028c66691b11072117c24888d3202211fc2b99251201217ac80e40658022009e01f8007286a000a00bc29b007d00462308003003a025c0088031002e009c9c2800b271e51d4469822b1072)) (q (ReplayFast.packedGroup 6 0x25453b8042803f004c004803b0032007c35d81b902ae12d424286db0dce00c46a0879e803f09cc01d914d08da00640238013050a224400f90f9096a12140ac90fd004a178c0c3803f004200c201fc01308da0064023816a80431b9c36d80090f3e00849ae40258032011c142889108da007c87c815921fa004c04a84e7004a00c415c80428063002401d8595012a4a442298042804b1b6c00980090076165404a8019008e0a1444886290e760c9c15b8025192a010a012c6e901d6008637386db0f3e47ac2094019801209dc35a801900a6177c87c812322121a8a00cc6b504ee002400984e70076008447e917b00322bb2010c2770d6a025404c80310042009401f84431cc6183c02a8151153500fe0f7801280630254003803e8043004c273837f0076011413b86b5032a11cc00984e70012110c353917b24b22bb401892eb064a01240108519123d0126221827709ce145442840458d6a00242ca9387008a1f6c3eb8bfc808b2ffc3ee8c40807f002402240138076000400986b5007e23f2022c071020500fe004917b05521dda01bc2c100b100c63a98285112211cc73187bb0bc20122015c0bf001201640aa804e804b02641968031050a2244239801f01c5004e004802b0b260a144488099000211cc13b86b5032a007c0098025275e2ab2012c0090002001c13b86b50026009404c859300560a14448819508e6007c97d80370d06005c06980cf024e049405480b102021d9c5d78bf722ae075c0ed8b710c2230b2012c473004a1d2c0304037802e0c1406b80e3152e0c1c5414013850a224400086b504ee0654239801f000e002401585930132005c00980b101a61ad404c80b480274e1c022818326261d2c25a941b0f3a1c3448f4009850a224401d809b007e00042c88473000e09dc35b8195003e016c02e806b0012004c1f28b930f6e43f402482b70e6a017c40b84b90b9630bc61184bf183d004e0ff805103c9002601f800104ee1adc035806500ba04bc01d809b00b60a14448819508e6007c0038591013200242ac9167054e0abc00981df07d1004e00f804906060cac01b85cb0f4a1b6ca024009807e000402e800701360a1444886b704ee0654239801f0076018c3248013013201ac2c8800919260f9440b85cb0f4a1b6c06e940480c71adc13b8195050a224415b83e503523592009c03f000209dc35b805d0136004c15b808f00d9004e02e80650642026c01f8001025e00ec02d86b708e616440ae87b7011e4be40318009812a017401f8001000e089c00984590011004e0328095007e000435b8007013600ec04c8013002d01b647e800080d711cc3d9806080cb00fc9d4800080c3191c353405f88e624cc2ef87350c52174c40b405d807e08fc000405b81ea02a42af80ec809f013c08b4055800e042a01fc03f000e012e01e8041812a000a01fc09b012a139c0568042803f0bbc17d81570cbd006e09f80f7007e02f4a724013803e006c3418099002e01bc02a923f106e20f446091390026012c01f8065298a010423184190c6206ba009c8c1005201bc0f881e9010203dc03f81350106018408e801303ba5314020846308324eec3b6848300d9007e0958111020a4b04084401b81f2047c02f801b0172007c020817302e1015604c801702fe48fc41d91cf1ac201843a480648093353432f403180620b0418c8112808f00c41608112807702540ad803304e643e401d4043820e00f624780fe8077000c01ac48f027900ce23880330002026c14680048067001c04d8004804b1c0c3ce401d98b6089c9fd82091076113c8ad83450ced005601280150122093c04a8279006a00cc0b18011003a190c00a834108ae11c414681210489007601383cf003a058c1a081ed0452029c072814500762d1c58c91bd108a083201dc06b00ee4a0c58840358c8600541a08457048d00ce049800a804b030c08d402380b603ec03a92050225005608d812f04c2501c00a8025051a008a012c449011a087a011c11b025e0984a0380150126024404a8137290204bc1b0812f26d21e6c00384f50c9e1984011803b0f8e087c044890d004a00cc0a7818d0f92210c2168acb16ce2c4c5b486cb0e860ebc498893b006a01243d7403582ce05a40b28b5b16c6070c5344033819604ea012c619041d004e8768c96801b005c009801d025e0034000801703f221d2006c163004a01cc042801700020034248801d025e21d41bc840e804b04a400b401d802e00740128875004e0d0403e808d219100c6692805a804b00740138035008e00340188227034a0092018c09100060264008834102c602440a088cd003a009c01a800d09220f3c0188ad9232a21d445385a100b900c61248874803b005c0488099003a003424880ab000500761a081e104520072012c025090e036a006c00d0027001c43a400d8002025c00580910006004c048800d10ea025c02381390062009c01a81a5018900c604b80df002604349db883d10b200c4072806f01c220dc03c88c10122003443a864308a604e40ba846d00ce03a4063812f079e15ac14b817b261224d47be8149028e03540214031853621d2006c01301be0244094800102a6025c08693b7106e444c43a8131058e032c0538643049a0a6c01880e5004e45fc06c800d019a0d940be81148063093413c8643008e00d40d280c90f72) (q (ReplayFast.packedGroup 4 0x7600a8003005a0072017c29b01d900b63c780cd05360132015c00d0015009602680cc8047015c218402180ae00e200cc0570031005e04b8016803b114c00e40099a4a002200fc1f50021006e016923f236220dc41d88c1239e03f2004c00900450016004800480330024052401380120632008c0110013012c00380010536026c0258009000e00040238013088e05aa009c04b01ca001c00084530032091423680128033190c02540098096001c000815f0096001c07080e50012137402580070002026400b8067118e02ec06640098032012c00380090132005c05080b3013e05b4025800702be000200cd2630095004e009804b000e02fc020810f0132005c01484dd254a05140684013810e002600480950026046404d801b000e030401080130136025400d8007018211b40968019025e002408c811f07a6056c0798571009a502415a87ab17f201a42c9401b812a004c04d800902320064097810701de04aa009c013000e00f2009c09b006a0254021801f0026498c00d4021837200ec026401f8026057a00cc23f1a820002009c09b0032004c00f86bb017e026400b803b005e0254010804e803f0064009801f017e026400b803b005e02540aa802b00434484083401f801200dc05b401380a611b400c8013003e33cca0f84250c0a) (ReplayFast.packedGroup 3 0x60004003800480070014001801500320032001c0150006002c00380090d720034008803301c2032c07280cd08ce1eac2b4800f08da33cc254914d0796029c26e853311da084441c947d004d003e00380e108ce00540018067001e006ca56812f044e0dea004c00d002a000c00880330016001c22980130b1a0024489800f032204ba007c22f0036019a004c00d000e008c00a80030052002401982f5078e17340108115002a000c014801f120e1684007400d802e00aa005c00b02c6005400c800c8017002c00e803301c90076017800b803a149c005858d0049)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32904 : (runProg 6 (evenMask 217) (s32904,get4 s32904 0) p32904).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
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
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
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
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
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
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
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
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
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
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h34 h36 h38 h44 h56 h71 h72 h74 h85 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s32904 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3304,(R Z7467 u104 104),(R u1 Z3 1)⟩,⟨Z1026,(R (R Z4576 u36 36) u56 56),Z1026,Z1026⟩,⟨Z1658,(R Z5749 u56 56),Z1658,Z1658⟩,⟨Z2674,Z6825,Z2674,Z2674⟩⟩,⟨⟨(R u72 Z289 72),Z3564,Z7678,(R u72 Z289 72)⟩,⟨(R u71 Z1193 71),Z4983,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z2064,Z6054,Z2064,Z2064⟩,⟨Z2805,Z6945,Z2805,Z2805⟩⟩,⟨⟨Z660,Z3786,Z660,Z660⟩,⟨(R u91 Z1392 91),(R Z5179 u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2350 u38 38),Z6341,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z2956 57),(R (R Z7197 u10 10) u74 74),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z807,(R Z4216 u36 36),Z807,Z807⟩,⟨Z1538,Z5415,Z1538,Z1538⟩,⟨(R u44 Z2453 44),Z6688,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3188,Z7304,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3331,Z7503,(R u65 Z32 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4648,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1813,Z5799,Z1813,Z1813⟩,⟨Z2690,Z6869,Z2690,Z2690⟩⟩,⟨⟨(R u72 Z393 72),Z3596,(R Z7775 u104 104),(R u72 Z393 72)⟩,⟨Z1236,Z5026,Z1236,Z1236⟩,⟨(R (R Z2166 u74 74) u108 108),(R (R Z6185 u10 10) u74 74),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨Z2853,Z6980,Z2853,Z2853⟩⟩,⟨⟨Z691,Z3854,Z691,Z691⟩,⟨(R u91 Z1424 91),Z5235,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2379,Z6398,Z2379,Z2379⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7229 u10 10) u74 74),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z830,Z4320,Z830,Z830⟩,⟨(R u27 Z1559 27),Z5508,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2541,Z6727,Z2541,Z2541⟩,⟨Z3207,(R Z7362 u104 104),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3380,Z7538,(R u1 Z92 1)⟩,⟨(R u85 Z1124 85),(R Z4720 u56 56),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1891 101),(R Z5869 u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 Z2734 101),(R (R Z6902 u10 10) u74 74),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u91 Z548 91),Z3642,(R Z7803 u104 104),(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5067,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2227 44),(R (R Z6224 u10 10) u74 74),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R Z2908 u104 104),(R Z7015 u104 104),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R Z723 u74 74),Z3886,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1500,Z5304,Z1500,Z1500⟩,⟨Z2415,Z6580,Z2415,Z2415⟩,⟨Z3105,(R (R (R Z7257 u10 10) u74 74) u104 104),Z3105,Z3105⟩⟩,⟨⟨Z920,Z4424,Z920,Z920⟩,⟨(R u91 Z1597 91),Z5600,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2585,(R (R Z6763 u10 10) u74 74),Z2585,Z2585⟩,⟨Z3259,Z7390,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3491,Z7562,(R u72 Z172 72)⟩,⟨Z1141,Z4935,Z1141,Z1141⟩,⟨(R u37 Z1961 37),Z5985,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2780,(R Z6924 u104 104),Z2780,Z2780⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z3742,Z7835,(R (R Z615 u74 74) u108 108)⟩,⟨(R u27 Z1367 27),Z5116,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u101 Z2304 101),Z6273,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2936 121),(R (R Z7174 u10 10) u74 74),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z773,Z4120,Z773,Z773⟩,⟨Z1520,Z5372,Z1520,Z1520⟩,⟨Z2437,(R Z6618 u104 104),Z2437,Z2437⟩,⟨Z3166,(R (R Z7282 u10 10) u74 74),Z3166,Z3166⟩⟩,⟨⟨(R u91 Z977 91),Z4512,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1635,(R Z5689 u56 56),Z1635,Z1635⟩,⟨Z2627,Z6791,Z2627,Z2627⟩,⟨(R Z3288 u56 56),Z7432,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3308,Z7477,(R u1 Z9 1)⟩,⟨Z1031,Z4592,Z1031,Z1031⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R Z5759 u36 36),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨Z2678,Z6837,Z2678,Z2678⟩⟩,⟨⟨(R u72 (R u71 Z334 71) 72),Z3570,Z7700,(R u72 (R u71 Z334 71) 72)⟩,⟨Z1203,Z4988,Z1203,Z1203⟩,⟨(R u121 Z2102 121),(R Z6071 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2829 u56 56),(R Z6951 u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R Z669 u69 69),Z3810,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1396 27),(R Z5187 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2358,Z6368,Z2358,Z2358⟩,⟨(R u121 Z2976 121),(R (R Z7201 u10 10) u74 74),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u72 Z812 72),Z4252,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1542,Z5442,Z1542,Z1542⟩,⟨Z2465,Z6700,Z2465,Z2465⟩,⟨Z3195,Z7314,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3343,Z7509,(R u1 Z36 1)⟩,⟨Z1106,Z4664,Z1106,Z1106⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z5843 u56 56),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2695,Z6873,Z2695,Z2695⟩⟩,⟨⟨(R u1 Z417 1),Z3604,Z7785,(R u1 Z417 1)⟩,⟨(R u72 Z1241 72),Z5033,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2170,(R (R Z6190 u10 10) u74 74),Z2170,Z2170⟩,⟨Z2857,(R Z7001 u104 104),Z2857,Z2857⟩⟩,⟨⟨Z700,Z3861,Z700,Z700⟩,⟨(R u91 Z1428 91),Z5244,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2388,(R Z6464 u104 104),Z2388,Z2388⟩,⟨(R u44 Z3066 44),(R (R Z7234 u10 10) u74 74),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4336,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1566 27),Z5535,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u34 Z2553 34),(R (R Z6748 u10 10) u74 74),(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3211,Z7368,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3445,(R Z7544 u104 104),(R u65 Z116 65)⟩,⟨(R u85 Z1128 85),Z4904,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 Z1896 101),Z5890,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z6908 u10 10) u74 74),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z565,Z3651,(R Z7807 u104 104),Z565⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5077,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2235 44),(R (R Z6230 u10 10) u74 74),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z2914 57),Z7025,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z734,Z4052,Z734,Z734⟩,⟨Z1504,Z5320,Z1504,Z1504⟩,⟨Z2421,Z6600,Z2421,Z2421⟩,⟨(R u57 Z3118 57),(R (R Z7263 u10 10) u74 74),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z930,Z4444,Z930,Z930⟩,⟨Z1609,(R Z5608 u36 36),Z1609,Z1609⟩,⟨(R Z2592 u98 98),Z6768,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3264,(R Z7403 u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3512,(R Z7652 u104 104),(R u72 Z185 72)⟩,⟨(R (R Z1169 u7 7) u21 21),(R Z4942 u36 36),(R (R Z1169 u7 7) u21 21),(R (R Z1169 u7 7) u21 21)⟩,⟨(R u101 Z1995 101),Z6021,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2790,Z6929,Z2790,Z2790⟩⟩,⟨⟨Z621,Z3749,Z7843,Z621⟩,⟨(R u91 Z1378 91),(R Z5123 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2313 101),Z6293,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2942 121),(R (R (R Z7180 u10 10) u74 74) u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z781,Z4144,Z781,Z781⟩,⟨Z1525,(R Z5381 u36 36),Z1525,Z1525⟩,⟨(R u44 Z2441 44),(R Z6624 u104 104),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3173,(R (R Z7287 u10 10) u74 74),Z3173,Z3173⟩⟩,⟨⟨Z992,Z4528,Z992,Z992⟩,⟨Z1643,Z5699,Z1643,Z1643⟩,⟨Z2642,Z6797,Z2642,Z2642⟩,⟨Z3292,(R Z7453 u104 104),Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3312,Z7481,(R u65 Z19 65)⟩,⟨Z1039,(R Z4608 u56 56),Z1039,Z1039⟩,⟨Z1765,(R (R Z5775 u36 36) u56 56),Z1765,Z1765⟩,⟨Z2682,Z6854,Z2682,Z2682⟩⟩,⟨⟨(R u72 (R u71 Z380 71) 72),Z3577,Z7719,(R u72 (R u71 Z380 71) 72)⟩,⟨(R (R Z1224 u8 8) u56 56),Z4997,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2117,Z6094,Z2117,Z2117⟩,⟨Z2834,Z6956,Z2834,Z2834⟩⟩,⟨⟨Z674,Z3816,Z674,Z674⟩,⟨(R u27 Z1400 27),Z5193,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2368,(R Z6372 u104 104),Z2368,Z2368⟩,⟨(R u121 Z2980 121),(R (R (R Z7207 u10 10) u74 74) u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u72 Z817 72),(R Z4276 u36 36),(R u72 Z817 72),(R u72 Z817 72)⟩,⟨Z1546,(R Z5460 u56 56),Z1546,Z1546⟩,⟨(R (R Z2483 u104 104) u108 108),Z6715,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3199,Z7334,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3355,Z7519,(R u34 (R u1 Z42 1) 34)⟩,⟨Z1110,Z4684,Z1110,Z1110⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R Z5848 u56 56),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨Z2700,Z6877,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z450 65),Z3619,Z7789,(R u65 Z450 65)⟩,⟨Z1245,Z5041,Z1245,Z1245⟩,⟨Z2214,(R (R (R Z6204 u10 10) u74 74) u104 104),Z2214,Z2214⟩,⟨Z2889,Z7006,Z2889,Z2889⟩⟩,⟨⟨Z707,Z3873,Z707,Z707⟩,⟨(R Z1469 u21 21),Z5255,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2401,Z6488,Z2401,Z2401⟩,⟨Z3091,(R (R Z7239 u10 10) u74 74),Z3091,Z3091⟩⟩,⟨⟨Z896,(R Z4356 u56 56),Z896,Z896⟩,⟨(R u91 Z1580 91),Z5571,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u34 Z2560 34),(R (R Z6753 u10 10) u74 74),(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3234,(R Z7374 u104 104),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3465,Z7554,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1132,Z4916,Z1132,Z1132⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5956,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2760,(R (R Z6913 u10 10) u74 74),Z2760,Z2760⟩⟩,⟨⟨Z582,Z3689,(R Z7811 u104 104),Z582⟩,⟨(R Z1331 u10 10),Z5083,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6245,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u57 Z2925 57),Z7029,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u71 Z752 71),(R Z4084 u36 36),(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1510,Z5345,Z1510,Z1510⟩,⟨Z2429,(R Z6608 u104 104),Z2429,Z2429⟩,⟨(R u121 Z3138 121),(R (R (R Z7268 u10 10) u74 74) u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z934,Z4464,Z934,Z934⟩,⟨Z1621,Z5644,Z1621,Z1621⟩,⟨Z2606,Z6776,Z2606,Z2606⟩,⟨Z3270,Z7408,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3539,Z7658,(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1176 85),Z4955,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 (R u71 Z1999 71) 101),(R (R Z6033 u10 10) u74 74),(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨Z2796,Z6935,Z2796,Z2796⟩⟩,⟨⟨Z642,Z3754,Z7850,Z642⟩,⟨(R u91 Z1382 91),Z5143,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2322 101),(R Z6317 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2948 57),(R (R Z7186 u10 10) u74 74),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z796,Z4160,Z796,Z796⟩,⟨Z1529,Z5401,Z1529,Z1529⟩,⟨Z2445,(R Z6628 u104 104),Z2445,Z2445⟩,⟨Z3179,(R (R Z7291 u10 10) u74 74),Z3179,Z3179⟩⟩,⟨⟨Z1005,Z4544,Z1005,Z1005⟩,⟨Z1648,Z5730,Z1648,Z1648⟩,⟨Z2647,Z6802,Z2647,Z2647⟩,⟨Z3296,Z7458,Z3296,Z3296⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3317,Z7485,(R u65 Z25 65)⟩,⟨(R u85 Z1077 85),Z4624,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R (R Z1788 u33 33) u36 36),(R (R Z5785 u36 36) u56 56),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2686,(R Z6859 u104 104),Z2686,Z2686⟩⟩,⟨⟨(R u72 (R u71 Z385 71) 72),Z3591,(R Z7771 u104 104),(R u72 (R u71 Z385 71) 72)⟩,⟨(R u72 Z1230 72),(R Z5012 u36 36),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u44 (R u34 Z2131 34) 44),(R (R Z6174 u10 10) u74 74),(R u44 (R u34 Z2131 34) 44),(R u44 (R u34 Z2131 34) 44)⟩,⟨Z2840,(R Z6974 u104 104),Z2840,Z2840⟩⟩,⟨⟨Z681,Z3833,Z681,Z681⟩,⟨(R u27 Z1404 27),Z5211,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2373,Z6382,Z2373,Z2373⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7212 u10 10) u74 74),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u72 Z821 72),(R Z4300 u56 56),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1552,(R Z5490 u56 56),Z1552,Z1552⟩,⟨(R u57 Z2490 57),Z6722,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3203,Z7339,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3373,Z7534,(R (R Z87 u74 74) u98 98)⟩,⟨Z1114,Z4700,Z1114,Z1114⟩,⟨(R u37 Z1885 37),Z5854,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 Z2712 37),Z6881,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u27 Z522 27),Z3635,Z7793,(R u27 Z522 27)⟩,⟨Z1254,(R Z5051 u56 56),Z1254,Z1254⟩,⟨(R Z2221 u108 108),(R (R Z6217 u10 10) u74 74),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2896,(R Z7011 u104 104),Z2896,Z2896⟩⟩,⟨⟨(R Z718 u74 74),Z3879,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u85 Z1482 85),(R Z5294 u56 56),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2407,Z6528,Z2407,Z2407⟩,⟨Z3100,(R (R Z7244 u10 10) u74 74),Z3100,Z3100⟩⟩,⟨⟨Z906,(R Z4384 u36 36),Z906,Z906⟩,⟨(R u91 Z1590 91),(R Z5588 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2574,(R (R Z6759 u10 10) u74 74),Z2574,Z2574⟩,⟨Z3251,Z7385,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3472,Z7558,(R (R Z163 u8 8) u36 36)⟩,⟨Z1137,Z4922,Z1137,Z1137⟩,⟨(R (R Z1957 u98 98) u104 104),Z5969,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6917,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R Z586 u10 10),Z3694,(R Z7816 u104 104),(R Z586 u10 10)⟩,⟨Z1355,Z5091,Z1355,Z1355⟩,⟨(R u37 Z2285 37),(R Z6261 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2932 121),Z7033,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u71 Z764 71),Z4100,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1515,Z5360,Z1515,Z1515⟩,⟨Z2433,(R Z6613 u104 104),Z2433,Z2433⟩,⟨(R u121 Z3150 121),(R (R Z7278 u10 10) u74 74),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u27 Z945 27),Z4488,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1627,(R (R Z5668 u36 36) u56 56),Z1627,Z1627⟩,⟨Z2620,Z6787,Z2620,Z2620⟩,⟨Z3277,(R Z7426 u104 104),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3547,(R Z7665 u104 104),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 (R u71 Z1186 71) 85),(R Z4962 u56 56),(R u85 (R u71 Z1186 71) 85),(R u85 (R u71 Z1186 71) 85)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z6038,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2801,Z6941,Z2801,Z2801⟩⟩,⟨⟨Z648,Z3775,Z648,Z648⟩,⟨(R u91 Z1387 91),Z5173,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2341,Z6325,Z2341,Z2341⟩,⟨(R u57 Z2952 57),(R (R Z7191 u10 10) u74 74),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z802 u8 8),Z4180,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1534,(R Z5408 u56 56),Z1534,Z1534⟩,⟨Z2449,Z6665,Z2449,Z2449⟩,⟨Z3183,Z7298,Z3183,Z3183⟩⟩,⟨⟨Z1013,(R Z4560 u36 36),Z1013,Z1013⟩,⟨Z1654,Z5737,Z1654,Z1654⟩,⟨Z2662,Z6820,Z2662,Z2662⟩,⟨Z3300,(R Z7463 u104 104),Z3300,Z3300⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3305,Z7474,(R u1 Z4 1)⟩,⟨Z1028,(R Z4580 u36 36),Z1028,Z1028⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5754 u36 36),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2675,Z6830,Z2675,Z2675⟩⟩,⟨⟨(R Z298 u69 69),Z3566,Z7680,(R Z298 u69 69)⟩,⟨(R u71 Z1194 71),Z4984,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u57 Z2067 57),Z6066,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2806,Z6947,Z2806,Z2806⟩⟩,⟨⟨(R Z665 u69 69),Z3789,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1393 91),Z5180,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2351 u38 38),Z6357,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2973 121),(R (R Z7198 u10 10) u74 74),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z809,Z4228,Z809,Z809⟩,⟨Z1539,Z5417,Z1539,Z1539⟩,⟨(R u44 Z2454 44),Z6693,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3192,Z7308,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3337,(R Z7504 u104 104),(R u65 Z33 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4652,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1814,(R Z5819 u56 56),Z1814,Z1814⟩,⟨Z2691,Z6870,Z2691,Z2691⟩⟩,⟨⟨(R u72 Z396 72),Z3598,Z7782,(R u72 Z396 72)⟩,⟨(R u72 Z1237 72),Z5029,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R Z6186 u10 10) u74 74),(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨Z2854,Z6983,Z2854,Z2854⟩⟩,⟨⟨(R Z694 u10 10),Z3858,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u91 Z1425 91),Z5236,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2380,Z6400,Z2380,Z2380⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z7230 u10 10) u74 74) u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4324,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1560 27),Z5516,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2545,Z6728,Z2545,Z2545⟩,⟨Z3208,Z7364,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3437,(R Z7540 u104 104),(R u1 Z104 1)⟩,⟨(R u85 Z1125 85),Z4724,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1892 101),(R Z5870 u56 56),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z6903 u10 10) u74 74),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u91 Z550 91),Z3644,(R Z7804 u104 104),(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5070,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2229 44),(R (R Z6225 u10 10) u74 74),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R Z2909 u104 104),Z7022,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z724,Z3888,Z724,Z724⟩,⟨Z1501,Z5305,Z1501,Z1501⟩,⟨Z2416,Z6588,Z2416,Z2416⟩,⟨(R u57 Z3106 57),(R (R Z7259 u10 10) u74 74),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z924,Z4428,Z924,Z924⟩,⟨(R u91 Z1598 91),Z5601,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2588 u98 98),Z6764,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3260,Z7395,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3495,Z7563,(R u72 Z173 72)⟩,⟨Z1147,Z4937,Z1147,Z1147⟩,⟨(R u37 Z1969 37),Z5987,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2781,Z6926,Z2781,Z2781⟩⟩,⟨⟨(R Z616 u108 108),Z3743,Z7836,(R Z616 u108 108)⟩,⟨(R u27 Z1368 27),Z5119,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u101 Z2307 101),Z6277,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2937 121),(R (R Z7176 u10 10) u74 74),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z777,Z4124,Z777,Z777⟩,⟨Z1521,(R Z5375 u36 36),Z1521,Z1521⟩,⟨Z2438,(R Z6619 u104 104),Z2438,Z2438⟩,⟨Z3167,(R (R Z7283 u10 10) u74 74),Z3167,Z3167⟩⟩,⟨⟨(R u91 Z980 91),(R Z4516 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1640,Z5691,Z1640,Z1640⟩,⟨Z2630,Z6792,Z2630,Z2630⟩,⟨(R Z3289 u56 56),Z7435,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3309,Z7478,(R u1 Z10 1)⟩,⟨Z1033,Z4596,Z1033,Z1033⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R Z5760 u36 36),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38)⟩,⟨Z2679,Z6850,Z2679,Z2679⟩⟩,⟨⟨(R u72 (R u71 Z335 71) 72),Z3572,Z7701,(R u72 (R u71 Z335 71) 72)⟩,⟨Z1206,Z4994,Z1206,Z1206⟩,⟨(R u121 Z2106 121),Z6080,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2830 u56 56),Z6953,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R Z670 u69 69),Z3811,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1397 27),(R Z5189 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2359,(R Z6369 u104 104),Z2359,Z2359⟩,⟨(R u121 Z2977 121),(R (R Z7203 u10 10) u74 74),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z813,Z4256,Z813,Z813⟩,⟨Z1543,(R Z5450 u56 56),Z1543,Z1543⟩,⟨Z2471,Z6702,Z2471,Z2471⟩,⟨Z3196,Z7315,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3351,Z7510,(R u1 Z38 1)⟩,⟨Z1107,Z4668,Z1107,Z1107⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z5844,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨Z2696,Z6874,Z2696,Z2696⟩⟩,⟨⟨(R u1 Z424 1),Z3613,Z7786,(R u1 Z424 1)⟩,⟨Z1242,Z5037,Z1242,Z1242⟩,⟨(R u44 Z2175 44),(R (R (R Z6201 u10 10) u74 74) u104 104),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2858,Z7003,Z2858,Z2858⟩⟩,⟨⟨Z701,Z3864,Z701,Z701⟩,⟨(R u91 Z1429 91),Z5245,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2389,Z6469,Z2389,Z2389⟩,⟨(R u44 Z3069 44),(R (R Z7235 u10 10) u74 74),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4340,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u27 Z1570 27),Z5567,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2554,(R (R Z6749 u10 10) u74 74),Z2554,Z2554⟩,⟨Z3219,(R Z7371 u104 104),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3456,(R Z7545 u104 104),(R u65 Z117 65)⟩,⟨(R u85 Z1129 85),Z4905,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1898 101),Z5894,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R (R Z6909 u10 10) u74 74) u104 104),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z570,Z3661,(R Z7808 u104 104),Z570⟩,⟨Z1307,(R Z5078 u36 36),Z1307,Z1307⟩,⟨(R u44 Z2236 44),(R (R Z6232 u10 10) u74 74),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z2915 57),Z7026,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z747,Z4064,Z747,Z747⟩,⟨Z1505,Z5327,Z1505,Z1505⟩,⟨Z2424,(R Z6605 u104 104),Z2424,Z2424⟩,⟨(R u121 Z3132 121),(R (R Z7264 u10 10) u74 74),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z931,Z4448,Z931,Z931⟩,⟨Z1614,(R (R Z5613 u36 36) u56 56),Z1614,Z1614⟩,⟨(R Z2593 u98 98),Z6770,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3265,Z7405,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3515,Z7654,(R u72 Z186 72)⟩,⟨(R Z1170 u21 21),Z4945,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1996 101),Z6022,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2792,Z6930,Z2792,Z2792⟩⟩,⟨⟨Z622,Z3750,Z7844,Z622⟩,⟨(R u91 Z1379 91),Z5127,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2316 101),Z6301,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2944 121),(R (R Z7182 u10 10) u74 74),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z783,Z4148,Z783,Z783⟩,⟨Z1526,Z5397,Z1526,Z1526⟩,⟨(R u44 Z2442 44),(R Z6625 u104 104),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3174,(R (R Z7288 u10 10) u74 74),Z3174,Z3174⟩⟩,⟨⟨Z995,Z4532,Z995,Z995⟩,⟨Z1644,(R Z5708 u36 36),Z1644,Z1644⟩,⟨Z2644,(R Z6798 u104 104),Z2644,Z2644⟩,⟨Z3293,Z7455,Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3314,Z7482,(R u65 Z21 65)⟩,⟨Z1040,Z4612,Z1040,Z1040⟩,⟨Z1782,(R (R Z5779 u36 36) u56 56),Z1782,Z1782⟩,⟨Z2683,Z6855,Z2683,Z2683⟩⟩,⟨⟨(R u72 (R u71 Z381 71) 72),Z3578,Z7721,(R u72 (R u71 Z381 71) 72)⟩,⟨(R (R Z1225 u8 8) u56 56),Z4999,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u44 (R u34 Z2119 34) 44),Z6095,(R u44 (R u34 Z2119 34) 44),(R u44 (R u34 Z2119 34) 44)⟩,⟨Z2836,Z6957,Z2836,Z2836⟩⟩,⟨⟨Z675,Z3823,Z675,Z675⟩,⟨(R u27 Z1401 27),(R Z5198 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2369,Z6377,Z2369,Z2369⟩,⟨(R u121 Z2981 121),(R (R Z7209 u10 10) u74 74),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u72 Z818 72),Z4280,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨Z1547,Z5462,Z1547,Z1547⟩,⟨(R Z2485 u104 104),Z6716,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3200,(R Z7335 u104 104),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3357,Z7520,(R u34 (R u1 Z45 1) 34)⟩,⟨Z1111,Z4688,Z1111,Z1111⟩,⟨(R u37 Z1879 37),(R Z5849 u56 56),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 Z2703 37),Z6878,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z455 u74 74),Z3620,Z7790,(R Z455 u74 74)⟩,⟨(R u72 Z1246 72),Z5042,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R Z2217 u108 108),(R (R Z6209 u10 10) u74 74),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2890,Z7007,Z2890,Z2890⟩⟩,⟨⟨Z712,Z3874,Z712,Z712⟩,⟨Z1470,(R Z5264 u56 56),Z1470,Z1470⟩,⟨Z2403,Z6509,Z2403,Z2403⟩,⟨Z3093,(R (R (R Z7240 u10 10) u74 74) u104 104),Z3093,Z3093⟩⟩,⟨⟨Z898,Z4360,Z898,Z898⟩,⟨(R u91 Z1584 91),Z5572,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2563,(R (R Z6755 u10 10) u74 74),Z2563,Z2563⟩,⟨Z3239,(R Z7375 u104 104),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3469,Z7555,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1133,(R Z4917 u56 56),Z1133,Z1133⟩,⟨(R u101 Z1939 101),(R (R Z5961 u10 10) u74 74),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2762,(R (R Z6914 u10 10) u74 74),Z2762,Z2762⟩⟩,⟨⟨(R u44 Z583 44),Z3690,(R Z7812 u104 104),(R u44 Z583 44)⟩,⟨Z1344,(R Z5084 u56 56),Z1344,Z1344⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6247,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u57 Z2929 57),Z7030,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u71 Z758 71),Z4088,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1511,Z5347,Z1511,Z1511⟩,⟨Z2430,(R Z6609 u104 104),Z2430,Z2430⟩,⟨(R u121 Z3142 121),(R (R (R Z7269 u10 10) u74 74) u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z935,Z4468,Z935,Z935⟩,⟨Z1622,Z5656,Z1622,Z1622⟩,⟨Z2616,Z6782,Z2616,Z2616⟩,⟨Z3271,Z7409,Z3271,Z3271⟩⟩⟩,⟨⟨⟨Z247,Z3540,(R Z7661 u104 104),Z247⟩,⟨(R u85 (R u71 Z1177 71) 85),(R Z4956 u36 36),(R u85 (R u71 Z1177 71) 85),(R u85 (R u71 Z1177 71) 85)⟩,⟨(R u101 (R u71 Z2000 71) 101),(R (R Z6034 u10 10) u74 74),(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨Z2797,Z6937,Z2797,Z2797⟩⟩,⟨⟨Z643,Z3756,Z7851,Z643⟩,⟨(R u91 Z1383 91),(R Z5144 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2325,(R Z6318 u104 104),Z2325,Z2325⟩,⟨(R u57 Z2949 57),(R (R Z7187 u10 10) u74 74),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z798 u8 8),Z4164,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1530,Z5402,Z1530,Z1530⟩,⟨(R u44 Z2446 44),Z6653,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3180,(R (R Z7292 u10 10) u74 74),Z3180,Z3180⟩⟩,⟨⟨Z1006,Z4548,Z1006,Z1006⟩,⟨Z1650,(R Z5734 u56 56),Z1650,Z1650⟩,⟨Z2649,Z6803,Z2649,Z2649⟩,⟨Z3297,Z7459,Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3321,Z7486,(R u65 Z26 65)⟩,⟨(R u85 Z1083 85),(R Z4636 u56 56),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R (R Z1789 u33 33) u36 36),Z5789,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨Z2687,(R Z6860 u104 104),Z2687,Z2687⟩⟩,⟨⟨(R u72 (R u71 Z387 71) 72),Z3593,(R Z7772 u104 104),(R u72 (R u71 Z387 71) 72)⟩,⟨Z1231,(R (R Z5017 u36 36) u56 56),Z1231,Z1231⟩,⟨(R u34 Z2134 34),(R (R Z6176 u10 10) u74 74),(R u34 Z2134 34),(R u34 Z2134 34)⟩,⟨Z2841,Z6976,Z2841,Z2841⟩⟩,⟨⟨Z685,Z3835,Z685,Z685⟩,⟨(R u91 Z1421 91),Z5221,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2376,Z6388,Z2376,Z2376⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7213 u10 10) u74 74),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z822,Z4304,Z822,Z822⟩,⟨Z1553,Z5492,Z1553,Z1553⟩,⟨(R u121 Z2516 121),(R Z6723 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3204,Z7347,Z3204,Z3204⟩⟩⟩,⟨⟨⟨Z88,Z3375,Z7535,Z88⟩,⟨Z1115,Z4704,Z1115,Z1115⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),(R Z5857 u56 56),(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨(R u37 Z2714 37),Z6882,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u27 Z524 27),Z3637,Z7794,(R u27 Z524 27)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5060,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2222,(R (R Z6221 u10 10) u74 74),Z2222,Z2222⟩,⟨Z2898,(R Z7012 u104 104),Z2898,Z2898⟩⟩,⟨⟨(R Z719 u74 74),Z3880,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u85 Z1487 85),Z5296,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2411,(R Z6570 u104 104),Z2411,Z2411⟩,⟨(R Z3101 u108 108),(R (R Z7245 u10 10) u74 74),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z907,Z4396,Z907,Z907⟩,⟨(R u91 Z1591 91),Z5591,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2578,(R (R Z6760 u10 10) u74 74),Z2578,Z2578⟩,⟨Z3252,Z7386,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3473,Z7559,(R (R Z164 u8 8) u36 36)⟩,⟨Z1138,Z4924,Z1138,Z1138⟩,⟨Z1958,Z5973,Z1958,Z1958⟩,⟨(R (R Z2777 u38 38) u56 56),Z6918,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R Z612 u74 74),Z3696,(R Z7817 u104 104),(R Z612 u74 74)⟩,⟨(R Z1356 u74 74),(R Z5092 u36 36),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u37 Z2290 37),(R Z6262 u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2933 121),Z7034,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u71 Z765 71),(R Z4108 u56 56),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1516,(R Z5363 u36 36),Z1516,Z1516⟩,⟨Z2434,(R Z6615 u104 104),Z2434,Z2434⟩,⟨Z3155,(R (R Z7279 u10 10) u74 74),Z3155,Z3155⟩⟩,⟨⟨(R u27 Z954 27),(R Z4500 u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1628,(R Z5669 u36 36),Z1628,Z1628⟩,⟨Z2621,Z6788,Z2621,Z2621⟩,⟨Z3280,Z7428,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3548,Z7673,(R Z272 u38 38)⟩,⟨(R u85 Z1187 85),Z4965,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6045,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2802,Z6942,Z2802,Z2802⟩⟩,⟨⟨Z650,Z3776,Z650,Z650⟩,⟨(R u91 Z1388 91),Z5176,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2342,Z6329,Z2342,Z2342⟩,⟨(R u57 Z2953 57),(R (R Z7193 u10 10) u74 74),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z803 u8 8),Z4184,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1535,Z5409,Z1535,Z1535⟩,⟨Z2450,Z6669,Z2450,Z2450⟩,⟨Z3184,(R Z7299 u104 104),Z3184,Z3184⟩⟩,⟨⟨Z1018,(R Z4564 u36 36),Z1018,Z1018⟩,⟨Z1655,Z5745,Z1655,Z1655⟩,⟨(R (R Z2668 u36 36) u56 56),(R Z6821 u104 104),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3301,(R Z7464 u104 104),Z3301,Z3301⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3306,Z7475,(R u1 Z5 1)⟩,⟨Z1029,(R Z4584 u36 36),Z1029,Z1029⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z5757 u36 36) u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2676,Z6833,Z2676,Z2676⟩⟩,⟨⟨(R u72 (R u71 Z331 71) 72),Z3568,Z7683,(R u72 (R u71 Z331 71) 72)⟩,⟨Z1201,Z4985,Z1201,Z1201⟩,⟨(R u121 Z2093 121),Z6068,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2824,Z6948,Z2824,Z2824⟩⟩,⟨⟨(R Z666 u69 69),Z3792,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1394,Z5184,Z1394,Z1394⟩,⟨(R Z2353 u38 38),Z6360,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z2974 121),(R (R Z7199 u10 10) u74 74),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z810,(R Z4240 u56 56),Z810,Z810⟩,⟨Z1540,Z5436,Z1540,Z1540⟩,⟨Z2455,Z6696,Z2455,Z2455⟩,⟨Z3193,Z7309,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3339,Z7506,(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4656,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1817,Z5820,Z1817,Z1817⟩,⟨Z2692,Z6871,Z2692,Z2692⟩⟩,⟨⟨(R (R u72 Z405 72) u104 104),Z3602,Z7783,(R (R u72 Z405 72) u104 104)⟩,⟨Z1238,Z5030,Z1238,Z1238⟩,⟨(R (R Z2168 u74 74) u98 98),(R (R Z6188 u10 10) u74 74),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨Z2855,Z6986,Z2855,Z2855⟩⟩,⟨⟨(R Z697 u10 10),Z3859,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u91 Z1426 91),Z5240,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2381,Z6449,Z2381,Z2381⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7232 u10 10) u74 74),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4328,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u27 Z1564 27),Z5525,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u34 Z2547 34),Z6729,(R u34 Z2547 34),(R u34 Z2547 34)⟩,⟨Z3209,Z7366,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R Z113 u7 7),Z3441,(R Z7541 u104 104),(R Z113 u7 7)⟩,⟨(R u85 Z1126 85),Z4728,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u101 Z1894 101),(R Z5871 u56 56),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u101 Z2738 101),(R (R Z6905 u10 10) u74 74),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u91 Z554 91),Z3645,(R Z7805 u104 104),(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5071,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2230 44),(R (R Z6227 u10 10) u74 74),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R Z2910 u104 104),Z7023,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z728,Z3890,Z728,Z728⟩,⟨Z1502,Z5310,Z1502,Z1502⟩,⟨Z2418,Z6592,Z2418,Z2418⟩,⟨(R u57 Z3112 57),(R (R Z7260 u10 10) u74 74),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z927,(R Z4432 u36 36),Z927,Z927⟩,⟨Z1606,(R Z5604 u56 56),Z1606,Z1606⟩,⟨(R Z2590 u98 98),Z6765,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3262,Z7399,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3508,Z7565,(R u72 Z180 72)⟩,⟨Z1148,Z4939,Z1148,Z1148⟩,⟨(R u37 Z1970 37),Z5988,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2784,Z6927,Z2784,Z2784⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z3745,Z7838,(R (R Z617 u74 74) u108 108)⟩,⟨(R u27 Z1369 27),Z5120,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u101 Z2310 101),Z6285,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2939 121),(R (R Z7177 u10 10) u74 74),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z778,Z4128,Z778,Z778⟩,⟨Z1522,(R (R Z5378 u36 36) u56 56),Z1522,Z1522⟩,⟨Z2439,(R Z6620 u104 104),Z2439,Z2439⟩,⟨Z3170,(R (R Z7284 u10 10) u74 74),Z3170,Z3170⟩⟩,⟨⟨Z985,Z4520,Z985,Z985⟩,⟨Z1641,Z5692,Z1641,Z1641⟩,⟨Z2632,Z6794,Z2632,Z2632⟩,⟨(R Z3290 u56 56),Z7438,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3310,Z7479,(R u1 Z15 1)⟩,⟨Z1036,Z4600,Z1036,Z1036⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R Z5761 u36 36),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,⟨Z2680,Z6851,Z2680,Z2680⟩⟩,⟨⟨(R u72 (R u71 Z336 71) 72),Z3574,Z7702,(R u72 (R u71 Z336 71) 72)⟩,⟨Z1212,Z4995,Z1212,Z1212⟩,⟨(R u121 Z2109 121),Z6088,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2831 u56 56),Z6954,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z671,Z3813,Z671,Z671⟩,⟨(R u27 Z1398 27),Z5190,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2365,(R Z6370 u104 104),Z2365,Z2365⟩,⟨(R u121 Z2978 121),(R (R Z7204 u10 10) u74 74),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z815,Z4264,Z815,Z815⟩,⟨Z1544,Z5453,Z1544,Z1544⟩,⟨Z2477,Z6708,Z2477,Z2477⟩,⟨Z3197,Z7318,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3352,Z7513,(R u34 (R u1 Z39 1) 34)⟩,⟨Z1108,Z4672,Z1108,Z1108⟩,⟨(R (R Z1867 u98 98) u104 104),Z5845,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2697,Z6875,Z2697,Z2697⟩⟩,⟨⟨(R u65 Z443 65),Z3615,Z7787,(R u65 Z443 65)⟩,⟨(R u72 Z1243 72),(R Z5038 u56 56),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨Z2181,(R (R (R Z6202 u10 10) u74 74) u104 104),Z2181,Z2181⟩,⟨Z2886,Z7004,Z2886,Z2886⟩⟩,⟨⟨Z705,Z3866,Z705,Z705⟩,⟨(R u91 Z1430 91),Z5247,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2392,Z6473,Z2392,Z2392⟩,⟨Z3074,(R (R Z7236 u10 10) u74 74),Z3074,Z3074⟩⟩,⟨⟨Z883,Z4344,Z883,Z883⟩,⟨(R u27 Z1571 27),(R Z5568 u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u34 Z2557 34),(R (R Z6750 u10 10) u74 74),(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3220,(R Z7372 u104 104),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3460,Z7552,(R u65 Z118 65)⟩,⟨(R u85 Z1130 85),Z4909,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z1899 101),Z5930,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z6911 u10 10) u74 74),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u44 Z572 44),Z3663,(R Z7809 u104 104),(R u44 Z572 44)⟩,⟨Z1329,Z5081,Z1329,Z1329⟩,⟨(R u44 Z2239 44),Z6233,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z2918 57),Z7027,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z749 u7 7),Z4076,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨Z1506,Z5333,Z1506,Z1506⟩,⟨Z2427,(R Z6606 u104 104),Z2427,Z2427⟩,⟨(R u121 Z3136 121),(R (R (R Z7266 u10 10) u74 74) u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z932,(R Z4456 u56 56),Z932,Z932⟩,⟨Z1617,Z5636,Z1617,Z1617⟩,⟨Z2594,(R Z6771 u104 104),Z2594,Z2594⟩,⟨Z3267,Z7406,Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z191,Z3536,Z7655,Z191⟩,⟨(R Z1173 u7 7),Z4947,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u101 (R u71 Z1997 71) 101),Z6026,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,⟨Z2794,Z6932,Z2794,Z2794⟩⟩,⟨⟨Z639,Z3752,Z7846,Z639⟩,⟨(R u91 Z1380 91),Z5140,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2317 101),Z6305,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2945 121),(R (R Z7183 u10 10) u74 74),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z787,(R Z4152 u36 36),Z787,Z787⟩,⟨Z1527,Z5398,Z1527,Z1527⟩,⟨Z2443,(R Z6626 u104 104),Z2443,Z2443⟩,⟨Z3175,(R (R Z7289 u10 10) u74 74),Z3175,Z3175⟩⟩,⟨⟨Z1001,Z4536,Z1001,Z1001⟩,⟨Z1646,(R Z5710 u36 36),Z1646,Z1646⟩,⟨Z2645,Z6800,Z2645,Z2645⟩,⟨Z3294,Z7456,Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3315,Z7483,(R u65 Z22 65)⟩,⟨Z1041,Z4616,Z1041,Z1041⟩,⟨(R (R Z1786 u33 33) u36 36),(R (R Z5783 u36 36) u56 56),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨Z2684,(R Z6857 u104 104),Z2684,Z2684⟩⟩,⟨⟨(R u72 (R u71 Z382 71) 72),Z3579,Z7730,(R u72 (R u71 Z382 71) 72)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5000,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u34 Z2122 34),(R (R Z6169 u10 10) u74 74),(R u34 Z2122 34),(R u34 Z2122 34)⟩,⟨Z2837,Z6958,Z2837,Z2837⟩⟩,⟨⟨Z679,Z3824,Z679,Z679⟩,⟨(R u27 Z1402 27),Z5201,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2370,Z6379,Z2370,Z2370⟩,⟨(R u121 Z2982 121),(R (R Z7210 u10 10) u74 74),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z819,Z4288,Z819,Z819⟩,⟨Z1550,Z5463,Z1550,Z1550⟩,⟨(R (R Z2486 u104 104) u108 108),Z6717,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3201,Z7337,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3359,(R Z7531 u104 104),(R u65 Z64 65)⟩,⟨Z1112,Z4692,Z1112,Z1112⟩,⟨(R u37 Z1880 37),Z5851,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 Z2706 37),Z6879,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z512,Z3632,Z7791,Z512⟩,⟨(R u72 Z1247 72),Z5048,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R Z2219 u108 108),(R (R Z6210 u10 10) u74 74),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2892,Z7008,Z2892,Z2892⟩⟩,⟨⟨Z713,Z3875,Z713,Z713⟩,⟨(R u85 Z1475 85),Z5292,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2404,Z6513,Z2404,Z2404⟩,⟨Z3096,(R (R Z7242 u10 10) u74 74),Z3096,Z3096⟩⟩,⟨⟨Z901,Z4368,Z901,Z901⟩,⟨(R u91 Z1585 91),Z5578,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2568,(R (R (R Z6756 u10 10) u74 74) u104 104),Z2568,Z2568⟩,⟨Z3245,(R Z7376 u104 104),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3470,Z7556,(R u65 Z129 65)⟩,⟨Z1134,Z4919,Z1134,Z1134⟩,⟨(R u101 Z1940 101),(R (R Z5963 u10 10) u74 74),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2771,(R (R Z6915 u10 10) u74 74),Z2771,Z2771⟩⟩,⟨⟨(R u44 Z584 44),Z3691,(R Z7814 u104 104),(R u44 Z584 44)⟩,⟨Z1351,Z5085,Z1351,Z1351⟩,⟨Z2276,Z6249,Z2276,Z2276⟩,⟨(R u121 Z2930 121),Z7031,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u71 Z759 71),Z4092,(R u71 Z759 71),(R u71 Z759 71)⟩,⟨Z1512,Z5349,Z1512,Z1512⟩,⟨Z2431,(R Z6610 u104 104),Z2431,Z2431⟩,⟨(R u121 Z3143 121),(R (R (R Z7270 u10 10) u74 74) u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z936,Z4472,Z936,Z936⟩,⟨Z1625,(R Z5659 u56 56),Z1625,Z1625⟩,⟨Z2618,Z6784,Z2618,Z2618⟩,⟨Z3274,Z7410,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3545,(R Z7663 u104 104),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 Z1178 85),Z4959,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R Z6035 u10 10) u74 74),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2799,(R Z6938 u104 104),Z2799,Z2799⟩⟩,⟨⟨Z644,Z3757,Z7852,Z644⟩,⟨(R u91 Z1384 91),Z5146,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2329,(R Z6319 u104 104),Z2329,Z2329⟩,⟨(R u57 Z2950 57),(R (R Z7188 u10 10) u74 74),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z799 u8 8),Z4168,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1532,(R Z5404 u56 56),Z1532,Z1532⟩,⟨(R u44 Z2447 44),Z6655,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3181,Z7293,Z3181,Z3181⟩⟩,⟨⟨Z1008,Z4552,Z1008,Z1008⟩,⟨Z1651,Z5735,Z1651,Z1651⟩,⟨Z2651,Z6804,Z2651,Z2651⟩,⟨Z3298,Z7460,Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3322,Z7488,(R u65 Z27 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4640,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1799,Z5793,Z1799,Z1799⟩,⟨Z2688,(R Z6861 u104 104),Z2688,Z2688⟩⟩,⟨⟨(R u72 Z390 72),Z3594,(R Z7773 u104 104),(R u72 Z390 72)⟩,⟨(R u72 Z1233 72),Z5021,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z6177 u10 10) u74 74),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2842,Z6977,Z2842,Z2842⟩⟩,⟨⟨Z686,Z3839,Z686,Z686⟩,⟨(R u91 Z1422 91),Z5228,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2377,Z6393,Z2377,Z2377⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7214 u10 10) u74 74),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u72 Z823 72),Z4308,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u27 Z1554 27),Z5493,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2529 121),Z6725,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3205,Z7349,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3376,Z7536,(R u1 Z90 1)⟩,⟨(R u85 Z1122 85),(R Z4712 u56 56),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z1889 101),(R Z5863 u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 Z2729 101),Z6883,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u27 Z531 27),Z3639,Z7795,(R u27 Z531 27)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5061,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2224 44),(R (R Z6222 u10 10) u74 74),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2900,(R Z7013 u104 104),Z2900,Z2900⟩⟩,⟨⟨(R Z720 u74 74),Z3881,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u85 Z1493 85),Z5297,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2412,(R Z6571 u104 104),Z2412,Z2412⟩,⟨(R Z3102 u108 108),(R (R Z7246 u10 10) u74 74),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z908,Z4412,Z908,Z908⟩,⟨(R u91 Z1592 91),(R Z5594 u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2580,(R (R Z6761 u10 10) u74 74),Z2580,Z2580⟩,⟨Z3257,Z7387,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3475,Z7560,(R (R Z166 u8 8) u36 36)⟩,⟨Z1139,Z4931,Z1139,Z1139⟩,⟨(R u37 Z1959 37),Z5974,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2778 u38 38),Z6921,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z3726,Z7833,(R (R Z613 u74 74) u108 108)⟩,⟨(R Z1357 u74 74),Z5101,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u37 Z2291 37),(R Z6264 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2934 121),Z7036,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u71 Z768 71),Z4112,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1518,Z5366,Z1518,Z1518⟩,⟨Z2435,(R Z6616 u104 104),Z2435,Z2435⟩,⟨Z3158,(R (R Z7280 u10 10) u74 74),Z3158,Z3158⟩⟩,⟨⟨(R u91 Z967 91),Z4504,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1629,Z5687,Z1629,Z1629⟩,⟨Z2623,Z6789,Z2623,Z2623⟩,⟨Z3283,Z7429,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u72 Z284 72),Z3550,Z7674,(R u72 Z284 72)⟩,⟨(R u85 (R u71 Z1188 71) 85),Z4967,(R u85 (R u71 Z1188 71) 85),(R u85 (R u71 Z1188 71) 85)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z6046,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨Z2803,Z6943,Z2803,Z2803⟩⟩,⟨⟨Z656,Z3780,Z656,Z656⟩,⟨(R u91 Z1389 91),Z5177,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2345,Z6333,Z2345,Z2345⟩,⟨(R u57 Z2954 57),(R (R (R Z7194 u10 10) u74 74) u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u72 Z805 72),Z4188,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨Z1536,(R Z5412 u56 56),Z1536,Z1536⟩,⟨Z2451,Z6672,Z2451,Z2451⟩,⟨Z3186,Z7301,Z3186,Z3186⟩⟩,⟨⟨Z1019,(R Z4568 u36 36),Z1019,Z1019⟩,⟨Z1656,(R Z5747 u56 56),Z1656,Z1656⟩,⟨(R (R Z2670 u36 36) u56 56),Z6823,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3302,(R Z7465 u104 104),Z3302,Z3302⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3307,Z7476,(R u1 Z8 1)⟩,⟨Z1030,(R Z4588 u36 36),Z1030,Z1030⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5758 u36 36),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2677,Z6835,Z2677,Z2677⟩⟩,⟨⟨(R u72 (R u71 Z332 71) 72),Z3569,Z7699,(R u72 (R u71 Z332 71) 72)⟩,⟨Z1202,Z4986,Z1202,Z1202⟩,⟨(R u121 Z2100 121),(R Z6070 u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z2827 u56 56),Z6950,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R Z668 u69 69),Z3799,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1395 27),Z5185,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2355 u38 38),Z6366,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z2975 121),(R (R Z7200 u10 10) u74 74),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u72 Z811 72),Z4244,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1541,(R Z5439 u56 56),Z1541,Z1541⟩,⟨Z2464,Z6698,Z2464,Z2464⟩,⟨Z3194,(R Z7312 u104 104),Z3194,Z3194⟩⟩⟩,⟨⟨⟨Z35,Z3341,Z7507,Z35⟩,⟨Z1095,(R Z4660 u56 56),Z1095,Z1095⟩,⟨Z1854,Z5829,Z1854,Z1854⟩,⟨Z2693,Z6872,Z2693,Z2693⟩⟩,⟨⟨Z406,Z3603,Z7784,Z406⟩,⟨(R u72 Z1239 72),(R Z5032 u56 56),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R Z6189 u10 10) u74 74),(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨Z2856,Z6990,Z2856,Z2856⟩⟩,⟨⟨Z699,Z3860,Z699,Z699⟩,⟨(R u91 Z1427 91),Z5241,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2382,(R Z6461 u104 104),Z2382,Z2382⟩,⟨Z3052,(R (R Z7233 u10 10) u74 74),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z866 65),(R Z4332 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1565 27),Z5529,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u34 Z2551 34),Z6730,(R u34 Z2551 34),(R u34 Z2551 34)⟩,⟨Z3210,Z7367,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3443,(R Z7543 u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u85 Z1127 85),Z4732,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z1895 101),Z5874,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 Z2740 101),(R (R Z6906 u10 10) u74 74),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u91 Z557 91),Z3647,(R Z7806 u104 104),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5075,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2233 44),(R (R Z6229 u10 10) u74 74),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R Z2911 u104 104),Z7024,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z731,Z3891,Z731,Z731⟩,⟨Z1503,Z5316,Z1503,Z1503⟩,⟨Z2420,Z6596,Z2420,Z2420⟩,⟨(R u57 Z3117 57),(R (R Z7262 u10 10) u74 74),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z929,Z4436,Z929,Z929⟩,⟨Z1608,Z5607,Z1608,Z1608⟩,⟨(R Z2591 u98 98),Z6767,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3263,Z7402,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3509,Z7640,(R u72 Z184 72)⟩,⟨Z1157,Z4940,Z1157,Z1157⟩,⟨(R u37 Z1972 37),(R Z5999 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2788,Z6928,Z2788,Z2788⟩⟩,⟨⟨Z618,Z3746,Z7840,Z618⟩,⟨(R u27 Z1377 27),Z5122,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2311 101),Z6289,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2940 121),(R (R Z7179 u10 10) u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z780,Z4140,Z780,Z780⟩,⟨Z1524,(R Z5380 u36 36),Z1524,Z1524⟩,⟨(R u44 Z2440 44),(R Z6622 u104 104),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3172,(R (R Z7285 u10 10) u74 74),Z3172,Z3172⟩⟩,⟨⟨Z989,Z4524,Z989,Z989⟩,⟨Z1642,Z5695,Z1642,Z1642⟩,⟨Z2641,Z6795,Z2641,Z2641⟩,⟨Z3291,Z7442,Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3311,Z7480,(R (R u1 Z18 1) u33 33)⟩,⟨Z1038,Z4604,Z1038,Z1038⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R Z5770 u36 36) u56 56),(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨Z2681,Z6853,Z2681,Z2681⟩⟩,⟨⟨(R u71 (R Z352 u69 69) 71),Z3575,Z7703,(R u71 (R Z352 u69 69) 71)⟩,⟨(R Z1222 u8 8),Z4996,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2112,Z6093,Z2112,Z2112⟩,⟨Z2833,Z6955,Z2833,Z2833⟩⟩,⟨⟨Z673,Z3814,Z673,Z673⟩,⟨(R u27 Z1399 27),Z5192,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2367,(R Z6371 u104 104),Z2367,Z2367⟩,⟨(R u121 Z2979 121),(R (R Z7206 u10 10) u74 74),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z816,Z4272,Z816,Z816⟩,⟨Z1545,Z5457,Z1545,Z1545⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z6714 u10 10) u74 74),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3198,Z7319,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3353,Z7516,(R u1 Z41 1)⟩,⟨Z1109,(R Z4680 u56 56),Z1109,Z1109⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5847 u56 56),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2699,Z6876,Z2699,Z2699⟩⟩,⟨⟨(R u65 Z447 65),Z3616,Z7788,(R u65 Z447 65)⟩,⟨(R u72 Z1244 72),Z5039,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2207,(R (R (R Z6203 u10 10) u74 74) u104 104),Z2207,Z2207⟩,⟨Z2887,Z7005,Z2887,Z2887⟩⟩,⟨⟨Z706,Z3868,Z706,Z706⟩,⟨Z1447,Z5252,Z1447,Z1447⟩,⟨Z2394,Z6486,Z2394,Z2394⟩,⟨Z3089,(R (R Z7237 u10 10) u74 74),Z3089,Z3089⟩⟩,⟨⟨Z894,Z4348,Z894,Z894⟩,⟨(R u27 Z1572 27),Z5570,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u34 Z2558 34),(R (R Z6752 u10 10) u74 74),(R u34 Z2558 34),(R u34 Z2558 34)⟩,⟨Z3233,(R Z7373 u104 104),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3463,Z7553,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u85 Z1131 85),Z4913,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1901 101),Z5954,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2753,(R (R Z6912 u10 10) u74 74),Z2753,Z2753⟩⟩,⟨⟨(R u44 Z574 44),Z3670,(R Z7810 u104 104),(R u44 Z574 44)⟩,⟨(R Z1330 u10 10),Z5082,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 Z2242 44),Z6237,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2923 57),Z7028,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z751,Z4080,Z751,Z751⟩,⟨Z1507,Z5337,Z1507,Z1507⟩,⟨Z2428,(R Z6607 u104 104),Z2428,Z2428⟩,⟨(R u121 Z3137 121),(R (R (R Z7267 u10 10) u74 74) u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z933,Z4460,Z933,Z933⟩,⟨Z1620,Z5637,Z1620,Z1620⟩,⟨Z2600,Z6773,Z2600,Z2600⟩,⟨Z3268,Z7407,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3538,Z7656,(R u37 (R u1 Z201 1) 37)⟩,⟨(R (R Z1174 u7 7) u21 21),Z4949,(R (R Z1174 u7 7) u21 21),(R (R Z1174 u7 7) u21 21)⟩,⟨(R u101 Z1998 101),Z6028,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2795,Z6934,Z2795,Z2795⟩⟩,⟨⟨Z640,Z3753,Z7848,Z640⟩,⟨(R u91 Z1381 91),Z5141,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2320 101),Z6316,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2947 57),(R (R Z7185 u10 10) u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z789,Z4156,Z789,Z789⟩,⟨Z1528,Z5400,Z1528,Z1528⟩,⟨Z2444,(R Z6627 u104 104),Z2444,Z2444⟩,⟨Z3178,(R (R Z7290 u10 10) u74 74),Z3178,Z3178⟩⟩,⟨⟨Z1002,(R Z4540 u56 56),Z1002,Z1002⟩,⟨Z1647,(R (R Z5713 u36 36) u56 56),Z1647,Z1647⟩,⟨Z2646,Z6801,Z2646,Z2646⟩,⟨Z3295,Z7457,Z3295,Z3295⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3316,Z7484,(R u65 Z23 65)⟩,⟨(R u85 Z1070 85),Z4620,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z1787 u33 33) u36 36),(R (R Z5784 u36 36) u56 56),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨Z2685,(R Z6858 u104 104),Z2685,Z2685⟩⟩,⟨⟨(R u72 (R u71 Z384 71) 72),Z3589,(R Z7770 u104 104),(R u72 (R u71 Z384 71) 72)⟩,⟨Z1229,Z5005,Z1229,Z1229⟩,⟨(R u44 (R u34 Z2128 34) 44),(R (R Z6173 u10 10) u74 74),(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,⟨Z2839,Z6973,Z2839,Z2839⟩⟩,⟨⟨Z680,Z3830,Z680,Z680⟩,⟨(R u27 Z1403 27),Z5205,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2371,Z6381,Z2371,Z2371⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7211 u10 10) u74 74),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u72 Z820 72),Z4292,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1551,(R Z5464 u36 36),Z1551,Z1551⟩,⟨(R (R Z2487 u104 104) u108 108),Z6720,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3202,Z7338,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3372,Z7533,(R u65 Z67 65)⟩,⟨Z1113,(R Z4696 u56 56),Z1113,Z1113⟩,⟨(R u37 Z1881 37),(R Z5853 u56 56),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u37 Z2708 37),Z6880,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u27 Z518 27),Z3633,Z7792,(R u27 Z518 27)⟩,⟨Z1249,Z5049,Z1249,Z1249⟩,⟨(R Z2220 u108 108),(R (R Z6213 u10 10) u74 74),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2894,(R Z7010 u104 104),Z2894,Z2894⟩⟩,⟨⟨Z717,Z3876,Z717,Z717⟩,⟨(R u85 Z1481 85),Z5293,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2406,Z6525,Z2406,Z2406⟩,⟨(R Z3099 u108 108),(R (R Z7243 u10 10) u74 74),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z904,Z4380,Z904,Z904⟩,⟨(R u91 Z1586 91),Z5579,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2571,(R (R Z6758 u10 10) u74 74),Z2571,Z2571⟩,⟨Z3246,Z7384,Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z141,Z3471,Z7557,Z141⟩,⟨Z1136,Z4921,Z1136,Z1136⟩,⟨(R u101 Z1941 101),(R (R Z5964 u10 10) u74 74),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z6916 u10 10) u74 74),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u44 Z585 44),Z3692,(R Z7815 u104 104),(R u44 Z585 44)⟩,⟨(R Z1354 u74 74),Z5086,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u37 Z2278 37),Z6251,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2931 121),Z7032,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u71 Z761 71),Z4096,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1513,Z5356,Z1513,Z1513⟩,⟨Z2432,(R Z6612 u104 104),Z2432,Z2432⟩,⟨(R u121 Z3144 121),(R (R (R Z7271 u10 10) u74 74) u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u27 Z941 27),(R Z4476 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1626,(R Z5665 u36 36),Z1626,Z1626⟩,⟨Z2619,(R Z6785 u104 104),Z2619,Z2619⟩,⟨Z3276,Z7425,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3546,(R Z7664 u104 104),(R (R Z270 u8 8) u38 38)⟩,⟨(R u71 Z1184 71),Z4961,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z6036 u10 10) u74 74),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2800,Z6940,Z2800,Z2800⟩⟩,⟨⟨Z647,Z3763,Z647,Z647⟩,⟨(R u91 Z1385 91),Z5170,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2336,(R Z6320 u104 104),Z2336,Z2336⟩,⟨(R u57 Z2951 57),(R (R Z7190 u10 10) u74 74),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z801 u8 8),(R Z4176 u56 56),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1533,Z5406,Z1533,Z1533⟩,⟨(R u44 Z2448 44),Z6660,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3182,Z7296,Z3182,Z3182⟩⟩,⟨⟨Z1011,(R Z4556 u36 36),Z1011,Z1011⟩,⟨Z1653,Z5736,Z1653,Z1653⟩,⟨Z2656,Z6805,Z2656,Z2656⟩,⟨Z3299,(R Z7462 u104 104),Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3326,Z7501,(R u65 Z31 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4644,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1812,(R Z5798 u56 56),Z1812,Z1812⟩,⟨Z2689,(R Z6862 u104 104),Z2689,Z2689⟩⟩,⟨⟨(R u72 Z391 72),Z3595,(R Z7774 u104 104),(R u72 Z391 72)⟩,⟨(R u72 Z1235 72),Z5022,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R Z6178 u10 10) u74 74),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨Z2850,Z6978,Z2850,Z2850⟩⟩,⟨⟨Z687,Z3841,Z687,Z687⟩,⟨(R u91 Z1423 91),Z5232,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2378,Z6394,Z2378,Z2378⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7227 u10 10) u74 74),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z826,Z4312,Z826,Z826⟩,⟨(R u27 Z1558 27),(R Z5505 u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2537,Z6726,Z2537,Z2537⟩,⟨Z3206,Z7351,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3378,Z7537,(R u1 Z91 1)⟩,⟨(R u85 Z1123 85),(R Z4716 u56 56),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 Z1890 101),Z5866,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 Z2732 101),(R (R Z6901 u10 10) u74 74),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u91 Z544 91),Z3641,Z7796,(R u91 Z544 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5066,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2226 44),(R (R Z6223 u10 10) u74 74),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2903,(R Z7014 u104 104),Z2903,Z2903⟩⟩,⟨⟨Z721,Z3882,Z721,Z721⟩,⟨Z1496,Z5300,Z1496,Z1496⟩,⟨Z2414,(R Z6572 u104 104),Z2414,Z2414⟩,⟨(R Z3103 u108 108),(R (R Z7247 u10 10) u74 74),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z918,Z4416,Z918,Z918⟩,⟨(R u91 Z1596 91),Z5595,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2582,(R (R Z6762 u10 10) u74 74),Z2582,Z2582⟩,⟨Z3258,Z7388,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3489,Z7561,(R (R Z167 u8 8) u36 36)⟩,⟨Z1140,Z4932,Z1140,Z1140⟩,⟨(R u37 Z1960 37),Z5975,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6923,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z3727,Z7834,(R (R Z614 u74 74) u108 108)⟩,⟨(R Z1358 u74 74),Z5113,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u37 Z2296 37),Z6269,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2935 121),(R (R Z7173 u10 10) u74 74),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u71 Z770 71),Z4116,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1519,Z5370,Z1519,Z1519⟩,⟨(R u44 Z2436 44),(R Z6617 u104 104),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3160,(R (R Z7281 u10 10) u74 74),Z3160,Z3160⟩⟩,⟨⟨(R u91 Z971 91),Z4508,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1631,Z5688,Z1631,Z1631⟩,⟨Z2626,Z6790,Z2626,Z2626⟩,⟨(R Z3286 u56 56),Z7430,(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩⟩,⟨⟨⟨(R u72 Z287 72),Z3563,Z7676,(R u72 Z287 72)⟩,⟨(R u85 (R u71 Z1190 71) 85),Z4979,(R u85 (R u71 Z1190 71) 85),(R u85 (R u71 Z1190 71) 85)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z6047,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2804,Z6944,Z2804,Z2804⟩⟩,⟨⟨Z657,Z3784,Z657,Z657⟩,⟨(R u91 Z1391 91),Z5178,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2348,Z6336,Z2348,Z2348⟩,⟨(R u57 Z2955 57),(R (R Z7196 u10 10) u74 74),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z806,Z4212,Z806,Z806⟩,⟨Z1537,(R Z5414 u56 56),Z1537,Z1537⟩,⟨(R u44 Z2452 44),Z6681,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3187,Z7303,Z3187,Z3187⟩⟩,⟨⟨Z1022,(R Z4572 u36 36),Z1022,Z1022⟩,⟨Z1657,(R Z5748 u56 56),Z1657,Z1657⟩,⟨(R (R Z2672 u36 36) u56 56),Z6824,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,⟨Z3303,(R Z7466 u104 104),Z3303,Z3303⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32904 ok32904)
