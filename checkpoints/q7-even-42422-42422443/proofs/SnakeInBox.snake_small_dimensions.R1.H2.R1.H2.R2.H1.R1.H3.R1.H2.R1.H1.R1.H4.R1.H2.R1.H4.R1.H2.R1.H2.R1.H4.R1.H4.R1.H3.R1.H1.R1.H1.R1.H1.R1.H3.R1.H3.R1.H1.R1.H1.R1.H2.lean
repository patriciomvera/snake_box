import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s17846 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 87970057289736) (lf 57349) (lf 57349)) (node (lf 103915460010125) (lf 9445777908613570691140) (lf 103915460010125) (lf 103915460010125)) (lf 9003074085041039229124) (lf 3408231)) (node (node (lf 9887652997285959254020) (lf 103363488743436) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 12953526425) (lf 13503584177088541573166) (lf 102266124582956)) (node (node (lf 1279055281669775386) (lf 107762474844186) (lf 1279055281669775386) (lf 1279055281669775386)) (lf 106115288670369) (lf 141304224719085) (lf 9150539907251877609496)) (node (node (lf 125906229469349) (lf 8781650068370359042084) (lf 125906229469349) (lf 125906229469349)) (lf 14430126230) (lf 3162383) (lf 1035937876733116456))) (node (node (node (lf 4630618117) (lf 1114120) (lf 4630618117) (lf 4630618117)) (node (lf 131403519221903) (lf 140753461313646) (lf 131403519221903) (lf 131403519221903)) (lf 130857454854310) (lf 3252619)) (node (node (lf 10537345171) (lf 6051252710184853962766) (lf 10537345171) (lf 10537345171)) (lf 33539064438813) (lf 70926084153425) (lf 102266661453876)) (node (node (lf 88521357615255) (lf 103364830920736) (lf 88521357615255) (lf 88521357615255)) (lf 125357748953220) (lf 1148555359906676926) (lf 6420241642551826022428)) (node (node (lf 15503532199) (lf 129754989428796) (lf 15503532199) (lf 15503532199)) (lf 69825498701911) (lf 3440943) (lf 864793390553235514))) (node (node (node (lf 2617368583) (lf 129751499767816) (lf 2617368583) (lf 2617368583)) (lf 106114751783081) (lf 136904835915977) (lf 94568469331996)) (node (node (lf 10671562903) (lf 130851414065166) (lf 10671562903) (lf 10671562903)) (lf 9298023808193998979228) (lf 16980582645) (lf 14362935382)) (node (node (lf 18144022470681) (lf 114359947362336) (lf 18144022470681) (lf 18144022470681)) (lf 1827025) (lf 70926889525313) (lf 8264979100320919928860)) (node (node (lf 97318121824393) (lf 1933420) (lf 97318121824393) (lf 97318121824393)) (lf 70925010214945) (lf 3547567) (lf 1117018065336205412))) (node (node (node (lf 92919001325701) (lf 87970325725196) (lf 92919001325701) (lf 92919001325701)) (lf 1564857) (lf 13429788193594314408036) (lf 116558836432926)) (node (node (lf 101715631349897) (lf 90170288537626) (lf 101715631349897) (lf 101715631349897)) (lf 17114325167) (lf 140754200363192) (lf 15033303136)) (node (node (lf 1008911880453079196) (lf 130852890460196) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 5704933395) (lf 1157563659344150720) (lf 1026906484464451612)) (node (node (lf 1417261) (lf 129754184122416) (lf 1417261) (lf 1417261)) (lf 59930162274341) (lf 3178833) (lf 1117019159479058534)))) (node (node (node (node (lf 1106053) (lf 8707583853505326350344) (lf 1106053) (lf 1106053)) (node (lf 1062952877965025444) (lf 129756331606096) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 9003074083391570215076) (lf 3195245)) (node (node (lf 94568470126724) (lf 8191291194421656813580) (lf 94568470126724) (lf 94568470126724)) (lf 16711622809) (lf 62129856946257) (lf 123156845821996)) (node (node (lf 12684861595) (lf 127553684439066) (lf 12684861595) (lf 12684861595)) (lf 7121298999747529801888) (lf 1153060609606910140) (lf 7895918118056491204636)) (node (node (lf 8412526040113757855906) (lf 107763951239216) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 5839167513) (lf 3326223) (lf 8486529186987256873000))) (node (node (node (lf 11074084997) (lf 140746616209416) (lf 11074084997) (lf 11074084997)) (lf 1071961176664227982) (lf 66527500755045) (lf 3449251)) (node (node (lf 12147957893) (lf 8560009904213916385294) (lf 12147957893) (lf 12147957893)) (lf 68723839311901) (lf 2056437) (lf 116560715481146)) (node (node (lf 88521357582479) (lf 122056528871456) (lf 88521357582479) (lf 88521357582479)) (lf 21878194182) (lf 70927023841377) (lf 8264916049926136627228)) (node (node (lf 15503581351) (lf 1605700) (lf 15503581351) (lf 15503581351)) (lf 69825364418591) (lf 3244337) (lf 9298194943326812946490))) (node (node (node (lf 10134560903) (lf 8707908112678497615880) (lf 10134560903) (lf 10134560903)) (lf 97318457409704) (lf 1049465172316979368) (lf 116558702215196)) (node (node (lf 14429708439) (lf 107761669537806) (lf 14429708439) (lf 14429708439)) (lf 4228341791) (lf 16980549861) (lf 1638512)) (node (node (lf 53328528777241) (lf 129753110380576) (lf 53328528777241) (lf 53328528777241)) (lf 1826959) (lf 70926084087873) (lf 9297996768450533867548)) (node (node (lf 97318121808009) (lf 129757271130206) (lf 97318121808009) (lf 97318121808009)) (lf 1153045214564843680) (lf 3293509) (lf 8265105231896812109908))) (node (node (node (lf 900803497552822404) (lf 8560009903114404757516) (lf 900803497552822404) (lf 900803497552822404)) (lf 1564823) (lf 16913375460) (lf 136350046027806)) (node (node (lf 50029859676187) (lf 103364428267546) (lf 50029859676187) (lf 50029859676187)) (lf 96718788228421268288176160) (lf 8523833435) (lf 126459138850916)) (node (node (lf 15235063971) (lf 103365099356196) (lf 15235063971) (lf 15235063971)) (lf 1744981) (lf 3318163) (lf 1035913683719208988)) (node (node (lf 33538393350157) (lf 129754989428796) (lf 33538393350157) (lf 33538393350157)) (lf 130307766132963) (lf 3293521) (lf 6051162634893771505672)))) (node (node (node (node (lf 1335431) (lf 90169080578056) (lf 1335431) (lf 1335431)) (node (lf 26941189316623) (lf 127558247841886) (lf 26941189316623) (lf 26941189316623)) (lf 7047274535) (lf 3162479)) (node (node (lf 1215997189164187654) (lf 129751768203276) (lf 1215997189164187654) (lf 1215997189164187654)) (lf 138001394393243) (lf 62129856913457) (lf 136350985551916)) (node (node (lf 12684861581) (lf 8707908122574102265882) (lf 12684861581) (lf 12684861581)) (lf 9445602264933327044768) (lf 70927023726687) (lf 6346436651858344083484)) (node (node (lf 8412526040113757855876) (lf 127555160834096) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 8120967253) (lf 3375389) (lf 9150620980841263448104))) (node (node (node (lf 13221601413) (lf 8191201120230085984264) (lf 13221601413) (lf 13221601413)) (lf 62125695688745) (lf 66527500754985) (lf 3391869)) (node (node (lf 954848893111255172) (lf 90169483231246) (lf 954848893111255172) (lf 954848893111255172)) (lf 103916399665325) (lf 2056403) (lf 138550948364346)) (node (node (lf 122608365592731) (lf 140748226822176) (lf 122608365592731) (lf 122608365592731)) (lf 128106595131529) (lf 70927023808577) (lf 9297933718055750565916)) (node (node (lf 26940786663433) (lf 130855037943876) (lf 26940786663433) (lf 26940786663433)) (lf 1843297) (lf 3424567) (lf 1144019866925006912))) (node (node (node (lf 747680011046158471) (lf 8559928838321111941132) (lf 747680011046158471) (lf 747680011046158471)) (lf 1482805) (lf 7449960547) (lf 10469900316)) (node (node (lf 31338296188937) (lf 127552879132686) (lf 31338296188937) (lf 31338296188937)) (lf 12953575611) (lf 16443547829) (lf 123159530176596)) (node (node (lf 88521357631641) (lf 9445804910420125663264) (lf 88521357631641) (lf 88521357631641)) (lf 22549364817) (lf 141304358772929) (lf 8412670146501176623132)) (node (node (lf 101716705222793) (lf 140753058660456) (lf 101716705222793) (lf 101716705222793)) (lf 15369789603) (lf 3227975) (lf 1008923971792142422))) (node (node (node (lf 900812294652502148) (lf 103363488743436) (lf 900812294652502148) (lf 900812294652502148)) (lf 8120705081) (lf 1957999) (lf 102265856147496)) (node (node (lf 86871888846994) (lf 122056126218266) (lf 86871888846994) (lf 86871888846994)) (lf 141300197744829) (lf 17114816699) (lf 136354877866086)) (node (node (lf 29140078338083) (lf 8560226089090658467876) (lf 29140078338083) (lf 29140078338083)) (lf 16443416773) (lf 3227913) (lf 1144000075715706908)) (node (node (lf 59926403915789) (lf 8707800059272789360708) (lf 59926403915789) (lf 59926403915789)) (lf 130307766132933) (lf 3244383) (lf 5903597689503081414664)))) (node (node (node (node (lf 872488965) (lf 96766150443016) (lf 872488965) (lf 872488965)) (node (lf 97318524477583) (lf 129757942218856) (lf 97318524477583) (lf 97318524477583)) (lf 131407277777063) (lf 3342703)) (node (node (lf 1234031379621265427) (lf 8781650055176219508748) (lf 1234031379621265427) (lf 1234031379621265427)) (lf 1548349) (lf 62129722695761) (lf 105564793733166)) (node (node (lf 52229017165839) (lf 8191093047033168429088) (lf 52229017165839) (lf 52229017165839)) (lf 178126521409540) (lf 1153061709118554334) (lf 8486258964412544385052)) (node (node (lf 6912598055) (lf 114361826410556) (lf 6912598055) (lf 6912598055)) (lf 8255168603) (lf 3375401) (lf 1026930677746794540))) (node (node (node (lf 1105927) (lf 114358336749576) (lf 1105927) (lf 1105927)) (lf 11216124835161333678124) (lf 66528037642281) (lf 3383707)) (node (node (lf 954862087519273092) (lf 114358739402766) (lf 954862087519273092) (lf 954862087519273092)) (lf 139101174472885) (lf 8121131093) (lf 12885819456)) (node (node (lf 8191210140627843104910) (lf 8707709967489032486944) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1044949476249731208) (lf 70926889590897) (lf 8412499009715336232988)) (node (node (lf 57727649128457) (lf 129756331606096) (lf 57727649128457) (lf 57727649128457)) (lf 53332689952801) (lf 3350935) (lf 117661166862422))) (node (node (node (lf 1188972293469052934) (lf 7674539165976971395084) (lf 1188972293469052934) (lf 1188972293469052934)) (lf 16443154597) (lf 68727060930661) (lf 92369580261406)) (node (node (lf 88520954929289) (lf 8781713106670514438158) (lf 88520954929289) (lf 88520954929289)) (lf 12819325103) (lf 140754200461544) (lf 123159664394326)) (node (node (lf 123708011454617) (lf 114360215797796) (lf 123708011454617) (lf 123708011454617)) (lf 184725470445649) (lf 141303956119745) (lf 1008892085954936860)) (node (node (lf 6789194545579406164104) (lf 8191237171017337569328) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 59930430971973) (lf 3162443) (lf 9150621013826612281444))) (node (node (node (lf 1155085) (lf 127552744914956) (lf 1155085) (lf 1155085)) (lf 12953526453) (lf 61030076833839) (lf 11275206696)) (node (node (lf 18143888236557) (lf 96767358402586) (lf 18143888236557) (lf 18143888236557)) (lf 106115557171377) (lf 14020102025499227619436) (lf 138555109113976)) (node (node (lf 99517413499043) (lf 130852890460196) (lf 99517413499043) (lf 99517413499043)) (lf 778327) (lf 3195149) (lf 9150539910550412492830)) (node (node (lf 130304007577765) (lf 130855037943876) (lf 130304007577765) (lf 130304007577765)) (lf 128108474179749) (lf 3514795) (lf 78074452492296))))) (node (node (node (node (node (lf 90119) (lf 6936696422425988169736) (lf 90119) (lf 90119)) (node (lf 130304812884133) (lf 8781713136357328388164) (lf 130304812884133) (lf 130304812884133)) (lf 9003074085041039229092) (lf 3228009)) (node (node (lf 94568470126724) (lf 8560136003903971360780) (lf 94568470126724) (lf 94568470126724)) (lf 16711688377) (lf 139654017630382) (lf 13423181868)) (node (node (lf 10805813403) (lf 8560172040397571784730) (lf 10805813403) (lf 10805813403)) (lf 141300197695665) (lf 141304224653501) (lf 8265105198911463276568)) (node (node (lf 125906229502117) (lf 8781695104366632828964) (lf 125906229502117) (lf 125906229502117)) (lf 14899929238) (lf 3211535) (lf 109962437984296))) (node (node (node (lf 4630814725) (lf 122054918258696) (lf 4630814725) (lf 4630814725)) (node (lf 1071953480082833550) (lf 8707908159957497610334) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 130857387704486) (lf 3375481)) (node (node (lf 12147957907) (lf 87970459942926) (lf 12147957907) (lf 12147957907)) (lf 68723570860077) (lf 62129454063665) (lf 105565196386356)) (node (node (lf 88521357615247) (lf 107762877497376) (lf 88521357615247) (lf 88521357615247)) (lf 1026937276696404100) (lf 2105473) (lf 6862963500321660567580)) (node (node (lf 11745419427) (lf 130854501072956) (lf 11745419427) (lf 11745419427)) (lf 53332690001951) (lf 3506479) (lf 8486457139288823463994))) (node (node (node (lf 122887) (lf 130851011411976) (lf 122887) (lf 122887)) (lf 106114751766697) (lf 136904835899593) (lf 95667980976156)) (node (node (lf 14429659287) (lf 140747018862606) (lf 14429659287) (lf 14429659287)) (lf 1564735) (lf 16712114405) (lf 15034024032)) (node (node (lf 35736342749213) (lf 8781587015776552484896) (lf 35736342749213) (lf 35736342749213)) (lf 1958097) (lf 70926621089889) (lf 8412553052910864777244)) (node (node (lf 128104984289447) (lf 1949806) (lf 128104984289447) (lf 128104984289447)) (lf 141302345375905) (lf 3178821) (lf 126457259884646))) (node (node (node (lf 110511187370117) (lf 7674566187574735667212) (lf 110511187370117) (lf 110511187370117)) (lf 1515687) (lf 13429734148749317144620) (lf 117658348077086)) (node (node (lf 828750302635278472) (lf 8707601877799440515098) (lf 828750302635278472) (lf 828750302635278472)) (lf 17114325151) (lf 8523849851) (lf 136354475212896)) (node (node (lf 1008911880453079192) (lf 140748495257636) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 14430150867) (lf 3162371) (lf 9150611967044938924060)) (node (node (lf 33538393350181) (lf 130853695766576) (lf 33538393350181) (lf 33538393350181)) (lf 64328208785445) (lf 3211601) (lf 1135043453861691504)))) (node (node (node (node (lf 1204357) (lf 90169080578056) (lf 1204357) (lf 1204357)) (node (lf 1062952877763625100) (lf 140751448047696) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 9003074085041038983332) (lf 3244397)) (node (node (lf 1171471) (lf 8781587004781436207116) (lf 1171471) (lf 1171471)) (lf 1414197357364871227) (lf 62129856946225) (lf 125355869110316)) (node (node (lf 10805813389) (lf 129752707727386) (lf 10805813389) (lf 10805813389)) (lf 9445602264933595545776) (lf 1139548161054703804) (lf 8264852999531353325596)) (node (node (lf 8412490009117514285188) (lf 114361021104176) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8120967255) (lf 3358995) (lf 1026913081534218280))) (node (node (node (lf 13221568645) (lf 7231916385199915925512) (lf 13221568645) (lf 13221568645)) (lf 1450033) (lf 57731273498665) (lf 3187075)) (node (node (lf 14295670937) (lf 8707583856803861233678) (lf 14295670937) (lf 14295670937)) (lf 68723570745373) (lf 2007267) (lf 123157785346106)) (node (node (lf 105014166282383) (lf 127554087092256) (lf 105014166282383) (lf 105014166282383)) (lf 21878325254) (lf 70927023841345) (lf 8412490002516081475612)) (node (node (lf 15503515783) (lf 122058944790596) (lf 15503515783) (lf 15503515783)) (lf 12913153249393756520478) (lf 3309873) (lf 9150593972437638709312))) (node (node (node (lf 11208302727) (lf 9445795890026731372552) (lf 11208302727) (lf 11208302727)) (lf 105564995961004) (lf 1117020816129196200) (lf 123155772080156)) (node (node (lf 14429642887) (lf 8560172033800502018062) (lf 14429642887) (lf 14429642887)) (lf 8523341883) (lf 16980549845) (lf 16644636792)) (node (node (lf 53330676293661) (lf 8560289137286418513952) (lf 53330676293661) (lf 53330676293661)) (lf 1958031) (lf 141304359002305) (lf 9371783744745506291740)) (node (node (lf 128104984289445) (lf 130856782774366) (lf 128104984289445) (lf 128104984289445)) (lf 140752589553824) (lf 3342661) (lf 9150548947436481200212))) (node (node (node (lf 900812293645844612) (lf 8781370831999322030092) (lf 900812293645844612) (lf 900812293645844612)) (lf 1368215) (lf 138554371768492) (lf 138549069316126)) (node (node (lf 85232590831888008332066826) (lf 107762474844186) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 96718788228421268019740704) (lf 8523833403) (lf 15301738596)) (node (node (lf 15235080355) (lf 8560136017098110894116) (lf 15235080355) (lf 15235080355)) (lf 5704933445) (lf 3383707) (lf 9150620974244193681436)) (node (node (lf 59927477755949) (lf 130854501072956) (lf 59927477755949) (lf 59927477755949)) (lf 128108474425541) (lf 3342673) (lf 76974940848136)))) (node (node (node (node (lf 1335443) (lf 8191093033839028895752) (lf 1335443) (lf 1335443)) (node (lf 61026184060943) (lf 129757271130206) (lf 61026184060943) (lf 61026184060943)) (lf 7449927779) (lf 3211631)) (node (node (lf 1215997190170861578) (lf 130851279847436) (lf 1215997190170861578) (lf 1215997190170861578)) (lf 104466222637210) (lf 70926084202545) (lf 138550008840236)) (node (node (lf 1302559) (lf 90170691190816) (lf 1302559) (lf 1302559)) (lf 9445602263833815416992) (lf 14093889002893577404478) (lf 6862945485923151052828)) (node (node (lf 1368103) (lf 129754184122416) (lf 1368103) (lf 1368103)) (lf 6510256153) (lf 3522845) (lf 9298194933431208296488))) (node (node (node (lf 1351813) (lf 107761266884616) (lf 1351813) (lf 1351813)) (lf 62125695672361) (lf 66528037642341) (lf 3416479)) (node (node (lf 954862087519273106) (lf 9445471634152094990350) (lf 954862087519273106) (lf 954862087519273106)) (lf 139100906021045) (lf 1859795) (lf 13423345728)) (node (node (lf 7010483411371519295630) (lf 96767761055776) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 128107132035209) (lf 70927023743073) (lf 9371720694350722990108)) (node (node (lf 26940786647049) (lf 1704016) (lf 26940786647049) (lf 26940786647049)) (lf 6510338129) (lf 3309881) (lf 9298276011418640646208))) (node (node (node (lf 1122313) (lf 9445372553860781031436) (lf 1122313) (lf 1122313)) (lf 12685090997) (lf 8255299691) (lf 136349911810076)) (node (node (lf 2214797321) (lf 129751902421006) (lf 2214797321) (lf 2214797321)) (lf 12953575599) (lf 16443416757) (lf 125358553464916)) (node (node (lf 106113677910169) (lf 96768029491236) (lf 106113677910169) (lf 106113677910169)) (lf 22549495889) (lf 141304224751841) (lf 9298113862040845713436)) (node (node (lf 128105521225897) (lf 130857722298476) (lf 128105521225897) (lf 128105521225897)) (lf 15504007331) (lf 3260743) (lf 9150593984532266614870))) (node (node (node (lf 106507) (lf 107761535320076) (lf 106507) (lf 106507)) (lf 3825541145) (lf 69826572574823) (lf 13423149096)) (node (node (lf 102265051635858) (lf 127553684439066) (lf 102265051635858) (lf 102265051635858)) (lf 106115691323553) (lf 139654890217658) (lf 16643981424)) (node (node (lf 55528357404707) (lf 122056797306916) (lf 55528357404707) (lf 55528357404707)) (lf 134154714497220) (lf 3293449) (lf 9298275991627431346204)) (node (node (lf 59927477723149) (lf 122058944790596) (lf 59927477723149) (lf 59927477723149)) (lf 130307766132901) (lf 3277151) (lf 6051171642093026263048)))) (node (node (node (node (lf 2483101701) (lf 103363220307976) (lf 2483101701) (lf 2483101701)) (node (lf 131403519221927) (lf 130857453863016) (lf 131403519221927) (lf 131403519221927)) (lf 130857454854370) (lf 3482023)) (node (node (lf 1237139) (lf 9445732841830971326476) (lf 1237139) (lf 1237139)) (lf 35738222026805) (lf 62129722695729) (lf 13423198254)) (node (node (lf 52228882915351) (lf 8560027928508030550048) (lf 52228882915351) (lf 52228882915351)) (lf 178127595151364) (lf 1153061709118554302) (lf 756690506821730332)) (node (node (lf 11342766243) (lf 1540156) (lf 11342766243) (lf 11342766243)) (lf 6376087579) (lf 3408169) (lf 109962706419756))) (node (node (node (lf 1006706695) (lf 8707800026287440527368) (lf 1006706695) (lf 1006706695)) (lf 11216124835161333661736) (lf 13282160193960349040680) (lf 3408255)) (node (node (lf 2080579607) (lf 1163278) (lf 2080579607) (lf 2080579607)) (lf 139101174472861) (lf 8389566565) (lf 136352327729216)) (node (node (lf 8191210140627843072142) (lf 8781496943784004911136) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 127556839309448) (lf 70926889590881) (lf 9297942725255005323292)) (node (node (lf 89464347826477860678582308) (lf 130855843250256) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 8657838161) (lf 3375425) (lf 1144031966519083094))) (node (node (node (lf 1188972293469052932) (lf 84671790792716) (lf 1188972293469052932) (lf 1188972293469052932)) (lf 1098981675520925860) (lf 62129722662957) (lf 94568603549726)) (node (node (lf 10805780617) (lf 87971265249306) (lf 10805780617) (lf 10805780617)) (lf 12819325087) (lf 1153058410180968632) (lf 139652339056726)) (node (node (lf 864779649745649816) (lf 1343524) (lf 864779649745649816) (lf 864779649745649816)) (lf 15101206729) (lf 1157564759124410592) (lf 9298167905236374257692)) (node (node (lf 8560118009301034123428) (lf 8560172052492199690288) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 59930430971941) (lf 3195211) (lf 9298194966416557129828))) (node (node (node (lf 1206980094170578948) (lf 129751768203276) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 12416622761) (lf 69826438291503) (lf 136350717116456)) (node (node (lf 33537319477275) (lf 103364428267546) (lf 33537319477275) (lf 33537319477275)) (lf 106115557105825) (lf 14020102025499227619388) (lf 139654620758136)) (node (node (lf 125906229436579) (lf 140748495257636) (lf 125906229436579) (lf 125906229436579)) (lf 712727) (lf 3244301) (lf 7822257249148155150376)) (node (node (lf 103915728511117) (lf 140750642741316) (lf 103915728511117) (lf 103915728511117)) (lf 134706081079461) (lf 3391845) (lf 8559928836122088685576))))) (node (node (node (node (node (lf 155655) (lf 87970057289736) (lf 155655) (lf 155655)) (node (lf 130303739076749) (lf 122059750096976) (lf 130303739076749) (lf 130303739076749)) (lf 8707908163813707907236) (lf 3309929)) (node (node (lf 10470137988) (lf 8781496932788888633356) (lf 10470137988) (lf 10470137988)) (lf 12416524441) (lf 62129856946281) (lf 116559775957036)) (node (node (lf 88521223397517) (lf 8781587012478017601562) (lf 88521223397517) (lf 88521223397517)) (lf 141300197695649) (lf 1153060609606975724) (lf 9150548914451132366872)) (node (node (lf 125906229436549) (lf 9445795905419894161444) (lf 125906229436549) (lf 125906229436549)) (lf 6510272597) (lf 3244303) (lf 1117002670025932840))) (node (node (node (lf 9463472261) (lf 127552476479496) (lf 9463472261) (lf 9463472261)) (lf 1071961176731410574) (lf 1908841) (lf 3408249)) (node (node (lf 12147990681) (lf 6936696425724523053070) (lf 12147990681) (lf 12147990681)) (lf 68723570860061) (lf 70926083956785) (lf 138550545711156)) (node (node (lf 105014166282395) (lf 114359947362336) (lf 105014166282395) (lf 105014166282395)) (lf 125358554259588) (lf 70927023841401) (lf 900814493943431196)) (node (node (lf 15503515811) (lf 140750105870396) (lf 15503515811) (lf 15503515811)) (lf 69825498701855) (lf 3178801) (lf 9150539925943575281722))) (node (node (node (lf 319495) (lf 140746616209416) (lf 319495) (lf 319495)) (lf 864788446912544936) (lf 136904835670185) (lf 105563585773596)) (node (node (lf 14429642899) (lf 96766553096206) (lf 14429642899) (lf 14429642899)) (lf 8523358271) (lf 16712114389) (lf 15302459492)) (node (node (lf 53328528793629) (lf 122056528871456) (lf 53328528793629) (lf 53328528793629)) (lf 1712271) (lf 70926621089857) (lf 837755300114546716)) (node (node (lf 128104447402121) (lf 2097280) (lf 128104447402121) (lf 128104447402121)) (lf 123709957996704) (lf 3195205) (lf 1117019164847833190))) (node (node (node (lf 110512261243017) (lf 87970325725196) (lf 110512261243017) (lf 110512261243017)) (lf 1515671) (lf 13429788193594314407980) (lf 123155906297886)) (node (node (lf 17044376608787) (lf 8781388854094412939290) (lf 17044376608787) (lf 17044376608787)) (lf 35738221944865) (lf 8389615707) (lf 138553498501216)) (node (node (lf 1008911880453062808) (lf 96768029491236) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 14430134419) (lf 3195139) (lf 9298185919634883772444)) (node (node (lf 26941055082509) (lf 107764756545596) (lf 26941055082509) (lf 26941055082509)) (lf 107598678076773038304280612) (lf 3244369) (lf 1144050653250650224)))) (node (node (node (node (lf 1335429) (lf 6493992579054663139336) (lf 1335429) (lf 1335429)) (node (lf 8707709976289488437388) (lf 8560289163674697580624) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1892455) (lf 3309933)) (node (node (lf 9961448981879698046982) (lf 122055186694156) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 11585104751533025091610) (lf 70926084202601) (lf 126455380754476)) (node (node (lf 12684894365) (lf 130852219371546) (lf 12684894365) (lf 12684894365)) (lf 9445602264933595545760) (lf 1153060609204256956) (lf 8412426952121298173980)) (node (node (lf 8412526037914533249156) (lf 1441840) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 6510272537) (lf 3162395) (lf 9150611973642008690728))) (node (node (node (lf 1155205) (lf 96766150443016) (lf 1155205) (lf 1155205)) (lf 26941189365801) (lf 66528037642343) (lf 3219847)) (node (node (lf 14295670941) (lf 90169483231246) (lf 14295670941) (lf 14295670941)) (lf 95509714830349899516968988) (lf 2007251) (lf 12483166266)) (node (node (lf 87421577519247) (lf 129753110380576) (lf 87421577519247) (lf 87421577519247)) (lf 128107132035269) (lf 70927023808625) (lf 774704905331245084)) (node (node (lf 8486285992611741450374) (lf 127556503011396) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12913288357932669026334) (lf 3326257) (lf 9371954901322555981888))) (node (node (node (lf 10134610055) (lf 78074720927756) (lf 10134610055) (lf 10134610055)) (lf 105564995961000) (lf 1117020815994978472) (lf 125354795368476)) (node (node (lf 7895918115861830975622) (lf 9445615749340171108366) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4228243487) (lf 16980549813) (lf 16913072252)) (node (node (lf 10625756967207516225564) (lf 8781695102167609573408) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 1712209) (lf 141304358969569) (lf 1026930676673052700)) (node (node (lf 101716168319113) (lf 129757942218856) (lf 101716168319113) (lf 101716168319113)) (lf 6913040483) (lf 3162439) (lf 9150593983432754987092))) (node (node (node (lf 7379454317793297612932) (lf 90169349013516) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 104465954029718) (lf 15906668716) (lf 139648580960286)) (node (node (lf 102815008792731) (lf 114359544709146) (lf 102815008792731) (lf 102815008792731)) (lf 96718788228420168508112928) (lf 17114833147) (lf 136354743648356)) (node (node (lf 124255955353763) (lf 107763145932836) (lf 124255955353763) (lf 124255955353763)) (lf 7852433477) (lf 3178761) (lf 1116978477548830748)) (node (node (lf 59926672416781) (lf 8707908141265799938108) (lf 59926672416781) (lf 59926672416781)) (lf 130307497681061) (lf 3162463) (lf 6493884492663606050824)))) (node (node (node (node (lf 89070240841860) (lf 8707601867903835865096) (lf 89070240841860) (lf 89070240841860)) (node (lf 61026049777679) (lf 130856782774366) (lf 61026049777679) (lf 61026049777679)) (lf 7449927719) (lf 3285391)) (node (node (lf 11745353871) (lf 140746884644876) (lf 11745353871) (lf 11745353871)) (lf 137451705696443) (lf 62129856716849) (lf 139649520484396)) (node (node (lf 18144022454287) (lf 7674584212968361459744) (lf 18144022454287) (lf 18144022454287)) (lf 1613893) (lf 14093889002893577273406) (lf 900812294920142876)) (node (node (lf 3154452519) (lf 130853695766576) (lf 3154452519) (lf 3154452519)) (lf 8120868889) (lf 3490079) (lf 9371981909726180720680))) (node (node (node (lf 1613957) (lf 8560172030501967134728) (lf 1613957) (lf 1613957)) (lf 11215908654132681343016) (lf 62129454227497) (lf 3539325)) (node (node (lf 954862087250788484) (lf 103363622961166) (lf 954862087250788484) (lf 954862087250788484)) (lf 106115557138605) (lf 137455329886418) (lf 123158187999296)) (node (node (lf 8191075032088930599054) (lf 103364830920736) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 127557309112516) (lf 70927023743041) (lf 6862972507520915324956)) (node (node (lf 57727649128485) (lf 122059750096976) (lf 57727649128485) (lf 57727649128485)) (lf 8657838175) (lf 3359035) (lf 9372062987713613070400))) (node (node (node (lf 1188963496369373188) (lf 5903651734897633214476) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 12416622757) (lf 1941613) (lf 138548935098396)) (node (node (lf 10805780631) (lf 130851414065166) (lf 10805780631) (lf 10805780631)) (lf 12953575583) (lf 8658034793) (lf 138552693194836)) (node (node (lf 106113677893785) (lf 103365099356196) (lf 106113677893785) (lf 106113677893785)) (lf 184725470445649) (lf 141304224751809) (lf 8265105201110486532124)) (node (node (lf 128104984289417) (lf 140753461313646) (lf 128104984289417) (lf 128104984289417)) (lf 1876069) (lf 3293511) (lf 9372063005305799114848))) (node (node (node (lf 122891) (lf 1146892) (lf 122891) (lf 122891)) (lf 8120639529) (lf 62129856897071) (lf 125355600674856)) (node (node (lf 102265185853586) (lf 130852219371546) (lf 102265185853586) (lf 102265185853586)) (lf 141300197744817) (lf 2072701) (lf 16912449648)) (node (node (lf 55528357437477) (lf 127554355527716) (lf 55528357437477) (lf 55528357437477)) (lf 1761367) (lf 3326217) (lf 9372080982320913285148)) (node (node (lf 103915728511141) (lf 127556503011396) (lf 103915728511141) (lf 103915728511141)) (lf 134705812644037) (lf 3318163) (lf 6493893499862860808200)))) (node (node (node (node (lf 4630585349) (lf 107761266884616) (lf 4630585349) (lf 4630585349)) (node (lf 105015240155279) (lf 140753058660456) (lf 105015240155279) (lf 105015240155279)) (lf 1071984270166999206) (lf 3391859)) (node (node (lf 1269907) (lf 9445777877827245113356) (lf 1269907) (lf 1269907)) (lf 68723839311931) (lf 70926084186193) (lf 11677859886)) (node (node (lf 52228882915343) (lf 8781388857392947822624) (lf 52228882915343) (lf 52228882915343)) (lf 125908377215173) (lf 1153061709118423230) (lf 9150341751067296202780)) (node (node (lf 11745435815) (lf 122058407919676) (lf 11745435815) (lf 11745435815)) (lf 1826911) (lf 3424553) (lf 1117002670294368300))) (node (node (node (lf 73735) (lf 122054918258696) (lf 73735) (lf 73735)) (lf 97318524526761) (lf 128108608659657) (lf 3441023)) (node (node (lf 5838675991) (lf 127552879132686) (lf 5838675991) (lf 5838675991)) (lf 7084401006900703232156) (lf 8389566549) (lf 138551351017536)) (node (node (lf 8191210140077751713934) (lf 7674728328156437577760) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1044949476249731208) (lf 70926889590849) (lf 900822190524940316)) (node (node (lf 97318121824421) (lf 1818718) (lf 97318121824421) (lf 97318121824421)) (lf 6510223393) (lf 3440961) (lf 1035953272043389028))) (node (node (node (lf 92919001325703) (lf 8559982881516640485388) (lf 92919001325703) (lf 92919001325703)) (lf 516153) (lf 68727060930605) (lf 95668115193886)) (node (node (lf 12416458905) (lf 8560009910810986151962) (lf 12416458905) (lf 12416458905)) (lf 17114325179) (lf 140754200461496) (lf 125359358771296)) (node (node (lf 1008894837821505688) (lf 127554355527716) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 15034097864) (lf 1157564759124213952) (lf 9371954881531346681884)) (node (node (lf 8560118005452542083208) (lf 122057602613296) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 57731139018789) (lf 3244363) (lf 9371981942711529554020))) (node (node (node (lf 1206988890263601156) (lf 130851279847436) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 12416622745) (lf 13503584177088541573222) (lf 138549740404776)) (node (node (lf 33537051025421) (lf 8560136011600552755226) (lf 33537051025421) (lf 33537051025421)) (lf 141300197728433) (lf 141304224768237) (lf 7896161310237346398232)) (node (node (lf 99517413531813) (lf 8560289139485441769508) (lf 99517413531813) (lf 99517413531813)) (lf 14899929298) (lf 3293453) (lf 9297996775047603634216)) (node (node (lf 130304812916909) (lf 9445732872617296904260) (lf 130304812916909) (lf 130304812916909)) (lf 130307497435301) (lf 3457381) (lf 9445372551661757775880))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 8560009900915381501960) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 130304812884109) (lf 127557308317776) (lf 130304812884109) (lf 130304812884109)) (lf 9003056068993060733092) (lf 3178861)) (node (node (lf 11543879812) (lf 114358605185036) (lf 11543879812) (lf 11543879812)) (lf 16711622825) (lf 70926084202605) (lf 117659287601196)) (node (node (lf 10537361549) (lf 122056126218266) (lf 10537361549) (lf 10537361549)) (lf 141300197630113) (lf 1153060609606975676) (lf 9150593950447406153752)) (node (node (lf 6641602578041397330052) (lf 103365904662576) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8120885333) (lf 3293455) (lf 9298167911833444024360))) (node (node (node (lf 1122437) (lf 130851011411976) (lf 1122437) (lf 1122437)) (lf 8781505959783715618958) (lf 62129454243941) (lf 3424633)) (node (node (lf 14295474329) (lf 87970459942926) (lf 14295474329) (lf 14295474329)) (lf 68723839311925) (lf 1666398940121808978) (lf 105565599039546)) (node (node (lf 122606352326811) (lf 1310752) (lf 122606352326811) (lf 122606352326811)) (lf 21878325334) (lf 70927023841393) (lf 7822194192156302082076)) (node (node (lf 11745419399) (lf 114362363281476) (lf 11745419399) (lf 11745419399)) (lf 69825364451359) (lf 3211569) (lf 8486529196882861523002))) (node (node (node (lf 9597689991) (lf 8560289124092278980616) (lf 9597689991) (lf 9597689991)) (lf 864788446912544936) (lf 1117020816129425576) (lf 13423050780)) (node (node (lf 10671546503) (lf 103363622961166) (lf 10671546503) (lf 10671546503)) (lf 4228341807) (lf 16712114357) (lf 15436677222)) (node (node (lf 53328528793625) (lf 127554087092256) (lf 53328528793625) (lf 53328528793625)) (lf 1958111) (lf 70926620958785) (lf 9150422815860589019164)) (node (node (lf 101716705222821) (lf 127558247841886) (lf 101716705222821) (lf 101716705222821)) (lf 140752589668512) (lf 3227973) (lf 136352864600176))) (node (node (node (lf 756688309476966532) (lf 8191075021639542636556) (lf 756688309476966532) (lf 756688309476966532)) (lf 1564839) (lf 13429788193594314358828) (lf 10604118046)) (node (node (lf 32437673631771) (lf 96767358402586) (lf 32437673631771) (lf 32437673631771)) (lf 96718788228421268288241696) (lf 8389615675) (lf 139653010145376)) (node (node (lf 11208532131) (lf 8191147092427720228900) (lf 11208532131) (lf 11208532131)) (lf 117661972979858) (lf 3252619) (lf 9371972895929856196636)) (node (node (lf 59926672416805) (lf 127555966140476) (lf 59926672416805) (lf 59926672416805)) (lf 107598678058756990325784612) (lf 3260753) (lf 1144052852273938544)))) (node (node (node (node (lf 1204359) (lf 6936714436824497684488) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 8781650092559614853200) (lf 1433647) (lf 1433647)) (lf 7449944167) (lf 3342701)) (node (node (lf 1215988393071165446) (lf 127552744914956) (lf 1215988393071165446) (lf 1215988393071165446)) (lf 1414197357364863002) (lf 62129856913489) (lf 11543642156)) (node (node (lf 103914654638221) (lf 8560289133987883630618) (lf 103914654638221) (lf 103914654638221)) (lf 9445602264933595480224) (lf 2089087) (lf 9371657643955939688476)) (node (node (lf 8412526040113556504708) (lf 122057602613296) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 8120885273) (lf 3195163) (lf 1035920280788975656))) (node (node (node (lf 11074117765) (lf 103363220307976) (lf 11074117765) (lf 11074117765)) (lf 62125695688749) (lf 62129454243881) (lf 3375485)) (node (node (lf 810733705035399300) (lf 7674584203072756809742) (lf 810733705035399300) (lf 810733705035399300)) (lf 106115557187765) (lf 2056419) (lf 136351925076026)) (node (node (lf 105014032031887) (lf 130852622024736) (lf 105014032031887) (lf 105014032031887)) (lf 114912455598217) (lf 70927023808609) (lf 9150359765465805717532)) (node (node (lf 1384489) (lf 129755526299716) (lf 1384489) (lf 1384489)) (lf 1144037465621446814) (lf 3359031) (lf 1116998268758130752))) (node (node (node (lf 11208351879) (lf 78074720927756) (lf 11208351879) (lf 11208351879)) (lf 105564995944616) (lf 7449976939) (lf 126454307012636)) (node (node (lf 1253401) (lf 122055320911886) (lf 1253401) (lf 1253401)) (lf 8523341871) (lf 16443547861) (lf 17047289982)) (node (node (lf 10625756967207516209176) (lf 8781713116566119088160) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 184725470445649) (lf 141304358969537) (lf 1135017067730141212)) (node (node (lf 128104447385737) (lf 130857453863016) (lf 128104447385737) (lf 128104447385737)) (lf 15504023779) (lf 3211591) (lf 8486511197877514797142))) (node (node (node (lf 900812294652502150) (lf 96766418878476) (lf 900812294652502150) (lf 900812294652502150)) (lf 4362543145) (lf 16913375404) (lf 94569274638376)) (node (node (lf 837756402579759250) (lf 1261594) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115691421873) (lf 16980598971) (lf 15435956326)) (node (node (lf 1351717) (lf 114360215797796) (lf 1351717) (lf 1351717)) (lf 14295916741) (lf 3211529) (lf 1134992876326748188)) (node (node (lf 33538124849165) (lf 8191291225207982391364) (lf 33538124849165) (lf 33538124849165)) (lf 125909316706469) (lf 3211615) (lf 76974940848136)))) (node (node (node (node (lf 1089541) (lf 9445471630853560107016) (lf 1089541) (lf 1089541)) (node (lf 11142328850567662002214) (lf 140752387571806) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 13208364209916567371814) (lf 3309935)) (node (node (lf 95668115988614) (lf 8560289126291302236172) (lf 95668115988614) (lf 95668115988614)) (lf 137451705688218) (lf 70926084186217) (lf 102266258800686)) (node (node (lf 52229017165851) (lf 90170691190816) (lf 52229017165851) (lf 52229017165851)) (lf 178127595274309) (lf 141304358985919) (lf 8412471988117571960860)) (node (node (lf 6912548903) (lf 107764756545596) (lf 6912548903) (lf 6912548903)) (lf 8120967193) (lf 3326241) (lf 1116985074618597416))) (node (node (node (lf 13221798021) (lf 9445615746041636225032) (lf 13221798021) (lf 13221798021)) (lf 11216124826914795126824) (lf 66527500738601) (lf 3359103)) (node (node (lf 954862087519223940) (lf 107761669537806) (lf 954862087519223940) (lf 954862087519223940)) (lf 106115557138589) (lf 8389599349) (lf 125357211287616)) (node (node (lf 8191210140627843104918) (lf 8560136014899087638560) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 114362699776136) (lf 70927023611969) (lf 900815593455075356)) (node (node (lf 57727112224777) (lf 127557308317776) (lf 57727112224777) (lf 57727112224777)) (lf 6510338081) (lf 3309885) (lf 1035945575461994582))) (node (node (node (lf 1188972292462395396) (lf 84671790792716) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 12685058213) (lf 62129722712165) (lf 139648446742556)) (node (node (lf 10268893321) (lf 8707908115977032499214) (lf 10268893321) (lf 10268893321)) (lf 17114341567) (lf 13872528070710125199416) (lf 139652204838996)) (node (node (lf 123708011454621) (lf 107763145932836) (lf 123708011454621) (lf 123708011454621)) (lf 184725470445649) (lf 141304224555201) (lf 9371909845535072895004)) (node (node (lf 128105521160329) (lf 107763951239216) (lf 128105521160329) (lf 128105521160329)) (lf 59930162520133) (lf 3342663) (lf 1035953266137808996))) (node (node (node (lf 221195) (lf 122055186694156) (lf 221195) (lf 221195)) (lf 94300641436780481642561560) (lf 69826572574767) (lf 126455112319016)) (node (node (lf 1286173) (lf 7231916395095520575514) (lf 1286173) (lf 1286173)) (lf 141300197744801) (lf 70926889492541) (lf 17046683760)) (node (node (lf 99517145063587) (lf 129753378816036) (lf 99517145063587) (lf 99517145063587)) (lf 712787) (lf 3178765) (lf 7822176178857304195102)) (node (node (lf 97318390243469) (lf 129755526299716) (lf 97318390243469) (lf 97318390243469)) (lf 134705812644005) (lf 3342687) (lf 6936615357632695353352)))) (node (node (node (node (lf 2483134469) (lf 114358336749576) (lf 2483134469) (lf 2483134469)) (node (lf 131404458762415) (lf 130857722298476) (lf 131404458762415) (lf 131404458762415)) (lf 127558852821158) (lf 3473779)) (node (node (lf 1728659) (lf 84671925010446) (lf 1728659) (lf 1728659)) (lf 68723570860085) (lf 62129722499121) (lf 138550143057966)) (node (node (lf 86441664369572614550798358) (lf 9445471644047699640352) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 116561655931012) (lf 1153061708313116862) (lf 9297915703657241051164)) (node (node (lf 11342766215) (lf 127555966140476) (lf 11342766215) (lf 11342766215)) (lf 53332690034775) (lf 3359023) (lf 963880283097710638))) (node (node (node (lf 1543626759) (lf 127552476479496) (lf 1543626759) (lf 1543626759)) (lf 106114751783085) (lf 128108608659625) (lf 92369446043676)) (node (node (lf 2080563219) (lf 129751902421006) (lf 2080563219) (lf 2080563219)) (lf 9298023808194401632412) (lf 7852564565) (lf 139650862661696)) (node (node (lf 1318945) (lf 107762877497376) (lf 1318945) (lf 1318945)) (lf 181426532859914) (lf 70926889525345) (lf 7822257242551085383708)) (node (node (lf 92919941079177) (lf 1900648) (lf 92919941079177) (lf 92919941079177)) (lf 8657838113) (lf 3522881) (lf 125357748256868))) (node (node (node (lf 110511187370119) (lf 8781343810401557757964) (lf 110511187370119) (lf 110511187370119)) (lf 1396149973103722518) (lf 68726792429613) (lf 13423067166)) (node (node (lf 12416393353) (lf 8781370839695903424538) (lf 12416393353) (lf 12416393353)) (lf 12819226783) (lf 136905574121656) (lf 126458870415456)) (node (node (lf 8265006124671624773784) (lf 129753378816036) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 6107603027) (lf 1157564758855778496) (lf 8486529180390187106332)) (node (node (lf 8560118009301034123400) (lf 127555160834096) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 64328745918533) (lf 3342667) (lf 1117018059967430756))) (node (node (node (lf 1206988891270258698) (lf 96766418878476) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 16711622837) (lf 13503521126143666995246) (lf 95669054717996)) (node (node (lf 33537319477261) (lf 7674728324857902694426) (lf 33537319477261) (lf 33537319477261)) (lf 141300197728417) (lf 139105067180221) (lf 8265096191712208519192)) (node (node (lf 125905692598437) (lf 8707863092075386617892) (lf 125905692598437) (lf 125905692598437)) (lf 122060220809366) (lf 3326221) (lf 1026930677478359080)) (node (node (lf 130304007577741) (lf 8707908145663846449220) (lf 130304007577741) (lf 130304007577741)) (lf 134705543946405) (lf 3359079) (lf 84671522357256))))))
set_option maxRecDepth 524288 in
private def p17846 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe02577c1d504992bb60b3801495d70dbc25a462d820618b2574c3ef07fe12d2573c40f06552b8623f85d58c2e1752538c02914e12a4e01d805494e307240334a6985e62b8251cc01900f528a601083188dfb0de430d46398076023a319cae100cd03760f68a9e81ab035406e4631807629022dfc5bf09f518b604e80b08c5701f40008a408c5313c416e82948b8304742e08005011d188600980ae8c3f113c10984808c3b07040e8826c8c37010c1944611807615dc5158a408c07006451c45fd80e629a22e0c07714e10e5e1cb86fc8b7310a451440eb80ee03aa049c0750125023603a808c811f01d4047407b80e601ea03fc07300fd020603980808b2717042c9425f8c52097a2c4c5b90b11162e316858a800f18b400345fb8c3617f22fac6330c3917b631986308bbb18cc2fd40998c7202622cfc6390b3d09de2fa82768b6f17d42db45db8c42180a2e8c6210ba1159631585648ac718ac2b145d98c5618422d9c62b0bd9129e30f84a6867f177419f458b8bb60cfa2b2c5d9067d09de2d982768133162c04c40078aca001a2b1c563000d04160828084946301d4518461580560c82167c2cf15250dfe1b2837e8be718542f94ae58b8a15ba026c0db157a07440e08a97009a056a0d6c21903592b8e10c826c8c2f17d430b404d952e0bcc120826d009a025a56cc0db15b12b861808adc817b00cc0c54091808601d42b785830b9e015402b808f01220ca405e82cd032a28e252ac02103e20f8452a415d80ea15bc2c18055011e033c089815c95bb012456e4adf85e6087c1264ad780e62b5a56ec04b04d92b6656c80b095b7113c2404a39953a01541398a3895b3003c0334225844a06ea305c31b0c16118a56ac02115a92b5e00c8ad48aeb16e42ba4ad580f615fe2bf85b90bd60d4a569c1f112a901c60ea806f80de00240384ad1807a2a720c8c03d11b506260c8800d031109ee13d80ae825b04b41364acf804229520ebc1d704d9163e316858e959b004c05a4acb889a112c1e78422846b083c0d7823495930cdc2244881910224d649a80f911f52b1e0f68870958b15bc2bcc62d0af12b0e0f689a0958300dc1904abf911a03f44834abd808e009c03348db81a6015242dc0f714bd1afe35f80ff01f6216a35fc86501fa236a35ac6bf0d6a14bc35d4abb85ca08e22d6c5b90b592ae612a81868c3b18742534ab7805a041c04e80b6956b00440c545f98022061a2cac5f90b292a8601083d914a916a6069805880b70084550807c80b3016c00080588ae315c431085a88c0b03043024ab3806a0c922cbc5b90b2d0536172814c956300a407081cd00e12abe2778294955b0f6418d4aab81b601a206ec0dd04d92aa62dc857e8b63033c02a425f8b62097a553c03107f20c82552c3bb06b12a8e04e80f0954315fc2dc85eb06b12a7e00c807c8ad315a418d4a9d8032015a036c02b00d929660da8a5895372a6c03e430585ee0c141364a9b8f2e11924a2c3bd128916ae2fa85aa95332a6454d83b3142d2a6e5058a99876a0eec5024a97825204ac1364a25832e2892306c5f50c192a5601b832286ff03141bf45af85ba16ba158c2b104b60a4c0198179013a0052549c4e30a4e11dc2894a9180aa16062c0862b0ad904f6132826102792a3e01d8a8d80fa15e4316856f00a9177e2ef833e951700841a88a8986322a1e2e285e2950b0084541c07d15030d4453fc57f0b7217aa53ec2db052529ee16b830a94f318842b84a778952137253ac5830c1318b4304428985121302539c26504c204ca31bc6390c6d29c61cd811d01d529be2c185c58c5a1712534c02114d201ea536c445050d29ae03e8a69863215fc2dc85ca84d709ac0994a678ba218842c245bf8b7e170431a45b58c7216d251cc1bb04be28e42cc43f787ee0632313c4ed0a3116f62de81398c52189a09ac13504d204e2532c4cd0a0d1f96484888f01f2251a26dc4c704fe136a3f1c3cf083d16be278851c8ad715ac2d7825e8b3b16f4314859c8f5f086c13645ff92a6264c0f8886e8a1b07cc4c342258bfe18e42cc42238446099c11241ad82ce06b2284c125024209b220ec50d09521422205c4cb0a1510160d283d308390c4e20284ab08150c3e1898261061d133e3d787e30a561f92200c4cf0801077e14281de94c7042c52f4a61814e297e01680848c0b0a040a980e286070c0c17a826c8ad3172421d85690c092976102802f010d182e30585c78c42171a270c031010d0a1e14384e08e0f12a425883728e0b07dc04347018342108237fc6ff0e021c141c287068e070a2426f46ff8dfa1c0c1c386fe8dfb0e2c1c886fc94b706a41e7841c8987130c26c4a59803e079403e85a7846e15e431685a694af0f6400e831a94ab01f42b3c57b0ace171c18d4a5387c20c6a528c3e100460c6a527c01b036e015a526c343068a08a2525c0431493084c520407d80e601f2523c023148b06cc521c03d00ad130626084dc948301d40484a3f8022003451ec1d500d5173631585cc9477122c2314a398c7216ba51bc2d3045128d61078248946707240354a3180860242517c1cf00d528b62bb8a2b8c5616023f0c0d904d91636315858c8f2f18342fa857c842f0684136419988ea066410b47918f2e1f8421a87908f2f109c21587969453109c3e34a2781860dfa0e9c1d3038609b2512c3cd082d) (ReplayFast.packedGroup 6 0x30661bc86d8960b2c1402a4ab581b601ba004c0091569305e2c3861709012d4600d8b5095c32b845fa441b879e106a60ac03b18270d4c5c2805698230d4c5c28a9c981f0d4c5c28ad0961700940434a43807a290c5858ae6952f011c0e881c1152e025a087c10f0105303612b8186981706fc0b381869813026c06b80b4980f072412743ed87f60fb425a4c0580560c8a5c0c01d0bc617842f285c50b9a29e45c0831a980712241aa4453889e114c2fd4c018c7a1452556cb8715592ffe1f98205840a11b211dc2e504752dd637e804316ea175a5fec01d06312fee1dd835097f30cc430a4bf780762edc0ba8a9c97eb00f41954bf383da01f25f8c3f308d52fbe281846a97db0be40e3824e8b1b03f42c64acd80662b340c74beb803a2d325f4c29501e52a06540807a97cf03e453b428185020c325f2c0c307012f8e134826101c52f8601d8b9d973a01525efc49506a52a3601d801915192f7632983910c952f6e1de835097b300cc05a8bd7802606325eac3b906a12f4e0d780588f8b07bc040479d89961412171c2e30a3d1e1601b83248f031f143c2842d0f011e6e01d8b0500ad1e663cd879908661e725e8c9cd03e6267a5e7c01d00a92a46010807c8b8300ec5488a408b1b163451585c08acf00842b34bcd8086294a343c4310d950e2e344868707161a425e5c03b011914ae271852b09f617b431d4bc987660d5a5c3ca8706a51da621887688c5f16d431747c5887210bc3e24a6b804229aa3e9c01b0f9b00ec02b47cb81fa01fa3e4c033015d1bfe11c85ab170d0e5e5158a30872b1bfc1ca8397071a0e243e643978f960e4c3e94395872a0e5c1c787c896fb00cc5be80b08eff1dfc5e487bf086e1f1a5e4c43508721f023bfc7830f0a10cc3bf4bc789460d4a5e2c44f0ac92f0e24f8354978307b42458464977f010c1954bbd818e03040344bbb804a2dba1d6c51107592ee61bc8b669637036c01382f305f60c045998add01362c6a5dbc019007618c40478a9d00aa0b3405d822d032a180a5dac0df04a602ba5d9c57d0b0e01f4000808e976300f41944a77804201ea2cec06900d6030430e45198a3e14641308a76834700540d1826c85d716741754797803e0f6c3cb452b89c6144a173c52b058a0b9a5d7c49f06a5294e1a98b8f1481166e2bd85790b8e294c2cd831a975b007c0f8807c9757123c1a94ba9807a2e9e573848f16b32e341a94705805e1c122cdc03d0ade173c02a8057065609cc5ac42db85b62a8a1f2c1bb0b360f922eec20f1461166e2ee859a95d70dc45754ba5820e2a8a5d1c03107f2072c19281f7031202b40444b9780322e5a5d0c3bd173f06445cecb8506a12c16582856c824f040c0938aa2964b0fcc5924b9b839607e41274b9987e211b25cbc07d172715e45c98b958bc60d425c9c03d0aee15ec2e68a7900aa0e341944b91860e093a5c7c5890bd52e2624c8b88867f2b9c227833e971717841a74b8980362d441a98b858aea17aa5c0cb8106552b5e5c58ad696b70ff45ad4b3580322e1459a8b88971b17442f24a7f94fe01ea5c4c03d0ade173c5c44b8b807a01ec2bb857b0b9a29e45c4c32b085e2b425c3c5e906a51e5e231879700f92e1600c8b8386a629fc03e4b818856290a0a1c1430471169651585a496ff28ac5bc4a6f94de0c6a5b9c4d116e52df604d826c96f706bc1244b798086023a19fc5d1067d2dde2e2831a96eb162408c4b738306096a5a1c33116852dc6109809296a703cc5a980f085b70b6c0794b6f83fe021a5b6c38506512dae1f08a3a96d309b406f8abc819303241c14a3b889e28ea0ebc1c503ad04be04e801502ce09b4097821d012d2d9e07c839b022e0eac2f785f10b1e1744075800506512d960238a70946700a40238a3286cb0d941c04b63813a03ca57fc191007a0de457f4b618ade15e451c4b5f82f60052096c12f02592d76079812f155d2d6e0fc818896b3065c1128a2495d30dbc5744b5781be2b72562cac50321046608c808e96ab010c08a80f9011e28b403d4b5385b62aba590c3fd16412d460db8a42969f09f40714b4d81a62a4a5a5c02107b2159e2b3807a969300940424b47840a00bc0444b4583ca01f2595c4c716552d0e1f88614966f2cdc5184b0780522c1a5a0c37916712cfe1bc8b3d881e1eda59dc11d0125134e05784d301612ce62078326966f160c59ac57900f92cce05780b109a6096a598c0db14e12c3601583fd03f207240c5801116192cbe1bc8328965b162c2f74b2b84fe137258fc01303152c5e0f281b3163e2b4205ccb1700a902ce05c800b01652ca654f8ac515392c9e30085dd07c9048e0918af2964b07e40e58b238066062c00980b0964307e42364b1f958a2a7a588cb11153d2c7608e808e82a328b45184129808e0544095812916371874033463383f218ca58cc03707fa0c92278c4ed0a410b7616e84f10a4117ee1f284a78bf6129a58bcae5063118ce01481c904922b7c127821b0c661f8607087e082e305c42b14b1587ba2c3a589c3dd06352c460108ad102ea0c6a587c31b081e170c2e6832a961b036c03345d38be6174a585c5cd0ad92c2601781f701052c1e0e78066960b28ac0474b03801e01a2580cae506352bfe2b685cd06512bf656e806695f700c40424af98076292257bc30702b52bd6183816295e7040c5514af18962)) (q (ReplayFast.packedGroup 6 0x2c024b3c03b0042294c318845b14dd24ce622848915b5239e226844b079e1022301c113041e2f2a10ac0bb059a085430145a787260d422cdc0210b35148601d856f0b062a7431881af14f502361a183c306ba0c1c04681e10496093c222855f0ac20b8427683410a4102361e18307004201f445d85770af600ec5158a79153a01540d780cf049a058c10781130119115e0d381a2882f095c6494105882e04144c94363893a2a92082c363020a115c2d3802117fa0d441a9845b0636170c2e585cd0aea32ea2d3c10508ae008403e857b14f229ac2d38393179d115e20b810508ae2e2c082841706c6115c52a83df0692259a300c4891939115e20b831508ae2c1c40c45f589122e1a2d3c105150a0d8a22bc1050b4e0d8c20b802108ae0ef41a88a8b0bc60da42bc807b01f2143463b88e68b4f04141b183d708ad15962448b8288af105c4994363882e262a058c0cd06fa12b41b180b11812043412d4417936604144e081ed0042127c5c143df87662a121ebc3bd15090e7e1ec8021090a15a21cccacf06bf0f841ec8970864f169c5f94045893212240108073159e01f45358a8507be0f5c22b85770aca17341af8399073e17d419483270c02011420b445380422ab2228c45108a52b3618d836907aa2b3213cc27904d92e2e0f88952821f0f54567402f805e043a082c10513652386227847e820b04144c689c1093e014c18a83370d91041664d887513820d2c4108349004a041447089dd11f2278c1d9807707362e2a470c025020a31c424f83151792178c2f085c514a2238403b839b178a270a470cb0711c131c61a4849f062a28542278cb1160e25ca100cb8d165d043e100810e83af075c3f0806e95b731c456d4cc797fa0d4a662c5e517912c1e014804701b62c1a661c363144e02ba660c0130f9132fe227858a8a3f0b5c28f4a2580aa015c06781af17b1089600e8aac81a328940cb80d104492e7e1de801d173d32f64108baf17fb178c2e28bfd0bca29e42f085cd17620e245e74cbb979e0e345d84cb9889e119265bc34910450c5e1ea8316996b02dc009818e99670c9c0228b2696c7041c5b14b27879a2c9c20b4c9b993626ca596c0771659328606f8ca0965b0e6c5968c969937270464d8926960f01a458383349937326c4c645b387722f541bc85e10b66325a64dc349093e326a658c02307c2079c3054c9b878a326a623c48f188d32b618a8cac995f1c043e14cad866a1b22655c111010502c601380d7013602c2543ca87162532a65288ca78b8e17945ed4ca5821203ca651c0c104d9328612a87c8957707ac55d40cd81ae026c0664c9f970e294264ec44f0c15326e3708ab9877225120e6c029039a2ae264ccbc50bc1325e08b839b0755325604e81070161324e04e81090f912f4e03b8bd299230b541844185830a2d7a58fc00b163d323e0e38255031124d603c86bf8d7e24d2374c6e90dd610b43764c8d84ae0434160c2fb0581322e4f580fd121932260fc83f308d932166428960825708740958096990f0bec18389a4990b07bc4d14c8381b62af2640c021170531fe0238027066a01aa63ec03d17012d7604e8b5d154531ee6318bd497a70e6c2b24acd84ae2b340c480cf17a528f6023802714792b960198189031e06bc00987c9016e033c1b4805915ca2ff263bc09d021231da63cc09d18ef00cc12b80b698eb011c555435787720d5a639c4d104b531661ee8c588ac7158c2b64c718bb21782637c0d7157931b624685110ded31ae0108c66857f189c15f4ad780322b5a3cbc1f10f2d2c560118b1491b7007446d461f8916187a61ac33314791f2e0f987ca8a1b07b42864bb5804e2ed2569c1f315a52c4e0118b12947f0ccc51f45af85aa16ba604c0271811302e0148c0a944b10ac5124553857230d2144c553051100c6018831e98d3095c0c44c6798c60d4a632c2fb049d28be0148a2e98c72a1c18d442388463186595844698bf0754199806f0492093c1ae8b6105a60a042ab846e98bb178c5ed4c5b891611fa62cc31b150e2eaa62bc1cf00dd18b601380db0c592d86199807103aa2d841ae4c0d80663032556c4991559315606a87c898a700c40444615865e18525e7c03d179d2dae0f38b6a85d7123c1758b12840f081c0434c5182222d22627c3b706f20eaa555c0271555299e0218a67149515a62078568989b00ac1988a3c9897010c5b64c49804e2b62623c40f0ddd2e2e2448bc51715057601d815c89b3028c00a44c5898a1362622c48906a52b061968ac096f7083c5bd4ac187f22b02621c03d165d310619683f1064130fe04e80f4867f01d4021833e987b0d8c1be4c3b89320d4a34dc2230d3516be0a9828081df0274077412182422bca15fc51f0b5e0b5c15f44fb89ce13ea440c6bf110130e613a84d6986f095c0c74c3584f230ce266825a986307c44ac4b6182b2093a28ac2e10a3d0d56271851485d72a1c1aa427f803200ec5b080568083131c13f403f807e010412f426f84de0bac0dd427f84fe137a617c27f098e096a53dc20f04990a0e141854f14f530b607b8aa294cf299c57345f78b1217da11bc23704de08e25a2c01f168930ae0838a5e83c7078c11d4c2995f2084c613c5a5046d30962cb814e984700bc10080869843006c0c84c13807a304a60fc4290cf5305e60b8a40983b010c5734c1b8772) (ReplayFast.packedGroup 6 0xbec0f08255049e06bc4db839f1375282e1cf895c940b06bc122498398fa0d4a460c4f718291e7612a849d195917e61a589ba88fb07c44b0446583c2282c1274255811a0d2c046834504a90c06179830104d9095612a849d090e26ea12ac25500421e742fc808d062a2c1c12a8465190226ea232c5f9039602342d3831507aa0d2412a844f1902266427b8465140a181c28885d908fa1034564479d98c2270a2fcc08d068a02341a582550f3a008463083e10bf11e765ec89608bf315944ac425583e60954282c1f112b513d60ea8c82892f2ff41b1446197fa311206cc3e107b2260a046c0d9011a2a844df418f83920024598408d83e6266c46081e1092e023422a82fb021a095c16082bd09de063c230824b043e141414b84cb18f111861ec81e104ae043416084f500420c6c2e4860d08c2172c2ba85c314560bec30188270066036c0e485f914e1063e08682fb1182078424b80d9011a00840c7831b0b86172c5158575180e180c412418f85f607840868257057a0b04277803308aa0f540c780130f3a02da460c1f3116a008406c8497117a0f6418d85c90c1a0784019808d08aa0bec086825705820af427a84ef08c223042d38bed049606f410f850504da035404d84d288c3113c242846094170bec569496b81ee2d2a301c03b15262a7406781af0c06056a414c03b1609125e04680d9092e203e56786b787c2203a24bc455062a0c4c0f881f30d6e25ac4d283d9092e1baa35bc82905f607c40f08455062a0c4c36286b71416093c53686ed0a8a258a505c455062a0c4c375482983e2203e1ec895c8f5f326462247a187aa318c1b145b7893a0d4c2f085e5145629e45db452184ae32ea20cc013001a02da156c56f0b062eda070c49d1051036645d80d903c207c40708b61055a2b4c17d824b049e083c0d7880b00762a741fbc3970ad90ab60f982558396169c4cd40e181b207c445d80e1146a07cc0f881e103aa31944b440e1839603640f9808d01c2169c4d240e181b207cc0f080e1117509462bc85c500f60c6407b836915b103860e585a704922664107849d1799036645d808d04a2282c06c8a5512f5036611580d91972038417d8a5510222a7c2bc852081c3109422a8021083a0fdc630841907c2085440740d994aa03641158471084a095440840d983aa0ccc1ae806f01b203840ac87af15dd094645d808d0042072c50582510b6e0ab44228a9f151e15dc06785cd154a1e822dbc425045611c46608255108909460e58a0b0b4e22ec046822b08aa0944156841d07ee266c20cc48708310fde212825510850ab60e58333147e00a45178ab100962b2c59583f709b909460e585a7084a08ac2388cc1055a072c2d38455083a094420cc4f70de9094666081cb0b4e11c4212822b04a20ab641782558b362a7a128c1cb0b4e115420e8adf004213dc664803b153e2a3c5678a6b0d9a15f42bd80cf07aa0da42db8a790f42289420c844104a209545be86f901ee15141564cc9904233060e58333156932ee6608c0c941722ec0468021141626cc24e8b82941700844738a0a99730ccc658c0db00e1327659788ce982b121c65c4a3592b207c440581f3004228d40d78c15093a321c4b84c5585b23152649c467103528d60f08a3512cd31c623388b4902f008403e8b830af62a1452a8a6b093a29e440b8393152531862438c9c9167092417d820a80b7016c4598bd987c22b3a10ac215153d1e865678a6b07aa0da46308bd880b712741dd805a8b4f0bec2d3408d98e20c1c04683c3155e22ec3d081e1049e092c032820f02ca03dc010815100f51e8655783c3060e00843d08065049a083c59b47a1860e00840b28af501ee044c0408b7f0aed157619a806e88cf07d463443998fc20592046c08d08ce0e640f8895903e20084556895c87330e640108aad14aa25d2233cc71011a0c1c0e48c07049a078423389b3041e0724010807d0aee2ab42b28a2b139e290456f821b00721f84538446791720c1c63881c9180e07d40f0808d0042324c300831b0b92172c2e3860d1552179404088bd0932119c1a788b511820ec415282a915be15743d04c93811a0f644684215807615dc2bd8a2b14f2023c520821500a931c60468c7119262aba638c08d18e232c465d83d900420c6c2e585750b8628ac1838aa103c2207c010803b00ae06bc123820f1481180e30182468f5f2b7c3d74cbb862a326c4db4cb1811a31c418a88b919370cec5574c93862a0cea638c08d00422ab44df4c0994aa22b25c3c333155d0236183808d03aa093c0f08aef041e008459b88ba95b7113c2448464959b113c2448462907307c4405408d9072023452a880a955f0f0c1ae4a8995120d4a314c5850ba21bf22aecaaf0c521572552c40d177d20e60e583071072078412748399176023441c83c306ba0ccc4104a8b8226058241cc30710722bbc1078a6f80422cda41cc83913170084473c07d0aee17345428c4b14d5169e0fa824e8993239c264844c811b02341838a6f117629544c58a550076008454f8a6b0af615e453c85e300aa169c4b74a7b83e222b2537c1cb011a0c1c45d8a6f03c207cc4b88999048e083c31880210b0616142e28a79159a0c62537c8bb007602340108a9f14d615ec2bc8a790bc601542d389b2931725644b8c03b03c200844b3820f048e06bc60a805708b6))) (q (q (ReplayFast.packedGroup 6 0x16407083630a0a0d7c2cd850506c60e2402c459b80420ccc2b2c99901fe02042bd85c714a225ba1c4c1d5004201f4567857707aa1734224840d0aca0d8c02c81d508aa0c541c44565977e22ba282c50500420d8c10fc22100f9086e10d821e8a0b0d8c0228acf00420f8447388a0899315dc542847d8b9a312a1b1c0e115a508862bc8c5c81c30d8c02c81c9044203821b1c3630442203a1b1c05906c6088422a8315066607541c4c35d00de0e24230cacf08c21b221b1c35f14aa25641eb822183c2141402c83630441117617e879c86c72d940e4825718de037c605826d043a0922110c1e100b2115418a8363084a14140e4896b04410e2614484c886c70d8c0f881e100b2011422a8021062a0e2422e81c9181a119c1e88a3f080222f463b8b5511e5117602c81f106c60c544ae81e108aa0ccc0ea824f05f20bf423e86c908ba1b3223ec4c109910e2648981c9181a28fc49543638a0a0d8c02c81c90042119c1ea831b0b8e17945ed89b2843f087c13643638042016428281c908ce0f5418d85c70bca078460680110026095c0148045124a0e241a9836301ee122449880af176a24bc23e80d7043e068a1c4c02100f6159c2bc845b0bc60d4a02dca3108ea2efa02cc82100b2016c1a2838888cb0114493438994ae172c2ba842508aa0c545a58aa101ee07840f983890aca2fac23288b48acb295c2e58575154207cc1c480451146248452b85cb0aea00ec54e81af154207845a580f7084a115418a822088cb08840d785a887132954022891317d6302202dc38900b5118622c86cc87130d1402c405b80b61184010807d14d615dc2e6804511462a3c046c3890c35016e4df8059011a0d140e5805b03e611942b383d5004201ec2bd8a7903e62fac638446583c2119227ac3d50636172c2ba88da88cb03dc0e588bb133609be010846704ae30341ea801306361f242e580cf0aea2a4a046ca5512b5016e1a2804512560d7c0f980450396078401088a31242119c12b8c0d07aa004c18d85670b9603dc2ba87c9019e2a4a02cc08d103e119452b85cb0aea023402d8455062a2d2c55080f703c207cc4cc826f01f230c411081af00b2033c20b88ec88cb023402d89b6811b016c0468021155a20920a3c07d0af2178c2bb8a2b151e18e40a38350811b016c04642218066095c2338c0d002605a420080b6811b2e7c02284531255016e02d881f011a0884230c021158a01f2110c05b0442072c618422180b630c40f9899903c2008401e8033181a095c233801307aa0c6c2b385cb01ee15d42d880ae821f295448a408d84de016e02d846109ea02341eb40e1821e119a046c565044220e40e5846501c202322b2c1f11016072c0f8880b104e1224046446583c207cc232824689eb1184022880088c3118401085650456109427a4497844224ba230c05b0b362e7c0e581f303c201142308921048e0bf424b893088c301141108461125d16de63d89ca8b372e7c1af447d85fa091a1afca55042b0114489405b88fa207c23e805b084a22e41af8a9f14aa08ac01082150b350d7e0f0835f186111f602d804508fa16dc54283bd100916de52a81e106be202a23ec02108fa16dc5478a6b07270e4c54245b783c2016c1af81f308fa29542db897105fa25522dbca55084a011401085b702820d8c4b141418bc617842f28579145629e451c863902822a4a2dbc5b7123d11f602d84250456008423e85f8893b0bf4125447d83c229ec1afc1cb0491016e02d881f041e22e41af839982a22a7a1afc8b9041e00840f98999186209bc5aa88ed0b82033c20b426f808a249202dc20f0042016c137835f08fa2cda1afc0e1179909be0228a550fe21fcc0e5826f093a1ff41cc83d684df29543f98021170602361378c6a80b71094115802100b617e4107808d03c207cc1af8a7a80b71094115802100b617e62b284f58b3601f223eca55101607840f9879d08cb0bf440d439983c207cc3ce82fd0fed0d7e3ce82fd1169023601089670c2201f202dc05b041e0232137c3d504dd02360e58967118607cc01087a118e1016e02d8839041e023202dc81700b509be0f98c9281b3143c35a85310a6e1b8a046c96714f50116046804501b22a5c64140d989ea0234022831501b228cc12ac3450669036613780d908ca13d4046834b06be26ea06cc08d08ca0954022834b09ea17e41838219008e04ac010834d06be036418d85cb0b8e2aa42f289cf0102126407b834f07620e62232c4f5011a0d2c0f8846508fa06bc50545f98042275430581f112c513d604684f5008917264598aee808b02341a5808d068a0112137c34501190116046826f0b920d242fc89cb008a3202305c60b143923865e985e08c17113c1ec84850c150d7e56780210aca0d7a2e4c08d068a09bc4d98489190109be13781e104aa023423e882713aa0c1c3ce85c90d670d144dd45c9844a273a1cfc307049509be137825503c207cc643824a84df0954046822b041e0e7c1a28021062a0ce413783d9090a0c6c2e48617082b103c470426f889e07cc0f8813f133e20944e889b705fe12244998c0f15c21acc20a82c504dd0e7e046834504aa07cc64381e1073e1e760e5824e873f07c44ac880b007a122423281af182109560468345011a0d2c3ce89bb04aa1e741cf802118c20f644db439f811a0d2c3ce81f31332) (ReplayFast.packedGroup 6 0x164010894906be2d54485807d16ea15dc5098a2b0262290461f820f05a20932090ca6b00b2008450484c900f902fe535802107262a3a046c00701c2019c02c884080cf00845478a9f0aee29ac2e6808c800f26fc0af80070532078401080bf18be019c1f9818f124e03fc03d82211365019e0f78021115a019c07f807b0af2178c5ed896e80cf07840f7891303aa019a05fc0bf0396078400388bb0042048407f807b049215dc107839682430784003815f017e048445d8821004201ec2bd8a790aee28ac5fb85668243072c1f98c8f01ee03f4493803307e6062c0b388ef0a122a8a05fc00703de256a003c99b03c2001c05f89bf03aa0ccc12782ef06bd02fe0af88bb104202fc01d81e1004213d423640d581f2242a05fc00703c2035405f8121126e07541998249049e0b4c1af412183c22d844cf40e9813a040c05740bf81aa02fc00389e7035e00840e58343118e321440d803b00ae15b451585cd177e28c423c802100e600ec13f80570f3603dc2b781130b162a8c07488fa817f035400381e10492083c01080bf068222d423683d50636170c51585cd0c621bf441840d5800e03540a281c1024204340f080db05f6056c12582df149905160f08c65024324ac01381e103aa30d412782ef05f22b7206ac00701aa048407b810d100e22a413f8567035e0f540ba846712350486003814501aa07840b9892b062a0bec125819d0386095c64681c7057a13fc16c8229052e048410d41c385f6092c0ce81dd050a094c05982c109960dcc259840708d905ce0f08c651255051600383f701ab057c06a80f70ace07841ea846c81ab057c0f080d5124e070c0e582fb0686092c114826905be0b64028815b057a02a4051846d07d205b400a4007800e22ec0a289bf00b200840b9899913d2091c0f0802104de04fc0108935194e027418d83d516a611aa123c0f704dd05ce0ea81e10042057c0b980f70ace01ec1ea857708d628ac15d85dd048d05ce4d9802102e609be110807a82e700840f0802701f223bc653809d06360c641ea836908d603cc15980b6828b22ec0038145133e05cc4db425181b615720b9c92b021a036c17d815b02ca044c1d8814986a22dfc2f0414583c207540a2892100cf009c01080db0492019c1078039148209442c1414583aa03560f08c65124d027e1f98466800f027c0038145136e078406a802100f615dc2bd8a2b14f20f8c41f40d581aa20920a2c8bd013f001c04f899903c2008445a814500f615dc2bd8a2b14f20f8c417414590360356010814101320d4204fc1e100b2008404f81cb08ba119c1ea83f30636171c2f280d50ace03dc137883b10960f041a840d58396119c1f980e0813f22ec4d9882103c200840a0809f06a20c6c04c807b04fe15e40ba8388813305140a48828800f02644cf809903c20164010800702de072c06a88a51272200c1568249013e15e4107831900f617041b480f7019e2c9206ac8c7105e072c01981e1017e0fcc0c58167004203540b980f700f6082e2bb857b145629e41f1417383c205bc01081730415035606a82f3049d05ce2e282ac817f01644d040078132001c490409f8b86172c515857507c5001e04c8999116a206c0f08021000e0c6c2e185cb0b8e28ac2ba85e50c621f3410781af048e2fec6434007804201cc4b4817302ea001c13f409983c2008404c816f04ae02fc04f88a9100e0ab42bc85c500f60c6c07b83d515c9027e12b81e100b2043464682fb057a09c41d684ef0ff62b941f6824f0496027c0de8c54875b043412b8021075a0f5418d85cb0aea20fc010826f035e1f321d6cae5107d09c60b781e10042212446b8ae507aa2ddc15640bf84ae05bc0f080590042072c0c483d507e60c6c2e185cb145615d405f8271176e2022138c1cb0b4d02fe0e580590b4e22aa04cc1e1004209c445e80990636170c2e58a2b0aea02fc1f188068133026449540bf85f60eb204cc2fb021a078404c80bf02ea09fc41f4099813225721fbc059139909c613888bb07ee008418d85cb0aea170c51581e100420f8c40243f783c20bec125820f0042043418d85cb0aea170c51586030b8e179440f835101260ec454543e380761f345bd8a40875b172c2ba81e100420eb41078247035e1f3441043ad8b8628ac318882084e3078445d83ad07ee05d41f1827f100a08ac08682fb0c8e194431f8645088a194c138854509ae16f417643f7922e043417d80be875b22ec0f083ad013305cc0ba8098875b245c17d824f049606bc408820f00420d8601d83f700ad057e02c89c081c3016445f40bf9022008403d85790bc615ec53c857714562a4c05f80cf0226057c1d8835112dd0266410802100e6001e01d80570ade1714003831906c2026205fc03b1796015c1078a04813300ec02b856f000e1e6c07080bf020202642c84389855a204208ec39b023a0eb2070c03b0f36015c072856280b303845508059137d0d8e0f9899a86bf009c0358b5700dd043e124824f05a60c0c140405980b20d0c1af405981c20164087802903aa0d7c199835d186a01bc0258acb051211821afc9b301c20f5c232421598960d42070c1f301c2266a105c31b06320f541b48b22821f01641af804706c607540708021004e30d408783d70ac9043e022810f01c2011422a802100f208541f08601092e082c124435f94aa)) (q (ReplayFast.packedGroup 6 0xd141a580771375021603b8085069626c203bc09b068a2eec0268349008e0f1407a8c4d09c2078411e8097019226cc03b8945139212241a785e30c122b3450883db12e501de0238c4d00ee063c4a34077808e31446268bbb1572037c03b839b0256063c00289ec8257122464c835681bf2bec0838047189a2eec06f818f1221037e24480de82532bec0138069014e00c207ac09b068a2eec0268349004e0214023834b01ea0acc09681ad04a626b207ac1071691026e026809a816303f407a404d8692009c023812b1906013430e81d1025202c204dc09b025e0d2443b412f813604bc1a48928825f0d241568047038e31341a2809b025e04dc5d585e30bc215e42e68ae7000201ec07c8906826f0d1404d8349136904be44b894b141a25f448783bd003e03e4540409b855a071c1a2809b026e063c42c8863022e04ba09bc047189a223a07ac01f0f89026e0e38345048e09fc0e382ad048e0d140238c4d073a009c023834b078a03d40e08701026e026c00a816d09660df4134413781ea0e74023834b0c3a0e0c10e8137012d03d61ce804706962af463780c301ea04de1ce83c5026e09a413384208387070c07ac0f5012d091e0238c4d12560e741a28047189a009c4db83b904aa07440e08271013600540b684b306fa091c0664271873a0e0c1384255873a0d1412a42ad838e011c013809d002a31341a5840506920d1415689c7081e24a41e289b515721b7a156c047189a0d2c013809d002a10141a48345012a2af406183c504e209a413fc18f128109a620783b704d109c649583c5183626da0e3c1c704e1094e0ea825284e3021443941c7868a071a0d6c425081e123c19a81ac825b27bc4f8844f04fd02560e081d1004e011c04e812d012e025410e8015154605b408484af0529071e0428047038e025c1a48271084a31fc0e881c1025a0ab2159c047038e0d2404b80270b3a04dc19a81d518dd09fe49e88ff076e09fa156c9231356269c475829787722ee2134c3790f9d071e01380470432087413481d50c3a0cd40e34271869202144d689231356269c0ea83bd04ab0de455e80c3078a1b62097c39b025d06b6657806a831f123c0758b40825f0de462785d3167103ae2e88cc481bf0ecc1bc87d08187030c1c14085810a0724159808514660ccc0978047166207240c7834b069203ac06f84670e0a2214445886b113206b442f412f810a28cc18a8255010a1c140428a330666011c59881c9031e0d2407580df08ce04bc4cc8863111221641db8004825f063c14b8047010a2cc443d844f091204bc43b885710e206b61de800481bf02145b280df01ae07245198047087a094c0d6826c825f219c42a88e1179103ae04280a196ca037c06b8027008e04ba042c34b01d609c4050808512c107ee0fd8caa810b0214075827101420a5c1a5834913a629442e385e505761aca042c0eb03aa2af406f8c6f010a09c60858b4881430ab413880a1068a2562159c315068a31fa156c271057a0c54050834d18fe06bc1a4848912ea245c4b983d9081e0ab2050c2b3068a26ca042c027008e0d24042810701420b040e1809684e30d14138423d8432087411e826884e30a5c4af829713720af414b834904e10af607581d5157a037c6378027008e0d2404280a1020e0b0415e8096858308740d142bd83aa31bc0e1c253026d03ae1a5818f10fa0d140758c83008e2aac18a81c2855b10ec1ab85db0bc903ae0c78887031e21b40c780eb06920ab2075c297031e2242002c379022e325c1cd80fb0bde17c42c785d1000a03aa15dc92f139e272c24c835684e3008c49689cd04e22722159c5f514a10ab62448a510b8e1794430835710ed0a5e5dd818f10e909fe1bc8b2c84e30ee4175426f910603ec4344253808e087404b82d50499063e1a2825319060c540e1818e84d331bc5b44263891e12844a84253831e0c540e1825301eb31bc55e80df043a2b8a04ac09501e9094e0c783150386094c0f0824884a70c540c781c304a507f60fe849c84a70164131825307ae26e2131c059125a094e55e80df008e0d2418a8c7f18de0e0c0138097031e00841a58249049a07f416a830d026e027400a82630b962aa4129808084c70c6c18c83d506d211a41b3850109fa04b40b584b484a7027407b8b5d01e611a416e8443078a156a0e1c1d50669063e0238aab008e063c10e81c3004e01a406b861c838f035c034418f947a28cc18a80470696025c1a481c718fe06bc0e881c10e02063c1238253004e2ef41c186c104c60de44c04263891e1b22129c02118b20f742db4247938e0ef41bc812d16ce23ca0c7c92b004e063c5de8919123a0e0c59f41c7869628f40238349012e0c544db8c7f0e02009c5de838313762cfc4da41c3947a0c5463f418f80420f74497848f0ad105ce45380ff118d048612b812082b71e043e387c308621e0a090c033024105160e381bd04d904c64f480ff1291048618d831907aa0da465a408d87ba25da002c005165d019e1318130800f26fc0468007004201e4033802703aa048445d8007131626ca033c8211176001c033413184c208a2090c333186a0d0c658806f06ba003c0258acb06820a24234846f078e0f540fe8559063609342e58a4d15520b6416f808101ea1afa070c33b06b90236003808d01c20fdc0ea802702420ccc61a8cb10072) (q (ReplayFast.packedGroup 6 0x10844a3442984fa096c21481c901c510a617a835f169d108607d890883bb109402081dc84431d3c39e82a30e49087610e82210e3210b438d422188721da210ec71d0eda10bc3b5413385aa04ca10dc05f0555085e16b827883bb077410d82170352087210dc21703ba06a410d834e83530b4c0d482788437077410b842504fa088410d8a5a826703cc09943db85aa0bcc07788808557056407141dd83ba085c12441dd842e0774212817903061dfc1a78295095e017c210834b00a1085e0ee81c9169e07740c082ab04fa0bcc10b86e88557077421280ab04fa0f5415581c907b60bcc10b84e10f0a0cea1edc2ab03ba07245a742ab87aa0774055878507b60f540ee8425055605e41a784af052a017c028834506710aae0ee803303ba0f540c581670556043a1edc6cb086e19ca155c2f307aa0d3c150c29504f1077613e825b095602942a98c2f18e6109414983db04f20c0c16b84d903ba107c15584290f4e1d7c3ec87db0fba0a8429289a4885310a437642ab85562694277842b183d13be37884370f2614943ca41dd84fa096c2558c2f18e610940ee841f00ca13843e087bd085a1efa270c5b90d8d136613e8c2f18e6109426c824303ba01943cc44d984fa096c2558c2f18e6109420f834e87b709f405180a9185e31cc1ed8295069d0aae26c82a305561c4c21b874689b31364150871f086e1dca26cc7a908561df2214c4310ce90b463b2874305461caa14ac1a509910a4e13e82d105260a5412d434f869e1e443ef84290fb113260d584ae85270b4413e80a50526132456e860489af223c0af89f4899f12ec22c847b164d132613e82d1099212ba265c1a7095d0a4e1688aa30525086610c84cb0eaa0ea43ae44cb874a0e8c3ab42198e161c241d0870e809f013c10c8096852b12a414a44c982ce09b225ac18518e5067e13e826d0337067c0cd84af815213621edc19f07b510560e78ab487130d4c5c6861a84f701bc1c4827b082912760218ba688cb170c2e38a2b0b9a17945bc861b07460d421f0c99700b221c21edc19b00290f461e8896508ca20421e8c3d113be06cc41f43d1836a06dc41642f987c20f6c4fa4117868a22ec02183d114c6249c1a089bd0736045c17c43d1985623ba0b6c3d102d910a6217878c869f0d3c24e878b08521e3a24ec43708621f5a1a7c439085a10cc3c442ed86820f1a09ac34102690766133826103b10b862fe857905c22e520a3c5b5028d0ba601e8b9c85c311f42bb428d8c5e0a3213fc2e109e10976176825d05d1098e13f8263099e0d3c3d8411997aa2e3c08c435782322e3c1ab44978036291223cc1b308cb06e44ae42638a1e098a16dc09d05b5051e1658146819b0124066436583f22fc2062c0c506c9118604e82db052d01b601583f9039e0c8c0c480ab00d9117600c8445972628e221ec09d020e044c078443b807a08061d98200882b01bc1c48b3302fa02ba203c3310d9110161988aa687ef297411e43ed950e2f1a1f4c01917250f8e0d987d287af0d4c5c28a9287a7042c58441fd836607f21dbca3b14ea292a1d6c44f17810eae248821314b10e4e26184c515650e260058b02870f1a3c34984590d150df660e85d5090a10521b9c00b001e01aa006c011001a01aa1b3c1e503da25da131c367099e0d3c13143678a5a14d429387b2869f1514298853d0fcd0c366138a40840308041a842f9965e174c62742eb87660d445c686fc85bb28ac52442c1896a0dbc1b342bd8b06173c2f1805b06a50aee0888a5e856706941e9841e855b04545bc429f800a001a14bc09d194200a456e829701ae2bb41364297813a1c1c20b8be885230ff430a428b8ee21db4297875884ff09fc14587ab0a6a1f52145c5330a921ed213fc5450a8614b43d64271806630da134ca990db21b8c1c386d084c7149435e425581b21b9a129c03d17022f1a0a3c4eb0515026600c809903c2051a123cb5917e908f60028104843b087437784310cf10886378867b085e1bca10ec42d087219da105c6c708e61b3a103c5e30bc215e4515862a83ff00b410341fd893e304a0e1c6a30d4e0a7c35e41418b4a2aea04cc0190282070c1a88099147107ee00c814683a307840e3c22100fd00c619881d50062298403741c38032082a0d6c5790b8a15d4588400380062f1209bc09d05223292097c1f3118104b600f8b82825729e402a40c9924e032407ac005104103ae2e2812081bf1c0420d840503150326064802d16de1c144d980df17b6179453c8c2112bd037e62285e514f230844ad40c99366026c43a40b181f2240202ac01904ae00cc01e8ad100aa06bc0678621181902860e583f908cd027e0e5809e813700645d0409581d6310a043c01f091207c45c1408583fe00b40434077813a3292026c1b7148500160268005008e2cc2026c047000a07245b2834901ae070c050800580ee0d2c1a489cb069601dc042802b068a0d24026809b000a025449785b3069623d2002c88b1286283c0fd8afb076e266408380051209026e1a480770696272c04d804d00ee0d2c04a80b1123a0a5c47240b1812a026c1a58085009a011c626807706f203244a688df092e0e6c1d980470696025c08983ab0bde17cc2bc85e701622f2449d8263093207f44a740c986f20ecc1a58b6711e9025604d83450692013404a8abd01860f141d98c188137) (ReplayFast.packedGroup 6 0x1e1407d8097084a085c027827d01c2086c15984ae81c3156c18780db01c103ee02780fa817b10940c087e30439025e13e80bd099a04e42aa84dc808f011c04b4139809e02f407dc13901f6029402880ab0c960e44324413982b2155c18740fb80a2029432940f981f6192205ec0bd042e03e4027813901b6156c1874139814a02ac028827904fa038c17b8208817b09f405e80a500a2131c617817909ba0c1407184af00be191a07cc0bd014a014413c82d5028a085c027829302b20c3c29185590c8609f405582c316e603e409c87430e1a1d9c3a887630482046c38b817d03b201943a641398272194208dc4e7032a09d461c86230b6a18dc2b5835502360a3a09cc27d01560b0c5b980f9028e1d2c2718138828f139c32b813988b212ec167863b0bda13e207cc7490eea1cec3a987650ede1dcc27584bf08ee144c31e813918721c7c07180650e9d02f6027898d0526051402880f9014a013c05e8147050205ec117876f05461d120bdc051014a19020a3c98707aa1904563846b134102f607c80a500a2051410b804f052602f44c38147185e06140c0817b0e421c44118872c830b1ce4395822f0ec1051e4c380ab04fa19346398181028e05ee56389a107e6267a0a3c7310e4e1ccc391872f0e2212f429281470c4630e205ec0a500a209e414980ab05a206140bd815905ee02f45958391051505ee13e8c7302f60c8a19ec44300810c8e1498051014a09f407184af00be0882145c7470ee60a8c39742818e6a1cec1518720848312e425e8772841319245958bdc81f70e4432940f9814a297a05ec741017a1d6a028c27905aa0a4c07b80ef04fa013c0288159061e155c440820901f22dcc23480fa841301440ac888101f2013c104827d16e6013c0288159061e15640bc817d0482086c257420988aa0822028c0f704f20b54149805101de216c440426d8766251207dc9a1129203ec48542418efe1134210423f81fa21fa028c293042e09e416a82f71656036c07b80ef015609041a483af00a208fc136828115e22992140c6d504df0e4437c426d84da0a9435483910d5d09b64d288fb0a76039c3574051814602ac13e834100a212d455983370d85090607b80ef0482298c0ee424183a6289c25684b10a0e090435586650dca039c15288fa848308fc1d286fb07221b5a11fc66104330e4433441d38752074c33683a10cc5077655f899c83a70e8c1d286da828b0b4c13c413385a6069c13c410f82a604ca05ec2a30e51013e13e810f015631cc5598c2f014a297c0a281dd009e0c1c18180e300ca017c1378447034a12ba027c5af04fa043c12d84ad015631cc5598553185e029452f80bd028a077411f804f011609040e9826d05e62f8c140833317ca0f2c10c428194020a7c44e426d817a02940878c2f0aa608fc12081d3009e022c2d7827d04b612b40558c731566297c0ee828102b20e0410c40e181c20cf210cc219075e226c00389fc848309f4087825b09520b5c28d83470a39074e27085390a4a1dc2027c23f028a09f4087825b095602ac6398ab30aa630bc0528a5f017a0774027821704f20bcc5f1800500ca074c120833308460a2c1a383c8809f16bc133804f05020564120826d0eb214ec3b7426d8a721362120c8cd000e214a11fc10f185e029405e8652821f02f4052823f1656090408786528483029405e80ab0c91043e1c8810f017a0294325410f84fa05140ac82ab04360194257817902ce043a11fc14504fa0c1c071805f04da12ba0e9c00510a20a7c46540bd847e02f207cc0f7035102f612080f7035202f412081dd01f20bcc05480a3033f09f413c819f08ae09220d4c0a90105062e0b3818a817b09f40d480bd18e605ec120824905a6132c13c41a9848203dc14980a901060f6c0e940bd848206a42238c2f017a2cac136c167060506a60d4824181ee297c13e8b7303ba0904179830704862cac136888f05eb09e414a844684db090414982f302a60bd406d81e104fa033c13680fd0ffe09e400c804f151e227a136c26d105e013c00c8a8f118d0bd607b80ee848303dc11f8a5f110108fe07b8293014603ca0dec0fd12110616393873f05461d4a0a2c14509a202ac0de80a90646029426381dd019e06141ae823f05e6054c58d830704f2013c12081d3089909064ae89f50046281c50e883f11a20eec5f0423f830a0294054814509a2131c26681dd052609f412082f5047e038a120c2810482090c2268a5f05020b5c1ed8259851628720c2c14509a202a405284c705260614226824303a6090604184f0830b056413e8185022e038c0ac823f05ea0f2a0c2c1dd02b20294051829304fa038c002813301de061211fc61d06bd06f612c8144830b03e4323414584fa10a417980a30152051412d81f904f2059c0de818b096a069c124414584fa096c21482f3014602a40a2823f048209e40b381a7030a062a0a2c429060e09f412d8b2b09ea029417981dd01562c240a2824903062a5426b44f583961134225818303510ea637386d907521992137c4f5135906a60d4824881f303e4137885c81f303e447e80ff11b903e607e80f9126d13d614f8878885310a427a44f787e6113227ac293014a0a0413e825b161213c61ed864689df279427b89f689c31dbc3b9852d0ee90a2e14584d90a7e149c3ae44d98ee6150c3ad442193ce))))) (q (q (q (ReplayFast.packedGroup 6 0xb7c651408f81da29f2035c62708dd01a6034804b0092075a034c06900d607143f04077889e177a027c453003a262c04885c5009d01962438a9a80c7083c1cc403f84260c32001c6070bb2183c2d68a2b0426187c5248093047208dc1628003074e00fc2748c0080c3010c16e405d8d4a0a6c358404f8076294418d845b06a6294c1eb8c130bc206541398a2b0376023c2cc82cd017615aa00ac01504fa038c02782b5056e06a402782fb017a018c15a80ab04ae017200ac0db0029017e025806a802b013c12b801480a308cc4ef4015815602f4027801500a20bf403182b500bb035403b4051809e0ad415b8024802b013c12b827d00ba028c05480ab00a202f403184d1009e0ad415b82af0572017c177806500c2112c13c8add034a0052030c065009e0abc13e82b9056e0ad402e84d100c602f402880ab0152028c02f833100c2043a032c04f055e0adc13e805d01460ae415a84d100c602f402880ab0152017c15a84d105720184237840280c30bbc073405f8622099c16a82d701de0184070806500be1f8c0ad87e504b10196133810080c3099c030805f0201018622583cf08de03ca028c05d09a2013c15a82b904fa0604030806501f202ac18f80fb03aa0c44028810f88de1022028c2d5017a02ac10b835d00c612cc1c0805081f711bc18940bd82b202f407d410182da005207dc2ed079503e613381c1062103ce18f840881c3314c0ff8312817b02f402782fd02b20ad415b827d01c6095c01280d4817b013c05180a90aa2018c15a82af05720a6413e80bd01f5018e02e833d00c5035643a898d03ca256a05ec2d30266068a058c1ed13190176055805c810700a40704025804a020a04bc0d51291017602e86c5009e0ae415a805d0d06025c22f86cc812f02f44e04063898e013c13e804109ba0bfc17880e304f207141af405d817a013c15a82b7055e0ae414c827d00ba131c26e80410a460bf42a784410152095c041810f01f21a2c34986810d2a1a3434784bb059611cc295405d809e0ad413e809700ba0aac03b405d812e040405e804f056a0ae402e838713c1017602e809700c604e405e804f056a0adc15782fb0146095c07980b1079601da058c15f0c2a0ccc058896d13ee0be43954139809e0ad415b810f810621d204bc10100ba02f402782b5056e0ae409c810f00ca018c04b8083028e225443f889105f6117c4328257077e21b40ba8786828f02f4027825712b605160f889c0821f02f402782b5056e09f407180a904ae0bec04185fe812f04044c6804f056e02f4080813900ca028c12b82af000a043c07982b9012e1b741c886d28163057c0584139817a013c15a827d0556018c58580a304ae17fc177819e820302f402782b5056e04040ac80a904ae020c08d8076820308ac02e80bd009e0ad415b82af057209f407183110152095c03282c305aa0b5c16980830202046e1b3811a82031a3c348866f0872040202ec04f04fa0bfc071806500b9046e44881e710d901de344869107221a1202ec04f05fe0bc402782b505ea095c150834f12ba0adc0548083055e01dc02e41018cfe1a4c34086910cb61a5433784b70a4a046a04bc6f90cf61bb404b845f02ea238a07dc0fb0cfe0b1c34040fb8cfe1a3c34986910d2a11dc25b85270a5503e61b385fe81cf09e456e816b002903860df818a80bb1f9402e40bd809e0ad415c846a816302c449f40978ca61abc073866880bb18fc32681750c8101461d78268809f01440cd827d009e0144133830902aa054c14980ab00ba025c2668c330152028c05e898714be08fc07040bd84ce0c2406d815302aa03bc0b3830b0aaa152c0ac80bd002a06ac24180f901f60ebc1c08a5f0962142c58c8341066e13dc0ad8a07111e1b2424a8c8a81f703bc52f81dc81f30e7406181d2817b069c00a409780ba09f4027805104ce0c240aa81530526025c61780ef017a03e407d8167099503ee07d82a511f6039c32e86590462199a07dc6710d5a08c434b40f9809e263205ec27d009e014413383090526054c0aa805d0d6203e40288097185e059c05e867c81f30384073866a817b028c05486f5002a08c4099869e812f025c05e82930d5e09f4027805104ce0c240ac829307221aaa05ec09704fa013c02882670612056402e830b0a46054c07c84bd054a02f431a8593027e040407382190cc903e613e804f00a2099c18481590dca09bc04b40e181de23e204bc0ab0daa017413e804f00a2099c184815502a60a4c05580970ef21e9407382a501de23ea04bc05d04fa013c02882670616148c1848153052602ac25b809701c210c407c82a5130e06e406d882e81f302ac14a87a281c3148c25b8c390c4a17b435480bd854a13ea04bc7770ef60b2407382a509ce0a3427d405d80ba013c028827d04ce0c240aa8159015603e4325405d80ba09f4027805104ce0c2c184815503260a4c61782830aaa05bc0b38041012e12bc09980bd067a195432886430cae1934267864e817b11245b980bc812f059c264405d84fa013c0288267061205542128041052a0872028c097084a010404b80a3009e017402840bd8e2a088439b8725045a261a02ec42504fa076c0ef806100ba05dc00a4051812e0294028827d01c202f463940e180a2029404b821d084a09f4070825b0956107a070c051014a025c3bf821d0156) (ReplayFast.packedGroup 6 0x2c2419a80a4804f0c54189802709320f64375402780862e9c50f8977162611940a040258046009449381df1381009610b808d0292071418a834d0216036c0178027004907164ad8b1308ca07720a4c217137d008e046834d038a05244ad807914c6007449383dd0045071603c808d14c600744938bbb008604645d381dd038a2d1c08381db178e178451582ad11dd071604581cd038907760218ba707da076e4ee834713c5009e19a8026811b01e4046801d03b6089441041db80f2023400e89270432210463e8ba917aa287c0a0c3471425023610c834d042e0c5419c81db03ba0f4c1898141011a1b120eec1dd1306094c24c89e083bb0c540ee884083b7086410b834d1432076c1e9814083b7085c10c81db143108660168a6316de01e400e882104a6263210bc079084a298c00e420988aa0d340828baf118908163fa8105105505761d8815c81a313bc4fd4095840631a200ec003003a21d4493809501a21c140efc0c9093e26320eec9a903b732f44c640d1812a249c06889bf17461014611834b118e1fe446282e5175e2bec1de80d30bd603dc6124191869226f2068c927032203420cfc005117506460c8834b119106461a6814987ee22ea068c34b033e232204ac927012a03440218119068e2842068cbff01a102561a588d317fe2342042c10513ed007600e808510ea249c45d8095091203261a985e114560ab45bc8113174a23ba04ac3bd02910216001887514ba270200ec0030692007443a405b84062fba00ec085003a1c1402d81db137d016e02d8489012a26f202dca1b142a278c202849f012a210a00ec08508aa249c1a6801d00b626a200ec16f069a28544fc83b907ee04141a888430456178c2f0801d0bc902160ee89270322021420280c9108102161a68a5d010906460c881de810b02144fb401d8b8a173453c801c83fb001442141df973e26a20eeca5d1431076e202882083232704064c3f90409021604580850209006e00d81fc80b7032408240238046318c5ed400380b6000c43a414f917a00144c84031869a00c2099c8d9047a280a018c9af047a22fa001c133124e053c4df80d10322256c5fc83d5000600c44c640038086127c0f38357137a000c0ecc34713850646068895b0322122402189c3068e04644de4191993e26a2068cbdb0bc228ac15680d116f1053e09989bf124e053c0ec81db066206440ee80311189077600286c909120d2c4f141db829e32a44d441d9869a22c4002823d12ca25b40c8c49f080d053e1a688d3000a27841a58a1f06920f1424a8a1307721b820a0c3150d6e0c4c19c86c481a310f448540579496084c0a0401d807a00741748bf500ae034418d4085943e0324469405b829e016c5dd887480b7053c493834d010a21b43f7801b077a2bfc0c8888d0ada29e42f2835900b60d1c449405b8192016c427419f973e1fe2099c95b124e04cc410414f829e249c0cf89a9168626fa0cfc95b131a0ef41a885e514f2125c410414f829e067c43a41d3868e22320cfc1ff124e2f6c0e9834b0bc61714011831b07aa11a418c83690bc228ac0cf88bb0086046415681d7868e241a0e9c34b1162010c08c81cd868e25ca0a7c14f03fe21d20e2c97912ca0604458414f838a249c43a898d17b617ac2cb85e90b560ef40a78149030222ea0a4c8d500da05220a7cb0b1692078407b899b05ca05340a78113019e011c11a8abc838b249c0e281cd173e20b20e6cbdb0bca29e45238820838b2e7c408419f833e2adc13e8c3280db044c08a8ba512190026004806c8383128c64041b187662a0a0c6c33103aa00ac1fc80ab980a02ac0c641ad981a0cd400640e18072038400441a18b9e17140d1414b83f20fcc1b28b1f16a5005600a8afc8107072400281f907e62e6c1248083146d04ee16f826b044d03c62e781ad0bad03b66338a8906a6260c1238c13079a12fc2f2819714f20f941398bce81af319c54484bf164d031e0d880ec802b035c00a40c1834210fc3f140af813a00b45b180f105b604ec0a580c1018e134c15880ae837f1bac21b86f282b71dfc3f1815a817b02f45df41bb81fe07cc03f4003889e000c23140a9855202a20d9c1b3143227842488a1e836706cc4ef848513c506ce245849b143506ae0f681a9842629ba0d3c5cd17e906960398ad48347008418d419f805a32520b5c32f02d5024600c809080db0cc4036419d893e05e20cdc4951705016e51585cd00b5065600c85c08327008418c8a6b1512170c117839683170b8453b4187837200ea0c2c049070106065258b8f17bd05f624581ed007e084c000832681470a14051417b839a004c6504027804e09ea0bcc57f00fd05de5398c9082eb0ff4236416d93ee0be44b6416b80560c7a051c19d0145059e12b8419028d056624f81ed1705055620d87b682a707945c1414b84ca098409d4147840609c209cc1b3003600ea099c01b1741043e00e803d00ae10bc5fa40a58392003403780a5030d04060ea8adf00d1038e22780e281f707b451d86070c1e28ac5548a4900022fca07cc127133903ce5bc8b8f187503be00e8b010f9903b65ef8b2717e900ee01d87cd0b022922073c0351881000e109849f0c0e183c30680030bb216b42f4861f047214dc60140e3890a1e5a070c3d500422c3a05ec42f06a502ee19683208153052c2df82e68147)) (q (ReplayFast.packedGroup 6 0xd2c462409b9686021406b80b9013603c449380e51916048c46a40f181ca03ae07f89ea81cb05e42518a1a81af2d0c1a58003010a05d40f088d109462f1c5c185e1000217341a38c9c8173000c054c20302e9004e4d4801301522634212808513160084001816f01ae064c1178a310b0a28ac2e885e1042902a607889c2813707a44d1409983d2266a009c9a9002602644f08a19010a062c07b802100062f1c0e081e90bc6078407589a0813302644ef808513160784010800302de035c0f484a5045e28c42c185c503460f5423589e70a06287204cc98d010a062c07b802100062f1c0e085e303c207a42e281211335004e1a68099124e03c409989b1139e26540428003178e07042f181e90b8a268c06d8012813326fc1a6806d13520264251898c813302140108003034a31ac54480f701fe0f541b48167133501ce2338c77026e2ba2009c257021a1f24059801306d20c5c0a34071989a0cc4008818d00e1002e0058bd6800702144ad8003015206dc6078b510ada17345fa842d082229e42f283511762128401e8073003e28ac2b98ad7166a07bc04c809b08760dec1c680b90f3628c416681990b42168c2cf825f0b2a16ec08f825d01ca05c413b40b98152000c0788ba9138502a600180a9017203d408dc34705d626f207ac0f5117502e605c849d138502e605c818f1176001465b40a98152000a085c347133903c61a588ba81ab0d1c4d540b983fa2352054c98d0133007c251815280070214001895a803715dc2bd85cd14f2171c5fa8ad1179e28a40d1819704e60f3425f83e48007006c0108003007a03c45fe832906a20e341c280b88007000c00d829f1041021e4098b4312fd006e4ad89bf0006021c4d4801b003e0264054821e8037006c0f08b990289006e493801f01aa2e5c00d40d59686035200dc07d0aee28ac5bc85cd0af20af400d8842815307c44108b431381021e00189a9010e02a44e083f102032e5c064c1e108d9021e07a801f0ff22d0c19888d303e2021c10f88d50192249a06ac00303aa007c011807d0aee28ac518820f0b9103260158100815307c45cb40038192000c011887e8007000c06a80a91315035606480030042008c462834913ba03540d840c981920212063ca910af2178c2bd8a790aee17345358acf097e00840ac80c715a1032605480030192262c085834b07be0d1c467410b91aa0d241ef8a1481af0d4c2f08a2b0b9a28c45df821101ad03260018021033602a601180d48007008c054886f0152000c4f180c90152008c41680d5172d032605489530152021c06489e11686277a064c9890153021405480c9003e07940cd40c98192000c4fc40c9810a02a40f2801f03360214054800314362c5c00f815910862d0c50f40a992ae2574042800312c202a4064880b168625da064cb9703c22e644af40a9892a0d4c2f085cd0bc6182403981ed02b21ebc5668adb0002139425d832906560ddc20984a707cd009622781ed092a01cc0218a4b04260edc2c18587182e081c2bc8609197e16ac5e1807f15b613a411c82370a5212ec05440038006032408d812d13122594012814f003e042c5a18927077a2a0c0f889e0804b26444168b9703c207c4012412d8236000c462411b8696000c46480c9000622c400f8b170ff223445a1815911a50326001834b0191042e1988c748193008c42640a580320562012cb991325000e4df8085000626a405282eb004902965a180a505d60502052c0231686046c24f812d12b5021601188748007000c410401b95060d1c30d83a31079000e00d8019000603dc22240038036006400180a513c2275c4ef8b9903c20212052c043162e00744bb896d12ba2e640f08b29153e08c40a8408d8bc617942bc8a79153e08cc54e401d8032303c1a98b830bc208b41cb401b804621fc011886d07c615b42e686fd03a5000e00e801b105a007400d800301ee07b40ce40038046000c3f6849f021a1fb43f481e708aa0834347401b81ee117400d4085953e07ec541857902ba249a00ec01d010a20b40f6849f025a202a042c0230fd50076042813f003a07ec00c81591715021649380850037008c43f8023003621b2042c01902b225940f88bad150615e40ae406d810a234a017c9bf11760d241a589bd031e270a013c8d1000a20fa011c0270046067c0118149005a1c145b7802e808f001445b40238292008c0528a63011a2974611806d01922bec07b898d13362c2c0f0892705ca270461d86ff0bd6083c2cb80470692044c136814c819326340468c23133605240468a5d00da298c49389c1104230ec0f581b90bd216ac11d408d81920aec53189270292263458581e112b6128c0da808d0476266a064c149005e085c1e88a63124e05240ff898d1336128c4ad882103c600f42b88a4e814b009c45d4023804626a2046c5ab0bd22f1a013c149014a009c1e98927011a12640644027804e0524011808d01e6042c5318927022a2bec08388ee8217126410b831302da1baa052c149004e01b40648a63124d023601389c080db126425189e0805f27044ad8b891041009e0168b6f14ba05245318927004e07fc0218ba702320d4c2f485e10b5628ac5bc806d004a256c4cd81b503c5009e24784a313c62dd4012c34713b9008e1a6808d004608f445d8023011a0c5410b802d069a00940a4802703ee) (q (ReplayFast.packedGroup 6 0x10e421a86ec8037070c02e829d054e1a82009c09d0066118405b4009805a041c04440058c5a040c5798125052d000600089b2800719e433a84330cf500060018005010a000400e801b00122a7c00980b101420d8a009c0850002006c0048013153d006e00d801d000200140428003005e02841b18b9680270074000808503e626fc4cd8ad7093203dc009401b810a000400e801b01622a7a00ec9c100020014042800307fa040200dc08507d20002009c085000200640018353170617940f0812a8013021401e800302de15dc2bd85791456173453c85e314622fd454e8353046210bc0484005800a00044d48013010a00240af800302de013c4f040138086021400e8193011a262c1a8823308fa15b45684009811602146638009000e31f40098ad101de15b421381a68027021405e8435034100260428cc7004e032405f400593520014042815f000a000445d800303f208ac0428059001203dc010816f01da2e7c4938c890696004c1a883b1137e2eac2508a21060e2e440b081650146092a009cc7d137d0026042800302de29dc56b801a80030004410400580020214002800913ae279441981e9172d00260098009000a02140118987118a03fc07e8927024623e2011c085000605bc1298099018d004e0428021000a00041a6801308aa05641024013810a0004001882d105e07a45488a6b19022a1456785770b9a004a004c08514ee15e42f18209010a29dc2bc85e306a215dc2e681a50ace17f4000800302de0024009c4bf02de20b424a84a316da0e14659400995ae004c012400580020214002800913ae02944194009800a1154042834d004204140ac88c4800b26a400280f700020214001834d004201b410181210b96171c2ba85e500aa0d4c00480730045009e01e808500060f541f981a30b86172c2e68aa90aea043c54f805115390016000800510661174042400580020d3419b8085000629dc2b3857907aa178c1a88005124e04343234025818e006a011c82d094a2112009c08514ee15ec53c81a5000605bc01e8ad7153a08cc00d4009905a128c41f4005869a2e7c1e0806d00b62112000c0050012000c0388000801300040428009002301644d44005800202140118011002600140128927133e06f409380b8804b03fc4f34005800a2342009c02301ee004c00180010392002461d85e10b9a00bc0798bbf02261034012892701b631240378af7063a13141a74025801200bc0428499093a010c008802301fe0092011c0010006072404280230052249c598802700fe15dc5158a31041e29a41264029810a071c013c0230022009c004845517a20212013c043000600040e48009010a1264079849d07122f340bc811306ea083c0f081f3019a00944938b31048a012c180402586ae26741a389a28023008c00989bf000600040e481f5181a0044598892708ce0fbc0218009093203cc24e8357022a00941a380d711e9009606b88f08047067c00040138002000c0e4834d01ca00940428009000201640118013010a002400080590006072422a81f508ce30344d6816901e6100408a8c7711d50096042800900020164023401387c206ec2bc85e3187626b2000c0011319003612b810d0f9100060018001039e00a4018833107f2315c00680aa800326fc00080db001230ec2f085e30af200bc0428025002602144cd87cb05d623bc09389bc802728ac14c804300262c7401340318012127c04281ed190226a2000c009093e02140008043124e0d5c012802783b226f2000c085001207b424f8b83000222ec10081908027004c47482eb01f1004e001841711ea0bac0eb4009810a000c00980830062072404b8009004e249c06d8b3100de00e41988ba70135002604b8031000607240428095066232c449381d107f2002204dc0831399025e0418085013e00c60018031012e0fe45fc4097810628640098471000600a4042848f174e00045c181e101be311a04ac0830026025c4e64031810627840418013030200c2041c003012a004c23880830006025400281c90026021404d8b5b04ae2c3449380d502e603fc24e89e681ab025c4df409b800602540fc80050026021404d80d501c227d45d3849d00722cc40b940e18026025c4d640d5800607241a681ac8137000c0fc80050392021414f849d012e038407b8b31013605ca04ac095131a004c5ef85e11456292c5a1802e812b004c06a89a900060fcc0e7809501d6263206ac0d513522634042802101ee004c0018495151231ac1b483d502ce03ae04280210132066a06ac013012e26b404b8085034a12544ef4097810a2e9c5d5800114fd01ce1f98bee804f04fc0988073012d004e00980271381027e0af89ae804f000c59080d5004e03dc00181c9010a03ac04f814b191503ae06a802713f203dc00181c9010a0d3404d80eb01cb0944493409b810a0a7c001834d01c9009e00180f7039202141a68633124e03fc013809b013e052c49a409b8086000c3198927010a0d3404d829f0232042c072c1f902f60724233825701c9009e07b81f9000a07240298173013e119c12b817b004e03961fd8c0b066a137c0ad40d581aa0214072818b1361039600288d481ab02140cf818b0137010c0018633124e046406a40138026026c4e040d7826e2bac63b409b8136046c4e140b985d6284204dc09b132a) (ReplayFast.packedGroup 6 0x2da002ca63027e022c00189af0162002c09f808b0006001440e8095027e022c0018988801702c409f808b002e002c0e585a7089e000c002800d0032009c4f289fb01a207cc0324027860e2e4412681e100c5003609f808b000620ca005c13f0116000c00280b7001620cc01b89d680170004027808b027e02dc00b8003000a0384238833b155e002c0fa802706f200cc086825701be0afc02c8069167a20d2005c001000a0cec557813f016e1bf42e789e50c1215e40f9812f153e20da002ca63027e022c00189af027e022c0018017016e00c40008005131203ec0be83d5035e002a002c13f0116000c00b80b701c20144006813f0116005c0018005005a0e6c47b821300a900b6016833f13b5014628689d9133a084c030806d146100c6045813f000627dc0458017039200c4028405586fa240a028c08b027e000c4f2808b027e005c0018005027e02dc027805b027e022c00188ea809f04fc045800301c226aa023c15f016d0106010821300ea2be40c383990122160c2c385c50c2e0c6c0468a288077113c62d40378032061c0604025800626a2009c0a90025008e08380ae803f0d0c000400f94ce27d2006c3330829000e00f887500022b040018341001a0a444c6800f00322be40c385850ba2310c4e3400f814a299c423400d95822634006801b00322be40c385830b0a15e42e880dd1886288a006c32f0c2a2aac06d800f00de00340bf807d0d0500765338a188037299c4124003800221d400f8ac1006e11c41a0800300461e1458c83ff00820e4c00d801d06fe030c1c180b501962d7a011c471158200dc00180df06e230f4012831d008201541c98022804b2b042388c3d06e2323c26f8047004a11b400d402588e2011c236801d88e227141c5801d05f6043415f8024803b0d8c4e0400388e22b0401d803703c207e40fa80030f0a0ffc0c18821008210744e28a8d019e0e4c059808502ae0072020c3c300a1000e560803b006e0dc441080030082131438184df07860c1c02e8162800711c45608c3d00060c7420d8aaf00aa008e03886ca800707d40fc8ac108e2013c20e80030037271406b848d090e2862001c01b0a3e090c00180231439006e00d80cf014e2a2c064401b82ca058c056808f05c6006a042c395018a02d2034c6c70d961b04367838f08f6065202ac0cd142d01461838085073e05fc126404f806e0f0c18380470abe15840fc81f500a1011e1e1830701420e7a01ec0d5107d00ee197809a803f249c00bc00100aa005c070803b018e21d401e81e50352084c00f89f308e22e1c4fd84930a22013a01ec0a512e500ee4c688750076011c071403b93ea0eac4b6402b808e256a00fc0ab12d9005e02a800101c221d401d80c70056005c01580e7003e04e406c401781ce084c05c80168057084c1968615170e0f5407d809d168600ac0298087130a00f403488e3024a2bca01dc00110ea031c07580e90076202a075c32f01c602765a285771456027452440e980c22d12072ca671421038e533895c818f01544c640b986ce0e6200bc80d018e205400b80b901f503861a080008077006401d405f87a211c40d9805f003e036407081e5185103864ef80e313c1036641680771081017e4bb8965012a204202ac00110ea015402f84250103001c4d4405f8682017c021c0431351017e238897312ba017c4bd848d09aa144437985190ded017e4b6802112ba0f0c1838aaf0676036c57a81650dfa044c07b85cf00be15e4107808103c20e7a02ac87500aa000206bc35b0d91021604280a18abe09fc2b04055806a01541968c4106822abc18f8c3d0d921b041bc80d680ab0154026c95b003e208402689be80ab00d41a0832f0c2a05ac5578055187a0364066851106f205ac61e832f08e202843dd87b908ea14543cf40d99422285c207848d0f85035e5098487142d03561be8840819b2cfc50e404380862c54003408d86d60db404640c9803220a201dc4790075031e40680771029030603b89fe817f045432f40bd82ee1a6202fc05f183902e61ea80ba816f249c058ca6310e902ae09c8832814b18a452540a38c2a0cbc20d86c6807b0ed401e40a182d60cbc30a8c3d02a9027601c8aaa8137072455a403183ea00c204bc035014e0c7a017ca2b005d025603080dc81272aec417407397ce04540394091845e08cc1b0408d88a2162c240847f09d20f342fd408990520454477408580ce137a009c1090025020e5b58a7516e1004e12b801280af122c02b400b821a002a036c06d00fd01f60f48ac28017036c005407783da018403e4073945a2dc201ec03d167501c626a89be8017095c005406180c215da036c213091607a42c185870c1216ac1d682a90471017e2eb858901250176074813c80b716342bb87ca805b00b4525402f805e187c1d38b7080a313b4028405986fe330c05b40558fc6030402f402d8b1200b2028c50b08160ffc192400d81b60032027c6f70a2a1a72023c21303ca29ba01ec5f7023900c608680db0a41008e01880230de614bc37b40318dce1b8c29686e0804f130c013402f80ea2f12016c07500ed00a636486cb085a1b1a005c00b0f91007600e80290a82151437c40298d7614e435e402789b60a1c0c440258d6a036412a85470df5008e2a185330df5007637a86f30a7a1ae200dc01b04c62692001c003037e)))) (q (q (ReplayFast.packedGroup 4 0x7242388ac10c2a0cbc14883ff00de1c0c00a89cc802311c40028001002207245608615065e0ffc0378703002a26fa003c001002e20840028003011602042388007137d005e00b80050116010c4ad4017800210940028003009a10942388615065e106c1a0835d078e00a4364854d0415005619784250ce61a1c051400b80660724005400d8006249a005c24f04920b4c0338229002a302a003c32d006a0c7c1b780bb07d60fd40ea8c3506ba0d040378373009601240c282c1078e0d7c565851706060a2427982d90499001643a81170001000e0028455027e022c05b8079002e05bc0068003000e01044c6400781c2002c41180a500162064001c00b011604fc05b800d00f2005c001800501c211c40fc80210002322464d806b000e31b44e2402181c226f2005c08b027e02dc03c8017000a11c40058021014a2632010c08b0041002e002813f011602dc03c80170002002c070802501ca2772012c005027e022c05b8079002e11c4010c1f90392301c12482f31662012c114400d827e022c05b80790049002e5c3833307e6073c55884f7098211a2002c0050016003405289e0801b03845094005827e011c002400b8016001409f80b70042009c006898c804f04fc05b802100ee03844c7400d97e615f42bb8617005d002e002813f008a) (ReplayFast.packedGroup 3 0x544208b49065e041c088890b134202fc172813b0179005600080110016122c00a8b0b16920cbc0f08097025201bc01c81af007d00560028820802300040058005002226bc43a8213091607b407d817d002a0f540d7803b081a10ac40e89ad0666112200ac6130c32185c2bc85ad1766050c03f40118426001443a801500222b0430a803c802b21d40038015002e0f5407d801c802f185402f4015806a02ec008c3d501f62702005c98d000f00140038820800b003406980050032002c5a688290ade044c2bc8c2d00f5002e00c80d30111001e0298007002a00440458471002e07e40054017813e001200ac0110002)) (q (ReplayFast.packedGroup 2 0x6a2008c9c10022003c0058005002a2d240888057133500562458213002a020c5b888110b0e308c2d58092802b044c08a8ba50ffd0046007800b035621d2007c00b000200440078213000e11c40458015000a006a00ac32f0d350046000801101ce26a2008c9a9002200040058213000a001c00184710116) (q (ReplayFast.packedGroup 1 0x2634109800111de045409a865c800b0014001808b000200241a08022800b003c005887500e623bc00280110016003c43a80151042004c01540158132) (ReplayFast.packedGroup 0 0x311760d140004003803e270c0068007000611c404580050446))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17846 : (runProg 6 (evenMask 217) (s17846,get4 s17846 0) p17846).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6427 := (m.poolC false [20, 45] [58] 0 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h46 h72 h74 h85 h99 h103 h108 h110 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6425 u21 21) u46 46) u85 85) u110 110)
  have u89 := (R (R (R (R Z6426 u21 21) u46 46) u85 85) u110 110)
  have u59 := (R (R (R (R Z6427 u21 21) u46 46) u85 85) u110 110)
  have u123 := (R (R (R (R Z6428 u21 21) u46 46) u85 85) u110 110)
  have u35 := (R (R (R (R (R Z7599 u21 21) u46 46) u85 85) u99 99) u110 110)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have good : Claims4 f s17846 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z6780 u21 21) u85 85),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1138,Z7765,Z1138,Z1138⟩,Z2588,Z3786⟩,⟨⟨(R Z272 u38 38),(R (R Z6986 u46 46) u110 110),(R Z272 u38 38),(R Z272 u38 38)⟩,(R u91 Z1426 91),(R Z2830 u39 39),(R (R Z4801 u8 8) u72 72)⟩,⟨⟨(R (R Z694 u10 10) u46 46),(R (R Z7356 u46 46) u110 110),(R (R Z694 u10 10) u46 46),(R (R Z694 u10 10) u46 46)⟩,Z1649,Z3195,Z5026⟩,⟨⟨Z924,Z7559,Z924,Z924⟩,(R (R (R Z2220 u99 99) u108 108) u123 123),Z3382,(R Z5377 u36 36)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z6812 u21 21) u46 46) u85 85) u110 110),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1184,(R (R Z7842 u46 46) u110 110),Z1184,Z1184⟩,(R (R Z2645 u99 99) u123 123),Z3854⟩,⟨⟨(R u74 Z486 74),Z7068,(R u74 Z486 74),(R u74 Z486 74)⟩,Z1508,Z2876,(R (R Z4826 u8 8) u72 72)⟩,⟨⟨Z751,(R (R Z7412 u21 21) u85 85),Z751,Z751⟩,(R (R Z1761 u97 97) u102 102),(R Z3263 u123 123),Z5088⟩,⟨⟨(R u91 Z971 91),(R (R Z7585 u21 21) u85 85),(R u91 Z971 91),(R u91 Z971 91)⟩,Z2388,Z3539,(R Z5659 u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z6871 u46 46) u110 110),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1232,Z2681,(R (R Z4753 u8 8) u72 72)⟩,⟨⟨(R u91 Z544 91),(R (R Z7105 u21 21) u85 85),(R u91 Z544 91),(R u91 Z544 91)⟩,Z1552,(R u121 Z2973 121),(R (R (R Z4860 u8 8) u36 36) u72 72)⟩,⟨⟨Z778,(R (R Z7462 u46 46) u110 110),Z778,Z778⟩,(R u103 (R u101 Z1986 101) 103),Z3279,Z5131⟩,⟨⟨Z1021,(R (R (R (R Z7620 u21 21) u46 46) u85 85) u110 110),Z1021,Z1021⟩,Z2455,Z3620,(R Z5776 u36 36)⟩⟩,⟨⟨⟨Z181,(R (R Z6933 u21 21) u85 85),Z181,Z181⟩,(R u91 Z1379 91),(R Z2774 u38 38),(R (R Z4775 u8 8) u72 72)⟩,⟨⟨Z608,(R (R Z7314 u46 46) u110 110),Z608,Z608⟩,(R u91 Z1597 91),(R (R Z3103 u108 108) u123 123),(R (R (R Z4885 u8 8) u72 72) u120 120)⟩,⟨⟨(R Z827 u72 72),(R (R Z7499 u21 21) u85 85),(R Z827 u72 72),(R Z827 u72 72)⟩,(R u57 Z2074 57),(R Z3316 u120 120),(R Z5179 u120 120)⟩,⟨⟨Z1095,(R (R Z7675 u46 46) u110 110),Z1095,Z1095⟩,Z2560,Z3689,(R Z5863 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6790,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1143 u85 85),(R (R Z7805 u46 46) u110 110),(R Z1143 u85 85),(R Z1143 u85 85)⟩,Z2592,Z3811⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z7011,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,(R u91 Z1430 91),Z2862,(R (R Z4806 u8 8) u72 72)⟩,⟨⟨(R u74 Z703 74),(R (R Z7384 u46 46) u110 110),(R u74 Z703 74),(R u74 Z703 74)⟩,Z1653,(R Z3208 u110 110),Z5065⟩,⟨⟨Z931,(R (R Z7568 u21 21) u85 85),Z931,Z931⟩,(R u44 Z2227 44),Z3390,Z5403⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z6817 u21 21) u85 85),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1200 u85 85),Z2649,Z3861⟩,⟨⟨(R u74 Z499 74),Z7078,(R u74 Z499 74),(R u74 Z499 74)⟩,Z1516,(R u121 Z2931 121),(R (R Z4840 u8 8) u72 72)⟩,⟨⟨Z755,(R (R Z7418 u21 21) u85 85),Z755,Z755⟩,(R (R (R u35 (R Z1787 u33 33) 35) u36 36) u39 39),Z3267,Z5095⟩,⟨⟨(R u91 Z980 91),(R (R (R (R Z7591 u21 21) u46 46) u85 85) u110 110),(R u91 Z980 91),(R u91 Z980 91)⟩,Z2401,Z3547,Z5700⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6878,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1250 u72 72) u120 120),(R Z2696 u120 120),(R (R Z4759 u8 8) u72 72)⟩,⟨⟨(R u91 Z557 91),(R (R Z7131 u46 46) u110 110),(R u91 Z557 91),(R u91 Z557 91)⟩,(R u27 Z1565 27),(R u121 Z2977 121),(R (R (R (R Z4864 u8 8) u36 36) u72 72) u120 120)⟩,⟨⟨Z790,(R (R Z7476 u46 46) u110 110),Z790,Z790⟩,(R u103 (R u101 Z1999 101) 103),Z3284,Z5136⟩,⟨⟨Z1027,(R (R Z7624 u21 21) u85 85),Z1027,Z1027⟩,(R Z2486 u108 108),Z3639,Z5789⟩⟩,⟨⟨⟨(R Z189 u72 72),Z6942,(R Z189 u72 72),(R Z189 u72 72)⟩,(R u91 Z1388 91),(R (R (R Z2800 u102 102) u117 117) u120 120),(R (R Z4781 u8 8) u72 72)⟩,⟨⟨Z622,(R (R Z7321 u21 21) u85 85),Z622,Z622⟩,Z1630,(R u57 Z3117 57),(R (R Z4889 u8 8) u72 72)⟩,⟨⟨(R u65 Z866 65),(R (R Z7516 u46 46) u110 110),(R u65 Z866 65),(R u65 Z866 65)⟩,Z2117,Z3326,(R Z5183 u120 120)⟩,⟨⟨Z1109,(R (R Z7720 u46 46) u110 110),Z1109,Z1109⟩,Z2568,Z3694,Z6717⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z6800 u46 46) u110 110),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1154,(R (R Z7833 u46 46) u110 110),Z1154,Z1154⟩,(R u35 Z2604 35),Z3818⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z7024 u46 46) u110 110),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,Z1483,Z2866,(R (R Z4810 u8 8) u72 72)⟩,⟨⟨(R u74 Z714 74),Z7392,(R u74 Z714 74),(R u74 Z714 74)⟩,Z1657,Z3219,Z5073⟩,⟨⟨Z935,(R (R Z7574 u21 21) u85 85),Z935,Z935⟩,(R u44 Z2235 44),Z3451,Z5409⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6834,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1208,Z2656,Z3874⟩,⟨⟨(R u74 Z507 74),(R (R Z7089 u46 46) u110 110),(R u74 Z507 74),(R u74 Z507 74)⟩,Z1531,(R u121 Z2940 121),(R (R Z4847 u8 8) u72 72)⟩,⟨⟨Z766,(R (R Z7422 u21 21) u85 85),Z766,Z766⟩,Z1860,Z3271,Z5100⟩,⟨⟨Z995,(R (R Z7595 u21 21) u85 85),Z995,Z995⟩,Z2435,Z3575,(R Z5749 u120 120)⟩⟩,⟨⟨⟨(R Z139 u99 99),Z6897,(R Z139 u99 99),(R Z139 u99 99)⟩,Z1307,(R u37 Z2712 37),(R (R (R Z4764 u8 8) u72 72) u120 120)⟩,⟨⟨Z582,(R (R Z7159 u46 46) u110 110),Z582,Z582⟩,(R u91 Z1580 91),(R u121 Z2981 121),(R (R Z4869 u8 8) u72 72)⟩,⟨⟨Z804,Z7488,Z804,Z804⟩,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),Z3300,Z5159⟩,⟨⟨Z1032,(R (R Z7629 u21 21) u85 85),Z1032,Z1032⟩,(R u121 Z2523 121),Z3645,(R Z5819 u120 120)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z6960 u21 21) u85 85),(R Z193 u72 72),(R Z193 u72 72)⟩,(R u27 Z1401 27),Z2806,(R (R Z4787 u8 8) u72 72)⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R Z7327 u21 21) u85 85),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,Z1636,(R u121 Z3144 121),(R (R Z4895 u8 8) u72 72)⟩,⟨⟨Z888,Z7542,Z888,Z888⟩,(R u74 Z2163 74),Z3353,(R Z5189 u120 120)⟩,⟨⟨Z1114,Z7745,Z1114,Z1114⟩,Z2579,Z3753,Z6733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z6806 u21 21) u85 85),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1180,(R (R Z7837 u46 46) u110 110),Z1180,Z1180⟩,Z2627,Z3825⟩,⟨⟨(R (R Z429 u10 10) u25 25),Z7029,(R (R Z429 u10 10) u25 25),(R (R Z429 u10 10) u25 25)⟩,Z1500,Z2871,(R (R Z4815 u8 8) u72 72)⟩,⟨⟨Z733,Z7406,Z733,Z733⟩,(R (R (R Z1734 u33 33) u36 36) u38 38),(R Z3258 u123 123),Z5083⟩,⟨⟨(R u27 Z954 27),(R (R Z7580 u21 21) u85 85),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u37 Z2290 37),Z3508,(R Z5467 u36 36)⟩⟩,⟨⟨⟨Z88,(R (R Z6857 u46 46) u110 110),Z88,Z88⟩,(R Z1225 u8 8),Z2665,Z3881⟩,⟨⟨(R u74 Z511 74),(R (R Z7099 u21 21) u85 85),(R u74 Z511 74),(R u74 Z511 74)⟩,Z1539,(R u57 Z2949 57),(R (R (R Z4855 u8 8) u72 72) u120 120)⟩,⟨⟨Z774,Z7441,Z774,Z774⟩,(R Z1867 u99 99),Z3275,Z5109⟩,⟨⟨Z1008,(R (R Z7609 u21 21) u85 85),Z1008,Z1008⟩,Z2444,Z3613,(R (R Z5764 u36 36) u120 120)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z6924,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,(R u74 Z1353 74),Z2764,(R (R Z4768 u8 8) u72 72)⟩,⟨⟨Z596,Z7170,Z596,Z596⟩,(R u91 Z1590 91),(R (R Z3099 u108 108) u123 123),(R (R Z4876 u8 8) u72 72)⟩,⟨⟨Z822,(R (R Z7493 u21 21) u85 85),Z822,Z822⟩,(R (R (R Z2037 u8 8) u36 36) u38 38),Z3309,(R Z5174 u120 120)⟩,⟨⟨Z1036,Z7647,Z1036,Z1036⟩,Z2553,Z3661,Z5854⟩⟩,⟨⟨⟨Z247,(R (R Z6967 u21 21) u85 85),Z247,Z247⟩,(R u91 Z1421 91),Z2819,(R (R (R Z4795 u8 8) u72 72) u120 120)⟩,⟨⟨Z673,(R (R Z7337 u46 46) u110 110),Z673,Z673⟩,Z1643,(R Z3179 u46 46),(R (R Z4901 u8 8) u72 72)⟩,⟨⟨Z914,(R (R Z7555 u46 46) u110 110),Z914,Z914⟩,(R u44 (R u35 Z2175 35) 44),Z3373,Z5282⟩,⟨⟨Z1134,(R (R Z7757 u46 46) u110 110),Z1134,Z1134⟩,Z2583,Z3763,(R (R Z6742 u46 46) u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z6782,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1139,Z7766,Z1139,Z1139⟩,Z2589,Z3795⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z6988,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,(R u91 Z1427 91),(R (R Z2854 u117 117) u120 120),(R (R (R Z4803 u8 8) u36 36) u72 72)⟩,⟨⟨(R u74 Z698 74),Z7358,(R u74 Z698 74),(R u74 Z698 74)⟩,Z1650,Z3199,Z5029⟩,⟨⟨Z927,Z7562,Z927,Z927⟩,(R (R (R Z2221 u99 99) u108 108) u123 123),Z3384,(R (R Z5378 u36 36) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z6813 u21 21) u85 85),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1197 u85 85),Z7843,(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R (R Z2646 u99 99) u123 123),Z3858⟩,⟨⟨(R u74 Z488 74),(R (R Z7069 u21 21) u85 85),(R u74 Z488 74),(R u74 Z488 74)⟩,Z1509,Z2878,(R (R Z4827 u8 8) u72 72)⟩,⟨⟨Z752,(R (R Z7413 u21 21) u85 85),Z752,Z752⟩,(R Z1762 u97 97),Z3264,Z5090⟩,⟨⟨(R u91 Z973 91),(R (R Z7586 u21 21) u85 85),(R u91 Z973 91),(R u91 Z973 91)⟩,Z2389,Z3542,Z5675⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),(R (R Z6872 u46 46) u110 110),(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,Z1238,Z2687,(R (R Z4754 u8 8) u72 72)⟩,⟨⟨(R u91 Z548 91),(R (R Z7106 u21 21) u85 85),(R u91 Z548 91),(R u91 Z548 91)⟩,Z1553,(R u121 Z2974 121),(R (R (R Z4861 u8 8) u36 36) u72 72)⟩,⟨⟨Z780,Z7466,Z780,Z780⟩,(R u103 (R u101 Z1987 101) 103),Z3281,Z5132⟩,⟨⟨Z1022,(R (R (R (R Z7621 u21 21) u46 46) u85 85) u110 110),Z1022,Z1022⟩,Z2481,Z3632,(R (R Z5779 u36 36) u120 120)⟩⟩,⟨⟨⟨Z182,Z6938,Z182,Z182⟩,(R u91 Z1380 91),(R Z2776 u38 38),(R (R Z4776 u8 8) u72 72)⟩,⟨⟨(R Z616 u108 108),Z7317,(R Z616 u108 108),(R Z616 u108 108)⟩,(R u91 Z1598 91),(R u57 Z3106 57),(R (R Z4886 u8 8) u72 72)⟩,⟨⟨(R Z828 u72 72),(R (R Z7500 u21 21) u85 85),(R Z828 u72 72),(R Z828 u72 72)⟩,(R u121 Z2093 121),Z3317,Z5180⟩,⟨⟨Z1106,(R (R Z7676 u46 46) u110 110),Z1106,Z1106⟩,Z2561,Z3690,(R Z5869 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6793 u21 21) u85 85),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1146 u85 85),(R (R Z7807 u46 46) u110 110),(R Z1146 u85 85),(R Z1146 u85 85)⟩,Z2593,Z3813⟩,⟨⟨Z300,Z7014,Z300,Z300⟩,(R (R Z1469 u21 21) u25 25),Z2863,(R (R Z4807 u8 8) u72 72)⟩,⟨⟨(R u74 Z708 74),(R (R Z7385 u46 46) u110 110),(R u74 Z708 74),(R u74 Z708 74)⟩,Z1654,(R Z3209 u110 110),Z5066⟩,⟨⟨Z932,(R (R Z7570 u21 21) u85 85),Z932,Z932⟩,(R u44 Z2229 44),Z3401,(R Z5404 u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6819,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1201,Z2651,Z3866⟩,⟨⟨(R u74 Z501 74),Z7079,(R u74 Z501 74),(R u74 Z501 74)⟩,Z1520,(R u121 Z2932 121),(R (R Z4842 u8 8) u72 72)⟩,⟨⟨Z758,(R (R Z7419 u21 21) u85 85),Z758,Z758⟩,(R (R (R u35 (R Z1788 u33 33) 35) u36 36) u39 39),Z3268,Z5096⟩,⟨⟨(R u91 Z982 91),(R (R Z7592 u21 21) u85 85),(R u91 Z982 91),(R u91 Z982 91)⟩,(R Z2404 u39 39),Z3550,Z5735⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6882,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1251 u72 72) u120 120),(R Z2698 u120 120),(R (R Z4761 u8 8) u72 72)⟩,⟨⟨(R u91 Z558 91),Z7133,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u27 Z1566 27),(R u121 Z2978 121),(R (R (R Z4865 u8 8) u36 36) u72 72)⟩,⟨⟨Z793,Z7479,Z793,Z793⟩,(R u103 (R u101 Z2000 101) 103),Z3294,Z5137⟩,⟨⟨Z1028,(R (R Z7625 u21 21) u85 85),Z1028,Z1028⟩,(R (R Z2487 u108 108) u110 110),Z3641,Z5793⟩⟩,⟨⟨⟨(R Z190 u72 72),Z6944,(R Z190 u72 72),(R Z190 u72 72)⟩,(R u91 Z1390 91),(R (R Z2801 u117 117) u120 120),(R (R Z4782 u8 8) u72 72)⟩,⟨⟨Z640,(R (R Z7322 u21 21) u85 85),Z640,Z640⟩,Z1631,(R u57 Z3118 57),(R (R (R Z4890 u8 8) u72 72) u120 120)⟩,⟨⟨(R u65 Z872 65),Z7518,(R u65 Z872 65),(R u65 Z872 65)⟩,(R u44 Z2119 44),Z3341,Z5184⟩,⟨⟨Z1110,(R (R Z7721 u46 46) u110 110),Z1110,Z1110⟩,Z2570,Z3696,(R (R Z6718 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6801,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1158,(R (R Z7834 u46 46) u110 110),Z1158,Z1158⟩,(R u35 Z2606 35),Z3820⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R (R Z7025 u46 46) u110 110),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,(R (R Z1494 u85 85) u89 89),Z2868,(R (R Z4811 u8 8) u72 72)⟩,⟨⟨Z724,(R (R Z7398 u21 21) u85 85),Z724,Z724⟩,Z1658,(R Z3233 u59 59),Z5076⟩,⟨⟨Z936,(R (R Z7575 u21 21) u85 85),Z936,Z936⟩,(R u44 Z2236 44),Z3458,Z5410⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z6842 u46 46) u110 110),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z1214,Z2658,Z3875⟩,⟨⟨(R u74 Z508 74),Z7094,(R u74 Z508 74),(R u74 Z508 74)⟩,Z1533,(R u121 Z2942 121),(R (R (R Z4849 u8 8) u36 36) u72 72)⟩,⟨⟨Z771,(R (R Z7428 u46 46) u110 110),Z771,Z771⟩,Z1863,Z3272,Z5101⟩,⟨⟨Z1001,(R (R (R (R Z7606 u21 21) u46 46) u85 85) u110 110),Z1001,Z1001⟩,(R u44 Z2440 44),Z3586,Z5750⟩⟩,⟨⟨⟨Z141,Z6900,Z141,Z141⟩,(R u74 Z1345 74),(R u37 Z2714 37),(R (R Z4765 u8 8) u72 72)⟩,⟨⟨(R u44 Z583 44),(R (R Z7160 u46 46) u110 110),(R u44 Z583 44),(R u44 Z583 44)⟩,(R u91 Z1584 91),(R u121 Z2982 121),(R (R Z4870 u8 8) u72 72)⟩,⟨⟨Z809,(R (R Z7489 u21 21) u85 85),Z809,Z809⟩,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39),Z3302,Z5163⟩,⟨⟨Z1033,(R (R Z7630 u21 21) u85 85),Z1033,Z1033⟩,(R u121 Z2529 121),Z3647,Z5820⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z6961 u21 21) u85 85),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,(R u27 Z1402 27),Z2811,(R (R (R Z4789 u8 8) u36 36) u72 72)⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R Z7328 u21 21) u85 85),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,Z1640,(R (R Z3155 u109 109) u117 117),(R (R (R Z4898 u8 8) u72 72) u120 120)⟩,⟨⟨Z890,(R (R Z7552 u46 46) u110 110),Z890,Z890⟩,(R (R Z2164 u108 108) u110 110),Z3357,Z5190⟩,⟨⟨Z1115,(R (R Z7754 u46 46) u110 110),Z1115,Z1115⟩,Z2580,Z3754,Z6734⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z6807 u21 21) u85 85),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1181,(R (R Z7838 u46 46) u110 110),Z1181,Z1181⟩,(R (R Z2641 u99 99) u123 123),Z3830⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z7030,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,Z1501,Z2872,(R (R (R Z4816 u8 8) u36 36) u72 72)⟩,⟨⟨Z737,Z7407,Z737,Z737⟩,(R (R (R Z1735 u33 33) u36 36) u38 38),(R Z3259 u123 123),(R Z5084 u120 120)⟩,⟨⟨(R u91 Z964 91),(R (R (R (R Z7582 u21 21) u46 46) u85 85) u110 110),(R u91 Z964 91),(R u91 Z964 91)⟩,(R u37 Z2291 37),Z3509,(R (R Z5469 u36 36) u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6860,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1227 u8 8),(R Z2670 u36 36),Z3882⟩,⟨⟨(R u27 Z518 27),(R (R (R (R Z7101 u21 21) u46 46) u85 85) u110 110),(R u27 Z518 27),(R u27 Z518 27)⟩,Z1542,(R u57 Z2951 57),(R (R Z4856 u8 8) u72 72)⟩,⟨⟨Z775,Z7442,Z775,Z775⟩,(R (R Z1868 u99 99) u108 108),Z3276,Z5113⟩,⟨⟨Z1011,(R (R Z7610 u21 21) u85 85),Z1011,Z1011⟩,(R u44 Z2452 44),Z3614,(R Z5767 u36 36)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z6926 u46 46) u110 110),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,(R Z1355 u89 89),Z2766,(R (R Z4769 u8 8) u72 72)⟩,⟨⟨(R u74 Z602 74),(R (R Z7301 u46 46) u110 110),(R u74 Z602 74),(R u74 Z602 74)⟩,(R u91 Z1591 91),(R Z3100 u123 123),(R (R Z4882 u8 8) u72 72)⟩,⟨⟨(R Z824 u72 72),(R (R (R (R Z7495 u21 21) u46 46) u85 85) u110 110),(R Z824 u72 72),(R Z824 u72 72)⟩,(R u103 Z2042 103),(R Z3311 u120 120),Z5176⟩,⟨⟨Z1037,Z7648,Z1037,Z1037⟩,Z2554,Z3663,Z5855⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z6968 u21 21) u85 85),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,(R u91 Z1422 91),Z2824,(R (R Z4796 u8 8) u72 72)⟩,⟨⟨Z674,(R (R Z7347 u46 46) u110 110),Z674,Z674⟩,Z1646,(R Z3181 u46 46),(R (R Z4902 u8 8) u72 72)⟩,⟨⟨Z918,(R (R Z7556 u46 46) u110 110),Z918,Z918⟩,(R u44 (R u35 Z2179 35) 44),Z3375,Z5354⟩,⟨⟨Z1135,(R (R Z7758 u46 46) u110 110),Z1135,Z1135⟩,Z2585,Z3776,Z6744⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z6787 u46 46) u110 110),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1140,(R (R Z7803 u46 46) u110 110),Z1140,Z1140⟩,Z2590,Z3799⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z6990,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,(R u91 Z1428 91),Z2860,(R (R Z4804 u8 8) u72 72)⟩,⟨⟨Z699,Z7375,Z699,Z699⟩,Z1651,(R Z3205 u110 110),Z5033⟩,⟨⟨Z929,Z7565,Z929,Z929⟩,(R u44 Z2224 44),Z3385,(R Z5379 u36 36)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z6814 u21 21) u85 85),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1198 u85 85),Z2647,Z3859⟩,⟨⟨(R u74 Z497 74),Z7071,(R u74 Z497 74),(R u74 Z497 74)⟩,Z1510,Z2879,(R (R Z4836 u8 8) u72 72)⟩,⟨⟨Z753,(R (R Z7415 u21 21) u85 85),Z753,Z753⟩,(R (R Z1763 u97 97) u102 102),Z3265,(R Z5092 u36 36)⟩,⟨⟨(R u91 Z977 91),(R (R Z7587 u21 21) u85 85),(R u91 Z977 91),(R u91 Z977 91)⟩,Z2392,Z3545,Z5677⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),(R (R Z6873 u46 46) u110 110),(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,(R Z1248 u72 72),Z2693,(R (R Z4757 u8 8) u72 72)⟩,⟨⟨(R u91 Z554 91),(R (R Z7112 u46 46) u110 110),(R u91 Z554 91),(R u91 Z554 91)⟩,(R u27 Z1560 27),(R u121 Z2975 121),(R (R (R Z4862 u8 8) u36 36) u72 72)⟩,⟨⟨Z781,(R (R Z7474 u46 46) u110 110),Z781,Z781⟩,(R u103 (R u101 Z1988 101) 103),Z3282,(R Z5134 u120 120)⟩,⟨⟨Z1025,(R (R (R (R Z7622 u21 21) u46 46) u85 85) u110 110),Z1025,Z1025⟩,(R (R Z2483 u108 108) u110 110),Z3633,(R Z5780 u36 36)⟩⟩,⟨⟨⟨Z187,(R (R Z6940 u46 46) u110 110),Z187,Z187⟩,(R u91 Z1381 91),(R Z2777 u38 38),(R (R Z4777 u8 8) u72 72)⟩,⟨⟨Z619,Z7318,Z619,Z619⟩,Z1620,(R u57 Z3111 57),(R (R Z4887 u8 8) u72 72)⟩,⟨⟨(R Z829 u72 72),(R (R Z7506 u46 46) u110 110),(R Z829 u72 72),(R Z829 u72 72)⟩,(R u121 Z2106 121),Z3319,Z5181⟩,⟨⟨Z1107,(R (R Z7691 u46 46) u110 110),Z1107,Z1107⟩,Z2563,Z3691,(R Z5870 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6794,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1147,Z7808,Z1147,Z1147⟩,Z2594,Z3816⟩,⟨⟨(R Z321 u8 8),(R (R Z7022 u46 46) u110 110),(R Z321 u8 8),(R Z321 u8 8)⟩,(R Z1470 u25 25),Z2864,(R (R Z4808 u8 8) u72 72)⟩,⟨⟨(R u74 Z709 74),(R (R Z7386 u46 46) u110 110),(R u74 Z709 74),(R u74 Z709 74)⟩,Z1655,(R Z3210 u110 110),Z5067⟩,⟨⟨Z933,(R (R (R (R Z7572 u21 21) u46 46) u85 85) u110 110),Z933,Z933⟩,(R u44 Z2230 44),Z3441,Z5405⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z6823 u46 46) u110 110),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z1202,Z2652,Z3868⟩,⟨⟨(R u74 Z504 74),(R (R Z7082 u21 21) u85 85),(R u74 Z504 74),(R u74 Z504 74)⟩,Z1526,(R u121 Z2933 121),(R (R (R Z4845 u8 8) u72 72) u120 120)⟩,⟨⟨Z761,(R (R Z7420 u21 21) u85 85),Z761,Z761⟩,Z1856,Z3269,(R Z5098 u120 120)⟩,⟨⟨Z985,(R (R Z7593 u21 21) u85 85),Z985,Z985⟩,(R Z2406 u39 39),Z3551,Z5737⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z6888 u21 21) u85 85),(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1252 u72 72) u120 120),(R Z2699 u120 120),(R (R Z4762 u8 8) u72 72)⟩,⟨⟨Z560,Z7136,Z560,Z560⟩,(R u27 Z1570 27),(R u121 Z2979 121),(R (R (R Z4866 u8 8) u36 36) u72 72)⟩,⟨⟨(R Z801 u8 8),Z7484,(R Z801 u8 8),(R Z801 u8 8)⟩,Z2011,Z3296,(R Z5151 u36 36)⟩,⟨⟨Z1029,(R (R Z7627 u21 21) u85 85),Z1029,Z1029⟩,(R u57 Z2490 57),Z3642,Z5799⟩⟩,⟨⟨⟨Z191,(R (R Z6953 u46 46) u110 110),Z191,Z191⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R (R Z2802 u102 102) u117 117) u120 120),(R (R Z4783 u8 8) u72 72)⟩,⟨⟨Z647,(R (R Z7324 u21 21) u85 85),Z647,Z647⟩,Z1632,(R u121 Z3132 121),(R (R Z4891 u8 8) u72 72)⟩,⟨⟨(R (R Z878 u85 85) u89 89),(R (R Z7525 u46 46) u110 110),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,(R u44 Z2131 44),Z3351,(R Z5187 u120 120)⟩,⟨⟨Z1111,Z7727,Z1111,Z1111⟩,Z2574,Z3750,Z6719⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z6803,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1167,(R (R Z7835 u46 46) u110 110),Z1167,Z1167⟩,(R u35 Z2613 35),Z3823⟩,⟨⟨(R u103 Z346 103),(R (R Z7026 u46 46) u110 110),(R u103 Z346 103),(R u103 Z346 103)⟩,(R (R Z1495 u85 85) u89 89),Z2869,(R (R Z4812 u8 8) u72 72)⟩,⟨⟨Z726,Z7403,Z726,Z726⟩,Z1712,(R Z3234 u59 59),(R Z5078 u36 36)⟩,⟨⟨(R u27 Z941 27),(R (R Z7576 u21 21) u85 85),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u44 Z2239 44),Z3465,Z5411⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z6844,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R Z1222 u8 8),Z2660,Z3879⟩,⟨⟨(R u74 Z509 74),(R (R Z7096 u21 21) u85 85),(R u74 Z509 74),(R u74 Z509 74)⟩,Z1537,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z4852 u8 8) u72 72)⟩,⟨⟨Z772,(R (R Z7438 u46 46) u110 110),Z772,Z772⟩,(R (R Z1865 u99 99) u108 108),Z3273,Z5103⟩,⟨⟨Z1002,(R (R Z7607 u21 21) u85 85),Z1002,Z1002⟩,(R u44 Z2441 44),Z3589,Z5751⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z6917,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,(R u74 Z1347 74),Z2753,(R (R Z4766 u8 8) u72 72)⟩,⟨⟨(R u74 Z592 74),(R (R Z7161 u46 46) u110 110),(R u74 Z592 74),(R u74 Z592 74)⟩,(R u91 Z1585 91),(R u44 Z3069 44),(R (R Z4874 u8 8) u72 72)⟩,⟨⟨Z815,(R (R Z7490 u21 21) u85 85),Z815,Z815⟩,(R (R (R Z2035 u8 8) u38 38) u39 39),Z3303,Z5165⟩,⟨⟨Z1034,(R (R Z7632 u21 21) u85 85),Z1034,Z1034⟩,Z2541,Z3649,Z5851⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R (R (R Z6965 u21 21) u46 46) u85 85) u110 110),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,(R u27 Z1403 27),Z2813,(R (R Z4793 u8 8) u72 72)⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z7330 u21 21) u85 85),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,Z1641,Z3158,(R (R (R Z4899 u8 8) u72 72) u120 120)⟩,⟨⟨Z896,(R (R Z7553 u46 46) u110 110),Z896,Z896⟩,Z2170,Z3359,Z5192⟩,⟨⟨Z1132,(R (R Z7755 u46 46) u110 110),Z1132,Z1132⟩,Z2581,Z3756,Z6736⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z6808 u21 21) u85 85),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1182,(R (R Z7839 u46 46) u110 110),Z1182,Z1182⟩,(R Z2642 u123 123),Z3835⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z7033,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,Z1504,Z2873,(R (R (R Z4822 u8 8) u72 72) u120 120)⟩,⟨⟨Z739,Z7409,Z739,Z739⟩,Z1752,(R Z3260 u123 123),Z5085⟩,⟨⟨(R u91 Z967 91),(R (R Z7583 u21 21) u85 85),(R u91 Z967 91),(R u91 Z967 91)⟩,Z2382,Z3510,(R Z5470 u36 36)⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),(R (R Z6869 u46 46) u110 110),(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,Z1228,Z2676,Z3883⟩,⟨⟨(R u27 Z522 27),(R (R Z7103 u21 21) u85 85),(R u27 Z522 27),(R u27 Z522 27)⟩,Z1547,(R u57 Z2952 57),(R (R Z4857 u8 8) u72 72)⟩,⟨⟨Z776,Z7445,Z776,Z776⟩,(R Z1870 u108 108),Z3277,(R Z5128 u36 36)⟩,⟨⟨Z1016,(R (R (R (R Z7618 u21 21) u46 46) u85 85) u110 110),Z1016,Z1016⟩,(R u44 Z2453 44),Z3616,(R Z5774 u36 36)⟩⟩,⟨⟨⟨Z175,Z6928,Z175,Z175⟩,(R u27 Z1363 27),Z2768,(R (R Z4770 u8 8) u72 72)⟩,⟨⟨(R u74 Z603 74),Z7303,(R u74 Z603 74),(R u74 Z603 74)⟩,(R u91 Z1592 91),(R (R Z3101 u108 108) u123 123),(R (R Z4883 u8 8) u72 72)⟩,⟨⟨(R Z825 u72 72),(R (R Z7497 u21 21) u85 85),(R Z825 u72 72),(R Z825 u72 72)⟩,(R (R (R Z2063 u72 72) u102 102) u120 120),(R Z3314 u120 120),Z5177⟩,⟨⟨Z1039,(R (R Z7673 u46 46) u110 110),Z1039,Z1039⟩,Z2557,Z3665,Z5856⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z6969 u21 21) u85 85),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,(R u91 Z1423 91),(R Z2827 u39 39),(R (R Z4797 u8 8) u72 72)⟩,⟨⟨Z679,Z7349,Z679,Z679⟩,Z1647,Z3186,Z5021⟩,⟨⟨Z920,Z7557,Z920,Z920⟩,(R (R (R Z2217 u99 99) u108 108) u123 123),Z3378,Z5361⟩,⟨⟨Z1136,Z7762,Z1136,Z1136⟩,Z2586,Z3780,Z6747⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z6789,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z1141,(R (R Z7804 u46 46) u110 110),Z1141,Z1141⟩,Z2591,Z3810⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z7010 u46 46) u110 110),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,(R u91 Z1429 91),Z2861,(R (R Z4805 u8 8) u72 72)⟩,⟨⟨(R u74 Z702 74),(R (R Z7383 u46 46) u110 110),(R u74 Z702 74),(R u74 Z702 74)⟩,Z1652,(R Z3207 u110 110),Z5039⟩,⟨⟨Z930,(R (R Z7567 u21 21) u85 85),Z930,Z930⟩,(R u44 Z2226 44),Z3388,Z5401⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z6816 u21 21) u85 85),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1199,Z2648,Z3860⟩,⟨⟨(R u74 Z498 74),(R (R Z7076 u46 46) u110 110),(R u74 Z498 74),(R u74 Z498 74)⟩,Z1513,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z4838 u8 8) u72 72)⟩,⟨⟨Z754,(R (R (R (R Z7417 u21 21) u46 46) u85 85) u110 110),Z754,Z754⟩,(R (R (R u35 (R Z1786 u33 33) 35) u36 36) u39 39),Z3266,Z5093⟩,⟨⟨(R u91 Z979 91),(R (R Z7589 u21 21) u85 85),(R u91 Z979 91),(R u91 Z979 91)⟩,Z2398,Z3546,Z5693⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6874,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1249 u120 120),(R Z2695 u120 120),(R (R (R Z4758 u8 8) u36 36) u72 72)⟩,⟨⟨(R u91 Z555 91),(R (R Z7122 u46 46) u110 110),(R u91 Z555 91),(R u91 Z555 91)⟩,(R u27 Z1564 27),(R u121 Z2976 121),(R (R (R Z4863 u8 8) u36 36) u72 72)⟩,⟨⟨Z784,(R (R Z7475 u46 46) u110 110),Z784,Z784⟩,(R u103 (R u101 Z1998 101) 103),Z3283,Z5135⟩,⟨⟨Z1026,(R (R Z7623 u21 21) u85 85),Z1026,Z1026⟩,(R (R Z2484 u108 108) u110 110),Z3635,(R (R Z5783 u36 36) u120 120)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z6941,(R Z188 u72 72),(R Z188 u72 72)⟩,(R u91 Z1387 91),(R Z2779 u38 38),(R (R (R Z4780 u8 8) u72 72) u120 120)⟩,⟨⟨Z621,(R (R Z7320 u21 21) u85 85),Z621,Z621⟩,Z1629,(R u57 Z3112 57),(R (R Z4888 u8 8) u72 72)⟩,⟨⟨(R u65 Z859 65),Z7507,(R u65 Z859 65),(R u65 Z859 65)⟩,(R (R Z2112 u97 97) u109 109),Z3322,Z5182⟩,⟨⟨Z1108,(R (R Z7719 u46 46) u110 110),Z1108,Z1108⟩,Z2565,Z3692,(R Z5871 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6795,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1148,Z7810,Z1148,Z1148⟩,(R u35 Z2600 35),Z3817⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z7023 u46 46) u110 110),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,(R (R Z1473 u21 21) u25 25),Z2865,(R (R (R Z4809 u8 8) u72 72) u120 120)⟩,⟨⟨Z711,Z7388,Z711,Z711⟩,Z1656,Z3211,Z5072⟩,⟨⟨Z934,(R (R Z7573 u21 21) u85 85),Z934,Z934⟩,(R u44 Z2233 44),Z3443,(R Z5408 u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z6833 u46 46) u110 110),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1205,Z2654,Z3873⟩,⟨⟨(R u74 Z506 74),Z7087,(R u74 Z506 74),(R u74 Z506 74)⟩,Z1527,(R u121 Z2939 121),(R (R Z4846 u8 8) u72 72)⟩,⟨⟨Z764,(R (R Z7421 u21 21) u85 85),Z764,Z764⟩,Z1857,Z3270,Z5099⟩,⟨⟨Z989,(R (R Z7594 u21 21) u85 85),Z989,Z989⟩,(R Z2431 u109 109),Z3572,(R Z5747 u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z6895 u46 46) u110 110),(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1253 u72 72) u120 120),(R u37 Z2703 37),(R (R Z4763 u8 8) u72 72)⟩,⟨⟨Z565,(R (R Z7158 u46 46) u110 110),Z565,Z565⟩,(R u27 Z1571 27),(R u121 Z2980 121),(R (R (R Z4867 u8 8) u36 36) u72 72)⟩,⟨⟨(R Z803 u8 8),Z7486,(R Z803 u8 8),(R Z803 u8 8)⟩,(R (R (R Z2032 u36 36) u38 38) u39 39),Z3297,(R Z5155 u36 36)⟩,⟨⟨Z1031,(R (R Z7628 u21 21) u85 85),Z1031,Z1031⟩,(R u121 Z2516 121),Z3644,Z5818⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z6959 u21 21) u85 85),(R Z192 u72 72),(R Z192 u72 72)⟩,(R u27 Z1399 27),(R (R (R Z2803 u102 102) u117 117) u120 120),(R (R Z4784 u8 8) u72 72)⟩,⟨⟨(R Z665 u69 69),(R (R (R (R Z7326 u21 21) u46 46) u85 85) u110 110),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1634,(R u121 Z3138 121),(R (R (R Z4894 u8 8) u72 72) u120 120)⟩,⟨⟨Z883,(R (R Z7540 u46 46) u110 110),Z883,Z883⟩,(R u74 Z2152 74),Z3352,(R Z5188 u120 120)⟩,⟨⟨Z1112,Z7743,Z1112,Z1112⟩,Z2577,Z3752,(R (R Z6725 u46 46) u110 110)⟩⟩⟩,⟨⟨⟨⟨Z35,Z6805,Z35,Z35⟩,⟨(R Z1170 u21 21),(R (R Z7836 u46 46) u110 110),(R Z1170 u21 21),(R Z1170 u21 21)⟩,(R Z2616 u59 59),Z3824⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z7027,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,(R (R Z1499 u85 85) u89 89),Z2870,(R (R Z4814 u8 8) u72 72)⟩,⟨⟨Z728,(R (R Z7405 u46 46) u110 110),Z728,Z728⟩,(R (R (R Z1733 u33 33) u36 36) u38 38),Z3241,Z5082⟩,⟨⟨(R u27 Z945 27),(R (R Z7578 u21 21) u85 85),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u44 Z2242 44),Z3475,(R Z5412 u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6847,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1224 u8 8),Z2662,Z3880⟩,⟨⟨(R u74 Z510 74),(R (R Z7097 u21 21) u85 85),(R u74 Z510 74),(R u74 Z510 74)⟩,Z1538,(R u57 Z2947 57),(R (R Z4853 u8 8) u72 72)⟩,⟨⟨Z773,Z7440,Z773,Z773⟩,(R (R Z1866 u99 99) u108 108),Z3274,(R Z5105 u36 36)⟩,⟨⟨Z1005,(R (R Z7608 u21 21) u85 85),Z1005,Z1005⟩,(R u44 Z2442 44),Z3603,(R Z5763 u36 36)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z6919 u21 21) u85 85),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,(R u74 Z1350 74),Z2754,(R (R Z4767 u8 8) u72 72)⟩,⟨⟨(R u74 Z593 74),Z7167,(R u74 Z593 74),(R u74 Z593 74)⟩,(R u91 Z1586 91),(R Z3074 u59 59),(R (R Z4875 u8 8) u72 72)⟩,⟨⟨Z819,(R (R Z7491 u21 21) u85 85),Z819,Z819⟩,(R (R (R Z2036 u8 8) u36 36) u39 39),Z3306,Z5171⟩,⟨⟨Z1035,(R (R Z7646 u46 46) u110 110),Z1035,Z1035⟩,Z2547,Z3651,(R Z5853 u120 120)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z6966 u21 21) u85 85),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,Z1420,Z2815,(R (R Z4794 u8 8) u72 72)⟩,⟨⟨Z671,Z7333,Z671,Z671⟩,Z1642,Z3173,(R (R (R Z4900 u8 8) u72 72) u120 120)⟩,⟨⟨Z911,(R (R Z7554 u46 46) u110 110),Z911,Z911⟩,(R u44 (R u35 Z2172 35) 44),Z3372,Z5199⟩,⟨⟨Z1133,(R (R Z7756 u46 46) u110 110),Z1133,Z1133⟩,Z2582,Z3757,Z6737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z6810 u21 21) u85 85),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1183,(R (R Z7840 u46 46) u110 110),Z1183,Z1183⟩,(R (R Z2644 u99 99) u123 123),Z3839⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z7062 u46 46) u110 110),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,Z1507,Z2875,(R (R Z4824 u8 8) u72 72)⟩,⟨⟨Z747,Z7410,Z747,Z747⟩,(R (R Z1760 u97 97) u102 102),(R Z3262 u123 123),Z5086⟩,⟨⟨(R u91 Z970 91),(R (R Z7584 u21 21) u85 85),(R u91 Z970 91),(R u91 Z970 91)⟩,Z2383,Z3536,(R Z5543 u36 36)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z6870 u46 46) u110 110),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1229,Z2677,(R (R Z4752 u8 8) u72 72)⟩,⟨⟨(R u27 Z524 27),(R (R Z7104 u21 21) u85 85),(R u27 Z524 27),(R u27 Z524 27)⟩,Z1550,(R u57 Z2954 57),(R (R Z4858 u8 8) u72 72)⟩,⟨⟨Z777,(R (R Z7447 u46 46) u110 110),Z777,Z777⟩,(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u39 39),Z3278,Z5129⟩,⟨⟨Z1018,(R (R (R (R Z7619 u21 21) u46 46) u85 85) u110 110),Z1018,Z1018⟩,(R u44 Z2454 44),Z3619,(R (R Z5775 u36 36) u120 120)⟩⟩,⟨⟨⟨Z176,Z6930,Z176,Z176⟩,(R (R u27 (R Z1377 u25 25) 27) u59 59),Z2771,(R (R (R Z4774 u8 8) u36 36) u72 72)⟩,⟨⟨(R u74 Z605 74),Z7305,(R u74 Z605 74),(R u74 Z605 74)⟩,(R u91 Z1596 91),(R (R Z3102 u108 108) u123 123),(R (R Z4884 u8 8) u72 72)⟩,⟨⟨Z826,(R (R Z7498 u21 21) u85 85),Z826,Z826⟩,(R u57 Z2070 57),(R Z3315 u120 120),Z5178⟩,⟨⟨Z1040,(R (R Z7674 u46 46) u110 110),Z1040,Z1040⟩,Z2558,Z3670,(R Z5857 u120 120)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z6976 u46 46) u110 110),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,(R u91 Z1424 91),(R Z2829 u39 39),(R (R Z4799 u8 8) u72 72)⟩,⟨⟨Z685,Z7354,Z685,Z685⟩,Z1648,Z3193,Z5022⟩,⟨⟨Z922,Z7558,Z922,Z922⟩,(R (R Z2219 u108 108) u123 123),Z3380,(R Z5376 u36 36)⟩,⟨⟨Z1137,Z7763,Z1137,Z1137⟩,Z2587,Z3784,(R (R Z6773 u46 46) u110 110)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17846 ok17846)
