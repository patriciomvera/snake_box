import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s39748 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195179) (lf 129757136912476) (lf 57349)) (node (lf 6912598055) (lf 9150611964845915668504) (lf 6912598055) (lf 6912598055)) (node (lf 57729259986953) (lf 12013797408) (lf 57729259986953) (lf 57729259986953)) (node (lf 110621361578709332567834702) (lf 999876090070286348) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 147336437276676) (lf 3277151) (lf 147336437276676) (lf 147336437276676)) (node (lf 1071961176664227982) (lf 9371810772940340330536) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 122609976533143) (lf 1153057308252569680) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023635) (lf 1071934784022577166) (lf 2023635) (lf 2023635))) (node (node (lf 14429659287) (lf 136349643374616) (lf 14429659287) (lf 14429659287)) (node (lf 8120639541) (lf 9371972905825460846638) (lf 8120639541) (lf 8120639541)) (node (lf 1144037465621479582) (lf 5903624711100845686792) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 114852675792889672658288700) (lf 891800694129475616) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506840682637) (lf 123157785346106) (lf 121506840682637) (lf 121506840682637)) (node (lf 17114341567) (lf 98415418343432) (lf 17114341567) (lf 17114341567)) (node (lf 57731273498665) (lf 1071931485487693832) (lf 57731273498665) (lf 57731273498665)) (node (lf 141304224751857) (lf 8707755018878469062716) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1409359877) (lf 3506487) (lf 9445732885811436437596) (lf 1409359877)) (node (lf 7046766601) (lf 1008900885000749084) (lf 7046766601) (lf 7046766601)) (node (lf 6376005711) (lf 1112503468981616688) (lf 6376005711) (lf 6376005711)) (node (lf 1144046262788341934) (lf 8707529813608332689422) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 9961593105864873598982) (lf 3211631) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 132503030849705) (lf 9150666016837537234984) (lf 132503030849705) (lf 132503030849705)) (node (lf 16846151899) (lf 16577839214) (lf 16846151899) (lf 16846151899)) (node (lf 16980582645) (lf 8781442893991406600212) (lf 16980582645) (lf 16980582645))) (node (node (lf 88520954912905) (lf 109961766567966) (lf 88520954912905) (lf 88520954912905)) (node (lf 9150449853405299277976) (lf 9150666030031676768320) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123710025212065) (lf 8191075019440519381000) (lf 123710025212065) (lf 123710025212065)) (node (lf 9445872513900345000124) (lf 140748226822176) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10805829775) (lf 136352864600136) (lf 10805829775) (lf 10805829775)) (node (lf 96718788228421268288241696) (lf 12013633548) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66527500509225) (lf 7674512144379207122956) (lf 66527500509225) (lf 66527500509225)) (node (lf 3227907) (lf 936857581124190278) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1543626759) (lf 3162439) (lf 1543626759) (lf 1543626759)) (node (lf 103915728511117) (lf 864785697058848798) (lf 103915728511117) (lf 103915728511117)) (node (lf 132506252353737) (lf 16577429564) (lf 132506252353737) (lf 132506252353737)) (node (lf 70926084186193) (lf 8707655914397899292686) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1728659) (lf 3506553) (lf 1728659) (lf 1728659)) (node (lf 1466531) (lf 864793394579767354) (lf 1466531) (lf 1466531)) (node (lf 121510733455517) (lf 129754385449064) (lf 121510733455517) (lf 121510733455517)) (node (lf 2023655) (lf 8707800032884510294036) (lf 2023655) (lf 2023655))) (node (node (lf 14698373279) (lf 136350717116456) (lf 14698373279) (lf 14698373279)) (node (lf 11658900736126696767516) (lf 9372081019704308629600) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 15772459235) (lf 8781496930589865377800) (lf 15772459235) (lf 15772459235)) (node (lf 140203773386943) (lf 8117459201921619902512) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 53328528793625) (lf 138553766936676) (lf 53328528793625) (lf 53328528793625)) (node (lf 9445602264933595545776) (lf 891811142040076302) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1941613) (lf 96766418878476) (lf 1941613) (lf 1941613)) (node (lf 3244301) (lf 8707863110767084290118) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740205143286557491204) (lf 3293521) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4228243471) (lf 8412499016312405999656) (lf 4228243471) (lf 4228243471)) (node (lf 1744981) (lf 1112519963132674118) (lf 1744981) (lf 1744981)) (node (lf 141303419117745) (lf 8191291195521168441358) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 117108525703317) (lf 1080947480969371672) (lf 117108525703317) (lf 117108525703317)) (node (lf 1515671) (lf 1117018063457157220) (lf 1515671) (lf 1515671)) (node (lf 69825364451415) (lf 8190984947447971807240) (lf 69825364451415) (lf 69825364451415)) (node (lf 17114833147) (lf 8781713109969049321492) (lf 17114833147) (lf 17114833147))) (node (node (lf 51131384569869) (lf 102266258800686) (lf 51131384569869) (lf 51131384569869)) (node (lf 7084401006900703232156) (lf 846775145363636232) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1892455) (lf 120955406614536) (lf 1892455) (lf 1892455)) (node (lf 70927023611969) (lf 140749300564016) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 123708011454617) (lf 8264898033328603856920) (lf 123708011454617) (lf 123708011454617)) (node (lf 1630279) (lf 891811142442729492) (lf 1630279) (lf 1630279)) (node (lf 132507057823917) (lf 114358605185036) (lf 132507057823917) (lf 132507057823917)) (node (lf 3375385) (lf 990906274210873424) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 548871) (lf 3440943) (lf 129757271130206) (lf 548871)) (node (lf 15503532199) (lf 9150666008041444212760) (lf 15503532199) (lf 15503532199)) (node (lf 13490512009) (lf 98417028956192) (lf 13490512009) (lf 13490512009)) (node (lf 132507192090855) (lf 1062926485121990668) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 95118293049477) (lf 3457381) (lf 95118293049477) (lf 95118293049477)) (node (lf 62126769446959) (lf 9150485872852442087464) (lf 62126769446959) (lf 62126769446959)) (node (lf 1108007568553853078) (lf 16577708126) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056371) (lf 6936696429023057936404) (lf 2056371) (lf 2056371))) (node (node (lf 14429642887) (lf 11544002588) (lf 14429642887) (lf 14429642887)) (node (lf 3825541145) (lf 8486403092794760036404) (lf 3825541145) (lf 3825541145)) (node (lf 53332690051153) (lf 81372987424776) (lf 53332690051153) (lf 53332690051153)) (node (lf 139105067049149) (lf 114359947362336) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121508719730837) (lf 109964048269376) (lf 121508719730837) (lf 121508719730837)) (node (lf 12819226783) (lf 1071955126732570632) (lf 12819226783) (lf 12819226783)) (node (lf 66527500755017) (lf 5460875833932270125068) (lf 66527500755017) (lf 66527500755017)) (node (lf 141303956250849) (lf 120958896275516) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 172037) (lf 3506491) (lf 8781713149551467921500) (lf 172037)) (node (lf 101716705222793) (lf 7896017197248293535772) (lf 101716705222793) (lf 101716705222793)) (node (lf 7449731143) (lf 16577331248) (lf 7449731143) (lf 7449731143)) (node (lf 70926084202605) (lf 7305631307199385174030) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 11678113926) (lf 3342703) (lf 11678113926) (lf 11678113926)) (node (lf 132504104607917) (lf 9372062974519473537064) (lf 132504104607917) (lf 132504104607917)) (node (lf 1810525) (lf 135804450832476) (lf 1810525) (lf 1810525)) (node (lf 16980549861) (lf 846758100785922068) (lf 16980549861) (lf 16980549861))) (node (node (lf 6789122479188201341064) (lf 11544100904) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16845873339) (lf 9372062987713613070400) (lf 16845873339) (lf 16845873339)) (node (lf 141302345474257) (lf 7674638242969750470664) (lf 141302345474257) (lf 141302345474257)) (node (lf 2089087) (lf 9445723845626832846880) (lf 2089087) (lf 2089087))) (node (node (lf 122606352326807) (lf 126458199326806) (lf 122606352326807) (lf 122606352326807)) (node (lf 141300197744801) (lf 999897532962947084) (lf 141300197744801) (lf 141300197744801)) (node (lf 1925227) (lf 9445399575458545303564) (lf 1925227) (lf 1925227)) (node (lf 3326211) (lf 120959567364166) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10134560903) (lf 3342663) (lf 10134560903) (lf 10134560903)) (node (lf 103365905588364) (lf 864785697729937448) (lf 103365905588364) (lf 103365905588364)) (node (lf 16107962577) (lf 135802303348796) (lf 16107962577) (lf 16107962577)) (node (lf 70926084153393) (lf 8117414147233648443406) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 29139004465171) (lf 3416479) (lf 29139004465171) (lf 29139004465171)) (node (lf 4094074901) (lf 1135012670757371968) (lf 4094074901) (lf 4094074901)) (node (lf 139103322218653) (lf 1071986465699643500) (lf 139103322218653) (lf 139103322218653)) (node (lf 13872528070710259515448) (lf 122055723565076) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 119859250954386) (lf 12081004596) (lf 119859250954386) (lf 119859250954386)) (node (lf 103916399665309) (lf 9150666050922397696102) (lf 103916399665309) (lf 103916399665309)) (node (lf 15772442787) (lf 8191246156226359771144) (lf 15772442787) (lf 15772442787)) (node (lf 9445881518900173848766) (lf 8781541988576371720240) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10625756950164884652056) (lf 139653412798566) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9445602263833815416992) (lf 9529876494) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 13429788193594314408036) (lf 103363488743436) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162383) (lf 1071965570348154950) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9740205152083657170948) (lf 3424599) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 97318524477583) (lf 9371729708147047514152) (lf 97318524477583) (lf 97318524477583)) (node (lf 14295916693) (lf 13960110160) (lf 14295916693) (lf 14295916693)) (node (lf 9445818464107209818288) (lf 9445669792535699652622) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 7822122132367603810436) (lf 1135006070465912884) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1466519) (lf 1135033561478299750) (lf 1466519) (lf 1466519)) (node (lf 105785658228184424664121374) (lf 5460875831733246869512) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 17114816747) (lf 8117360113933724549152) (lf 17114816747) (lf 17114816747))) (node (node (lf 12684894365) (lf 126455514972206) (lf 12684894365) (lf 12684894365)) (node (lf 9298010295745849426076) (lf 936823494652878856) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 108203214782563847118798886) (lf 130851011411976) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 70926889525313) (lf 8781641067768174051376) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 1008911880453079196) (lf 810742501127651352) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 98530627489893313900199942) (lf 999897533499818004) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1080994218402152620) (lf 8707800028486463782924) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3440927) (lf 999913473465630800) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204357) (lf 3309873) (lf 15972810856) (lf 1204357)) (node (lf 15503581351) (lf 8412471988117571960860) (lf 15503581351) (lf 15503581351)) (node (lf 745551) (lf 1112519960582537248) (lf 745551) (lf 745551)) (node (lf 140203907735727) (lf 5903624714399380570126) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11544002701) (lf 3309929) (lf 11544002701) (lf 11544002701)) (node (lf 1369155862660497448) (lf 8486529186987256873000) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 6376087635) (lf 2023528) (lf 6376087635) (lf 6376087635)) (node (lf 9224480056518695862450) (lf 8117288049742616723476) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 18143619751945) (lf 105563585773596) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416622745) (lf 9298167921729048674362) (lf 12416622745) (lf 12416622745)) (node (lf 53332689952801) (lf 8707529810309797806088) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304224653501) (lf 8707800039481580060704) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 18144022421519) (lf 131954281152576) (lf 18144022421519) (lf 18144022421519)) (node (lf 35738356260897) (lf 806225706555179020) (lf 35738356260897) (lf 35738356260897)) (node (lf 62129454227529) (lf 7674485122781442850828) (lf 62129454227529) (lf 62129454227529)) (node (lf 9482770506747171700960) (lf 130854501072956) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 10000375941) (lf 3277117) (lf 1153043558988316766) (lf 10000375941)) (node (lf 101166412513416) (lf 8486367050803601473564) (lf 101166412513416) (lf 101166412513416)) (node (lf 7449731087) (lf 1112518862144634928) (lf 7449731087) (lf 7449731087)) (node (lf 62129856913489) (lf 8191075022739054264334) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1543675923) (lf 3424627) (lf 1543675923) (lf 1543675923)) (node (lf 1080969475564880044) (lf 1116988376643207214) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12839366271999406669852) (lf 1153057309057876060) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16443547829) (lf 8191246162823429537812) (lf 16443547829) (lf 16443547829))) (node (node (lf 828750302635278472) (lf 105564391079976) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 35738222026781) (lf 8855473093253559795784) (lf 35738222026781) (lf 35738222026781)) (node (lf 1153045214564942032) (lf 792708308187611144) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 115457138711704186634747966) (lf 9445732852826087604256) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10671546511) (lf 126458870415456) (lf 10671546511) (lf 10671546511)) (node (lf 106115557105825) (lf 135799082123276) (lf 106115557105825) (lf 106115557105825)) (node (lf 909419) (lf 87970325725196) (lf 909419) (lf 909419)) (node (lf 3178761) (lf 130855172161606) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208351879) (lf 3244363) (lf 11208351879) (lf 11208351879)) (node (lf 129754989961356) (lf 1035922483570327592) (lf 129754989961356) (lf 129754989961356)) (node (lf 5839151123) (lf 990900781685899334) (lf 5839151123) (lf 5839151123)) (node (lf 132507192107217) (lf 8117459183229922230286) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 83418980732527781374738436) (lf 3383707) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1098981675520925874) (lf 1080980470345105492) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 9298167940976811344028) (lf 5460866824533992112136) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 136905708437688) (lf 140747421515796) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 33537319477269) (lf 15033794656) (lf 33537319477269) (lf 33537319477269)) (node (lf 139100906021021) (lf 9372081028500401651824) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315693667) (lf 9445624753240890982408) (lf 7315693667) (lf 7315693667)) (node (lf 70927023841393) (lf 936845486496284720) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 88521357631641) (lf 138555109113976) (lf 88521357631641) (lf 88521357631641)) (node (lf 14295834757) (lf 990890333842407438) (lf 14295834757) (lf 14295834757)) (node (lf 1639378441600868452) (lf 7674737324360576057356) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3293455) (lf 9445804931310846591046) (lf 3293455) (lf 3293455)))) (node (node (node (lf 110512261243017) (lf 3178845) (lf 110512261243017) (lf 110512261243017)) (node (lf 131403519221903) (lf 9297969753449839362088) (lf 131403519221903) (lf 131403519221903)) (node (lf 16443416725) (lf 1112510068198965328) (lf 16443416725) (lf 16443416725)) (node (lf 111830139851395718072385586) (lf 129751902421006) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7822230220957885309060) (lf 11543969816) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1368215) (lf 1144050656337707128) (lf 1368215) (lf 1368215)) (node (lf 140202833862871) (lf 7305550239107557474312) (lf 140202833862871) (lf 140202833862871)) (node (lf 16846119099) (lf 7305757417884556427296) (lf 16846119099) (lf 16846119099))) (node (node (lf 14832345237) (lf 139649654702126) (lf 14832345237) (lf 14832345237)) (node (lf 8523358271) (lf 9127223304) (lf 8523358271) (lf 8523358271)) (node (lf 1108016365720846534) (lf 8707854069482969071624) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 70926620958785) (lf 1062946276331290672) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 6778429481) (lf 1135001674298916888) (lf 6778429481) (lf 6778429481)) (node (lf 126458200129735) (lf 1112518860265586708) (lf 126458200129735) (lf 126458200129735)) (node (lf 1957999) (lf 122055186694156) (lf 1957999) (lf 1957999)) (node (lf 3277089) (lf 1062963868517335120) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1335443) (lf 3359031) (lf 140753461313646) (lf 1335443)) (node (lf 3825606697) (lf 810742501396086812) (lf 3825606697) (lf 3825606697)) (node (lf 1486246157188972610) (lf 1112497971423395888) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 140203773452463) (lf 81373390077966) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1215997190170861574) (lf 3260781) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 97318524526761) (lf 8855473075661373751336) (lf 97318524526761) (lf 97318524526761)) (node (lf 14832853203) (lf 16577822828) (lf 14832853203) (lf 14832853203)) (node (lf 8121131061) (lf 9445453623052120358932) (lf 8121131061) (lf 8121131061))) (node (node (lf 10330428896601853558792) (lf 126454307012636) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16711688377) (lf 9298167925027583557696) (lf 16711688377) (lf 16711688377)) (node (lf 70925010313249) (lf 7305631303900850290696) (lf 70925010313249) (lf 70925010313249)) (node (lf 139104664395965) (lf 122056528871456) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 52228882882575) (lf 117661166649416) (lf 52228882882575) (lf 52228882882575)) (node (lf 70922862567457) (lf 1112492471449255948) (lf 70922862567457) (lf 70922862567457)) (node (lf 57731139051561) (lf 5903624713299868942348) (lf 57731139051561) (lf 57731139051561)) (node (lf 9482770504547611443392) (lf 1071960072790016060) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 1006706695) (lf 3408193) (lf 1153051255569743976) (lf 1006706695)) (node (lf 19999309870) (lf 8855473069064303984668) (lf 19999309870) (lf 19999309870)) (node (lf 1513262256791076936) (lf 1112497972228702268) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 62129856716849) (lf 96766553096206) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1220755) (lf 3252619) (lf 1220755) (lf 1220755)) (node (lf 483379) (lf 1080962878159061044) (lf 483379) (lf 483379)) (node (lf 123709890978005) (lf 135804585050206) (lf 123709890978005) (lf 123709890978005)) (node (lf 974951) (lf 114359142055956) (lf 974951) (lf 974951))) (node (node (lf 14698143901) (lf 123156577386536) (lf 14698143901) (lf 14698143901)) (node (lf 68723570860061) (lf 9371981940512506298464) (lf 68723570860061) (lf 68723570860061)) (node (lf 1153045214564843680) (lf 103363220307976) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 141304358887647) (lf 8781713116566119088160) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 122608365592719) (lf 139653010145376) (lf 122608365592719) (lf 122608365592719)) (node (lf 141300197695665) (lf 806225706689396750) (lf 141300197695665) (lf 141300197695665)) (node (lf 16846266603) (lf 8781370831999322030092) (lf 16846266603) (lf 16846266603)) (node (lf 3293449) (lf 8707854103567829532742) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7305658333200028598407) (lf 3178833) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3288719375) (lf 1144008874627416104) (lf 3288719375) (lf 3288719375)) (node (lf 14295916691) (lf 108863664488518) (lf 14295916691) (lf 14295916691)) (node (lf 132507191877809) (lf 8781541969884674048014) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 86321931657363) (lf 3277185) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730989123072213014) (lf 1080987067414872160) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1826911) (lf 7305541231908302716936) (lf 1826911) (lf 1826911)) (node (lf 8389615707) (lf 8781641052375011262484) (lf 8389615707) (lf 8389615707))) (node (node (lf 51131384602653) (lf 16644407416) (lf 51131384602653) (lf 51131384602653)) (node (lf 139101174472861) (lf 806225706286743560) (lf 139101174472861) (lf 139101174472861)) (node (lf 13134604257418583777378) (lf 936823496263729160) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 70927023808609) (lf 122057602613296) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 123705863954585) (lf 6641530511643681980440) (lf 123705863954585) (lf 123705863954585)) (node (lf 14228717700) (lf 1071955127135223822) (lf 14228717700) (lf 14228717700)) (node (lf 139104127639781) (lf 891789699013197836) (lf 139104127639781) (lf 139104127639781)) (node (lf 3522835) (lf 129756331606096) (lf 3522835) (lf 3522835)))) (node (node (node (lf 7379454317793297612932) (lf 3293533) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1071961176731410598) (lf 8412580081105698816040) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 52232641372183) (lf 135803645526096) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007251) (lf 8707854072781503954958) (lf 2007251) (lf 2007251))) (node (node (lf 5838725143) (lf 109961363914776) (lf 5838725143) (lf 5838725143)) (node (lf 1515577) (lf 8486403089496225153070) (lf 1515577) (lf 1515577)) (node (lf 140202699612319) (lf 8190993954647226564616) (lf 140202699612319) (lf 140202699612319)) (node (lf 70926889492541) (lf 7674737335355692335136) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 88521223348365) (lf 125356405981236) (lf 88521223348365) (lf 88521223348365)) (node (lf 8523341855) (lf 990890333439754248) (lf 8523341855) (lf 8523341855)) (node (lf 9076870067985174806694) (lf 8707863076682223829000) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141304359002337) (lf 108864268189756) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1315106070263562244) (lf 8855301930079440338968) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 126458200121478) (lf 1112497970349654048) (lf 126458200121478) (lf 126458200121478)) (node (lf 69826572574823) (lf 140746884644876) (lf 69826572574823) (lf 69826572574823)) (node (lf 3227941) (lf 9445795929609149972560) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 155653) (lf 3244331) (lf 130856648556636) (lf 155653)) (node (lf 11342766243) (lf 9298185917435860516888) (lf 11342766243) (lf 11342766243)) (node (lf 57729796874249) (lf 16577200160) (lf 57729796874249) (lf 57729796874249)) (node (lf 110620845065368920025317422) (lf 8707863078881247084556) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 17985282052) (lf 3318163) (lf 17985282052) (lf 17985282052)) (node (lf 1450033) (lf 8412616109902717845544) (lf 1450033) (lf 1450033)) (node (lf 1108007568553951430) (lf 14765416540) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023603) (lf 1152999578523205646) (lf 2023603) (lf 2023603))) (node (node (lf 14429642899) (lf 138548666662936) (lf 14429642899) (lf 14429642899)) (node (lf 4362543145) (lf 9150620984139798331438) (lf 4362543145) (lf 4362543145)) (node (lf 1144037465621446814) (lf 6493920521460625080328) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 141304224768237) (lf 8707755003485306273824) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 121508719763613) (lf 125356808634426) (lf 121508719763613) (lf 121508719763613)) (node (lf 12819325103) (lf 74774777495560) (lf 12819325103) (lf 12819325103)) (node (lf 66528037642343) (lf 1152996279988322312) (lf 66528037642343) (lf 66528037642343)) (node (lf 141304224751841) (lf 8781541995173441486908) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 73733) (lf 3522871) (lf 1062970465587101788) (lf 73733)) (node (lf 57727649128457) (lf 1080958479038808092) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449747535) (lf 11811577904) (lf 7449747535) (lf 7449747535)) (node (lf 1144045712696983726) (lf 8781316789903305113614) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 96217938911367) (lf 3260783) (lf 96217938911367) (lf 96217938911367)) (node (lf 132504104607919) (lf 9298239969427482083368) (lf 132504104607919) (lf 132504104607919)) (node (lf 1827035) (lf 17181335680) (lf 1827035) (lf 1827035)) (node (lf 16712114405) (lf 7305757411287486660628) (lf 16712114405) (lf 16712114405))) (node (node (lf 101715631349909) (lf 123155906297886) (lf 101715631349909) (lf 101715631349909)) (node (lf 1531963) (lf 9298239982621621616704) (lf 1531963) (lf 1531963)) (node (lf 141302345490641) (lf 720650714149552136) (lf 141302345490641) (lf 141302345490641)) (node (lf 9445872513899808129212) (lf 8191345248612301635616) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12819112095) (lf 138551887888456) (lf 12819112095) (lf 12819112095)) (node (lf 96718788228421268019740704) (lf 16577036300) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 108807751488355205487820840) (lf 81373255860236) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3252619) (lf 8707800060372300988486) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2617368583) (lf 3211591) (lf 2617368583) (lf 2617368583)) (node (lf 130304812916909) (lf 8855446048566051340318) (lf 130304812916909) (lf 130304812916909)) (node (lf 131956429430984) (lf 1112510066856788028) (lf 131956429430984) (lf 131956429430984)) (node (lf 70926084186161) (lf 8781442890692871716878) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1220629) (lf 3187075) (lf 1220629) (lf 1220629)) (node (lf 1466515) (lf 1135009372222488634) (lf 1466515) (lf 1466515)) (node (lf 139103053766813) (lf 130853897093224) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023639) (lf 8781587009179482718228) (lf 2023639) (lf 2023639))) (node (node (lf 102265185861778) (lf 138549740404776) (lf 102265185861778) (lf 102265185861778)) (node (lf 11658900736126696718364) (lf 8855473108646722584676) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 15369789603) (lf 7674737322161552801800) (lf 15369789603) (lf 15369789603)) (node (lf 9445881521099734106334) (lf 8191246178216592326704) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 35736342732825) (lf 131956831289446) (lf 35736342732825) (lf 35736342732825)) (node (lf 9445602264933595545760) (lf 1112497969141694478) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 68727060930667) (lf 8191147079233580695564) (lf 68727060930667) (lf 68727060930667)) (node (lf 3260685) (lf 8781650087062056714310) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9740205152082650513412) (lf 3342673) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7449600047) (lf 8486285992607378423848) (lf 7449600047) (lf 7449600047)) (node (lf 51132995624981) (lf 1153030368271532102) (lf 51132995624981) (lf 51132995624981)) (node (lf 1153054011731837136) (lf 936826794798612494) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 117110136316053) (lf 1134990677303123992) (lf 117110136316053) (lf 117110136316053)) (node (lf 2023609) (lf 1135032461966671972) (lf 2023609) (lf 2023609)) (node (lf 69825364353055) (lf 630578721601978376) (lf 69825364353055) (lf 69825364353055)) (node (lf 16980599019) (lf 7305703374689027883040) (lf 16980599019) (lf 16980599019))) (node (node (lf 10478164998020239958036) (lf 105564793733166) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 9298023808194401697964) (lf 1112492471180820488) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 61029942616135) (lf 122054918258696) (lf 61029942616135) (lf 61029942616135)) (node (lf 70926889590897) (lf 8191345257408394657840) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 864779649745649816) (lf 8412471985918548705304) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 56630687899719) (lf 936847138716516372) (lf 56630687899719) (lf 56630687899719)) (node (lf 139104396091565) (lf 8117504218126684389388) (lf 139104396091565) (lf 139104396091565)) (node (lf 3408153) (lf 8707854109065387671632) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 548883) (lf 3178801) (lf 130856782774366) (lf 548883)) (node (lf 11745419427) (lf 9298239960631389061144) (lf 11745419427) (lf 11745419427)) (node (lf 114912455614601) (lf 135800424300576) (lf 114912455614601) (lf 114912455614601)) (node (lf 140203907735787) (lf 1071933684510949388) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 94568470126724) (lf 3424615) (lf 94568470126724) (lf 94568470126724)) (node (lf 62126769446953) (lf 8855392010868080934952) (lf 62126769446953) (lf 62126769446953)) (node (lf 1794139) (lf 852019) (lf 1794139) (lf 1794139)) (node (lf 1859795) (lf 7305631310497920057364) (lf 1859795) (lf 1859795))) (node (node (lf 7895918115861830975622) (lf 95667980976156) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120639513) (lf 9298167918430513791028) (lf 8120639513) (lf 8120639513)) (node (lf 70925010329693) (lf 8117233999950018412552) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224719085) (lf 8117504229121800667168) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 121508719730829) (lf 123158187999296) (lf 121508719730829) (lf 121508719730829)) (node (lf 17114325167) (lf 1112519958971924488) (lf 17114325167) (lf 17114325167)) (node (lf 66527500754985) (lf 6493893502061884063756) (lf 66527500754985) (lf 66527500754985)) (node (lf 141303956250817) (lf 122058407919676) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 9463472261) (lf 3522875) (lf 9445804943405474496604) (lf 9463472261)) (node (lf 828759099802173576) (lf 8486313007608072929308) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 5302181903) (lf 98418102698032) (lf 5302181903) (lf 5302181903)) (node (lf 62129856946257) (lf 7674566188674247294990) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11678236815) (lf 3482023) (lf 11678236815) (lf 11678236815)) (node (lf 864788446912544936) (lf 9372080988917983051816) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 68725987057755) (lf 1071977669606621276) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980549845) (lf 7674737328758622568468) (lf 16980549845) (lf 16980549845))) (node (node (lf 720660063086346376) (lf 95668786282536) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1126004373065261234) (lf 8486529204579442917448) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 123709890896033) (lf 96766150443016) (lf 123709890896033) (lf 123709890896033)) (node (lf 70927023726687) (lf 999887085186564128) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 105014166282383) (lf 138552827412566) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115557171377) (lf 76972793683980) (lf 106115557171377) (lf 106115557171377)) (node (lf 7449976939) (lf 6936696424625011425292) (lf 7449976939) (lf 7449976939)) (node (lf 3514795) (lf 122059079008326) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208302727) (lf 3490121) (lf 11208302727) (lf 11208302727)) (node (lf 129754989985965) (lf 900814494748966952) (lf 129754989985965) (lf 129754989985965)) (node (lf 131956429430984) (lf 936857586157355078) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129454063665) (lf 846754802251038734) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 29139004497941) (lf 3441021) (lf 29139004497941) (lf 29139004497941)) (node (lf 93091568025198314593337364) (lf 1144019870012129344) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 139103053717661) (lf 1112519965682810988) (lf 139103053717661) (lf 139103053717661)) (node (lf 141303956283577) (lf 9932963860) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 119859250970770) (lf 12483657786) (lf 119859250970770) (lf 119859250970770)) (node (lf 139100906021045) (lf 9372026979807314968678) (lf 139100906021045) (lf 139100906021045)) (node (lf 1053968771944571042) (lf 891787499989942280) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 9408965512754617893054) (lf 114361021104176) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10625756967207516225564) (lf 136355548954736) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 581699) (lf 12013649934) (lf 581699) (lf 581699)) (node (lf 1639371844329750628) (lf 8117414146134136815628) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3211535) (lf 1153030364848783430) (lf 3211535) (lf 3211535)))) (node (node (node (lf 92919001325703) (lf 3490135) (lf 92919001325703) (lf 92919001325703)) (node (lf 131403519221927) (lf 6862999535715749363752) (lf 131403519221927) (lf 131403519221927)) (node (lf 16443482325) (lf 13959618640) (lf 16443482325) (lf 16443482325)) (node (lf 1153054011731607728) (lf 120955809267726) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 7822230220957885309074) (lf 1080987063388209219) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564839) (lf 1117024660526923888) (lf 1564839) (lf 1564839)) (node (lf 105785658228184424395685918) (lf 5903597689503081414664) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 17114816731) (lf 8191147090228696973344) (lf 17114816731) (lf 17114816731))) (node (node (lf 14832378013) (lf 131953073193006) (lf 14832378013) (lf 14832378013)) (node (lf 9298023808193998979228) (lf 936847137911209992) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 108203214755541699262988326) (lf 140746616209416) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 70926889394241) (lf 999895881279586352) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1008911880453079192) (lf 837764098891923480) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 98531217785703672605851654) (lf 81370840195092) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1135039063399415980) (lf 8781587004781436207116) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3490079) (lf 8707863116264642429008) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335429) (lf 3375413) (lf 17180917864) (lf 1335429)) (node (lf 15503515783) (lf 8486258964412544385052) (lf 15503515783) (lf 15503515783)) (node (lf 876623) (lf 1153057305031344160) (lf 876623) (lf 876623)) (node (lf 140203773485287) (lf 6936642382528994508814) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 94568470126724) (lf 3178861) (lf 94568470126724) (lf 94568470126724)) (node (lf 1369155863667154990) (lf 8855464068462118993960) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 8255168603) (lf 15838576691) (lf 8255168603) (lf 8255168603)) (node (lf 2007157) (lf 720657311219318804) (lf 2007157) (lf 2007157))) (node (node (lf 31338296188949) (lf 116558702215196) (lf 31338296188949) (lf 31338296188949)) (node (lf 16711622837) (lf 9298122889031309770816) (lf 16711622837) (lf 16711622837)) (node (lf 70925010329633) (lf 8781316786604770230280) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304224522429) (lf 8781587015776552484896) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 34636831121423) (lf 136352327729216) (lf 34636831121423) (lf 34636831121423)) (node (lf 35738222010401) (lf 1112477078286237708) (lf 35738222010401) (lf 35738222010401)) (node (lf 62129454227497) (lf 78074720927756) (lf 62129454227497) (lf 62129454227497)) (node (lf 9482770506747171700928) (lf 140750105870396) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 1155205) (lf 3326269) (lf 8781713150650979549278) (lf 1155205)) (node (lf 828759099802173576) (lf 8855301932278463594524) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1712209) (lf 1071955129416925232) (lf 1712209) (lf 1712209)) (node (lf 62129856913457) (lf 720654012684435470) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5570207763) (lf 3473779) (lf 5570207763) (lf 5570207763)) (node (lf 1080969475564880040) (lf 837768498280611892) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 12839492374438441861148) (lf 122052770775091) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16443416757) (lf 891794097059708948) (lf 16443416757) (lf 16443416757))) (node (node (lf 828750302635262088) (lf 109962437656616) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 68723839311931) (lf 9150620998433449492552) (lf 68723839311931) (lf 68723839311931)) (node (lf 1013431976714698912) (lf 8707655911099364409352) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 115457138711704186634616894) (lf 1062937480238268448) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 12819095695) (lf 131956428636256) (lf 12819095695) (lf 12819095695)) (node (lf 141300197728433) (lf 1062947927746248716) (lf 141300197728433) (lf 141300197728433)) (node (lf 876643) (lf 8117288045344570212364) (lf 876643) (lf 876643)) (node (lf 3211529) (lf 140750776959046) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355835527) (lf 3260747) (lf 13355835527) (lf 13355835527)) (node (lf 1062952877965025420) (lf 1080958479844114472) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6107586579) (lf 1112510067527876678) (lf 6107586579) (lf 6107586579)) (node (lf 132507192107185) (lf 8191246159524894654478) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 83418980840616371656237074) (lf 3441023) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 9002857885867424759956) (lf 1080981569856733270) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1135030266232520860) (lf 5903588682303826657288) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 140754200477880) (lf 8191345242015231868948) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 51129505521685) (lf 15302230116) (lf 51129505521685) (lf 51129505521685)) (node (lf 139101174472885) (lf 806221308240166920) (lf 139101174472885) (lf 139101174472885)) (node (lf 64328745951333) (lf 114358336749576) (lf 64328745951333) (lf 64328745951333)) (node (lf 70927023841377) (lf 8707800048277673082928) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 106113677910173) (lf 139654620758136) (lf 106113677910173) (lf 106113677910173)) (node (lf 15369576581) (lf 999897533097164814) (lf 15369576581) (lf 15369576581)) (node (lf 132507057873125) (lf 108861046964236) (lf 132507057873125) (lf 132507057873125)) (node (lf 3326223) (lf 120960238452816) (lf 3326223) (lf 3326223)))) (node (node (node (lf 756688309476966532) (lf 3195229) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 131403384938639) (lf 7084387486198430908456) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098999269653364884) (lf 999913478498795600) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023669) (lf 130851414065166) (lf 2023669) (lf 2023669))) (node (node (lf 1237015) (lf 95667712540696) (lf 1237015) (lf 1237015)) (node (lf 2023591) (lf 1144052855360962684) (lf 2023591) (lf 2023591)) (node (lf 123710025162911) (lf 7674485120582419595272) (lf 123710025162911) (lf 123710025162911)) (node (lf 2072701) (lf 103364830920736) (lf 2072701) (lf 2072701))) (node (node (lf 12684861581) (lf 102266661453876) (lf 12684861581) (lf 12684861581)) (node (lf 4228341807) (lf 12013600776) (lf 4228341807) (lf 4228341807)) (node (lf 1108016365720846502) (lf 8781641045777941495816) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 70926084087873) (lf 1071953475720249392) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 160532187643908) (lf 6862999526919656341528) (lf 160532187643908) (lf 160532187643908)) (node (lf 117661167575174) (lf 1071955127537877012) (lf 117661167575174) (lf 117661167575174)) (node (lf 62129856929895) (lf 9396092940) (lf 62129856929895) (lf 62129856929895)) (node (lf 3326241) (lf 1071971067906293840) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 89070240841860) (lf 3408183) (lf 999920070535397468) (lf 89070240841860)) (node (lf 3288670217) (lf 837764099160358940) (lf 3288670217) (lf 3288670217)) (node (lf 1925339) (lf 936845484885434416) (lf 1925339) (lf 1925339)) (node (lf 1144046262788374758) (lf 8117234003248553295886) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1216014782356905990) (lf 3309933) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 106114751783085) (lf 9150620980841263448104) (lf 106114751783085) (lf 106114751783085)) (node (lf 16846135515) (lf 15972810803) (lf 16846135515) (lf 16846135515)) (node (lf 8389566565) (lf 96766955749396) (lf 8389566565) (lf 8389566565))) (node (node (lf 88520954929301) (lf 131951865233436) (lf 88520954929301) (lf 88520954929301)) (node (lf 12416524441) (lf 9371954901322555981888) (lf 12416524441) (lf 12416524441)) (node (lf 70925010214945) (lf 7674566185375712411656) (lf 70925010214945) (lf 70925010214945)) (node (lf 139104127525053) (lf 10738270240) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 52231030431759) (lf 123158724870216) (lf 52231030431759) (lf 52231030431759)) (node (lf 35737953509409) (lf 891811141905858572) (lf 35737953509409) (lf 35737953509409)) (node (lf 66528037642313) (lf 6493920523659648335884) (lf 66528037642313) (lf 66528037642313)) (node (lf 9482761497348356702400) (lf 114362497499206) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1543577607) (lf 3440961) (lf 1153052355081388136) (lf 1543577607)) (node (lf 163834346553390) (lf 9150620974244193681436) (lf 163834346553390) (lf 163834346553390)) (node (lf 1513271052884099144) (lf 12616958003) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 70926084186217) (lf 8117360104038119899150) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 14161191059) (lf 3408249) (lf 14161191059) (lf 14161191059)) (node (lf 417811) (lf 1116991675178090548) (lf 417811) (lf 417811)) (node (lf 139103322218715) (lf 1062971569863491678) (lf 139103322218715) (lf 139103322218715)) (node (lf 974935) (lf 8117504222524730900500) (lf 974935) (lf 974935))) (node (node (lf 14698373277) (lf 125355600674856) (lf 14698373277) (lf 14698373277)) (node (lf 35738221977629) (lf 9150666047623862812768) (lf 35738221977629) (lf 35738221977629)) (node (lf 1153045214430625952) (lf 8117414143935113560072) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 141304358887615) (lf 9445804910420125663264) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 8191210140627843072142) (lf 126459138850916) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 141300197695649) (lf 1112477078420455438) (lf 141300197695649) (lf 141300197695649)) (node (lf 16040943843) (lf 9445453618654073847820) (lf 16040943843) (lf 16040943843)) (node (lf 3326217) (lf 8781641079862801956934) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1122313) (lf 3211601) (lf 1122313) (lf 1122313)) (node (lf 7449485359) (lf 6641611585233067819048) (lf 7449485359) (lf 7449485359)) (node (lf 14698602707) (lf 135802974437446) (lf 14698602707) (lf 14698602707)) (node (lf 141303419347153) (lf 9445624756539425865742) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 117108525670547) (lf 3309953) (lf 117108525670547) (lf 117108525670547)) (node (lf 1515699) (lf 1117015864433901664) (lf 1515699) (lf 1515699)) (node (lf 53332690034775) (lf 7674476113383164837896) (lf 53332690034775) (lf 53332690034775)) (node (lf 8389615675) (lf 8707863083279293595668) (lf 8389615675) (lf 8389615675))) (node (node (lf 33537050976269) (lf 16912842876) (lf 33537050976269) (lf 33537050976269)) (node (lf 103915996946589) (lf 806232303356608520) (lf 103915996946589) (lf 103915996946589)) (node (lf 15906676963) (lf 8707800026287440527368) (lf 15906676963) (lf 15906676963)) (node (lf 70927023808577) (lf 11812012080) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 106113677893785) (lf 8855139800492854706200) (lf 106113677893785) (lf 106113677893785)) (node (lf 15302459524) (lf 1153019920428040206) (lf 15302459524) (lf 15302459524)) (node (lf 130307900350637) (lf 8707754992490189996044) (lf 130307900350637) (lf 130307900350637)) (node (lf 3195157) (lf 130855843250256) (lf 3195157) (lf 3195157)))) (node (node (node (lf 900812294652502150) (lf 3342685) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1071953480082833550) (lf 8855301938875533361192) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 12618104422856248672278) (lf 1062963873282097232) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2007219) (lf 8781641049076476379150) (lf 2007219) (lf 2007219))) (node (node (lf 10268893331) (lf 123155503644696) (lf 10268893331) (lf 10268893331)) (node (lf 4362543157) (lf 9150485876150976970798) (lf 4362543157) (lf 4362543157)) (node (lf 140202699579551) (lf 639585920856735752) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926889361469) (lf 108862389141536) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 103914654638229) (lf 131953475846196) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953575611) (lf 999897532694511624) (lf 12953575611) (lf 12953575611)) (node (lf 62129454243941) (lf 8781650052977196253192) (lf 62129454243941) (lf 62129454243941)) (node (lf 141304359002305) (lf 8117459208518689669180) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 160535408967684) (lf 9298167903037351002136) (lf 160535408967684) (lf 160535408967684)) (node (lf 1646665) (lf 936836688792412192) (lf 1646665) (lf 1646665)) (node (lf 62129856897071) (lf 8191345237617185357836) (lf 62129856897071) (lf 62129856897071)) (node (lf 3309861) (lf 9445804936808404729936) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 548869) (lf 3309867) (lf 140752253354076) (lf 548869)) (node (lf 11745435815) (lf 8855473066865280729112) (lf 11745435815) (lf 11745435815)) (node (lf 1477237857751474246) (lf 1112510064977739808) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 110621361578709332567638062) (lf 8781650055176219508748) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 17985404941) (lf 3342687) (lf 17985404941) (lf 17985404941)) (node (lf 35737416622121) (lf 8486403086197690269736) (lf 35737416622121) (lf 35737416622121)) (node (lf 1108007568553951382) (lf 16577691740) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056419) (lf 8781713106670514438158) (lf 2056419) (lf 2056419))) (node (node (lf 10671546503) (lf 139648178307096) (lf 10671546503) (lf 10671546503)) (node (lf 4362543129) (lf 8264979113515059462196) (lf 4362543129) (lf 4362543129)) (node (lf 1144036915530088606) (lf 6936642379230459625480) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 139105067180253) (lf 8781541979780278698016) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 103914386137229) (lf 131953878499386) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819325087) (lf 135798813687816) (lf 12819325087) (lf 12819325087)) (node (lf 62129454243913) (lf 8781713103371979554824) (lf 62129454243913) (lf 62129454243913)) (node (lf 141304224751809) (lf 9445624781828193304636) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1409392645) (lf 3359035) (lf 1071977664976060508) (lf 1409392645)) (node (lf 57728185999369) (lf 1135001674567352348) (lf 57728185999369) (lf 57728185999369)) (node (lf 5436465167) (lf 12013928496) (lf 5436465167) (lf 5436465167)) (node (lf 1974385) (lf 6493974567954688507918) (lf 1974385) (lf 1974385))) (node (node (lf 95668115988614) (lf 3285391) (lf 95668115988614) (lf 95668115988614)) (node (lf 106114751766697) (lf 9372026945722454507560) (lf 106114751766697) (lf 106114751766697)) (node (lf 1794259) (lf 999920075568562268) (lf 1794259) (lf 1794259)) (node (lf 16712114389) (lf 103364025614356) (lf 16712114389) (lf 16712114389))) (node (node (lf 101715094446217) (lf 126454441230366) (lf 101715094446217) (lf 101715094446217)) (node (lf 11585104751533025091634) (lf 9372026958916594040896) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 123710025113761) (lf 8707583853505326350344) (lf 123710025113761) (lf 123710025113761)) (node (lf 9335178535360133824700) (lf 990879885931806752) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14966595743) (lf 139651399532616) (lf 14966595743) (lf 14966595743)) (node (lf 106115691323553) (lf 990890333708189708) (lf 106115691323553) (lf 106115691323553)) (node (lf 108807456308923179341512744) (lf 8117234002149041668108) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3293443) (lf 8781587036667273412678) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764852231) (lf 3227975) (lf 4764852231) (lf 4764852231)) (node (lf 130304007577741) (lf 9371954882630858309662) (lf 130304007577741) (lf 130304007577741)) (node (lf 15034097864) (lf 999902483382517820) (lf 15034097864) (lf 15034097864)) (node (lf 62129722499121) (lf 7305757407988951777294) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 29138736029715) (lf 3219847) (lf 29138736029715) (lf 29138736029715)) (node (lf 1482805) (lf 1080969475228827712) (lf 1482805) (lf 1482805)) (node (lf 139103322218709) (lf 140749501890664) (lf 139103322218709) (lf 139103322218709)) (node (lf 2039929) (lf 9445669795834234535956) (lf 2039929) (lf 2039929))) (node (node (lf 119857371906194) (lf 139649252048936) (lf 119857371906194) (lf 119857371906194)) (node (lf 106115557187741) (lf 9150621013826612281444) (lf 106115557187741) (lf 106115557187741)) (node (lf 15772475619) (lf 108860778528776) (lf 15772475619) (lf 15772475619)) (node (lf 9445881521099734106302) (lf 891809490222497840) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 53328528777241) (lf 136354877866086) (lf 53328528777241) (lf 53328528777241)) (node (lf 9445602264933595480224) (lf 936847138313863182) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 68726792478821) (lf 792710507210866700) (lf 68726792478821) (lf 68726792478821)) (node (lf 3293453) (lf 9445732873716808532038) (lf 3293453) (lf 3293453)))) (node (node (node (lf 79791760605869319544422404) (lf 3359063) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7449468943) (lf 9150368779262130241576) (lf 7449468943) (lf 7449468943)) (node (lf 14832804051) (lf 1153057307581481030) (lf 14832804051) (lf 14832804051)) (node (lf 1153054011731837104) (lf 8707800029585975410702) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 117110136348821) (lf 1080956277062393896) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564851) (lf 1144039661221429348) (lf 1564851) (lf 1564851)) (node (lf 105785658228184424664186958) (lf 8781280757807751200776) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16980599003) (lf 7674638256163890004000) (lf 16980599003) (lf 16980599003))) (node (node (lf 10805813397) (lf 123156980039726) (lf 10805813397) (lf 10805813397)) (node (lf 9298023808194401697948) (lf 891811141637423112) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 61029808365639) (lf 9127657480) (lf 61029808365639) (lf 61029808365639)) (node (lf 70926889590881) (lf 990888682024828976) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 1008894837821505688) (lf 8486258962213521129496) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 56630687948871) (lf 1112503467102568468) (lf 56630687948871) (lf 56630687948871)) (node (lf 139104127590573) (lf 8191291194421656813580) (lf 139104127590573) (lf 139104127590573)) (node (lf 3490073) (lf 8781641085360360095824) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1161964988953313284) (lf 3211569) (lf 140752387571806) (lf 1161964988953313284)) (node (lf 15503515811) (lf 774711505353768988) (lf 15503515811) (lf 15503515811)) (node (lf 14027399305) (lf 1062947929088426016) (lf 14027399305) (lf 14027399305)) (node (lf 132507192090799) (lf 1152998479011577868) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10470137988) (lf 3457383) (lf 10470137988) (lf 10470137988)) (node (lf 1369129474381430824) (lf 8855446054063609479208) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 6376104027) (lf 1466472) (lf 6376104027) (lf 6376104027)) (node (lf 1859763) (lf 7674566191972782178324) (lf 1859763) (lf 1859763))) (node (node (lf 1253401) (lf 98966515908636) (lf 1253401) (lf 1253401)) (node (lf 12953526453) (lf 9150620987438333214772) (lf 12953526453) (lf 12953526453)) (node (lf 53332690051105) (lf 8191020976244990836744) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304224719069) (lf 8191291205416773091360) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8117414157133615890572) (lf 125357211287616) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 17114325151) (lf 1153019920025387016) (lf 17114325151) (lf 17114325151)) (node (lf 57731273269289) (lf 6936615359831718608908) (lf 57731273269289) (lf 57731273269289)) (node (lf 141303956119745) (lf 12617318460) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 10000343173) (lf 3178813) (lf 1062971565098729566) (lf 10000343173)) (node (lf 101166882300070) (lf 8855247889082935050268) (lf 101166882300070) (lf 101166882300070)) (node (lf 7449862223) (lf 135801498042416) (lf 7449862223) (lf 7449862223)) (node (lf 62129856946225) (lf 87970459942926) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 95668115988614) (lf 3359091) (lf 95668115988614) (lf 95668115988614)) (node (lf 8855301943827497320616) (lf 900815594529030190) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 68725718605909) (lf 1071977665580089436) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980549813) (lf 108861583835156) (lf 16980549813) (lf 16980549813))) (node (node (lf 828750302635278484) (lf 98967321215016) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1548349) (lf 8855464086054305038408) (lf 1548349) (lf 1548349)) (node (lf 141302345474209) (lf 8117360100739585015816) (lf 141302345474209) (lf 141302345474209)) (node (lf 69826438225983) (lf 8707863089876363362336) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 122606352326799) (lf 139652339056726) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115557171361) (lf 98415686778892) (lf 106115557171361) (lf 106115557171361)) (node (lf 8255283307) (lf 7305631306099873546252) (lf 8255283307) (lf 8255283307)) (node (lf 3547567) (lf 13288407110) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355786375) (lf 3162443) (lf 13355786375) (lf 13355786375)) (node (lf 129754184654988) (lf 1008900885806055464) (lf 129754184654988) (lf 129754184654988)) (node (lf 5839167571) (lf 13289021510) (lf 5839167571) (lf 5839167571)) (node (lf 70926083956785) (lf 7674737325460087685134) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 46732801155093) (lf 3539325) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916265447573) (lf 1035937877001551944) (lf 103916265447573) (lf 103916265447573)) (node (lf 1135030266232520916) (lf 1153052358504087662) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 140754200477940) (lf 129752305074196) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1286173) (lf 12886310976) (lf 1286173) (lf 1286173)) (node (lf 103916399599773) (lf 9298276037806919712880) (lf 103916399599773) (lf 103916399599773)) (node (lf 1876069) (lf 8707754990291166740488) (lf 1876069) (lf 1876069)) (node (lf 2105473) (lf 8117504237917893689392) (lf 2105473) (lf 2105473))) (node (node (lf 10625756967207516225560) (lf 138554572243056) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 680003) (lf 9530433550) (lf 680003) (lf 680003)) (node (lf 1639378441600868458) (lf 8191201122429109239820) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3244303) (lf 8781713137456840015942) (lf 3244303) (lf 3244303)))) (node (node (node (lf 110512261111943) (lf 3539287) (lf 110512261111943) (lf 110512261111943)) (node (lf 105015240155279) (lf 7084360464600666636328) (lf 105015240155279) (lf 105015240155279)) (node (lf 14832803989) (lf 16577593424) (lf 14832803989) (lf 14832803989)) (node (lf 1153054011597390000) (lf 122055320911886) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 7822230218758660702340) (lf 85772107743256) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564823) (lf 1144046258291196016) (lf 1564823) (lf 1564823)) (node (lf 140202833862875) (lf 6493893499862860808200) (lf 140202833862875) (lf 140202833862875)) (node (lf 17114816699) (lf 792721502327144480) (lf 17114816699) (lf 17114816699))) (node (node (lf 10537312397) (lf 136351119769646) (lf 10537312397) (lf 10537312397)) (node (lf 4362592315) (lf 936823497270362120) (lf 4362592315) (lf 4362592315)) (node (lf 131407143526599) (lf 8191345235418162102280) (lf 131407143526599) (lf 131407143526599)) (node (lf 70926621089889) (lf 8707863098672456384560) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 1008911880453062808) (lf 1026915283241828376) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 98531217821735768159698950) (lf 81371847262228) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1135037413930598572) (lf 9445669791436188024844) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3178785) (lf 8781650092559614853200) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1204359) (lf 3391797) (lf 130857722298476) (lf 1204359)) (node (lf 1384489) (lf 8855193845887406506012) (lf 1384489) (lf 1384489)) (node (lf 745539) (lf 846775148047990832) (lf 745539) (lf 745539)) (node (lf 131407411994799) (lf 7305577264003856629774) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1171471) (lf 3195245) (lf 1171471) (lf 1171471)) (node (lf 11216124835161333678120) (lf 9150611973642008690728) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 12765696389844770185298) (lf 15839158380) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 8389599349) (lf 8707583860102396117012) (lf 8389599349) (lf 8389599349))) (node (node (lf 31338296188937) (lf 123155772080156) (lf 31338296188937) (lf 31338296188937)) (node (lf 12953526441) (lf 8855446067257749012544) (lf 12953526441) (lf 12953526441)) (node (lf 70925010313297) (lf 6493974564656153624584) (lf 70925010313297) (lf 70925010313297)) (node (lf 139104664527069) (lf 9445669802431304302624) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 52229017165839) (lf 138551351017536) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738221944865) (lf 806241099718197260) (lf 35738221944865) (lf 35738221944865)) (node (lf 66527500738633) (lf 639588119879991308) (lf 66527500738633) (lf 66527500738633)) (node (lf 9482770506747171569856) (lf 990895279094595644) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1220741) (lf 3350935) (lf 9445804944504986124382) (lf 1220741)) (node (lf 101166882300040) (lf 9298023790048298139676) (lf 101166882300040) (lf 101166882300040)) (node (lf 62128917192777) (lf 1112519961656279088) (lf 62128917192777) (lf 62128917192777)) (node (lf 70926084202577) (lf 8781370833098833657870) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 10109185075051545919507) (lf 3506547) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 1080969475564863656) (lf 864790096044884020) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 12839492372788973043740) (lf 122057804021854) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 991351) (lf 8707754996888236507156) (lf 991351) (lf 991351))) (node (node (lf 10671595667) (lf 116559507521576) (lf 10671595667) (lf 10671595667)) (node (lf 33539064504349) (lf 9150666034429723279432) (lf 33539064504349) (lf 33539064504349)) (node (lf 1153045214564941984) (lf 8781442887394336833544) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304358985967) (lf 1071944679627227168) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 14966579343) (lf 136354475212896) (lf 14966579343) (lf 14966579343)) (node (lf 141300197728417) (lf 1071955127001006092) (lf 141300197728417) (lf 141300197728417)) (node (lf 16040960235) (lf 720652913172807692) (lf 16040960235) (lf 16040960235)) (node (lf 3227913) (lf 8191345269503022563398) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355901063) (lf 3293515) (lf 13355901063) (lf 13355901063)) (node (lf 1433647) (lf 1116987276863143976) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 999907980940656710) (lf 14430150867) (lf 14430150867)) (node (lf 141303419363537) (lf 891790798524825614) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 83418980840616371454885892) (lf 3506559) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1098979476296319124) (lf 1026943871886327904) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1135028616763703452) (lf 6493884492663606050824) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2056315) (lf 990873288862040084) (lf 2056315) (lf 2056315))) (node (node (lf 33537319477261) (lf 15436447846) (lf 33537319477261) (lf 33537319477261)) (node (lf 106115557073053) (lf 1112466082901360648) (lf 106115557073053) (lf 106115557073053)) (node (lf 7315726437) (lf 8117504215927661133832) (lf 7315726437) (lf 7315726437)) (node (lf 70927023841345) (lf 8781587024572645507120) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 123705863954589) (lf 139654889193596) (lf 123705863954589) (lf 123705863954589)) (node (lf 15369674885) (lf 98415820996622) (lf 15369674885) (lf 15369674885)) (node (lf 139104396091627) (lf 8117459182130410602508) (lf 139104396091627) (lf 139104396091627)) (node (lf 3358995) (lf 122059750096976) (lf 3358995) (lf 3358995)))) (node (node (node (lf 900803497552822404) (lf 3244381) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 131404458745999) (lf 9297996775047603634216) (lf 131404458745999) (lf 131404458745999)) (node (lf 1761367) (lf 1112511167710609488) (lf 1761367) (lf 1761367)) (node (lf 2056437) (lf 140747018862606) (lf 2056437) (lf 2056437))) (node (node (lf 2080579607) (lf 98966247473176) (lf 2080579607) (lf 2080579607)) (node (lf 2023575) (lf 8412580084404233699374) (lf 2023575) (lf 2023575)) (node (lf 140202833862815) (lf 78074452492296) (lf 140202833862815) (lf 140202833862815)) (node (lf 68727732019293) (lf 8117414157129253093408) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14832345229) (lf 105565196386356) (lf 14832345229) (lf 14832345229)) (node (lf 4228243487) (lf 9127780360) (lf 4228243487) (lf 4228243487)) (node (lf 1108012517094375590) (lf 9445723832432693313544) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 116061638510497148122693696) (lf 8781713125362212110384) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 160535408967720) (lf 7084360455804573614104) (lf 160535408967720) (lf 160535408967720)) (node (lf 126457260597382) (lf 846775146974248992) (lf 126457260597382) (lf 126457260597382)) (node (lf 69826572574827) (lf 129751768203276) (lf 69826572574827) (lf 69826572574827)) (node (lf 3178789) (lf 1153035862406922320) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1089541) (lf 3424567) (lf 8707863122861712195676) (lf 1089541)) (node (lf 7046832169) (lf 864785696924631068) (lf 7046832169) (lf 7046832169)) (node (lf 1917146) (lf 936847140595564592) (lf 1917146) (lf 1917146)) (node (lf 1080995317913796782) (lf 8191020979543525720078) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1216014783430647814) (lf 3342701) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 132503030849709) (lf 9298194933431208296488) (lf 132503030849709) (lf 132503030849709)) (node (lf 1810651) (lf 15973376110) (lf 1810651) (lf 1810651)) (node (lf 8389566549) (lf 8117360107336654782484) (lf 8389566549) (lf 8389566549))) (node (node (lf 84122774184073) (lf 136349911810076) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622825) (lf 9150611986836148224064) (lf 16711622825) (lf 16711622825)) (node (lf 123710025212113) (lf 87970057289736) (lf 123710025212113) (lf 123710025212113)) (node (lf 9445872513900345131228) (lf 129753110380576) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10551960982613844549654) (lf 126457259802696) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 70922862469153) (lf 1112497969007476748) (lf 70922862469153) (lf 70922862469153)) (node (lf 66528037642281) (lf 6936642381429482881036) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162371) (lf 8117504250012521594950) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617319431) (lf 3522881) (lf 2617319431) (lf 2617319431)) (node (lf 19999309882) (lf 9371981903129110954012) (lf 19999309882) (lf 19999309882)) (node (lf 1513271053890756686) (lf 12617932860) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129722695761) (lf 8191147080333092323342) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1237139) (lf 3424633) (lf 1237139) (lf 1237139)) (node (lf 1482931) (lf 1135006073687605300) (lf 1482931) (lf 1482931)) (node (lf 123709890977949) (lf 1071978769118249054) (lf 123709890977949) (lf 123709890977949)) (node (lf 2040055) (lf 8191291198819703324692) (lf 2040055) (lf 2040055))) (node (node (lf 12550660243) (lf 126455112319016) (lf 12550660243) (lf 12550660243)) (node (lf 68723839311925) (lf 9372026976508780085344) (lf 68723839311925) (lf 68723839311925)) (node (lf 6913040483) (lf 8191201120230085984264) (lf 6913040483) (lf 6913040483)) (node (lf 141304358756543) (lf 103365904662576) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1318945) (lf 131956697071716) (lf 1318945) (lf 1318945)) (node (lf 141300197630113) (lf 806241099852414990) (lf 141300197630113) (lf 141300197630113)) (node (lf 16846282987) (lf 7305703363693911605260) (lf 16846282987) (lf 16846282987)) (node (lf 3178765) (lf 9445723866517553774662) (lf 3178765) (lf 3178765)))) (node (node (node (lf 40134926082057) (lf 3244369) (lf 40134926082057) (lf 40134926082057)) (node (lf 61026184060943) (lf 6862972514117985091624) (lf 61026184060943) (lf 61026184060943)) (node (lf 14430134419) (lf 1062958375723958342) (lf 14430134419) (lf 14430134419)) (node (lf 141303419347121) (lf 114358739402766) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 117110136283283) (lf 11274838056) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564857) (lf 1035953270164340836) (lf 1564857) (lf 1564857)) (node (lf 69825498701911) (lf 76974940848136) (lf 69825498701911) (lf 69825498701911)) (node (lf 8255266875) (lf 1062930883168501780) (lf 8255266875) (lf 8255266875))) (node (node (lf 51129237020685) (lf 17047060606) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100905971885) (lf 806241099449761800) (lf 139100905971885) (lf 139100905971885)) (node (lf 16443613413) (lf 8781587002582412951560) (lf 16443613413) (lf 16443613413)) (node (lf 70927023743073) (lf 129754184122416) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 123705863938201) (lf 774711505085333528) (lf 123705863938201) (lf 123705863938201)) (node (lf 125358554284164) (lf 806241100255068180) (lf 125358554284164) (lf 125358554284164)) (node (lf 139104127639725) (lf 8781541968785162420236) (lf 139104127639725) (lf 139104127639725)) (node (lf 3227925) (lf 140751448047696) (lf 3227925) (lf 3227925)))) (node (node (node (lf 900812294652502148) (lf 3162463) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1071961176731410574) (lf 9150449844055423057960) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 12618104419007622332438) (lf 1071971072536854608) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056439) (lf 999877189581914126) (lf 2056439) (lf 2056439))) (node (node (lf 10671562903) (lf 126454038577176) (lf 10671562903) (lf 10671562903)) (node (lf 3825639465) (lf 8486529190285791756334) (lf 3825639465) (lf 3825639465)) (node (lf 1144037465621479638) (lf 8707502788712033533960) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 68726792364093) (lf 8117459193125526880288) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121506840682645) (lf 138550545711156) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953575599) (lf 1112511162878771208) (lf 12953575599) (lf 12953575599)) (node (lf 66527500755045) (lf 9445732839631948070920) (lf 66527500755045) (lf 66527500755045)) (node (lf 141304358969569) (lf 8191246184813662093372) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 3154452519) (lf 8486529178191163850776) (lf 3154452519) (lf 3154452519)) (node (lf 57729796874311) (lf 936847139521822752) (lf 57729796874311) (lf 57729796874311)) (node (lf 69826572574767) (lf 990868890815528972) (lf 69826572574767) (lf 69826572574767)) (node (lf 3326245) (lf 122060555403356) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 155655) (lf 3326251) (lf 14899019870) (lf 155655)) (node (lf 11342766215) (lf 9150620972045170425880) (lf 11342766215) (lf 11342766215)) (node (lf 14027399367) (lf 1112511164489383968) (lf 14027399367) (lf 14027399367)) (node (lf 110621361578709332299202606) (lf 9445732841830971326476) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 147336437276676) (lf 3514795) (lf 147336437276676) (lf 147336437276676)) (node (lf 62125695688745) (lf 8855337967672552390696) (lf 62125695688745) (lf 62125695688745)) (node (lf 1108003719927611542) (lf 14899634270) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056403) (lf 9445804900524521013262) (lf 2056403) (lf 2056403))) (node (node (lf 14429708439) (lf 92369446043676) (lf 14429708439) (lf 14429708439)) (node (lf 8120705081) (lf 8265006135112823734324) (lf 8120705081) (lf 8120705081)) (node (lf 1843297) (lf 7674512142180183867400) (lf 1843297) (lf 1843297)) (node (lf 139105067180221) (lf 9445624766435030515744) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 121506572181645) (lf 138550948364346) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114325179) (lf 1062947927477813256) (lf 17114325179) (lf 17114325179)) (node (lf 62129454243881) (lf 9445804897225986129928) (lf 62129454243881) (lf 62129454243881)) (node (lf 141304224555201) (lf 114361826410556) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 106501) (lf 3391803) (lf 1153042459476688988) (lf 106501)) (node (lf 97318121824393) (lf 7379508363183486566428) (lf 97318121824393) (lf 97318121824393)) (node (lf 6375989319) (lf 11812134960) (lf 6375989319) (lf 6375989319)) (node (lf 62129856946281) (lf 6936696425724523053070) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10604372102) (lf 3309935) (lf 10604372102) (lf 10604372102)) (node (lf 132503030833321) (lf 9298275998224501112872) (lf 132503030833321) (lf 132503030833321)) (node (lf 2056411) (lf 120958292394076) (lf 2056411) (lf 2056411)) (node (lf 16712114357) (lf 8117414150532183326740) (lf 16712114357) (lf 16712114357))) (node (node (lf 101715631349897) (lf 136350046027806) (lf 101715631349897) (lf 101715631349897)) (node (lf 12819341499) (lf 9298276011418640646208) (lf 12819341499) (lf 12819341499)) (node (lf 141302345490593) (lf 8781370829800298774536) (lf 141302345490593) (lf 141302345490593)) (node (lf 9445872510601273245884) (lf 8707854082677108604960) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 88521357582479) (lf 123159530176596) (lf 88521357582479) (lf 88521357582479)) (node (lf 141300197744817) (lf 1112510063635562508) (lf 141300197744817) (lf 141300197744817)) (node (lf 108807751488355205353373736) (lf 666609717644263436) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3318163) (lf 9445669823322025230406) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9597689991) (lf 3293511) (lf 9597689991) (lf 9597689991)) (node (lf 130304812884109) (lf 783720904437121064) (lf 130304812884109) (lf 130304812884109)) (node (lf 16107839688) (lf 103366106349628) (lf 16107839688) (lf 16107839688)) (node (lf 70926084153425) (lf 103363622961166) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 46730922074131) (lf 3375485) (lf 46730922074131) (lf 46730922074131)) (node (lf 3825639445) (lf 1116998272247857216) (lf 3825639445) (lf 3825639445)) (node (lf 123709890928797) (lf 140754065293416) (lf 123709890928797) (lf 123709890928797)) (node (lf 113643749955258445950943288) (lf 120956211920916) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 119859250970780) (lf 11678351406) (lf 119859250970780) (lf 119859250970780)) (node (lf 139101174472891) (lf 9150666049822886068324) (lf 139101174472891) (lf 139101174472891)) (node (lf 15504007331) (lf 8117459179931387346952) (lf 15504007331) (lf 15504007331)) (node (lf 9445881521099733975230) (lf 8707755012281399296048) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10625612834976808796184) (lf 138553901154406) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 9445602264933327044768) (lf 1112503466699915278) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 68727060930661) (lf 7305757406889440149516) (lf 68727060930661) (lf 68727060930661)) (node (lf 3326221) (lf 1062958370959196230) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9740205152083657170950) (lf 3408215) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 91277957943850287122137102) (lf 9297942731852075089960) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121510330785941) (lf 13959299123) (lf 121510330785941) (lf 121510330785941)) (node (lf 1085498367919390896) (lf 8781587005880947834894) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 6641530511650192507012) (lf 123156845822019) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1466535) (lf 1117019162968784998) (lf 1466535) (lf 1466535)) (node (lf 105784551419033653416149022) (lf 9445363544462503018504) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16980598971) (lf 96767761055776) (lf 16980598971) (lf 16980598971))) (node (node (lf 10805813389) (lf 125356003328046) (lf 10805813389) (lf 10805813389)) (node (lf 9298023808194401632412) (lf 1112497968739041288) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 61029808136231) (lf 129751499767816) (lf 61029808136231) (lf 61029808136231)) (node (lf 70926889590849) (lf 8707854091473201627184) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 8265006124671624773784) (lf 8855193843688383250456) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 98531217821735768226848834) (lf 12013699092) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1135039063399416036) (lf 936825695286984716) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3490077) (lf 9445723872015111913552) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1106053) (lf 3244337) (lf 15838576744) (lf 1106053)) (node (lf 11745419399) (lf 7084306414808068325404) (lf 11745419399) (lf 11745419399)) (node (lf 114362699792520) (lf 1112518861070893088) (lf 114362699792520) (lf 114362699792520)) (node (lf 132507192058031) (lf 9445804899425009385484) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11543879812) (lf 3211625) (lf 11543879812) (lf 11543879812)) (node (lf 11216124835161333678120) (lf 9298167911833444024360) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 6241869907) (lf 974952) (lf 6241869907) (lf 6241869907)) (node (lf 1728691) (lf 87970862596116) (lf 1728691) (lf 1728691))) (node (node (lf 18143619768329) (lf 102265050841116) (lf 18143619768329) (lf 18143619768329)) (node (lf 12416622761) (lf 8265006138411358617658) (lf 12416622761) (lf 12416622761)) (node (lf 70925010329681) (lf 666607518621007880) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224653533) (lf 936836690403262496) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1302559) (lf 126456722931776) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 806222408020246540) (lf 1581121) (lf 1581121)) (node (lf 66528037642341) (lf 7305550241306580729868) (lf 66528037642341) (lf 66528037642341)) (node (lf 141303419248833) (lf 129754989428796) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1122437) (lf 3195197) (lf 1071978764487688286) (lf 1122437)) (node (lf 96768366002312) (lf 7896071240443822080028) (lf 96768366002312) (lf 96768366002312)) (node (lf 6375989263) (lf 1062947930162167856) (lf 6375989263) (lf 6375989263)) (node (lf 70926084202601) (lf 8117288046444081840142) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1204243) (lf 3391859) (lf 1204243) (lf 1204243)) (node (lf 1080961229026328744) (lf 1035923583350390830) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 12839492374438441861204) (lf 1153042462899437660) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16443547861) (lf 8117459186528457113620) (lf 16443547861) (lf 16443547861))) (node (node (lf 828746454143238280) (lf 102265856147496) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35738222026805) (lf 9150611991234194735176) (lf 35738222026805) (lf 35738222026805)) (node (lf 141302345375905) (lf 8191147077034557440008) (lf 141302345375905) (lf 141302345375905)) (node (lf 115457138711704186634747998) (lf 8781650066171335786528) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 122608365609119) (lf 125359358771296) (lf 122608365609119) (lf 122608365609119)) (node (lf 141300197728441) (lf 76973800751116) (lf 141300197728441) (lf 141300197728441)) (node (lf 893035) (lf 7674566187574735667212) (lf 893035) (lf 893035)) (node (lf 3383707) (lf 129755660517446) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10134610055) (lf 3195211) (lf 10134610055) (lf 10134610055)) (node (lf 1062952877965025420) (lf 1026915284315570216) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6107619411) (lf 16577511494) (lf 6107619411) (lf 6107619411)) (node (lf 141303419363565) (lf 108861181181966) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 83417800140907063963435012) (lf 3359103) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 846777897163571348) (lf 1144024268058640456) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1008927827197329564) (lf 1153057310265835630) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1153058410315284664) (lf 130851816718356) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 18143888187405) (lf 13423181896) (lf 18143888187405) (lf 18143888187405)) (node (lf 139100906021037) (lf 9372063014101892137072) (lf 139100906021037) (lf 139100906021037)) (node (lf 59930430972003) (lf 8781541966586139164680) (lf 59930430972003) (lf 59930430972003)) (node (lf 70927023841401) (lf 8191291214212866113584) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 10625756967207516209176) (lf 139654083887216) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 15369674953) (lf 16577052686) (lf 15369674953) (lf 15369674953)) (node (lf 1639378441399517284) (lf 846753702739410956) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3260687) (lf 9445795924111591833670) (lf 3260687) (lf 3260687)))) (node (node (node (lf 92919001325701) (lf 3490139) (lf 92919001325701) (lf 92919001325701)) (node (lf 131404458762415) (lf 8855247895680004816936) (lf 131404458762415) (lf 131404458762415)) (node (lf 134705007206549) (lf 990906279244038224) (lf 134705007206549) (lf 134705007206549)) (node (lf 811091) (lf 9530310670) (lf 811091) (lf 811091))) (node (node (lf 7822230220957683957892) (lf 92369177608216) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2023615) (lf 1135043457082949752) (lf 2023615) (lf 2023615)) (node (lf 123710025195679) (lf 6936615357632695353352) (lf 123710025195679) (lf 123710025195679)) (node (lf 16846250171) (lf 8781442900588476366880) (lf 16846250171) (lf 16846250171))) (node (node (lf 12684861589) (lf 138550143057966) (lf 12684861589) (lf 12684861589)) (node (lf 4362592303) (lf 1112503466297262088) (lf 4362592303) (lf 4362592303)) (node (lf 131407143297191) (lf 990866691792273416) (lf 131407143297191) (lf 131407143297191)) (node (lf 70926621089857) (lf 8781650074967428808752) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 124256760676515) (lf 1080958478770372632) (lf 124256760676515) (lf 124256760676515)) (node (lf 127008023044231) (lf 1062947928283119636) (lf 127008023044231) (lf 127008023044231)) (node (lf 1135039063399366828) (lf 120955675049996) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3211553) (lf 9445732879214366670928) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1335431) (lf 3522869) (lf 140753327095916) (lf 1335431)) (node (lf 2751782921) (lf 9150341751067296202780) (lf 2751782921) (lf 2751782921)) (node (lf 876635) (lf 891811144321777712) (lf 876635) (lf 876635)) (node (lf 140203773485231) (lf 7674512145478718750734) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 43433863667727) (lf 3244397) (lf 43433863667727) (lf 43433863667727)) (node (lf 1369155863667154984) (lf 9371972902526925963304) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 14967087323) (lf 15838666860) (lf 14967087323) (lf 14967087323)) (node (lf 8121131093) (lf 8781370836397368541204) (lf 8121131093) (lf 8121131093))) (node (node (lf 10330428900450345598996) (lf 125354795368476) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12953526425) (lf 9150593972437638709312) (lf 12953526425) (lf 12953526425)) (node (lf 53332555735073) (lf 6936696422425988169736) (lf 53332555735073) (lf 53332555735073)) (node (lf 139104664527037) (lf 120957017227296) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 52231030448159) (lf 139650862661696) (lf 52231030448159) (lf 52231030448159)) (node (lf 70922862567473) (lf 846775145632071692) (lf 70922862567473) (lf 70922862567473)) (node (lf 66527500738601) (lf 9445372553860781031436) (lf 66527500738601) (lf 66527500738601)) (node (lf 9482770506746634698944) (lf 8781641074365243818044) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 1105927) (lf 3375425) (lf 1071986461069115496) (lf 1105927)) (node (lf 19998916654) (lf 8855464061865049227292) (lf 19998916654) (lf 19998916654)) (node (lf 12396716473473078771784) (lf 891816092325429308) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 70926084202545) (lf 7674638246268285353998) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 10134659219) (lf 3539315) (lf 10134659219) (lf 10134659219)) (node (lf 434227) (lf 1035926881885274164) (lf 434227) (lf 434227)) (node (lf 12839492374438441811996) (lf 122053777490014) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1040503) (lf 9445624759837960749076) (lf 1040503) (lf 1040503))) (node (node (lf 12550660253) (lf 117659019165736) (lf 12550660253) (lf 12550660253)) (node (lf 68723570860085) (lf 8855464099248444571744) (lf 68723570860085) (lf 68723570860085)) (node (lf 9445746397716005126304) (lf 7305757404690416893960) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 141304358985951) (lf 1153009474127855648) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 122606218043535) (lf 138553498501216) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115288670369) (lf 1153019920293822476) (lf 106115288670369) (lf 106115288670369)) (node (lf 15906726115) (lf 8707583855704349605900) (lf 15906726115) (lf 15906726115)) (node (lf 3260681) (lf 990900776652734534) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13356032135) (lf 3342667) (lf 13356032135) (lf 13356032135)) (node (lf 4228259887) (lf 1135001675372658728) (lf 4228259887) (lf 4228259887)) (node (lf 14698586323) (lf 1112511167039520838) (lf 14698586323) (lf 14698586323)) (node (lf 141303419363505) (lf 8707754993589701623822) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 83418980840616371656237060) (lf 3211649) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1098981675319574676) (lf 1035951071141085280) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1135030266232471708) (lf 6936606350433440595976) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8523849851) (lf 8707854076080038838292) (lf 8523849851) (lf 8523849851))) (node (node (lf 51129505521677) (lf 16107536496) (lf 51129505521677) (lf 51129505521677)) (node (lf 139101174472877) (lf 806222407751811080) (lf 139101174472877) (lf 139101174472877)) (node (lf 7852630117) (lf 8191291192222633558024) (lf 7852630117) (lf 7852630117)) (node (lf 70927023808625) (lf 120958090969136) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 106113677910169) (lf 774704908015468568) (lf 106113677910169) (lf 106113677910169)) (node (lf 15302557896) (lf 1062947927880466446) (lf 15302557896) (lf 15302557896)) (node (lf 132507057873069) (lf 8191246158425383026700) (lf 132507057873069) (lf 132507057873069)) (node (lf 3391763) (lf 13959495760) (lf 3391763) (lf 3391763)))) (node (node (node (lf 900812293645844612) (lf 3277149) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 855780697969049742) (lf 8265006128515753967656) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 52232641470535) (lf 114361222627408) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007267) (lf 990869990327156750) (lf 2007267) (lf 2007267))) (node (node (lf 5838675991) (lf 105563317338136) (lf 5838675991) (lf 5838675991)) (node (lf 9076653869361316282518) (lf 8412616113201252728878) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 122610245099679) (lf 8117206978352254140424) (lf 122610245099679) (lf 122610245099679)) (node (lf 70926889492573) (lf 8191201133424225517600) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14832607389) (lf 123157382692916) (lf 14832607389) (lf 14832607389)) (node (lf 8523341871) (lf 16577003528) (lf 8523341871) (lf 8523341871)) (node (lf 1108016365720617126) (lf 999873891047030792) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 116061638510494949099438144) (lf 7674737350748855124028) (lf 116061638510494949099438144) (lf 116061638510494949099438144))) (node (node (lf 160535408869380) (lf 9297969744653746339864) (lf 160535408869380) (lf 160535408869380)) (node (lf 1035945575462789254) (lf 1112492472791433248) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 62129856929839) (lf 130851279847436) (lf 62129856929839) (lf 62129856929839)) (node (lf 3195173) (lf 8781713142954398154832) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 872488965) (lf 3473719) (lf 8781650099156684619868) (lf 872488965)) (node (lf 3825541129) (lf 900814493943660572) (lf 3825541129) (lf 3825541129)) (node (lf 5436465223) (lf 936845487502917680) (lf 5436465223) (lf 5436465223)) (node (lf 1144046262788374702) (lf 666610817155891214) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1216014783430770703) (lf 3162479) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 106114751783081) (lf 9371981909726180720680) (lf 106114751783081) (lf 106114751783081)) (node (lf 14967070931) (lf 15972884590) (lf 14967070931) (lf 14967070931)) (node (lf 8389566517) (lf 8191147083631627206676) (lf 8389566517) (lf 8389566517))) (node (node (lf 88520954929289) (lf 138548935098396) (lf 88520954929289) (lf 88520954929289)) (node (lf 16711622809) (lf 9298194946625347829824) (lf 16711622809) (lf 16711622809)) (node (lf 141302345490653) (lf 8117288043145546956808) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445872513900345131196) (lf 130852622024736) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10551960982613777367054) (lf 131954818023496) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 96718788228421268288241712) (lf 936847138179645452) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 62129453998121) (lf 7305577262904345001996) (lf 62129453998121) (lf 62129453998121)) (node (lf 3195139) (lf 8191291226307494019142) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764803079) (lf 3547567) (lf 4764803079) (lf 4764803079)) (node (lf 163834346553390) (lf 9150666010240467468316) (lf 163834346553390) (lf 163834346553390)) (node (lf 1513271053890756680) (lf 12617441340) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 62129722695729) (lf 792711606722494478) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14161207443) (lf 3449251) (lf 14161207443) (lf 14161207443)) (node (lf 1532083) (lf 1144013272942362676) (lf 1532083) (lf 1532083)) (node (lf 139103053766869) (lf 129749620686899) (lf 139103053766869) (lf 139103053766869)) (node (lf 2089207) (lf 936830093333495828) (lf 2089207) (lf 2089207))) (node (node (lf 14698143891) (lf 131952670539816) (lf 14698143891) (lf 14698143891)) (node (lf 68723839311901) (lf 9372063005305799114848) (lf 68723839311901) (lf 68723839311901)) (node (lf 15504023779) (lf 846751503716155400) (lf 15504023779) (lf 15504023779)) (node (lf 140204578824383) (lf 108863462883376) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 18144022470681) (lf 136354743648356) (lf 18144022470681) (lf 18144022470681)) (node (lf 7121298999747529801888) (lf 846775145766289422) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1126030764565946594) (lf 7674638245168773726220) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3195149) (lf 999907975907491910) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9740061028098481635332) (lf 3260753) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3154436111) (lf 8264925063722461151272) (lf 3154436111) (lf 3154436111)) (node (lf 981902380739747986) (lf 1071965574978715718) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 132507057660081) (lf 8117504219226196017166) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 86321931657349) (lf 15033172035) (lf 86321931657349) (lf 86321931657349)) (node (lf 1515687) (lf 1080989266438127716) (lf 1515687) (lf 1515687)) (node (lf 53332690001951) (lf 8117197971152999383048) (lf 53332690001951) (lf 53332690001951)) (node (lf 8255135803) (lf 1071938082557460500) (lf 8255135803) (lf 8255135803))) (node (node (lf 51131384569877) (lf 98967723868206) (lf 51131384569877) (lf 51131384569877)) (node (lf 139100905906333) (lf 1112485874110955528) (lf 139100905906333) (lf 139100905906333)) (node (lf 134156258156770) (lf 9445669789237164769288) (lf 134156258156770) (lf 134156258156770)) (node (lf 70927023743041) (lf 130853695766576) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 123708011454621) (lf 6641584554839210524696) (lf 123708011454621) (lf 123708011454621)) (node (lf 15302557828) (lf 846775146168942612) (lf 15302557828) (lf 15302557828)) (node (lf 139104396091621) (lf 9445624755439914237964) (lf 139104396091621) (lf 139104396091621)) (node (lf 3326229) (lf 8191345275000580702288) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1155085) (lf 3211615) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715618958) (lf 9298023796645367906344) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609976631495) (lf 1153035865829670992) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023651) (lf 1062927584633618446) (lf 2023651) (lf 2023651))) (node (node (lf 10268893319) (lf 131951596797976) (lf 10268893319) (lf 10268893319)) (node (lf 3825639449) (lf 9150611976940543574062) (lf 3825639449) (lf 3825639449)) (node (lf 1008928926708973726) (lf 8781289765007005958152) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 114852675792889672658419772) (lf 8191246169420499304480) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 103914654638221) (lf 105565599039546) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953575583) (lf 74773770428424) (lf 12953575583) (lf 12953575583)) (node (lf 57731273498697) (lf 1062924286098735112) (lf 57731273498697) (lf 57731273498697)) (node (lf 141304358772929) (lf 891816087292264508) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 6912548903) (lf 8855464059666025971736) (lf 6912548903) (lf 6912548903)) (node (lf 44535120453641) (lf 936836691409895456) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826438291503) (lf 8781641047976964751372) (lf 69826438291503) (lf 69826438291503)) (node (lf 3162411) (lf 14764802140) (lf 3162411) (lf 3162411)))))))
set_option maxRecDepth 524288 in
private def p39748 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x121a630cc6118be0ea40b381e8a35f108c8cf91ad8e7246ae2518500a337466c8cf91a923323f048c68dd6a3533f3c8c68ddea33f3f348c68ddca33745d400780a6a303109421191910842104c20891872302465c6a6919f0b9a46a46a35181a2723bec8cd8413072a46048d585cca3033ee428b9180a3570e54208889511322314452880d10ee0a5c1118fb70a2e464a8c0d1811f7146a628b8159234f226484c84b2a3373bec21191911f660e54209919b0e723f348d2c5cd112a231440691a384360a5a8d0c4970a0145fe462880d22fd467e6a48d4f1aa2466624b873923314676210842308263c1c77f8f0522ba1ce477e919b892e466628f8500a32f38a48c38d18a32310948c88e4ea32b1094727519382b212ca8c8c4131f5e173444a88c5101a02ac12a8293072e3de28c7c0b90e4d463600f9166a3174624462880d05260a5c12a80ad008e086c6a65189a2de461e02380a6a30b055404251819f0210847e09181029a057c75a91838172128c0a25181884a395c20884b310f2220c408917f852645f612a80aaa2f713244ca51799f0a1ce47c15177882617347e05175830202328b9c4130b9a3c0a8b8c60b0cd145be3df8895082617346a68ddb22db007c041516b887e0a5c8b4d13710c1459e209914ea2cb1b0c35f8504a2c71b0c35f84fca2c30b9c3468572a2bf007c031515d9e0645346d6515b8cae187a8acc7390a01455e0178078a2ab013420483f4a2a709dc3115151843a42b28a7d1410105453637e8161229717348a4d0510109451e2e69145a24e21e21d4c3a907760bda8a1c2c30582006a8a0d0510b9944fe10d81f2a27b3ff428b8f18a277049c03a513988423eaa855c01f044642aa89bc883102144d6431887b087210442585047a08e0fd2899c03508da0f62898c025029e0202897c07700ea0c6c096512d834e06ac17b512b8a2e10fa894c025010e41442e551279106226a892c31b0261448e20d84fe8c17182c20e512182061212873c6bf070e439a3a3c6bf0e8d447e1a7911d8dce1c7a88dc655089144663e488c30f61445e29084d290af215c20c51158106444e21c91118f8e20d443146cf8d7a1b3a887c039221b020c3e08063221722e43da50c58d7a4312369c6bd0da5442613b82110c35441e3e59105918a225283ac6bd20e9440e18f9074864b0ae419248cf91a2233a880c2ed078d43fe0ef83c4a1fb210444950fb820e43e622a8486a1ef211445c87cc907b20f441f88cc904b234441250f5871209da879c2090ae911f614f827a889b03e4226847ca1e322ec16547e381961f8c16550c387161872754c2d921861fa240bc1611d511eb63d6881685970adc16547ab8d7e1b843a141198f560462877c5e30e4520ee41d88bd917e22f2460c6a90e411eae3d588c085af0af416b48bb902a22ea876c1c921d71efc456c8c50fdd2236455888c8fc71f8c08b47af8f5e22b433847e3902a1f8a874c53f0ae920564648814a1cf1bb43a348198f5e206416c5069822e0b6483487e0a1cb08443078576a1c71a2417b47e58d620b523d5c7ab0fc90b4615e82d085ab0af416a50e18b5e1732432c8d110c909f6370874484f709ec175827ca1bf03ec0974727893a0512167c2bd059d1c8e39386750e454376361810108aa1212351c6bd0d4642da86dc6a90e4a1a142af50d98d7a4362859c6ab0e490e8e1b783a305b241a441b4a818d7a42ca1e4c6c1041a151c2b941338cea1a1c239412b82660b8409543c587920b741e24a7d950229dc3ac8a7ca1b30c7435286d0967b2c6c59e876f167d435e16e82eb04612d365908b4d0eaa2d3a86ac17d08da133a869c0b9028943460c090cf80660232866c31b046505e60bc90cb80620232448c3b9074e0bda3d3c7a71121432617583c0a18f00c40c3808ca18b0c64369480980660f6a133c26705b22024861c8bf103942fe35e90bea18300cc04750bf863a1b4a85cd0b905da1d2285ec101026142ee39c85230c3e106c27e50b98d7e12143438742846b08242bb422f845e0b7c11a50b7863a1b4285ac31f0da542ce18f86d0a163084429f8572a15f1a8c36650ad804e42ae041829121531efc462880ca14f029c054807700ea041c1c4831b208d42962009078a147230c3ff50a182223b4284fc1610dfa021484ec4b321371f0c84cc8a510ed425e022842b013542563548690a127008c1108062900b1e9c40250918b6a1072847c65f08911fee44187faa11b127c348508b8ca216d42f45089a0aa08e2843c8c510014216022908384ba0272840d0590fe941fe04e9055a0aa200283ec4a308391e8e01387a2a0f71bf42e75079807e018a83bc5b104b608e283ac6a10d9d41ce03b80750ff30c6c11647a383ee1fe43d187c1010521064618840a0e3018c837c7f7118a1eca836c62d0b9541ae2d785caa0d3234440c506782220722832c7ff11861ef2831c045013941863288446959b158c56640df871a1b8406f505f813a41762098238a0b71ef482cc8c30f91415e08f82f6a0ab23143e5505384ca08e2828c89b11061f12827c7c1209b22e43fc504b8aaa172a824c44d08f5037e35f84f50ef21d1a06cc0d901be006a823c6c104120bda822c31b0202121c097804d00e20fd2821d0431692164c54d50438af6160455050418af615fc59a503f841215ca81ec1010909) (ReplayFast.packedGroup 6 0x466439c84cd21f613f28b3c42322ce462c1ca91c7a30a1f14441881123870a4c12a919d836a02aa8c5cddf1bba45be0da9198a2cf06d48ce4dada2723e6a630cac51f4a10b47cf4ac5884610847e147ff8c22093c562409981323de2271c52b088902662718e4f085e3eac04c8c610a4a112404c87ff18c2138c7278dad08623ec432a872312b60a0c1254dad850624460c0891098c331847cd4cd98446018a400c52722b11ffe04c84e318c220043ff8cd9086210bc8b3916f1b5945de3a08500a2e719dc34287249b5b0a0c1278dad12ae256c4a6874d0e4614ac4a890c512b21d644ae86e10c160e0424b8746a2df026463084e310021ffc66c842f072e36b27e0cfc1229a3ed27e7c4131bbe3f3c8a68fbca2cf3ac47e2c52b1efb10342224dad8506093c4ab895b1b5a19547e2872304b2125c8c589469b5b0a0c13d8259128d33662098e571b1e459c8a680251ca2472c70a47ff89c645bc462880d22e631842718099100236b42178cd90a4a10c43ff839722363df28b9c29304b236b277cc6551d6b1ce430f44c3898610726d6ce571b1e4634678480188263e8c6e891c31c9a45340ad842f1f3a3aac7cf823b893a148486a40999b5a02640a88395029a138c727842f08260964149880d118a225440085cd22ee08ec75a84a3064629d605c81488f931b9c19540999b5a053453a84e318c23be471491731126225446188c50f92203404c8d19237b00ac0464dad9b5a138c8de82591c9d46f61ca8413052646a6406911d918a200411c4dad89c6318477c8e2922e610c444a88991e0a2314452880d10ee471c78383971b59026604c8dad84b20a4a04cc039085e3bfc2188f05072e3c1c39c8523085e3bfc12c8099031e46aa53ac4e318c229d40a68dad02a205640aa8d9f1baa37446c780b9093a10c421781491bba375c28e8449099e134c32a846f223929d627191bd072a29d4462880d0526104c8cf85cd1136220c3e2808504b2363a8cfc2591cad29d620988950f7e17340428dda94e329d41978a70a317183420e5189862e0efa7c2c50b096520be851889289c7138c0d0882e9f0714bc88d4f818a5e1122417c82f09c63dde053800f1a87059c046482f89c631844178f811b8e3ddc8c691671a6e007401280471a863a8a6a6c12100e920be27181a1105d350e090840d00e920be2718c61105e350c0a68f85050646246a680ab118a14ac12a880d1f0607a26a1cd4322ff06848c34f85835a46248c388c5101a350c29280ab03d209547c1c38f0525350e7d18dd1231a350a417c4e3034220bc2718c6123860a0c8c591871a9a0e5c66c852b085a11243ff86551efb46a46a84eb188263f346ee914d1f7535368c38cd9085a1ffc127895712b619543914cd99f82375c8c68d48905f138c63091c3082606b42929189014e02ac8c388c5006e09543d9880d05260a441c781eb021a11141fd882f19b21732417cddb1a9a007c03047ffa33e353a271cc610506104c8bf87ff105e3df47c08ef11eee173444a8899118a22943f788d710ee3ac42168f8323923e141ce85130eea138c0e551c98822195422485070a5212cc7bd482f8ffe0a0c4178eb1829a24461258090905f31843ff917f082610444888395239a063c7cd8eb1118a2254417887322ee17341a0842d06463f348e484b31f7205d424e808d00220522758c7ef101a071c0e582930a0e095422480a9001e011c0468eb1085a144c28681751f7a19547dd4eb19a9204440b68eb0a39b24441ca87ff22fe104c20880a70156003c12a808d05262034462889510e645dc2e681751f721434259491198c21ffc8bf82831df245cc77f8899085a22947828877238e0f147838397122226540ba8722a38f104432a84490a0e14a42598efc8fff104c8e38f811b8e46342e68d371126011c46180a90ffe095411c51c798c2471c6d681551ba536b62098ef91e0636b48ae815b231a3bf47458d192397103489951c7a2fe318420991bd072a462c0c791c3238e45dc2e6842d1bb63f3404287bf118a1fbc0e591c98a0e144c88d8fcea38f0e5444a88c5101a0a4c14b825519b2471602380a8a387104c7d1914b1ba1462e2099189118a2034149829704aa02b4023918b19b3226c44187c5010a086c66c518b8b9a462a8cbc1b5014d45fe8bf8f810826173444988c30ffe06d425180a70156005412a814b064608ea8bfc1b5232e0e54209917f0b9a317425180a7015600540a5841d07061bbc195517fa2fe22528cbc09522e6465c44a80ab118a0954406829104463c028e0c523089146fe0da918ea37b45cc8a48dac8f8f20d43e34c6198c246528c8c739092e061c28f84cf232213f2630d139036a31828ddc8a50fe146e64418811234546de4068292a36b1ffc461880aa35f2314439519188ce121a8c0c395234531862128c611c9d45e62a683de98c3108c8c88421082631847be8f851f023e0c61c91790b9a466444c8f7b114a21dc8c08ef10a4e46ba8c0c4211efa104428b84b3029a054c8c18ea298c3108c8c884212302461c6308d491a9e2d9c6a885270e7246be2808503093e029c8cdc04f090d31868c08421233631848bb8895118a203405582550522088c7df519b884610848c8919b08660a0c391866d1399318621191810a4e46bc0538051009e318439c85012367140c24f91b18d86)) (q (ReplayFast.packedGroup 6 0x3a321f2c099083e10a478983971e2a1ce40498f0b082212cc28391aa81e7024c04c8427083e104c079832b9fbe37948a68fea81e7024c04c842b083e104c0798d911cbe453473240f38132107c04983e5072a45bc0da8099083e10a4049842b07ca1f6c44d8395084e0a0c0558275049e1ffc07983c50e462b2437c86fd1fcd03ce3a6873901e628743c78a2281e7063425180b922ca14140a582bf06561a1c36a848701e60b841df8a4115960de435b872f033e235444387ea8fff107c21483e50fb6128c8ac87fe913705540ac8de28fb7104c7f2914d1bd50f962098f111e1645346d7409381261f6c29c8099083e3f6404c842b083e397404c80930fb6226c28383e5036a05440a68395092e026420f841322ca1b9c37c85cd112a231446b87750e52141439380c1017a121a373d18f1d8919a68c78ec287cb026404987db05060f1444d8395092e10a420f86690dce13cc51a8a33145e10741f28609146128d620f84c91fba1be45918b13083a0f943048b1e8dcf0e5424b8283078a45943738a33083a45c430685bd0a0a02b402784870cf2115438f84d48dcf0e543738fdc9137107c78447db8132024c213841f0a3e3f52373c6f922f519a67fd86690df228cc2648b22812702642158427083e0a0c20987db078a226c0498e611cca38ac7348497072a1be42e68899114a20c451a814d02a2134c2678e170d5602e438f86e7029128d6213841f0856398424b84291cce2f145e38341064628d2049c89b05060f14213841f082632047f78feb1e1a1be41cb85cd113222944188c75029a054487d8ebd093a00c405c84cf01260524355911e98eb109c214841f1fda0d0424e832318ea31cc51ac175146a0524267841d01821aac7e74c819902107c2148ff7092e06d428080ab2323185c20e4c81892e104c8c883951902173444a88c5101a470a640c429083e1bcc37c8c811ff6467e63f8eb0a323107c2098f150df20e5c2e68895118a20340da91871a360a5c1118f0e913710ac20f84132322226c6c88e651c5639a437c914123094646213841f08263fbc7f586f92282478244dc41f092e226c1ca87ff22df471c6f447ff836a0e541418429083e104c055850104aa1ffc37c85cd112a23148db47ff878a1ffc7fd489b88263c4478a8daf0df2173444d88830f8a02140a6815b237e3a323edc099085210ac213841f0fb63fac732916f1fed1f6e04c84290856109c20f84130fb6173444c88a51062477c8cf8bc7178a39847338e2b092e1ce48cc839509fa041c8c88e1702a20d0419181750292134c060870d23a1467e8cf84130b9a2254462880d0852107c8f1916f072a0a4c14b8255238a086c6ae51e38852107c8b78f12a3bf104c3ed85cd1136220c3e280990856107c8f091df1b22461471551e1884e107c6f291851e19477e04c84130fb6173444d88830f8a45bc214841f1e2646146f550fb829a127426947db8de60264214842b084e107c3ed8bc71cc2399c24b90fa8fb702643798429083e1f6c8cfc427083e3f523edc7db1fb51ede45287b6a2bb03f48974989932211044c44fd189623f068d7885a9aa32254462885a8fb746640db915c813302647bc4069918a1f6a033c0690002019a04ccfaf013235447e047b58f6a22e44074cd9807233626a8cd511f5d3ac675884cc9b5b11ac2328fce9aa336b404c86f91aa214a47d94d51813236b46a886f91fa2112432a8fb2a3371f0c8dd81ce9fa33ec42168faa9d6311ac72dc46523a135466d680991aa2147437984971d6135466a880990de636b428e849709a6053472d8ddb010a1f14441881102d63c0c1ca919f0525396e379851d092e133437c846b08ca1074224919b1cb6318c63284311f9e3f428cdc6552335477627e86c3020e121a8eac8b90fb9466e72784311f6135466d6851d092e02643798eb11aa121a645f88689e0f081413c4d519b5a0264379851d092e13346a884970a3a06b48b284ff1e0e029a6a8cd511f5d3c1e22a919a9aa306d404c86f91b5a1474379849709a60534266828309fe14047838395230e47546ef8d51237302148dc87c4a3ab125c8b2828323321cf48ea51d7857e0caa8eac45523a93c1e28e849709fe115428091651e0e466439e91d5890e0bc40278279015936b67cd80991b5a3f047d75139852e45a48954fc18dfa3ea26d6cdad050624447e05117892e445a7e0cfc12271474e023802b00ed462e43187f3906a1fca7e0c423084a026437984971f82395c5e18e590df2462a7e0c1b51f8147467e7841ca2bb125c28f8739099a13f487cc6c321f13f3e2de85bb0d213f0604c86f31b5a3f0437c8fae9f83125c1418fc123320f1478383951f9e05340a890d31d6d3f3e0ba81451466005420e860d01593f0621184971fa2147c758c17509a536b604c8dad23a247542128423084245748e98eb123ae3f3c7e091db894647627e0c4131f8147660d68800a3af1be437d8fb8a3ab3e8c37e8f9ca2bb02646d691d1084a45741ca91850f8a220c408829304aa474c8ce9138a3a7395c37e8e50a3a3376c37e8dd4a2bb104c8ae8efca39b0e540e54dad813236b48e691391f461be47d3852d239f12743799166a39b1bcc24b852122cf05ac2694dad9b5a3e6c8b38faea393063c0e55167884a108c24b80990de61be48b38bc31cb2462e72d851f21f7) (q (ReplayFast.packedGroup 6 0x201e41a88068ffb20d43fe47df906a1f7a3e9c8350fa520864628820801b231400647f7918a1fda24ac887092921ae443886a9097221c42547e7910e1f9a444c8ab111103ce46480f28f3f23243cf48279192209a05ac8d10169220e44188da90fb229446c47a191721e82422c8b910892076461881c8f3b230c3ce486f9186227a42ac8c310f919c645b867090a722d43384851916219c2427c8b30ce1125643784948833214c20c484d90a21062410c84f0831207e42a8418903b213420c42d990420b6240dc81f05b11f6640e82d88fab206c16c40b58faa02d23ebc7d901691e7e3eb80b4801b1e7c00647a98f5200323d2c7a500191e863d0800c8f3b1e7400650638856418a87dc02f07b543ce35e91028f171e2c86250e98d8243ca872c45d224109f635f827ca16f1b0487250b58d8243a2858c6bd216942be35e90aea07f1af485b503d8d8242c211ac6c104691d0e35f87428e971afc3a547458d7e1d12368c6bd0da11b3635e86cc8e931afc3a442d3857a0b4a2bac6c10ae915e636085788ae31b042b84a358d8240fa2b9c6c10ae515de360857683df0b040f748a38d8640f2241c6c309051216361848489131b0c24446838d064582440c8a3114a220205ec49b146902960d0872703d2005405e83a5076e0294854c26905ed229e44188a69ff7103c1ed4feb8b5e44a27bbc72b0c0939961db8dae9bdb1ecc3e58061013604340c781e49b5f01246d74de5874a09bc1594daf80960bda6c8c18123791eee41a87ba9903216c63ac7bf010131861fe843a80fb0ffc21d407b80f6003c03e4bc78d521c7a58fc52908912c4e37e84b2955700fc8af4aa780a209cc0544a8f8d521c92520c1b105ed28d624c86909467318421384291fd9208e8a285ce8fe30b6441f88228f6f1edc3f84a31872a3c22517c315077d22b60e78873915a21ca43bc7b710ed226e25181b51135288e3d987bf918a1efa1f2c01f07c923561ce8f92915f125c267489b8daa051244ac1a1231d223e375874691171bf42e64831803e088c408c08321520a5a3ffcaa7151e1d6455547dda1520a4a3c7c0470dcf00b403946c58e7609d430f46698826104437e878e89a3265c4c587591325121e125808e86831464259433f8a46446a0f3c21d051d026611182968127026420f8f87013210ac20f8e5d012606840498f7703cd0cae45f888a83cf024c0d0809901260d04213841f230e079c0a6833f0656336c0ad918f1a0d0cfe19f8fdf02c2379219fc14d067e378c0af91831b410cfe0a6815b02c2121a195c32b029a0cfc6f2815b231e3af219fc6692332134419f4669829a37a40ad918f1d81134620986f923490cfe0a68ded02b61b9a195d187072e0cac66d8d571abe05848cc8d5486570cfc1cb84d1065619a48c681611fc519a68ed8dec89a337948c68fea865746646f6918d1ff1079e04991870132107c1a084270826079c66d8d571ab60cac8a68d548657461c20991991abe1be48a541e783ce026420f8093084e0cac2688fdf1bca3fac37e918c89a302640f3841f09a2026404981e706560d0420991a5083e1be437e91db1fcd0cae20f84270656379404287c51106204414b82231fd10cae20f83410a42125c8cc9165065613468dc8de88657104c8d2841f0de61be48cf41e78126461c04c841f0682104c0f3832b19b635548a68d5a865702640498341083e461c0f3842708260cac04c80930682107c8c381e7072e0e3c268866923b63fe2334c0930132107c20984110b9a225444c88c5114a1ecc4478877231a378c25a84611bda149c39c91d9094219a439286a91bce088c852801d07bd19a63ca86c51bce088c20090a50b4e00748bc44d1883e19a437e8de9003e02143df88c509a23fc2334c41f1bc6007c04287bf118a3f84268c7b307c9079e1cb8427083e079c6ab91991abd079e1cb838f084e107c3348de51fd63fbc8c6801f0a5a021437987c111721f740b5849d09a21c9c0f38461015e02e408680d11d7919a61cb841f0a42125c8cc91651ff237b463f918d0de63ac21a0c429084e107c2098ff71bd63fb40d6914d1fca0d040a6815b0cd10d06209841f08523fdc6f584271fda06b48c38d5d003e020c3e288830f8222e43ee8811231a45347f2834123451fae22a86908683109c214841f1fda14841c7833d02d61c9c0f38669015e043406740938132024c1a0478fa34e17321f2c22321490d0620f8f8681e722bc3384093813210ac213841f0826104404980f306823f7c7f58e611e1a1bf40ac83950b9a225444c88c5114a1fbc406883110ee0d0c25a82c508c20f940c787db0fd63af21f2c395230e468c6ab434181320d0420f8fd8868303cc04980990856107c209841107ca0e541a0818f0f1e397c37e81590b9a225444c88c5114a1fbc4188877068612d416284610fb6385c3f5c0cd038d1f6e018816d017203ba3c7c1b5068310a4215841f082610443c783411cbe399c37e85cd1132229443b84b30a0e14648d68e688f1f05340a88159090f460c75d4341872a104c25184870b9a225444c88c5114a203441882930682095419180ad002a052a243c6fd083e3f4a1f2c093013210ac20f84131e1638ac37e85cd113222944188877036a026420f842b1c56024c785848707ca0d0419184a30e5f052c36ac015014d121e0a6815f2306) (ReplayFast.packedGroup 6 0x425a98ec4a303754c6e2da861ea6331f4c42b5183836a460a3edc0330fb54c5e35882d0a62308849885315881e2022989c3fb07b14c460118555250e41bc0fb43738a9a2022133c37304cd49862149260836f06dc053530f800e017a986c53f0d214c2e250849f25a94c262d785cb260f449c40f53058a86082c0f753038b5e2072426c845109946fe88287ee8fb702e48df87daa60316bc41052ff881e44ca97ec4e708ea0fca97dc25d013d4be62d78238a5ef05249448144915701341fa88ab07e5420e2189082a5eb05d404652f38dee146425b46c786021b1a978c26520c54bbe1788278a56b4ad439352ed89a6133c35586e30d214bae37792ba8ddb1bb41c38744a5d30e140a452e784ca41fe83f9052a5cb06d48c352e3848a023a970c18f03914b7e22a84728f6f1edc0e452dd826616fa96dc26523e14b660ca850d252d106620c909924194b5e25392b1894a4b52754c1b50946029c055841d002a09b4958814a833f3aa40cf52d58ab6157434852d3807e0084200904924064a02968d20d25221f4c43d52cf84ca414c82a9062a2bb457403a52cd8b0e172a965c40922654b26016846d146603a407786b1024a0b42963c54d0f454b160c790d2a587041c244506d8b5641b2960c7bf22614afe354855ea57b10b440e50a9814e42a405447df8fbe21ea95dc38323ad4ae6139827505ed119e2339270a1530e24854445d88ba46c2906c50d24194ade12a80a894eb05c453a52b583664ace20e814925631bbc8eb52af892e1332956c7b30f7e2b12955c0bb08fe117a415c325105619c2920c14f24824a02954c5b104714a9e027805105ed41262149048948306cc52047c981721f2486952a5a4e210723e4c14903661f22364c7f110da11ec364848f09614a8e29d89b6a5433f3c83e529f8a0a13fc94ec7390a754a6e82a809ea533063c04d5297a522072494ad1bb0f9d4a462179290a52704ac4765291832a026a947c09b20b60202946c71508de1352945c5b520f91f263e484d4a5130e143e45259a4b21a42943c22121494a16204803508da03a407780fd062204c2941c03900c14a060888060a4ff142c257505f84b2417a3d0c8050f4903160f980c50f4149f61228090a4eb49d483148a5862a08b208fc11f114949ee0d69186a4f32a9c8969186a4ef14b426943e78852158c1f352758f9649ce3df8082a4e316e4937c5b70d2149b607380e90d660b42935c6b105ad49a60d28144a4cf0fac12a85610c39414e2d89052a4cb02ec3485263817a1a442dc841ca4c316c4410525f8bd217b4387866aa4bb1a2c242525ba35a446402f52598176117a92bc21b247e2aaa078c3eb21ee418a075c0f1002203aa92ac21b22bf45b4511915ea4a7068405652518ab615741e780bd09aa493e2ec841ca49b1294348524b9446020a924c0bd0839491e0d091a4a48b0e0c3e45243a47e0f9291ed23d010149065118080a47f288c8b6523d8f82442c030523b8f7a48e682c921aa3fb00bc8fe52378c0648d64509233a10e41da918c8b300e548be3858690a45b1c3c2f3522b804e021c823d06520ed047e32985b5009a00bc20491fd07b201dc1f98127023e4374823874104de187a452c04d005e10248fe90fb07b201dc090855b044e15cc4525229a4361f2c3df8084a44f1e749115225848a4302911c7bd010d48863cd87990dc21d2a90fc3870dda1d2a90ec53f0ae5486e12c9062a4334174464488d88620994464481b911a206a90bc255052148568328238a427029c02782f6a4231154242520f8b6a194c2f451ad886246b2906c48d0961415e0939056a4171f1c04048a5914a0fda904c55d0bda1aac1ef520798ea210a902c6ab0e41480e42087b0a4030fec1fa51ff806203ba8fec40923f7013403a51f9900a08e28fbc73909f947d682c809aa3e7189410a82b2a3e3422405051ef8dee190c2e840c9819207ca8f6c54d07b547ae12a809ca3d30f648f3c6af0abd479623083dea3c7013400d51e1883620028efc6250b95476e37b86430b9947662a681f6a38f16bc12c82388f5316bc3d48856a38703bc8dfc0e90d620c4416851b7a36e08e2485c27b121546e611c882f0b9546de4038856a35b00e484151ab8e961e4a8d3c5910b26018a8d2c16521a5467e13691d6a31b123442b517b80a60954056517988d21a428b8c3bd0cae0aca8b7c15d004a021a8b0c03507bd45662e6914b882e12ca461c165118544862518800a23f1ce43cb5103823e22ca85cc02f11a7013420480768fb31f6446950a7891a2072824c56307d541161f590418c063996453884698c30e947324ac5803e0202373c1210dcd28ce01a846d07bd236e13880a891b300e404d411b8236048c17b48d184e202aa464c0390139231602980ac918702e407448bf8dda0e1c8eb48b984ba418a45bc5ab04ba181245ac521234122ce113822905ed22c602980a69157011c85348a588aa411244fc41f18c101f620f807c889b1aec22648958d7e42e22b5c6b90ad515a635c856888f71aec23d46c98d76412235ac6b50d911b1e35a86c68e671adc39947318d6e1cc21f6c3cb07d90f9e1e583e687d70f2c1f548878afa41021f4c3cb07d121460b288948f930afc3e4483f9466107c56247d7907e1f5a415c83f105520d645f88508fb322fc3ec47a9906a1ea2419c8351065)))) (q (q (ReplayFast.packedGroup 6 0x523e3e587bf22dd52360d181e2a91705d48de5489861e0b3aa43c159239952160b79182a907096404e543f8b6250faa40d3c722dd181e4308859114e215427484e5031e11d405683f904aa1584303547f8a1251f6210843ca8f700bc1ee54798dfa16ac9eb456b8622038c097453d83fe14f42b55477832a2b02a3ac0530ada0fd2a39c4230c5610f2a38c64b087d4f3e21593cea8df108c21d5267808a41644209267013951b61238090a8d70e5414b4b1382b214342468b12a8d3055404354678c8a16bc21e94659aa2172a9f6c40707ad4bf6246885520b214349488195006e4bf29e7c84120b201149e7809b08ea4fb2a31c03f07d5518612c90aaa8bf1474222545d8ab61574a2dc0bd099951660838484a8af101c1ec545580ea04061f98101225d482e259920b10f5117e060845ea8a7148c32d8442a8a31aac239544f8436019aa26c1ad116108fe12a823ea8971c442f75343892e147c9a1544982ae4fa69f4808484cf099c11e54478c9642aaa22c3010d69510e00f9434a88306d40a5543f8e561802a1ec1111e3950ee323843ea87300e4920543780660f7aa1ac039084a49f693e8060a86700f440c485f90be10e2889d1130101276616489d8a863204c165542f80a60fca1e1c317078550b62118639087550ae1fd83d6a85300bc1ef491388564f3a476c8ed121a03344894b33884a10e255ac4c50d561c72544c4f5071a1d2250ec18b01150cee1fa91b0866b254421a894e86630cec1988a19065e2872198c33b06620cd455a4a8596662a242c18a84958300e49b68062956712141fc433b94362acc19d8ac097bb0b245ee4ac383060d9a55ed42915922af41978ac2a85350a45608337156950a6199833d15650a16071828481f703fc07d801aa84f05f4236803501dd5096212809ca847183c1fa51ff857a0b0c8ff542183061c4c26b541f843a2a4aa0ec7bf10b610eaa0dc64f274d5066081801a874715b41fc42858d660b520fec28503fa0e8aa0bc425013d505616d86d08143011421580a0a7f7109421d4a83a7f62a0a4f6c9f113de171c4f654138836193c2f346c78d321b1a51cc58b1471209641288c6966716742c38b32a82316142cd859f1535503e20f843aa81b31341fe8c68a817106ca04c6c10d7e186aa03c03900c5501602a83f4a8070ba402c9142a8030ffc6b253ffa7fe50042008d52a8033e6c9ffc3fd080635129fec293264a418a9fdd3fb27fa167c2c88a94a7fb4fec5508599168d4fee2cd85a10b2a2a4a541ca8327f62cb42cb8b34a7f7164c2ce8b2e95072a1c544858f15054fe6325889ea7ef195422153f58b56108c40e53f38c8a10f22e1c5c3103947d601c91f50f794fc621f85cb27df0fec2a683dca2b71ce48ad44eb831e11d427553ed831e13fa9f5c15d22de4fa684d84b0a7cf12342108820a7cb01141f553e3871209e2082c10501fa01d29f0c07500ee08143fc53df80564b8a9eec18b048202429edc01101194f6618d8230a7af450404353d587620ac29e9c1af035222ca9e8c16b0e4d4f3e02283e8a79b128c0d284fe915700bc20488aaa797102c22253c98342029a9e3d11108794f1609282cd01cd4f0e2d7823ca78300fc1f453bf8e921d0c16e86750d9d4ef630793bb842215ca9dcc4a3028d1b9600d914304160bda371c6e30dca1072398c3770e614ede13a81ab0155207e246881ea76b1a8c86c83dca7671e643cb86a1207d4cce013855526654ec62958448a75f014c054439f8d2e1d6c1cf86b4a75b4eb45448a850afa2a0a9d6d3ad0b2e162c59553ad96661604597483b8ece0c1c35a883b07414eae322807ca753109421d935b01394e9e2da85ea8dc31b843a34f85891a3e129d2c49708394e8e0138082a7430004040539f8ca618729cec4130b954e6e211863108754e662aa87a2a69b0f2c9a65397a6b6418a9cac509086d4e4e2b1938ea7231ce4310538d807e4124318938ca71f16943d38846a71b4d0403e4c8182ae32049ab538b871a1d2a434d05b25e119be2d486f30bd515a640e88930b990cae19588690ad219bc23d5389a24613f41c68744a5d34ba48695387835a07aa052c16b01494e1620d85e8a70705ac9c0c49d099d4dfe0278890883316bc2468418873f20ec1cf537d8a3e47da940c02125014dee2389178a6f305b48695377a6ea44449ab5375803e4dce0ab8080a4fb4d2421c4181830249f29b8c32326df12740a4536da3ea1ec29b5d099095d4da60b281a521a549be2f785e90dc649ba934c4a324d14d960b59364a6cf06b40535365834a07a29b1c85b08714d86266935f8b7216dc23584650d214d7682d888ca6b71f4c431535990b2416446c53578a2e10e29a5d33d26954d5631e93538b5e15542e581f726a31ff444e534f8c7a4d2a9a6d0490b5621329a5c023250e227c9a4c7bb10c54d1e3cf87d4a68b00fc920c01f24814d0e38784cca67b1ecc3d887f7108207dc2bd83eaa6631f143de87fb10820fac2c3857b03ed49ce20f801f266249cc99e5341908a217299ec03f0f66210c99e533f9f8212da99ec3eb0b0e2aaa99dc5af0b96354444f5339a20a172a99bd12710c210ea99ac01f2667172c8288082a663007c44f932fa222020a996c1ad11a14cae436847aa653009404153278522027c992d05910154c8e29f83f4a643147c269531fa0b2) (q (ReplayFast.packedGroup 6 0x577612194e6abb7055c90655d98bce106c26655d7884618c421b55d588524f0295ec48d0b624af2ae9c7c122161ef4420842715561604a3155d1857a0afc1b455cf85860afc0a455cd88463b3a810c5110a364082ae5c0a7036242a2ae4c61f0e5213a236ac16b03421b54393524d894e4932a3ec51128f9571e3df95c2ab8b106c2f655c390b651faae0d3c7010156fe0d680aaab7b158c82055bb8172052a909d4fb087d44b68969212ab730d8c09b836aab6f1c4437042af855e0ac418a8230ab6b1c6c0c191169eef10b47bb4b4b8ac618bc3958b4aab6704743c755b18e56273aad7c62f2abd56b6a9e8858ab0708543d1522781fa04b236bd111297d0c0e3a986d683fb0c0c0fe439f804e489a183c307073d4a169429132aa0f1eaca83529b84ca4a6a34ac7670d2951de2179476a87f10b4a1f538d88064e323edc7db286d207e210881e916f18b445b54dd8042560a89fc023227d51a629394dca823007ca34540187fa5002542d41115094f1601693c4a8070b9ca0155038cc22c7a939c40124e502d615d80b48faf0aec3eb479f85761e7a85dc655217515262a4958e83af0dfc0eb53e588564f9229ec5810a7950862969420a2430694890435386a6540aad5c03307b1439636190e4ab534cbc9fd42b98572569e2d8823c93ab274c4cb876713a956961d882b4ab47127420e55a184ca065494d52c5829a4b12acfc525211d56762058446a2cf12748b3559b873a0a4aaccc71b2ae5565e3168602ab2b224c2e744e7891a139aac9c40b21ed56460268d4cab1f1bbc2df45fd8bfa13a2a46c22f064131860168d4d024205948818c612919430e861861aab1b068c1d281e8ab17102c27155898a7e28d2ac3c4970a42133aac2c51508790ade15b802703f5560e15d82b70222033aac0c14d219d463e0b8918eaaff102487d557d881a43eaabdc529088544fe15b913eaaf3126c96a55778c7e172aabac41f07fe518aab9c49d02ee1352ab8c169064e068c0a15103aae201d48818076aae3012c0249057116601eaab7c1a5094605a40a2556d848e023aab5c50d2ad312349f555678a3a112287bc65f088d35360168d4ca10b011421590f72109559612e90acaac752fcab0d11129a94e5e3259396aabf158c4e1555d84964302a2ac02b009a102ca2a555b90b6556684391c6aaaf41344015555a86620dc1d055539446019a6f6c0391bd912ee25d841caaa310842848438aa4f1084a93554f80724a423d7c48d09651c063d788c70e014ad60ba849d011a004495a554d82da460aaa5d46500f954d60119534aa93101c22355478d4a1b32aa2d2670f61203e12d81f705224134407554388ca12e48e85541884618ac21d553f8cb2111a1f2d24b07c954f61e5848d084e20728cfc4a70156467ca85553b8c3a18841c685bd09ea1d1aa9cc401269954de2a683d6aa6b08849aa5533806a3fea9b4c4a326d1217e25884212132217aa98c02f08120f62a97c2210806008ca4d5359884a4d649ab552da0de07caa95c21b0072008ca94d52100c5549e2888438a9430654217850d091a5282a92c42526ad548e018808aaa431ec482c87b3210e417aa8fc455090554760239187005e1034222951b83b201d2a8cc48d2579545e2009048aa2b16ac31385caaa2718f444f55118cb2543e2068446a52f011c46d43c3832a4a5a0ebc1d7078554361a79244aa1702e40a1550982ba056c69d55078e92439c1c08366a09f413c0fb5505a0ca4be23d2c7fb0f4920f634f82ca8d2b0c1c34a83330db60e8441e86feaa070c3483ac6ad05a11e163c2831920e954060c194fca88b1a64a2251f58d421b32466c6db064920e61c58748902b0e0c30f41a9835206bc9184813880640423d6c4250e6747d456246d78dae0dc440988150f5a233c41c88cd0e660e842868700a53710c494d9052a9ff413c0fd483b8d2a20eaa7ec71309a553ee960885aa9f3007c01c92ad00c553de18787e4a9eb444404254f38d4e53ca90cc7bd20b21f144029218a9e70c4c36854f186261a9c16852678856499aa77c659276153b632e87110bd553ae0139114a9d307cc837805ea9cf1c6c2f554e5804e0202a71c00901390a161888284a9c30e2403a8077020a4574092820505ed537e3528a80a9bb1cf40d78500a1ef43dc82450bfa16242fc03d54a1a942139a442c7d31109536e18d82f6a9b30d541e254d7872e1bec3ba54d582ae02129cbd397113d534e1488303052553460b080848e331c6434854cb892e532aa67c05307e950ce01d9432a99b014c00d54cb8a3a1402a64c16d2195530e8d6825d2985531e12c94c5a906530e9928290a9833f3c9d254bf8a2e10f2a5ec315078d419e0a99066a93300fc1ff9498a977014c45883f3031e11d427354b98a4a1112a4cd49900f9513e088944ea96f16c430188a90471181e02988610c0e229c20b8600a96b011482441d1808e46f40e880aca9673f0425954b184e24ebaa57c0410322026a9b6d36d00c152b6007808aa957005c1e483f4a50f008c94354a98852518a820c4292082518a454c8071151529e20594a5809a0fd2a51c53f0ae1528644287d30135527e3e2880520a55276829906522dd480e9018064a937109401c843b29334d240315497801e023aa4ac02b011d524e01f8401214a480c8245491808e08a4113912d0159) (ReplayFast.packedGroup 6 0x5cfe01395e4ae7b1554b564a378aaa293a516ca37142a07c4516573b8d0e1c7a0e8d05704d20742067c02902a20b240675739859207eaa7fc15b059253fc04354919aa25ab20a4c24102910bd601582e905ea524414c808e97e32fc45f782f6ae6f09549544add8c8e383a527cadd149e162c5704ccb81fa49b2664ccc919960bdab6dc1a12db52ace347868315655cd61de852d03d95cce39589b8adef090cb7b5731914e1802b97c6252bc95cb60a5814502d2475ab7bc65d2ded5cae38d969aae5316ac3139128a0cb419495447198e265a6a384c7090e315c9e0a58145068a0d3415a50218a2e40827efc5191fbd5c960ab8ebaa1c719f487157178e3e5bc633b85be966b4f1c04145d98bb21332598d6f12e2e3402543ca85166a2cc42c58a86ae4715ec9f2572180724a02b8fc35b01d95c760d2852503d15c6e0d183272c155c66026840b07e5083e372820f05ed5c5eb78815b1a2d5c56026840b1a995c4e01c8f1b2522401ab88c51b1f6543ce879878503d94966446900aa0d30c2401c90688e0b4a3426a870524b15c3e42d970d8fee07cab85c2430bde1c5c93757098df63e12b83c51d211d512e121944aae0b106c26a5069842e027404d80f506ea41a2b81c42f26d922be28e88aeae0302e4b7fc16501cd0d2e1a580eeadfb1c6c2f656fb832a425ab2ac5612ca95be61c0861eabfb57f47c356f384d65bcab46c2c32d19434e0b790d2adef0ecc15a56f5831e425ab79c26f05ed5bc60a781551a095bbe83185fb27c95bb60ab814f1a155bae77a8ef12a7a3bdab74c22103ed4a268c78a7525125852b5cc5070895070604187bf10b61ef482c84252d7223640e08b32adcf21043de56e587660ab2b71c6f907320d0ab70c6412cfd5b7e39484d10eb61d844da56dd8342052ab6dc16903c55b662df841ca44348849d9903f0cea1d2ab6bc48b02955b5695e81612445591e37c9646ada74da468456d1886210bc80556cf885e2072b66c6f72c8d5b2e5c28b8105ed5b2631e93faad8f16ac31485c8ad8b439c1b24f9582b63e5240bc8171da94db601c936cad871afc31056c1891a12bab5fc4410cc55af62468d3cad7718a42d586f902b64f5ab23c6292c8d5ae68b68a2325055ade42d91052d5d5ad6b569010a6bb4d748b656b38646050ab58c6612d495abe2d5862b0b995ab62d5862b0b955aae13296a9a42a020ab53d24d02955a96297844aa14f10bc85356a3aa0a020aa3cc16128f15a8629493f6ad3f055c1a0c6f706815a7635b86b90c015a6e24e817709a51e6639e8798a9c3011c8e294e1230d58560b89614a55f14749575675acea1212b4cc62b08465792aa9c21b2aa64e8ab26d1372c991ebe28687aeac0f1c4cb0356778ac2108cb04561dac3a59dab4bc17123055a5612a92f8ac1705acb054e9182d61274748569382ba1bdc9eb40c7818e0182b48c22329255116a2287c4ad1f0e740e741cd8a260e740e6568d857a03b2acdc6432b355a2e1088576ad1312740a545c38b8612cab43c6f321c159de2119676892b02cc24a5685a65e503ab41c8412ae95a062109032acff146c21f567d80a60fd4b3dd3af04224f8ab3cd6711a8559de2d58602a28b45142e856578842595ab3ac45501d159ce42c9394ace3003c9e4566f814e0054073830d03c559b68d88504acd7354421b5657891a595c9ca56698dfa1742b33c25b0b6246dab32c82111414e562109394a7a306849e854339aa21742a18c69f286650c2b31c5ab2a3159861cb8f14915b143458981591159597e0888eb8acbb16ac214881cacb716ac2148820acb30e043a448538a1210dc9f3885a892b12544295657a602216ab2ac2550c41594e38694c0a17b439407780e9062242f2b28c2c903e5065e0cb84e8ac9f15841fa564d872a5912b25d12b200159262848d20a643125c99056478b5617328acc6fd02b245628bdd17b0395591612d8292818f031c3ce5643a502368ab20c85d2a4d4bbe17692eeac7f0dfc1aa83beac7b421c97c563b8a2e3d8ab1cc18b049558de21d9169a2d20a420a4c18501150476326959a821705bc0a440b7823a02dc0855445914e582245dc8bb288958d631e862b1ee558ce31e8f5aac6318e43259036ac5f192c807562da24e41aab15c82f25f158a6288913cac4f10842888436ac4b0e0c13c56098b6258228bdc18f22f5588e1c5837d0f29587e89385af2c3e41aa397c1b50e5d5886872801aac3f20143fd81f7050e08e2b0ec255275d586e2d781f72c334d442e74873839e21cc25b45698b5618b42b4483390662272b0bd53d10e22c4ab0ac49d09a9584e0b9824aa28f2c4c37e9146ac234414406560f864a209e41387d4ac1b1cac592560b893a051aaddc4a32b754f8e45893e3275d48de2d8825b246d582612d8602ac0f05dc26b560582da542ab01c39d052d5806a32947c94eb127453a55ff8732072aafec15502b63a32afdc26d01560dfc15855f9ab7606320dbc04f036d57de1d8836aabeb106c2f555f380a242a2af8c26d015557be02988b1034e42a2af6c6c10d86014c1fc4e918342051a744ce9102c205747444e919dea056c74855eb84da06ac05655e98846108480f4d7d8a1214546be55e784861c6c2f755e5a65e10eaaf1c423083e3c12797cf3b0a1e3cba798c5090a2a3cc2af0cf2502ba3a4aaefc6c107f1))) (q (ReplayFast.packedGroup 6 0x153498a46719d1e4304120887d07fe18ac2d583e1219e053475486712dd63bd4b398ef68ce3008c1e582c90ce21534a1b84611e2e1bf4b57889311324af484c913d096d19c6b5682c7a6a207ea058c1fd092a036c16380b10fae0ff433847d7a44a35fa338c3cb01b600cc860824504825a6c2d892f51d5235c46bc8565a7ce216c9ca40b1ae8e02c49128edc858f07f424a842901b60b1c2b28d0f219e0ff4a32851702ea342a2b2c0db092a07f4163887d07c24304120840f10590b1e31585ab079600fc1ff807d06864e3442d885910ba2fac5f6908724c221048858023278655d4aea8061001a552c36f8565089e043c3eb85570ce1065e08784290796003415d819681630ffc01f83cb00424a043d987b122161fdc420885d2aea575435c85670b62447400685fb04c60aec05980b1087e144423d886d0fe20b1c10f81f2905b0f2c06d88090a9a3aa4b568893112e413401481fb059234ec95e8d3c8f5318ac28b86fd2d6e10da1a1c03f00fa4d2494041fd892a036c0fe8d071d7e52a49128ec083fb07f424a80db2c8e0d0c6ac8d550b62430412282411ab63e1c3138ea9228e355a1a1d64703fa12541e580210222433c860814d048a09047c38ea924063fc47f092971fd107f624a84290796036c7468d1b17f62ffc01f80210b62433c01990c1029a09141208f111f0e0b2475492f51e1a3c2c24686fd2cba46dc3d488930fea20b405896cd03e607f41a15647892a21f60ba90ce8eeb0e6437c96470eea21f444c575d836a02b2badc4a3036a13fab4ec51729015a6e31586311afd590eaa08d66a7eb1c3caec4495892a590c9fa5579893255e2b21d6432d3636c2b21d69b07fe590c3d99087221621743d888412aea545c03e5643807e590ab4dc3ff004610a404195e50f8a1ef440288412aea545e2fd92a8a9f700fca8b53f5a7ea3c22419c15105921be441954f58de655ca9fac4950046597c9018fd6a6c302f428f84cd0f2e119439b8690892b5d4424a80db26c234721f3d5d710b6218442c88a710820f9c23a8429079616c493092bd0c02122c6708729036a14129b0c0db19ba10a406d80272dda02043df885b28024d5c6b04495892a036c66e4495aea212549b080db1a394d8621480db28025cfc31886351a1e53ec06d94010872549c2838d6316ee2dcc6b584970e1e4d8420e449581b6125466e80db1ace10a43158d1d2dda53d436cd4bf1ac1125606d8cdd01b6125406d8d6701b6342406d8d1d0c5616ac0139131029e1efc9eb885b0de651cc283969a892b359c598802708520f2c2d5862b27ae021c3e287bd224e229c9fa96ad2d3a1b642a685510aae342468e8027010e1efc42d87c123aa12a4af2947d07f60f5c69c8b7108c20b2424a80d4a87f229ca1f575181b6354a433c51b0c6a10f23cfc3ff26891cb6a088a232501065e228879f10ce1f5423d872d0a1a12340cb574d894606d40a2574780465b1a94bc6fd252d5bf62d591270ff620142e796e383f60cdcad35539807e10a4a9c56c78442524ab1ec2b300a22242ad9c6f72d8d52a62b18627080208842aa938f2951547612081730121480e200803f0442480c8244833adc620cc2e854bb8dfa12da94bd2bd10e21eba918c6ad05ad489e2d584290c06462eb1e88a08fb349c4b7e43938a9a28ca092c3930fb1036e09280db252e328206dc0db024a5d345d140db805e011c09286810cfe19cc17993df219e157c0f794370036036ca458472a067009c761d32f28f9089e1fe9464824b011c4598125044e4a5c4558fb0824f0feca5d4125808e074409281269c0b462c0e441d1aa3a5d1a093c227024e381476180472bd60742761d2971bed381609382271d86011c1f09297232e381441f8fed205e4f7ca4583fd206644f4a324ec39d86049c94b8227084e37dc78f901127be14441fe946520293b0e1139226824f3b0c023802f024e029a761c2271d86011c94b919720153b0e0138227252e48c476f8ec31d2e0ff49979526a463089c91892971e3d51962d785550c7a519421b5231a52e489c89887bf10b6549c1fe9010a44f4a5c7ed4227844e46e602388b3805e450a17ad0cf005a01d407095aa844f011c113812585ea1e3cad9812521510bd611480472b95074601582f503a201ca17ac0472bd60bd44594227a2fe089a093c0472bd6069c91881272151089eba382272ea24f7c8dc88ab1f5d46e61139227237247129aac02926a95d3e1e481ef24ba0fe2913c8ab1f59089eba882272e9e158c1f093df244e18c47ec57558a8216fc33a855eae9f189c2b183e1244f43040158047252e5d3c0569755244e01cc15389c2ae9f4a5c13485772e9d089eba893df201e3c6c02391972ea2430401580472eb602b491380730452089c5205227a19e00ac91382df291604d400d81ef0d1619dc2a1847307bd5d6e12a829923a60fecbad862b1fad5d6e97c880510c2401cb138fd6aea35d1cba857598a3610f2babd13122224e6aba8d7572e9a4714455929704d215dc6f98dd30c625d42babcde12e9b5d348e25755846a15dc03982df244d5d4e2a69428ae9b0954013974caea3158cba7c9c3053a2552ba6d06501055d163189744ae97164c0f957498b22167c0fb5747805e1034a70574587fa108caf280012e87503c9a09048a37309542aa86270b5646e2ba0c62b0846) (q (ReplayFast.packedGroup 6 0x591c1ff8c4ca47b036c5b99391006a450c01b8c4d174203be20f8035057a0b0c00f93772ba203b4077810d029a48f2ae8c46d19054e4662696470866065c01f95d117522e445da928104e21ec4885884110ba5adcaba807d0c8215843129391176d57469a28be6a4df1c6cae8490392060ae493756218abe0f7a937c2bf0e5e53245f44903984a0ae493788db001e4b8c06d86890cf60b6c17482bf018604a486082410e5e4bd45bd8cbb188a329439281110dfa240a937c43305820afc161872f197a065cb108c548573144461280db24de320c15c955110b6217443187bf22161fccb4c96432c8e5af45c8928120ce00fc0c788b117355af6b239225235e00cc17382e505b60ba4867914302e600dc9408bf116262f7ab4ccc2524de320c15c955110b61efc21080db2d325af45c394d516a600c497156bd8f7e123406d9301000a53240418b52ad3330949378c830572554442c884110b6123421093772d325af4a648b9b07964c02b5ed4c92d6f10cc5cd8bb3032e55d45da85612d5f09c42da939ead330b041618053003600c45d042b985820b0c15c964707fe31340298be1806a006a15cc0db05b60ba409482b917c2591e06d8b7297c30af41ff964717c2044486088f504820b2461b564785820b0cb10c0530fdb00cc00d42b987f6144421080db2c422d4c5c883ff02a604445cd942f08ea0ae43f65643a2624dd45ac562181b62dcc0ab83fb0a22108456283ff0f7a1f0c42a91bb2c42063c4588c4cac43139c8338475285e2f82937c0db057e0b0c53a849d0ce2052c0ba818f17422f9c0a68511004a02043e191bb039204445b95113804a444a8ffc11111f1478e16082c323c547b60ba8670a23b0b04161802d23c540ce0c391fe8e5f128c3974ef78946052a761c1770ce137ee4c08977065e262a5ffc13101cd1b5e123808a8ce31274ae7447ba4de1c542f7423f816211ec5ff823f0ce2374c31585ab01b61b5c44b8d47229a521469b46d78c56108c36b96431f511b669d190512d5919c611f8bff08f602c46e9862b01b619c48198d488ce318ac21186d7003e590c7618fb4847f1b643388bff08f637ec11f4ef5880637ca11fd11d28e6216c84385ab036a56ec4628323047d37ee23d889717fd1b665ff847b01b6225c36c88970c56108c36b801f2d3237362018ffe912f18ac211913314660fec2a69491087519c623d8bff1dea19c23d4c0532c4119c606d86710be200d402980b9003652ac1e483fb07f21ea40b788968f533bdca39885b220a46bc21191ed1bf61ea46e651ed9b922c4cb9e8dfc8ce33bdc33894729deb47b42f880db1dea216c3df803500a602e400d83c907f2591c0425673ad7a34ea338c85b220a19c28f6c01f2c8658a48f65647829a00d406d8897a17a11a444b5643a2660fec1f35621a85e52acb1046d997da18ac21186d88f6f1edc03343dd8a9a11841ee410b81720ca408554bb82b252eab0ec053232d5466a8c87bc88f702c406d847b1a8a02c423d8bff1ba63ab4211862b22621efc42d843b1a7b100c7d646d78dae4dd223dcbff01b611ec66e80db1a12014c31585c101b644c43e287bf114e216c69e96429deb18aca3e8d6288f72ffc77a8da3003e11ec76555d590b6552e3df916ca3db4cbca394ef59dea2ffa88ec5171bdd3bd677a862b084604446f9840308762174885910d8442019a77bc5111be13bd6029862b084644c43e287bf114e216c21d8d3d87f60fd42b0961c90cb21947ea4bff97fe37822b9c5450ae52ffe2d58fd717f7189c9994897890a041c45847ed8392139c42a87ec90db3f9c2868fee90cb14347e9447b88065a62227c4032ead0ae60c788b0838f063c19781c681630ae406d81971a3a065c05880c308f6113c0cb8f088d77153443645f38916107223dc1971b61113e00f83ff007e10a41e5910d010657943de87c10f7e2104885885b2aea575403084390be603dc184881d022e113c26d87e110ca11ea1f3c01f2d31065e05894c9032e036c1f394012ea10f9e0cb80b101b6225c1f386bb08525d142b38d6e8ce328cc2a696ac87cf036c67185630c6219c41f38cde97db216c5f5c7bf2745225e0cb975087cf145c1f34567804e32020cbc197057353240584197816210a415c83ff032e4ddc9c686711ffd065e15c83ff007e02c406184290ce2008cba38baf1bfa4d5c42d885910ba210442a910b2aea575403180610ace087c0cb486d8b6218acaa5482dae62211a35dc3e125fd19c61f080db25fd0ae601f80b108520f2c2d882b91bc2007c33882430d7620b4ba38fe10106055c3e287bd073e201440e80af2b4e122c191810a905b062438d95d109291aeeba38c788ce33e1ca0887bd108253ec7eb4495831244cc18bd25114650ae605882b91bc2007c2d8803f08520f2c04187c50f7a201440e848b2b4e1e7419180af02150ae60588f871bc23f6406194110f8a201415c831707f6007c01a91ed2df90c5ea0887c122161ef442087c5100a007c01f8429079657541f58aab00c24aa435d8567043e043c3ce826308a24d1a0fec3170261052601881488163036c24a80b10ce207f49128d2483fb12540fe80b10ce243041ff8429079609142d8882d1e5a433c0ba8f270a1212349f391b71086216caba85fb086d20b61208ea88ce302c406d8d1d03fa02c433884948faf) (ReplayFast.packedGroup 6 0x1704326864b0e2222f419a82e705b6258c143822d12610cd62da862506aa0cd43bf861e917b0cb415f82bd06ca247c487890d122a1a7c36d878d0dfe247446588bd0d8d5bf615c864b194d5bae15c864b2d3230040ab8ca697d74e8cb4c411d929a300453c82b904aa5bf4b75871b2e8a04744069137210e21845f5973917492fae15c8c0104aa5d1408e8beb10195d164a696eb0e361c4437996fd180229e45db8caf0a2e055ca6a87c30f7e426442d84b32e7b1044a5f56eb85ce0ae414182e504f2095453c96eb0c9e5cf45db96b719895cf6b75894d057e0af415c828305ca0b6c17382790c9e0f1c1b185e106ca0534b7e8255180229e428d811d101a44dc3df8861010a10fc5d6840307fa2d4cabf8b9aadd75a649d196fd05ce0ae414182e504ee09543e287bf226e1fec42d8291281e5cc40299143003a5baab9cc239082652fab75c21d2dd55cc610e8c58a81f0f8444f96bd281d485690a94d4adfb0ae43258c8cadd70b9c14182e504f216d416d82e91166179cb65854d043607dab5ec2e705ca0b6c1748c5907fe46e4b6556b78c964542992d3250519253615c828314f209244a64bd984b22f62b4ec0392905253661e82b918020a0c17282db077e0e544a6569994f22e82b46c0472285591e015956cab9f0964a419561a0aa4be29cbc18b219d4c7608888ee86870ffc1a14a7994f2433a937c645293129e60b98a78a47b0874b65511d804240ce3258223293132ee1ff928094f329e415c8c37850655724bfc2bf057a25d64ba897f066e26525dfc3fb101129e615c8c0105060b9416d83bf05ce29e465d8b610456086c61b8bbf04ee3bde12c892a986f008c10d890300a630dca4c864b188d32ee4818a45008e30dc5df8c55188d29e615c839505720a0c17382e505b60ba453c822b1262087410d96ca94f3240c14182e705ca0b6c15e804704ee08b453c893103e225d253cc96304b22f54325821d14f629242f08a7898ab09649cb4c45928215f449e4be988da40ca521c3372785170e82681f28acf1e849e142c7858e173a15cc2b91802159c2e149038066450a2e1c5c31795238e00f84030c7a57923f6c01f07fe07022e1c903008a1fb421293a30f7a416404d87ed120601141e5818f032a238c21282bf0586290c0a680850f7a1f0c3df90592132216c04d9291031e2ee40a585c32c8d240e48187ed148605345f487bd20b231145b945c38916145c2e194be988b0afc161801f00721eb40e09291031e100c0a584a31969240e3f6890317e71ef49d14be9829a53925dcc2bf05865a22481d059084a0afc1618bb901364a440c78903009a22ca471c2bf05863bdc65d47ed97422fcc3f688e3177300dc45948e38056478c82c8425057e0b0c04d9291031e238c481cef718a9238e21290590136063c94883cb057e0b0c0a5848b094620742d78cba8fdb2fcc82c8bb9084a1fb45bc8039120623623f6cba11772433c5f984250d1219ec16d82c105d20b0c0b6817302521c9447180370fd9238e82c82bf0586026c948818f0296122c2518b7b188a32ec5f485af0dfa0444471881c97e72ee45d08a4302da21645f983fb2a4a320a5f9c67b0d1e11ccad54bd180525ce25dcd1ed1741291601591e290ef11b4b464867831249ba2b3c877184a300415c856717e6219c5dc91310f7e216c3e19099029e063c06182bf0586290c0a5818d0946090c88e8bd117a61ebc522947ea23b122c0a78425032a329428b969d148a12ca5dcc18f057e0b0c5c781950296128c5d4486790ce2e82522c6f30c4a57d2433c56710ce290e17282e9057e0b0c0a1931d2b9d219e89887bf10b61f0c84c91bb029e030c17382e5057e0b0c0c682431772052c24584a314860a044338425148a189432e90210879291612195f506b20ac2521c24308660b9432993a70de61c44adb90210a6e072c2598a43148a1d7c6574bb98486053c89887c323761efc42d87bd20b204e48488bb910cf0afc15e8bd117b2145c211886703962f6c1c7871106c52fce15c8c0110ee159c17282e9057e0b0c24e814b031e06ec9458ba122621ef482c8bcb1773109404f82651939159e15f856714ea0afc1618b9117721094338849d029a052c0c780850f7a416404f826521222fca2b3c56717962f9c88e939116e54476219923d223a50345d6523da47a22ca98fd31f0f7948f62128433190653543de9059009a00dc15f809b2522063cadd940d1969159e91e956116ae2ee45e88b8f223a2f0420f8566aac35a6464195612a495a6621282bf16a62e445d295251166216401b90592522026c5d4818f2b7548f6b4c8c83084a0afc9ac937724795a665e88b8f26ee108c2108bd925162f4a91ecb91031e0654add8ba890ef0ae460088771849240e948818f2c8d21de9ef8b7327224f7c12280330122450c0a6803712061044212842308422d5c5ec8bd30b6a194c9d293a717aa2f4437990930a2e21dc2594903a7be2dcc5e58033228600dc122809112062364948818f247a442c42e952502ea591e15f82c31dee329291ec033228600dc1228091250205b45f349038066450c01b87cd20b2442c42c92812a4a320c0c38be68573300461280db0572240c5b980db05d20b6c16082c3247a014c00d80350252574464682e705b608c4b21c22111dd57460888be6a723100c646523da47a))))) (q (q (q (ReplayFast.packedGroup 6 0x8745ae4bc184ca02725dbc17f28d92ea610d90ac85830b0416194cc91a7414c661467182d619c21b0c5b527490a1e15f82bd04820d82036cc95191a0a1c0368b730072100c110915f1782234a5cbc03914f3100c48fc22122bd234e5b98039084a0b9c16d822b11a6247c8b687bd0f8241648858967290630aa48fc2e7012a0b9413b8b9504b229e2469c2e7012a0b6c11582e504ee2dcc011803900de234c615896704421ecc3fb891f02ce024248fc24703e630540bc8bdc91a700e421282bf057a096410d94832a42291c52e8a5b0fa2259c1239137188e0cbc14648c7843a0a42036c287084a231c037868d05ce0b04161806d17222eb401388d301061f143de880520b2414c66185b50ca6006c8f180370aea027412a861c91a701b461582e705b608b414388c727461ef482c921b11a63162036c287084a247c1fd806d172e009caf2864b18492e5e17382db045a01bc5cb864b043a102433d82db0da21a341738575127e24f44a0857d127617848608ba080db48945d0867b05b6247c368868d05ce10242ba83fb050e1094013806d2bca2e944e2858712812e962c1859d12790aae14082aa80db01b4459491f850e231c346867b05ce0b6c87d854d123e2f040138ba523c615d44ce86d11342160cad44ba588665034026958300ed247e87d806f05ce0b6c116891f172e08743258ba1011e178449f4b97972a2e460b391bc923f009c04187c50ff6309401390fb0a9a08740fb4287923e2f2c46382c1058646e400d803700a62e445b98b97050e457a5cbc4032d792e4616d91b905ce08ac16082c30036014c01b806f057a2f4c5a98b9b172a0ffc011821b083e018c49687b12216210442e83e908ea2e5c5c89427174a5544a4c8439285a2ea43268507176a06b42818739176d2e5e164890f172d2f4eb3c806e963b11cca1b491f918e247c58e8c94978348945d04b1da44a2e8416082c30036014c01b80db0d1a0b9c01380830f82442c2ba96af17822c741fe96bc97832d944b38c58963b009c04187bf10b61f0488587bd10821f14402841f07d6503c58e928720922e2258ed5171985247e4638bd7244a2e3c16082c3004e020c3e087bf2216216c00d8037123e01345ea8bc1083e0ff4998889e923f2d5c01b896717a9231e463891f179529e610d892a929b1534b74436187620d8248fc02f129a29e448f8b870072007404187c12216259c660491f805e007448f825504b2099458e4b5984864f5258ecb1d18562d742018221221d2c7617382db046201bc12183b1055a18943298b892a5e330a48fc02f003a0b9c17282db05d22c740419219123e2d7258ec02f084a007403782bf057a090c1d88361029a02043de905911922dca53cc033174125360198ba1118e25345e54985834a052a4a6c01d01061f04885894d007232344b3c403212525364638035005e00cc00e82e705ca0b6c1748b5316ae2d645b082c901061f143fd94ff03e65b2c2cc85932b51247eb5b96ca921f0afc16181a102d2050a486c7110491233e201843a918f003c9e4806e866b41dc12d82b9a36a0a42143c21b184903be284956880df0b9c17282db05d20ae4141806f050e0cd460691b9170e03bc8a1803504562fc4094821b263903be0378335050e46e45c38c0d2d3200dc0298c5d07fe4d140778bee8eef09344ab433585725a649d187bf10b61ddc19a93ab16e50cd619a8287117b4ebc6264777a3720a1a19ad69927461f144029694850f2f2c15c825914f20ae4141806f05ce0b9413b811d849a251a037c2b9057a0474037833517d61f1489b828709f60a444b5894712be17840f8896689f7096c5ec4287929a3b0c27d8beb0f7e216c19a806f18021ddc14344fb97d61efc42d87c5226e01bc08e82b9281e13ec14893af2e6113ee27d806f17d61efc42d940f066a1a0c60082b90d3e52fc895842307f6533c62f44fb929a1c4419a82bf057a13ec1b1838f193a01bc5f587c5226e591415c44fb80de2fac3df885b09f63004a3e87c5100a0cd415c85d7274a32f4954888384b632f23bbc42319391a7e12d8caa89f70474037896b066a0ae412d8c9c866b01bcb4c811d129a300415f82bd0b6a0cd438884fb0156063c76181b517d61f0c3df91bb10b651f4652851702ae072c1c783650272107227dc2b90b822534196811d00de0cd43a687110c9e13ec2f8969918020afc15e898512f625ac4e686db0d3e1bfc9d188c70f7e233c42d873128fa273c39c8bd289f709644b54335929a3b0c15c828305ca0b6c1e3806f180219ec5f587c50f7e44dc42d83350d9e22f4651851b073a51c414b85a10b322b1c2f08b1c866b0cd4600806f17d61efc42d8287084a16d408e82b90d120b9430f87290e8e22f43bb8caf17b644ac055805307f613ec1f947778f7e216c3e28883226e146c1ce877728e2168414b433598025a640378beb0f7e216c143841f084a1f0c8dd811d0572318c6288335178122f6600969900de2fac3df885b050e10943e191bb023a0ae46628ca717aa0cd628d839d02ae47240554287887a52fc28d8cae80df0ae4326864b198a253476182b90c72327415c864b0c4a04742da806f0842187c39c8cb480df2fac3df885b18025bacb7e851726ae0ae4141811d05ce0b6c1438289051608b4495406b80de01ac00d4287929a047415c83fb0506) (q (ReplayFast.packedGroup 6 0x4102840c023210141063199040afaf07dcbead35120d54a9698592a4afa74c2c2ed841cafa3175420e52ff844253e2281c525035a06dc05584490a064bfc8d85207803e481c9f257cf806a1034abe83d90d5e4c2c23492a4af9b187c30d82110ae95f2e217815725f95f2601a92d507b55f1e2069060af8b01141f457c382fa0c5abe0c15d22255efe39189b6af7b5244a3957bb807e49f2bdcc56314095ede9e7841b24cd5ed628e8442ac5b09d40565523848e548a97fc687093e2d34280450389fe140c2508b4ca1e309cc52048258db61bfc4128324a0eb0c3c83a46c78d3243c436347bb8eb61d7c55045fb85be0bc409843e9aa4e4d6c948407d87d23724bda807d10921eec97f43e987fe45b43de97b72c5901f601f83ff083e0fa423a95750ac21f3442e9063212e01f421c8255031e18942fd850709be3e447c591230c395ed61ff841f007e21141f497b51b9245b4bdbc47507fe107c3de87bf20b2216c9fd909700fa10e47c8818f0c4a141c26f8f8b2246499abdad10b25ff4bfc779937982ce433a97fc3ff086600fc1f0805b25023a9497f8f8926b2063c0ca93792f47128c7c5563fa5224d6ca3e50798046086c83c5635805e10240268078ac63086c10e8d3eac53055c0a78ea6832f06f40cb55ef8c8a58c2a50c6452c69074e0e9963ea89706f4b144f318a2e3cc2a1fd5ed2bdd1a561b686948fb705b43ed52618796498245bc431116d0a1e0bf8286a5d302e497441d1a3720742955c49f255522ae8dc88aa816f1974a254049809202da22ec00f25e9040e081845c97fb01bc5fe4c7b80da31ea303c42d0c0d4d36214934ca5db106c976484d8b622134a7d4847a9f6158ca1f8846a7431ba420e4a89951220e40555081a4364204bd152038046480a97ed2fd29421ef49d057b388c24b42bd8c1a11161435635784729187127401a846d231e43540ec88c2af5f011439c80f18c3e186c12a856101e15eb62928448af5710bc82c881d00124a42bd4caa7276e44b2b2ec3cb2cb94fc69f487c50f7e1184893885b27e1417e000905ea277011c89d927897e32fc4a6757a7843a0cd2bd2c0230436018abd1cbd904360fec1b981f6af4310ec9a49282ad93100cb6444ab90b612aca3941c1803e07029bfc8db154e4dfa937c21b24dd49f620f83ff24f94c1e2d5930720d95e7e345855e866b18cc19a50418ac6096c820579d8c36430c447579b8a5e4fdabccc25d22a15e5e3249602af2b019483796e8af271a2c33b8472af2342bcaa39160af1f101c271578d88da5e2e01a9456a5f710c497d5789898e56aabc3c00f01515e1624282ed23ad5e0e083814aaf030fc4a029210aeff078403d551ba30e011ca8d495792ae256c2e38952aefb04840bd81e2a13b057484e916eaef74f3c3de4e65a96a3994bbcc6270ac616ac2148602ac5b21044894b51ac5a1f125a6c611164f0e2c3a24b23a36a09e23a8c9d50ea22d345a88b228ea31d5c3af8751164d2d463b7875b16a12c8e3ab874f16452d463b38b5086e30ba43478484860f0dc4183577788565312992c259264a520a96cc15325b14ef601c806320d24a0a960d2c10f9522064408600a4bb50bc02983f5088e22c4054810724ba4ef2bbac49d02e2133abb9c615042215ca968d5db02ae4b4443d80012ee31f1c9b9410b894e042abb7d57f081201349919498a50b02e494250ed829e43b489852c9805e02e40b8846d25920d2e1a59572a4ef1c3c93b576d8a9a50dabb5d4370122179426a40c78042031abb4d2d5101144a60ad9128a2e309c48b85767805e43ec1ec86af2ecb15042af46238c46187439c866c8527097414956a384b25a8abb1c45507e557e6afc93b8aec3091c50e575f809a0fd4ac480768fbb096ca6a839d0fb94fee3e5884310b64feababc40d29715d460078057243a0f6aba2c40d28bd4feeb7793faae7305cc44d50cb830a432ab7fc0512c4a02aab7ec5ab0c5a222ab75c6a50da15a7e1d98796ad3306d4280568f8cb2552288fc527223d506e24f84a108361ce4327941b0bd2186c385930cac8b15348b055e1ab56566e6d693a4a2b3145c32294bf10b646bc8829158ab0753543e287c3224e42648ed84172d3d54a629193f6aa2f09648ed96112b35533623095daa847508c2235499aafe479ca98542791621114279942ea81f194422452df8c72108c21e514b83960ccc3d74547841a151c2ba4b29810a1f143e19127213229d68a585ce8697062405c834b14e92c6e35292de962f2c6c5948b170ebe2cfa594c75d0ee62ca258dc76f0eda1d5c58d40fd81fa03fc05353aba75640142848fdca81b1d3c4ca53d5adbe26e29d5c50b0a1e3f4a9c8d00d1faa14547fe51c98b6e152a8dac0a90712029a76aced52bc236d276ad1b51bfa053c76a51b582a6055c6d3510f89da107265ec3ff083e4dda657c5192d1d0a2635286ce838724fc49882891255026608680b9006205b40748461241a070c04c4cab804e56a2652c2e705ca0b6c17493912d95328ea068c8c930b01bc0138ca301061efc42d89850ce2329a4c2c06f2aa2261465a4ca380da314631e80272666104caf24c0d805a303260ac2bf058606840b28142981b0af416181212dfd2fc62b0960897b3086c5ec4befa85a2fae919885a97bb1094464498589460afc161898497b300e4a944bd38442) (ReplayFast.packedGroup 6 0x1a2417382870e3e08c42af8b9f0aaa0afc15e89791306254c4e089bf05520cdc82f898c973f0af46628c470df2250ca91897c872f0f941cb8b9f1dee31da883d06b220e520a77bc06f0d1a19ec5e9c68f0abe50dc868817908e52e7e1cb82db05ce0f0411983e50d1a19ec5cf8bd3303248f42af893a97a70f941e08397173e0b6c173823304461a3433d8ef6973f30749bc806e872f0f041cb82db05ce08cc346867b0abe2f4c5cf505f8ece3e4a77bc55f173f155449d4397872e0f94346867b18b22e3e2af8a45880e20221cbc65507ca309434682e707c215d433d868f0abe0e5c86590cf286e062c23949bb8d1a0b9c1f0857505b619ec3678233137648f4c0849bb8cf61a342af43c1878226ec32c8c2493770f041f2980f171e0f04c078c7b0d1a0b9c1f28a450aea19ec16d8c1d18ee195c367855f13752e3e037868d0cf6157c5cf49bb8aaa2e3c4dd4b9f9b2205e458e4b8f92a626fc153858b30210f061f28a450c4a2e3c04a83c1173e17040368c771896545c10e80452eed2e7e5cf8259012a0a0c17382e504ee092c4a34b9f8d1a19ec86790cb0316157c58e43c1971e025414182e707ca0b9416d8651045a09dc77b8a452e620874af98cc0872f0a0c16d82e7045a19ec36786890e3e0e5c10e9810872f0a0c16d82e5078233141cb8c46971f0f94346867b171e2e7c328905e973f00acb468bc4971f2e4403743e587ca2f2c5cf8625171e2e84c0a825900da16bcb5180010472606e82a9424b02b2ecc63b4ca588065a225cfd815171e603c63d8625194a2e7c5a995351759329663d981b130a16bc9998ca4b02b2e3cc0798151741606ec098c76b02b2e3c0178c690d1a19ec4c283fb0abe0f6ab08c54d2af92e3e3288b8f23b71a3433d905f8abe55f25d9c25922a12e3e32a865107ca1894c0a8b8f17663304c05946117ad2e3e8ed8b8f16a62d5c8358893113a416485187c720be020a5c7d61130362e3ab08d611175a606e5a8916cac23088c12c906b2c220a428edd1db30330b9c17282db05d21554b6551db8aaa2eb48b687c5224e16bc2e68555198a476c37c8ca71d86311ac0ac6590ca21894c0c43e58c4a0f94c0a86590ca260666178c2b30262e52c0ad1b907ca603c63d981530322d74a9a8c2ab03301bcc0bc1a111a160561f2980f18f6189463b8b9f302716bc999580f8b82194c0368c1c87cb1894c0785c10ca201b463b8b9f2372602c00f981300a60f9462558138b8201b45cf92b7215555561979554b023250449e857d1275603e8dc82db05ce0a0c119923d049a24a2c06c68d29315e268de8f7d081a5e2258ec67b0d1e2c72c05c06d16d619445c357dd82fe433a91ec21b05ce0b9416d82e924795e862f090c0a247101c891555b884a556c21d57658046086cbeb4987a19e261c8605725857e0b0c2459440ad13007caf2498782fe092a4bfc97d065e261a1cbc39712fd57ce12c95612435545e12c8bc4a54b157495253ad936a26dc3a789b8968b012c03b4b2d965a25024e3ceeb168a3ba24d5c5d32ec9268e4d189c707c626aa9d5c74f12894e46b8294e692bb1d3c4ae46818d0211ca821c5af2a2d310e1bf837d168d30163608a9319511d4e21297a0825b1d943a98af081c70c44071812c97ef0bccaf94ba5ae4a3a325a4ccd5044237125a3c04701592d1628685091dc92d0e24e84cc965f512c78b4a9ba7564e4254cc66108912a160588d18947f16acb55494b92b60ce44a54a3b8d7a1afc3c84a3995362a1c54285890b422a62509ca3b1472284c2c18a149473167451c4a3b942e28fc2c38a3a965b2e9449f4a9b950e2a145a4858d15412a56b44818c910f4eb4443857f0b32165454d4887910e16242c68a94910f2a442d08b448b0b221c59685851686166c5a245858b1216145a34b2d965e2cac2c18b2c910f221c4ce85910b2a2d225d3ca4d0b2e2b6a549ca9320862d1cbee8b44973318ac8124b9397ee2e4c5d3815917312fde5fb8c4302aa30125fbc15702c22fdac04c051014d081e0288269015901f67238f7900fa34e2101c20704054f3e9e787b08f4b1e940fb5123a84659f230bc41b0a0a448c30b838b0a461d12975c72f25d602aabb8d77110f521fe29186648bfb065424684250a2e1f2c42d887f013e17f4a5f4f858dee3e12a48d4912a81601e1f883f30a7e084c348921d094e60162de841c8bb34d7c2ec9436a847014ca1193aeae070654b815803a0b64a42c00c42b12265ebc23a841b23ed5ffe2da8aa704e25abc85a80ab0c3e037c2f340f1808a10ac07857fd8d9a42bc35085e6a3374dd40ab919aaff71094aad93f2aff3065497d54db808e2a9c03a8077236a03f4a6d57438c625d0a101c20300351ba63748742afef54a47b057f58ca2110abf9c4230c6252fabf8c4071a894cfe28b933f26ad1cf639e83890a015fbe45880a7009e1222406d70d10195fb6011805e9ecb5fb47b2821b1add5fb610e82211a594b6e2d892daafd7099473257e988e250dabf3c54303dd2c66585832f163129d68d7910514e95ba601196e8afcb19848e057e38a32144c7fe57e18f1a14d2befd3b305655f762c38a9495275f74bef8a930afa2a62befc5970b162d0abeec59d0b06163c54857db8172006a1f7d0e500360fbc0848488aa4707c44e04185830a548abecd1d70172129c95950418b62))) (q (ReplayFast.packedGroup 6 0x15545d649c18d1a19ec019855f1ff5220e08e828f2182036c539828705ce0b9416d82e9138201bc51b888314975af4b6583e71759220e143828f138201bc51b811d2182036c539888316a652a45cd4883850e1a0c08e828f01b629cc4418a4b16ca100c1f34a4b87fa2b32441c883023a0a3c06d840e946f0ba4029944d1565270608e828f11060a1c341867b05b631dc4dd8c4b05824ebca6782a107a61b4451b49bb823a0a3c06d8b6b295229ca441c5c10d1a19ec2af888292f353ec2b18401271d21361e584291099220e16d867b023a1984367828f050e1a0c06d82e7057a08c44bc8883146e33124bccae114aa07c455d4883823a0a3c06d82e705b60af411882e50d120a1c330874511062b9455f81f114b1220e08e828f01b60b9c16d82310cf6198436782870d0629cc2e0872b0e9e1d644418979110e11045d34979857e1cbc65a488385b619ec3678689149e2b8c56a8cb50a3a1c72147c11d051e220c32f91da8b170b6c33d86cf14c22bd457f8b0115fa1d6c2c58cc4851f0a3c6344883851e29cc4418bc516d625c682990551119234e08e865f1929220e173811d05b608c432f867b0d1a157c33086cf05ca0a1c341888314e60ba44b8888717aa5b2c5d6916d0f8a20144694971880e323464a8b7329523132441c11d0d1a19ec17382e91206016444184071012197c2af4883851e220c5e249658a9a2f42441ca730862240c01b92e689f72dac32f8b86851f29cc03685ab050e189413f933327461f1440288d317a909fe03685c100de1a3433d8bd317410766013949f010504b6b4a93ae823b04b4143811d193904b613f8883275d0476172828704fe0b9c4b282e5050e09fc17384fb05b60b944bc811d0cb607641e3867b0d9e1a2414387450d0630941738233247a0a3c220812d30220b6c33d86cf181233141ce8a7c851f30944bc811d05b60b9c119923d05ca196c0ec83c70cf61b3c1438683057e0af41ed85e10bbe294452a8a4b06c62af42c48c4683b325e413f828705ce0b9414781d912d309e405541d9888a138c33d868f057a0b0c0ea81d912d2039c23983d892d30b9c1728965801e09e4054428f84fe0a1c17382e509f60a3a096c2db05ce25e408e823308820fec33d865b0d9e0b9434482870e8a30942f085df149a295c0968964851f0fec6128979023a0b6c1738233247a196c4b282e50d120a1c4bc811d0cb61d141478c2492cb331463190411719220e17382e5050e09e23ffca7d0ffe1d543b3876b167d1a7e00f9690823b3254143827f184a259417282e704f247149f180ab12e206843468579023a2ed45cd825b12d2158c5d6411d85ce4f8c2d782bf023a2e245bc8b5b16ca1cbca6a83cb2a322dea08ec2e727c616bc1728279057e45b43de811d0d3e096c3978c5f2a7a220a4b8c2870d121a342df95a292cb09fc143868d0d120b9c17282790b7e02a4055841d001e04e4046492b878229fa27dc279238909fe4bc828709f630cc5de892b04fe2d744b2935d17292596346867b05ce0ba44818b8f00b109fe1438a6b050e13ec4958bbd14ce0b9c172827f12f218946158c33185e16ac34194a7182e29b4732977914c6166499c88a0925713ec14382e705ca09fc4bc86890cf60b6c32d868318561d147b086cf14d6259227dc2e705ca0a1c13f89790d1219ec16d82e914e226ec27d89711256332432d87450d9e2594666492b850e29c44dd84fb05ce0b9413f89c112e225e4538892b294e299c17282870d12317432d874518c65cc41474971850e299c53889bb09f625c24e0c56312d125c617382e504fe1704346867b0abe08742aa8a60925729c44dd8a6705ce0b94143827f12f21a2433d82db155a24ac5eb8b570cb6088c3a286cf17b629ac53489c114ca11043ac8a5e925729c44dd8a6705ce0b94143827f12e2088c535892a92e32ab453889bb05ce0b94143827f12f21a2433d82db17122e1c12e865b0e8a1b3c5c68965938211044b2896d0eb225c2557d16d20a241b2556ca7113760a1c53382e705ca09fc2aa82870b8219ec346855f247a13ec5304a71850e1a0a4ddcbd514e22e045388039050e1894661923d137529ce1438c9c94e325e4a53828719862f5462c9077100a1f4445c4a6d9866158c60b4a6b89f630cc1328bbc94cf0b6c173822c938327045338aad15f617842be8af694cf15fc2c48ab10bc22bfa4e0caf9155e2c0c2f0859515f926ee12e84312989263644990a320ed260e2d7914c92f30a1c634806d0b82199a1f2c24d06c50f0615f82bd14da0cdc5394397857e0af453882bf057a0ccc19e8a6a851f0a1c31282e705ca096c83b8279148e29a485185e31016299c3aa828e850f1a3433d82e705b60f0414385c10ca61944327806d301608cc60e86cf18ee48f41cb857518964a1c3d987f7188a5ba21cbc28707ca5e8414386510b8201b41e08653183a48f463b864f05b619ec36782e70466602c1cb80530152183cc0843978046307417382e5178a545c13b8396850f0f0433d82e705b60a1c63d980b1982196432a8c2f04661b3c4dd8c5d0cf61a342af8cc118f6448c0118c2f04460b9c172827717ae09641cbcbd914c21654532428787820f941cb8659050e01bc5b58903006e31dc346867b0abe202401182210aaa07dc1fd9070850f0b6c33d83970cae1b3c1e083e50d1a) (q (ReplayFast.packedGroup 6 0xcd47c8894d8b6a568a23ccf8d0c7a11e447ec85b220a1554835447988f23e3431e88fd1de6100c6208c3d0d9e589cb70843f1f223e2c7c98507092e47dc758847f2ca523f603e90d11b911f8610d8a5688f301f46e4803300b645d47798f7907fe10cc2079133152101f67c6807d003e45b43e287bf0ff6216c3678f9108f21894323863d1f263e3c38785b5129a179a23ccf8d22da1efc42d86cf1f221f14893840300fa310461e88cf087e10842838f8b092e0d8475896871f1d11de9af922c86130ffc92b407d80fa100c7c6407d80fa109420f8e471ef23e341848f3d275e0954a23430980fa107c7bc84231f22109472384211f16045e13880b5836a231203ecf8926ee3bcc05a8f8b08ee14547c9807d22425ec47c889711c8d01f602d807d26ee3bcc05a8f8b035a11dc2838117061213fa23bc0b51f164ddc77997c126d23a92184cf79003e11d408193c110861efc040814d0289045ebd180b5a6ee3bcc00f8c3f18761424aa897c110b6216442e90591082442c47e8e472f623de41e5803f24fa4f04555830908ee11e408b87e1016a0032548cea5025647fa543d059290529fe92381a102ca467a53ecf87031e425c9ad951284570c54102822a94e7158c4d84a71977657b45fc4a6d893e10722b7c41b251a119a02bc0570ade0fd2535c6510c3d29a67e8843694cf158c91b4a658ac6096c9134a63a88a020a530c6ab08ae11ca15cc2b920ed297e24691ef0dee142c9b5889894af18b4a614a4d8c4a16d430e488b8b5e222a525c63d2a5d130626384c109963ac2524c5b50ca65772523c02724964a1a51bc46b2a852706abe853f293126ee29184ef2a7610742a285749337197c8478271275e5ffa4c2c03f123f551403149018a2a50ea47ec4252779234e01a83df25564a9245ec40f1335220e3278eb490ef509c92e428986321e3414448478702223a353c02f0406455a189c6a706260b52084c10928311c7e1108f1a8d9f100c9cd4689884618d4ac2468388c25db22ffd0c12c72433a2bcc18b28d913ee317884689eb099401396a88987499c3de4129984a04a41e0c4c318d2130c04789850782328a261c11d2a1d0b062918442825304a464642a78b5e1584211862b0c050a1e15f82c309465102094cc2502520474346867b05ce0b6c36882872a9215d415383fb046228e2153c2e705d20474aa48059054e450a147c039123d0a1e0478c6900da09fe31e98128253309408e868d0d120b9c17282db04fe04a41388287265a4ebc2ba86210e8e08c48b84287850e09c445e428784e2047434682e707c215d430e85a90c4201bc0478b7318d2320c600844926ea02ac27a87bd2a7a321a094cc25011e047409482872a9231345b9801f0cf60b6c3688683023a32742b19493138a16744e1428780de1a0c08e867b05ce0b6c63e80b118960b04a6783d304620a3a094c27f146e15e42e0806d02522dac6258c7d18de53ec2619261108504a614383fb146e04a48a18037193a3134824884309f649822bcc28707f628dc2078129228600dc27d8c95193a4d3462644fb89160afc16196dc89875c942468c72850f1a0c08e867b05ce0b6c1188286858f158ca5b427f984a19ec16d86d116e6047434682e705d209fc2ba8c4d08020a9c16393b10262300443b95d1120223fc2c188fc858f2dcc6268401023a0b1c634427f823a014caa4827f26ce01bc63442c7881e01b431e899e854f1a3417385750cf60b6c368811d04622a1c094840e84ff0ba402988db156504a620682e705b60f4c11882a6811f09fc5d0867b0d1e00cc04792252992023409482c7098e11ca163c11d089104a6346867b2c41023e0198d430066023c06d90c125c609047c38c7b16d62ff4344867b05b60ba415e91ed299231bc3928be302521bf408882c913ed023e047890305ce0ba402c93df218231ec12085af1f0e47b4a648c6f17c62c7437e802905921534163408f823a023caa491ed18dd023e019808f0482091434484a90cf61c9408e82bd2a923e1c63d86fd12fa0b24a648be2878301b42e0980c866319eca0a42a7823a1a3433d82e705b6101c368857515250a3e3688a92850f1b4451c411d87820a9c036811d18f6197463f82db0cf61b3c1728689050e1d1463b868306623e1c121828f01b613ec53982e7046208845288a5914aa17fc3ad8a47054629221e0c2a711a50cc6196811d054e01b414780db09f629cc143868d05ce0b6c19885791106130c32f871f198208c41108563072e294454e82a90781130e08e82a700da0a3c06d84fb14e6189417382db18f602c432e8c77046231fc11088470ac631cc528829d2b7d0cc619682a7051e0474344867b057e0af49d782a3053a2af4198871f18f619742ea84c30e411c7e344867b0cbe198438f4883854e01b408e8c4b0cbe31722c5c521035a4682153cc8d05ca1a24143811d137619843a2828f11060a749d782a705521a0c53980db13822d942e0868d0cf6157c2aa82210b162a442ff8a96938304741478a7301b652a45b949bb851e0474441829d275e270463b89bb189527062e08287051e0474441829d275e1a0c06d8a731382292c52f8a4d08060ff45b24a4d8b8219ec346855f149a295c2b18b2a94970b9c17282db05d2292a52fc11d051e036c441829d275e103a52bcb9b07ce2d92526d81907ce) (ReplayFast.packedGroup 6 0x43ba85bd5ef29423dc22e3c5c71ee120961b68824a0e31af435f8792907b0cf441e505f85c20bc41194107a362041c280505b805253fa82ac41b27113fee7fd94e0976b060c5da5045848653b253ec51f14f9301635e8c04a083036c69c503b881a5fc27fdd51b08893bde01296ba9d4b54747544e8981323cf227bc40d159513b63bf84ec88b7116c27b40c5a09a031272dc42b2f5d048e091966e8fbb18dc3ee4dcb804a5a4a630c2452edd08fe0de823e981b0f2cb2d4671981a3182052c671014936ce220853a9b570df4b7c4da5871a09f26cec2df219133362158045199306549474cc588562f52661c555274616bc01393330f46167c9984cc1a0b22104b774ca38d660b5a63ec6c105de0bcc35f915298ef085408680728d6b192c31c903a86173b440ae900482331284c0240f781ee0c2c08c86b490cb512c4324c6385c2440262fc265282d127e017849f21f643541ec445988b211ca62ec15b29c9316633c973a989b05a4625c1a5277129ae2da8a6a814309940504c47884e01140ca809b252a4732622c65b1f01310683e848497f3191c7b045fd97f217f40aa815902a2369261fcbd7216a186a61dc563240d30ce11194768e832c0c1ed45458aea15dc2a287410c3d30be07680e929e130ae02682130ae9307621795ce982f18b4ab24c09b00644c25fdc42920890b2e34c82ca97f33a242fe8d9902be36ca2fecbf92c5217f46e54bf99d1236aa5f1c4a32d312f6e7ad8afb9cde036c6b2437f9eba39c406d8d66853f0dfc1be80aa84570a7c1154a8fab562336bc991e6917716bc57d43bf8bca2a3a18dc4cb216501ae18d80fb00d604ba0edc1db23110a9618a82a5077d20a624b84d28fcf507404242cb91760b2a0b1c8cd02c61f9c4144a2b80721094a634a2994560f8c5144bd9a54e02b2276c4ed108d1f8e34c87e297af186c108861e8bfb054c0ac8d9c8bef0904a4a45f5891a109428b85fd27ce17dc2fa809f110b22142744bd584b25a8c2d7800104724154a414bd3832a4c9a50cc33714312b2e01783d8958f2b1c5654bbd82aa02622b7c71b29ce15bc9c84b35884a2cd25dac52d29f92e9e9e393a2973f54c4232846b2afe0134204802f09362d948f193230d212e6e857954707bd2e56041911127e52e3e1da911e971b15dc85b821301512e26395842d105b158c41694fa950f2a1c3de4b87ab8a134a5c0c3fb09c52de612c90ac96cb1b0c36083f096bb55e4ae24b5b8e361c4c3324b578106416c8414b3f88063142599c5af229d2cae32993a695e702f472d4aef85c20b740dd4ac986c62af479e4ac795de2b243a78ac695df1d6c3aa8aee95972bcc565876715e12c7638d939081d35c7c074434b806a11b41a54b03a6164242363c40b2ebd0c0618086c69603105c2e44aff891a1bdc93f4afd8c8a556a57dd1a905210b4e35682d295f3100c8864af7883e0ffc9ab4af585d60b7411944f789ee516241dc36f10752b969e881a1002a02b2548c5b50ca25ff253ec4972a0126ee212809b26b65492337d1af104219bc259485f848a022a27fc6f7228a3e1226dc509091a217a04cc4db13763e1c03e8d39152237249ef8f8f1f1a155404c80db1c8e1094bb797671ef216bc1e585cb112617cc40e44db93763e1c03e8d39152237249ef8f8f1f1a155404c80db1c8e10941fd976f1ef216bca3283cb14fa172c283889310822074489848b09b611d427f8f8a952326ec7c3807d1a72036c03f8a911f192b8e2d582652d520004c0d92f8937726ec69c957d01b61034a888e471f2211e42188f79008a2b8c7c792251b923e34013856304ca414ca5b8803209a2114ba4904895c726ec69c80db1c8e1034abe951108f23de47c8826520a6421c45097791f1926ee5718e4710ee3de47c689bb2e8e3e42571c9711f2226ee4dd8dc9244a5a3c7c78f7926223e32570c43125cd21de2038876937719642238f8d2a2234e400f83fb080e3de401f8ae11f1e16bc4dd8e47085645b43de87c11082442c1f580630b0e160499a49bb95c23e3c32c95111a723e342038f790b5e00fc1fd801f04e22a9c22480ab13763e2c213916d0f7e1f14ae987b31086449c03192cd07d52b862038f7907f63e34a888d39003e19644cd85b51c8e08844c24ad588c254da566c5ab17f522768368893113a41643e390830002020a55fcbed113d2aee12c9274956713a412a87290c3d2ac612c96b6952337247238a91153a3de2556c3fd2e852a760138045084a4cbc01383fd08764cc40414a919b92391c03e8d3908122a447c88631153a3bcc0138aad1f125fcc8889372955b44cc752949f22612a766208c3d023e3e3c2d59332952301f469c8409005e01346e48c41187a2a44779811f00ee3e3c10a9398952301f469c8409294a15b402683f31c8e310461e8a911f1243eca9886af08aa3f3c9244a9180fa34e4204804d07e611d46e4842502ae4bf47c595630c7a295e9458f8e88f300bcbaf40998c9618f479e93df1f1d01f623c8f8914ae3bcc28b8f8d0806008c110807d1c8e2ccc9a4940680fb2a447c7807d1b9200cc04c92e31e7902667c68221080611e47c48a571de6145c03e8dc90c9651c442d886110ba46bc89b910b00ce0444752954d01323e2a548d5351f19295e03e93791b9111e603e8dc921823e3403e8dc908f23e3c11082451e7a)))) (q (q (ReplayFast.packedGroup 6 0x4d6e0b692e981724ba49595339a816458a995c1112e0545e6a1b97e922f14c9e67e8d8581623612623d029016239e23f8cc47264e4f7c6f940b384be00343f880b326554c9e4299327188e489467183ff15ee216442095750ac24ce470585b50ca65abc9338d94a6732bdc42c9059086602c49788d94a64f311c9128deea2e304447634a1d848a2872623d3391ffe37cc429806f264e3d6c62396471f19311e648802b0a2e05649ad83fb22e21d047378c47200d4d6e0ac8517083e4d5c43187f3290e063c8c38e6f188e4d369459006a64f214c28b841f0866103ca009327101256ac84893570aba118422b885b10ba11cc8d7910b030a12c40ac8f3d20f234fa99ccfff10a6145c80892fd1eb54cde95e8f58a66b18e415c48d5872a2352998c02b008e4f848e2532789164242985c7110b6a5f9c2f3508da812423420e52fd97d64b7a958caf7269241e28b8c02b29b5214e4298efa97f7194c9584a85808a2fea429ca8522e2036c4298db11e362a7471652e78b5e3bf2958c2430e0e4e9a94ec41f010644543de85072f6d3bfe02292a6950b3b9c5428efe9e03216c882906a950b3c0454244ab8b5618ac01393a3229e1ef43df84ab2cb94a362a686d8a09718c4af24a85804e2a14b42482f8b5e4be44178efc9e530e3427c92489e4f1914af24d519aa2222a781cf311e513c063258f1a97f709942d88bfa9dff214c6d84efd8c7a412a779d74b17a13bc68518841047259549f248578b5e215a745c20d0ae90b1e13282c690a721f44294d19aaae2f42429d1710056430442992e30482346477e8f031de253247458f010c7a155468b888a9a3345c44298d191e4e3c5c77984251e3618f41fe8f249de7214c521ca43218103d607a885a9dc716049f24d17a6a22f42429d0cf02e63bcc77188531e06191468b48539de63b8c4298efd1a324a2c7808eff24730964325821d22d251fa429c8531de734647798ee69e4f00ac9718f1c9e4b4cdc4454ef398aa3c6a717c045083e531a690c0290019345e68b8d191e3a3bec57e83fb1012153477986fd0ba248e44494d1fad6608da68cc3171c59345e18b8efd1e4e57cc7174a8587fa3c6a40fc5b50c9e396a18bc3170866207c06d8a8511b6003c68b92f51a3d345e18b881f01b610cc54288db001e4b8c69288d11a323484a8e8d169a4316bc37e81b51a421234284953d10e212cc0a6808c903f433c0b9881f22e24304774824a9e0b0fec23084da9dd7424424c849b25aa4c52774d1872122349e09c91bc9a2b123428484b2903f00cc97a881f10a73b8c78297a71e01207e68a95e31e3e207c2d883cb1dd23bb41fe863110a64b94775481f8c7216c41e5907714ce2014792881f25ca3caa68ad5e3062e34546938d190c72299c6915171862e347242bd61917a11ff63fe8856862f3bec18b934f1e3536e636096c29487090404c4a1da92e236a3eac24114390c5e77d8a432562290c18b8efb07fe1f546d88db90b6a194c8b884c3898645b28b8d2731c6536e694e897122e11f5652183171df64a346dc87d5253936e66da8db9250e5abc3d885612d054ac66db92731e654a769398f34a4c3137c9e051719c665d1c71a4a43862e489478e477ba53a14121c0c3810ef61b823ead6af0ac245c23a9c49908ca117a36fc49726f90c5e7738efb004640cc78d4187a266061c18b42678b5e099c97c4263a10e441495495a724c2222c13186df2c1d1a6e9078b2b21221b8c9584453a69255421e6c6fd0b9a19a4b3540f58b5e44143fb90870b9e290c0fd40f380721094011949b0ea610ec9d48217043e216c42c9105210e416404d80f506ea1f542d793c30b9a172c36d869b0aa203cc1e6800d08a64c02966c6312a5d4a9e132981b20a50db61b69554a51b10cc93fc0b11df52a1606d8a851a4d0ae612d821b05712f8605c8be0a4fb0594a855275884e0f2c2d8825b2cca3dda15dc2bb0f391cde359830f05a9082610490b48773141c39b870f0ab61704036865d1476157405e84d3029a13349af80850f8a1fec23292d52bba0f541e7846d0a9a026493a83b9077a1b443cd43b98f7e216c51d82dd07721e5c39a910324fa3b2c68486cf1d9d49f63e287fb17a149d65e88e8e8e6f141c32e870f14761704036851124ea4d0c357855b08ca4d8434883b90e6e1b443c852758a9a1c3c32e8c890ab6157405e84cd08da4d7c76495dd20b63e2a92ec6472cfd47a68f490fa80fb01f469c52578b6e10727e0c03508e5332e25391d08fd71abc3f54899ae32529cabe84f72b124374b1a44af88c251ea06bc6f70c82035c23088990b9a104c20b843d1f8212ba44cc899224e4264430973d095d035e32095ab286e0fec2a694332dc1034e3aa875b13a1000e06b800301a506ee5778ccb0375492e944871b2c29084e376836121cd083610682130035492644793a10e8d41e61ff9078a44f100ca3851ff937a165c4e551f7950642d451c45998b0216649f251ed843a36028edc65527ee186c3be8a38a39b55f446684f6854f014c9d78255054e0fe28d4c40707e65d441f851a18c7a100c895519f88024d1241ec21b04423daa17dc2fb107946261da879aa2e355d4b73916c930b007c4c2515782ae33222fac1950be9454e8118fb90ac640a2886cd6722033c740888ecca1df0bbc1e350d59e3614447eb50c986be) (q (ReplayFast.packedGroup 6 0x214c9ab885b10c221748d780690fee421c89b910b250e1ac4ab687e91e7a340c0ac82c90052155c69a8007057603522abcb5f2516424469784a5094e155c26d47e9806655b428b864b043a51ac68281530fd241dc6a047e996c64a2c8489673094a129c2ab84b08d6334443588d328d730454089803301665324b3c86b902fe26ec9c6802310be40cc94587e8937733b46748cef27f2087401482c92e1d217e9438023221640cc42e95511c791ae67208cfd223a38822abd2d523c90456089841f07c24de4958411380fe0f8406bd37901ad02ce820807f07c24de406b8853008a532401980b3022604542ab951d27be217c0a686b913762ab46b949bb80524b4cb90811104423e5c3d982c900d21fdc00184612eda07e235cced92e8e4d1a2abc3e126f2214c03f80d7208202cc0898115008a53242ab8aad1ed2192c88e93f9043a35cc4309647226e51ac7cb45579d3a421476c411587c240a48a986311509044e059904100fe0f849bc80d710a6532408981152a3a1ae42ab41bf859200a40df46b9a5164f7c122920f1da63e2c6b6854d00520b24b9082210f661fdc0fc4557a08202cc80041bf90b621643fb884103e63b8c5e8411580fe0f8406b8f67251631547b1411387c24de4be288528167410403f83e126f2035c42980452992107c4dd935707d22ab40c7885910824f9448986b9037e044ca8e81150aae02cc7c793df1a81155e77093df1a250456a8e83e110a6063c23a81bf299210cc08a80b314ae3e2a059c85b0fee06440c980b3057711844b29436822b04549ef928b1a1904565808eda82270f8403f80d710b241648318045155a044c12c8f5e82270f8403f80d710c211d489b84330aae41e49458f588167216402283cb00520aec0a9905920c6216c28b8115022602ca83ccb011ed9155e01983e110a6192c10e946b0aae4a2cab68f8aa08301fc1f0937911fa035a3f4d4c90fd23a8269acaad1a693dd6325952e86870d0c6964ea790b24972463d34f1a151ed61418f651a163a9c94387b526790dd601083748fe3410467747e98052107c01f93008daf18f43188f748d93145c42946b1805208743eb81f682ff05fc36b437584361fc483c432b8d6250da100c6c9118d067673b80db1add03e684b906327ca244c1ba820101f2067419587e8a68f3b5c9ef8d0aa67714247ac526982ce49a294fd29f26754c66325821d26321b24148533b9ae200fc99d8966a67b192ca35533b8f661fdcb745319a26e21849fc530192ce08849a548fd8c7a23f4a8952b190a6145ca32529f8c7a4cea941c22126793d9e62a8f6684cf46f40a68266a4df1424736521bab5a55428c9c4610fb54606250841ca06f54ac7394eff81b6364a580c4a3253d099e43187f310c244dc133468396021a0ca5d4eeb88c250da1a1c3431d393546b26886096031bf4580855081af035c6f94cbb8222368a35dc51b0a22381a06bc0d710a61aec77f8eeb1976522c0198045200e5bec1f4963f0f960fec1ff86450fee20248998d2b0a9a34243ea8bd100f932ee77f8eeb0b8232ec6a88e6e9977359465d8852997f044470c4cbb807e0ffc8038cbf0866016c65d9035881e44cc7654eeb80de10cc8078c9129163baa77fc06f0866522c77f426384c6486a77fc40f19225782778c5b5245932fe885964088bb117446d46bb81ae32fc80892cf2022214c35d8bdb0b8239fe14185fe9b0b2014851886111265504b568d3187f60dca35dc62b086634c41a186bb1c3202c474d46bb8d7628ca6a8c0db0bfd34c6011926e997f035c65f8eff202132fe65f8d311ce210cc6a880db1b0935466a8824b031646f46b34d51a92a359a698ce710866405405893351eb932fe65f948b1ac932fe860885300b6091c122807d2022431c65f87b9226e3d6c31c9180997f00fc1ff907925023a6a63bc8d51ec20e6479e4b8398860a9257bc51b0a2240d23f8c7b305925c3206bc7f101ae37ca53ac18f2b910b3e18682ce88a3040c0a540d790a6035c7ff900f15ee114453a951d1eb529d620f8f8d0a2e1bf40ac8b7f07f64d5c99f885b08c25d4c53a4b7f8b5e208a57bc0d71cde1bd606d91bd2c265252364c255238912de9818870891f3544a5f44518a2e5fea133c02b008e47148c38255031e0a4463b81c884c70964844411590b6218c8d780690fe612dc001833d039d043e1ca946b18ee073a06bc8531ffe043c0df8d7f105634fc0df851701ae360c20f91591a624b3c2d78d810d92208c32b8d7707f61ce437a9356821f214c0878d7f19f6145c20f85af022a4564b0b8d311d4a35da08acb8316fe34fc08a951d1a61045620f83cb0c8a4fcc247885a821f214c28b841f079610cc1ff803f15ee4ac4011885b10b2217443197bb1082442c3f98111022a043caba93c100c61ae410b845104ce18ac1e582bb04c5099e35c90870576099a228c3cb1cfe3dc465f8edd016240dc0a488d11f1e063c0ac800d039611441c8934690471bf401995ab07b611842a68823297520ae0b990ce8deb3bc442c46c9883e0f2c24693192df5155e14190cf2c2643020dfcaf710b2416483188412aea080435c83ff083e4f0442e910b10b646bc9ac8191032601141f485170796008ca0392830576087c0df86c88aa31bf48c9448fa10e441483590e125f24c049e185510aae1bd412b848f1055) (ReplayFast.packedGroup 6 0x10fc0df92c91b4522265d185c100da141c2878df90e1e3bc42ae855b079e516a441c0070f223704001821d1c5d217e0018201106b01143c88007155a37da100c791000e3bfc3c88003000e08043258dc084031e440018007113e218489b8d93040237023cfc791000e37d447e80028f23000c9398003153a1e7c00188350f21213e7c593691c2520d61fe8c51083e0e7c1bf83e1004e320442987b50fda4454284880d01b64cb46b1480da51649ba3dac02720951e7e0018a9d07c2107c00183fd004e1e446408853073e009c6958e3924f64cec88a479180061e443cf8a9d074f0e9c735479f8f22107c00183fd073e3d5a3c8c7b500060ff420f8791101a2a7432980272bca4454323879f07723bc2412c71b0cba0ecc8228b1d20e24d7a406ca9d157e18c43f6cd6901b639ca3cfce7501b635aa3c8c7b5083e000c1fe839f004e0f843cf879110a60d8488a85111eb11e461fe8c5100da107c1cf8abf0c4a191c7b0870f1de214b42ae855b147602f4266846525aa1cd43c8879707761b423cfc00307fa107c1cf879f0fd318c47af47b580062a7420f800307fa0e7c628837e8f3f2afc001473f8a5a5caa344c73f0c4112ae42c8900873f009c32595e486132d7426a42bba0b221049309096833b14c44d94003800e000c6f940f980224bda052d3c51b5d000e00180a5004e020c3e287bd100a416407c96fb033a0aec803900f094642443f442bb883e009c04181570f7a416484b80450f8a20141e5818f0b5e0e7c15d823c833b000c7ff40f9804e0294184828301f232f45ed40f981061efc42d87bd1082107c219819d1cee0ffc21d9463032e4454a9386250ac2409428d901b04e2188439c9026814b0f844298309050604a401380830f7a1efc82c885b0fda03e483182551ffe32443da8d6507f600bc88182eb05ba1e7c80384ab201e43ec2ae90b50da2029480985150d122cd45269010814b149c32e80a48957009c3da83fb01061ef482c906304aa0c242e084ab0f325d9c808915b20251e7e0178c910ce23b2c3cf80ee8fdb020c3df885b0f82442c141841f1ffe39bc5ed83ff007e018488a9551021a141c28a900720260ef49c3479f88c20f6207cc3ff01f11e6628a864116690e9e06d8d60814b0e9c3cc400387c2000c429806f014a1e7c01387ed01061ed43e287bd192235941fd880520b200bc87d83d92df61574232900725421fa682990108f3f009c3f680830f6a1f143de900f192235941fd912720b200bc87d96fb07b21534803959b2d6902961f0800310a60c242198afb00b61e7c81a40038006009c05287b5883e445404187bd1082244c82c909709be1efc9fd95e50c4a404494e9006814b009c001841f222a141c1848c91014a39ba1d2ce830c6a3a02001c30907f60ffc89982830252009c04187bd0f8241648ea8afb212e063c6488d651d9600bc1ec910308c20e940b5971b03c63e3408680028e1712745da40038592056c0014703a0b241a207cc027083e020c88a95e50f7a330482c8841212e244c26f80f88dff4f9cae1430986123d6a1bac7030f250c261ba93a30f8a201483b83088dbb143c6b543098612404235cc54d2c3d1a762a684bf931a41b2257c0071bed0c267ad8375095e107c34e83092372009c64886b90b6a424424d849925aa50a487d84bf07f65cbc2f346b9992246e40178433201e3c9c5ca83fb2ece44ec9d286b1a1aa401a184c3091ac91a76184841f07c235948dc802f27461efc42d87c321323ffc648869d201e4d348dc802f2aa20fec89d83d9299a214a34ec0270c8a3c9cab183fb2276214a257c4af1cdd16ce38585e68ab31904bac4463804e08dc11c86dd082e16cc90584b10d3a118c41a884f1196222437f855917a1155e581941b121a504a257c37500d23d6a1bac0071be50d0e3de916e8577207414bc323015e5b5a08ac1612e11044e2da888281eb478475a40d7800e3702059c54d095d01a691d93a2800f21f403f83e1000e0ff406b4007a99202cc003811300d204549ef80db0bee39e470d8e492a26155401480f4822b01a4089800707c210cc01992e30fae4a7a087d2251cf101a60598007022601a40878f572632044a087c03307c202cc003811300d259e442994c91eca043c14b8d2d1a1635c432580292ada045469d4297800e044c1f080b300d259e4429810f1eca4a1c01187b30f721fdc89b8297200255b415d96511e790aee325946b1f110a5e1f0967910a6043ca648ed71d3a55b43da410fa992544c31e88c70aaa0d0c43080292c3d01a6a6483e11c3638ec014864b043a00cc0348cf71722214c0878e792ada392408ac2c9101a51aa087c21d29924d5470d40698066532470d934f1cf255b41ba8e48800f02cc20f83e102260454003828326f2214c9ab885d22164a1c03493df06fd01a620f83e126f2214c9ab885d22164a1c01992e326f210cc67e93271d4a23446bc90cf027210742d4921a800f045408980330166107c1e583e1000e2e44429935710b6218442c8863235e44dc3f980692ada0aec97291bd1dd2043c99b8f5e821f053402385170866192c10e810f052e0a447c5839d04aa136c3d78533168e1a74412813713010aee71c80332ada107c1f08b9110a64d5c43091370c960874a358e4680d31bd47384007822a01b408980332992107c21983e10d72))) (q (ReplayFast.packedGroup 6 0x1ecc00687bf0fee032456248c7918e037c6f988fd0802337247ec9150ca216d493387b1250e3372463d7c71229222611691f691071cd429a47858c925312243c21d008a10aca4182590f961f343fb884503ee53142c8972286ff161c9f240df81be39c406f888906fe16d406f83e1090e194420e87852fba5eb47c08a4d187e20d444747859cde39ac71c84872f8e220c1178651030a00cc2da83e1280650240b682a50bce38b410e8e4702b20e545088785141d220e24397c7006616d41f094030ca2502420e87b7894a0a94a1b94510bcd121e0018e5c86ff037c6c942a5a5ae107206fc0df054a53246fa434fa19600c424342a581be0f84152828304e20d3c32c80a9154e02ac007818f1bea54fc046844907f605340ea8507027210742dd85750c4254ec3bf82b3042a0dfc7668f1d02221eda1a7c0db000637a47608ff11ab6008486082411f1e0b24110952d250d0a9606f834f1bea220c15297dd045e23f47b88d7f1dba086c46348fd9ace3b3411088c7825650f447742a5a18259e48078f1d02563e3c7668f5d072a359c088822311ee23bc14f82a491071034998434f80063f6206fc34f01be036c4cd88fd048a000c1f08cdb1bce088494380230f661fdc0fb854d2a65207eb188f3c81bf532406f477d806205b404543eb87d63e1a277c8c714ae356206fc91509de09246f9891507c2037c277822f212216d43289409103e1c442f3855d0ab630fc3758883125e1df46e0492f806a0f648ed937b05ce42d23bec6eb006a0f3c3be879b0da22a0416d9265185d1df611783e10efa2a9c85a821d1659220e84884ed281d207e48a83e101be08bc3289791103e220c5a48a84910708bc10e8a84903f16d4328940907c230fc41a924917422c0a277d0910b6a1944a0489bb2115037e8488651005a461c023844901be2a9c277881f26165f6a40fd17f0a690fae63b96611dc90d3e1a78a1d1336036c0018cdb1b42379c010928704421ecc3fb81f30592220c1218f86869f16d41f0834f2122263432883eb045e285c848881f07d643042da8651281230fc45f92d7025248f44978c3c903f19442da8247211620d440f498d913e59e44c6492f8aba179416b892e931b263484883eb00063e1c5308f511ab23afc787821b004600fc164811129d129d683797ec94c342441f5822f000616d452b8a75142f50dc53085e694232854508858f142d2a1649f893b0b1e250253ac3e1218216d40018f870aba179461f82d7117e24be497894294af231c10e8d28949b50dc2f386ab145b1b8c390498da1220fac1f090c10bc24c52497c92d066e24ba44fc0332ad90fae6939186869f2454516908b049216d43288a2d0bce422ca0481d1045e1c5c3888357069e37146718e0d043624fc49886cd0ede25021a7c5b50ca228b42f387110e2e50240e8822f07c20d3c55386cd152615d4bc9967107bd0d3e32885b52812074451685e70e2e1c44845835d06be26341ab834f045e293452b8a6b0c3609542b08a75007e0084200889f214a1ecc3d89087108241741f54a7599be054c669498d845e263444f8a11142a163c3668a16931b33544c68ce694af1c44371928b0e8e06ccb168015028529366cd821d1b3236a4324839d14f528b62da8651281242444ddcba125ad037e12480de931b192451649158006378247ec0031105232e39c85230a01231e10d82211ea1227e10d8b48911348946c94883811e430406d82710d3637a432c8aa7055d1a6eb5786c10d35217ebc9943681bf037c8c3483585d642d486140df8ca2422c2da940f187e037c9d3481f8ca2422c2da940f187e4e9c88795b6902f18f45cc46d78dae3dc219ccd0502c2342a0b1c33902c51e7e29989148f2344cc7ff44af8c8a1f9a255c81702ba3e52237c64b2021119e59180a887d311bc23342bb88da0d2c94442018c9e3bc20dfc5092d81035e1fe8df2800f16e48c040038576000c06b92870f6208041fe841f2216217401182210f22001ca4d84390c4a141c0df97b71be10aee00180d7250e1ec4100841f07fa442c42e82bb0871080610081bf0006035c94383fd083e1ec442094630ac24d3c3c880071bea5abc6c9420181ae000c0118791000e40cc6e041bf8006035cba3820081af1e440038cdd01ae1e7c3c8800307fa001c0df83e90b6a20d425786531be2207c6fc9267095520d63cf83e90b6a06fc06b800307fa554442c90591082418c9f282550ac24e7c257c003037e1e440038c551b810fa60018835037d08063c884ae837f035c3cf879100060ff4003841f07c206fc100928b1be1080677f955110b221544309137091a142426c85b50952170403684331746364c6e080470c960874100864f1bf214c41f4960310a50fa693c82dd1272492418e831527a90806148825514ea02b20dfc7910006001c20f8d931bee036c2b18631246e370206bc791000e33743cf8201037e0f8406b8853000618c431280450f220ff40038df707d2220a06bc791000e37bc0038791000606fc31886471bee18943cf85c100da035c5d18df90e1e3bc41de852d0aba156c3cd903f017a2a0403d83cf0999035e001864b0f22035a0dfc2010f3e06fc42f48838b6a1e4400183fd000e37c440f8df924ce3a9a0dfc8830f22001c6f78791000e0d846f885b50ca6577400183fd133e1e440038dc91112) (q (ReplayFast.packedGroup 6 0x4e8a459c04d11661074abf840916ca4b5a510c02d2fb502fe94580be8b235bdc351879284d74454100cb350b22167c3d1410585c249b205fc0bf009a54c420483f321ba47f2077d4d9123502fe0068f9b001a16d483e8229017e03bc72785b520fa00347d68853001a3cfc7d5864b043a09645e940efa7be02fc006810501de05bc7cd885304862924329800d0b6a41f482282290a66512c56c8a210402055c7db826b1f7903be08280bf001a3e6c429824314924f7c329800d0b6a00bc83e9045045214cca2597fd15b22b6c1008027222a03bc2cd8fb6840337643238dde820b4f7c00682011f3602fc429800d005a16d4964907d0452393ca258dd3004e020c88a8b350f8a1f0c1fd87fb21320f6423097491f6e3dfc7df8161241901260168105009108060068f9b017e00349ef82830b6a41f41148a2d1c9e214c00693df04025c4455880291ba6445459a83fb21f63ecc2a6864720b63dfa100cead040244c43df8aad1ef2216c7d58fad141e51f2100cdc71baa080455689649563367c7598eb704d7009c1354aad8ff61f148988dd2817f2e4405f4a9d843a1e8a530c1612b8129363258bf88d13116c1fc40bf929a02fa135c0830f7e216c323843d0a1e3eaa05fc0bf04d6102402695312afe0fcc02b855d08aa11cc344812105b608b4b1a4a3180ae1d0686e9635045a0b8424246918a1212347e8947e8d1355fca988409009a0fcc2ad8b650fd63534099426b84d609be0068f9a84d7003405f826b1ca237547a08ab11f6d09ae00680bf04d6313c0178dd31e7e09bc1fd85c100da1d02137d195073e3eb2135c00d017e2934137800d005e28c400685c100da00bc013868904d60fec87d83d90aba156c234810b0d21295e325947f1f551a2634483fb1e7e0f649d184610f861efc84c885b1f561424246947f0962192c0b08f7e949b2e7460c8bc318ae316c01385090c962cd2518c02701df09ac1fd83d91d5a11840778faa84d709ac041426f801a02fc6c78dd91bae48e46de411f881247f485c80570ff102fe00683c1017e3e6c2048b65023d02fe1e08653001a16d4a04811f1f524a2c1e086530b6a0034a04811f050602fc1378a2c817f0f0405f426f9ba609bc1fd8689a74609ae3df885b04d509be0908653005e43ec1ec910300ea156c9bd826f18561a22516cdd31d124e8c3e287bf0ff6216c7568bd10a9a43ec1fd826baaa23eaa114c421084a394a05fc65304862fec5ac95a5241e09ac11497e7017d285e42d91af037d285610e8ce2942316d4a0d841c817f09bc01796f325aa36bc05f801a941f0b240148ef293770b5c359855d285126363278711171d23f6101822c918f144caff42c385860af417482db17fd20465c88de08ed702bc9b840c580460312006c94d001912ae0d0927c890f06bc8bb40c58436520ca9080c50f99037e73095db1c55031e08c908c818b031402f400d801a000c7e9400d801a031c06f84ab090e0f84a99812900061dac40888c718f2356496b91a5031e425caa587ca918f194c2da83e127fe499c5f94811a51601142158003004e20447f491571e1d2046013928b008a10ac00183e127fe20448ab8a471a3520466ab8f0d0442055ca7c476b87c254cc094842b000630847a88d2909de4b5c9ff801f29f24b145604487a516003406380df0956121c32985b500061dac9d187bd24ce0fec63686708ed7011421580030ed6009c8ab8f088b33103c1ec40df80063f5c00680c70956121c2cc80030ca620448b787bd20b2418c12a8b591f0e21043e287fb004a037a2ccc0c7095601142158003251616644638c091e11231e945876b80063f522cccba51d1a3af40138cc88957000c3b592251bc1037e1648bd10b3207ca063c00d0b6a170400183cb07c2037c09488c71ea2398c329869b01b6424449782431ab2122ca9985e7004e00fc2558ebf0de602043de87c10f86442c84c84b508c250ac06348c78b82037c47e88c70006291c67948c78ed6194c2e080df0006231c7c38161001a04a42da9091091602143e19099125e179c37984b508c20f7c00788da925f194c48ac5b528120a9247ec76b0006036c72e45ed8b6a48242f485ed0c9e28b2463c00d0252000c3b582430d3639723b5c003001a3d2a243c0031e9500360018fd3001a17042438069118e000c2158045006655b47c390810ed635623e7c64f127d121e3e7800d090e05e410e8003030a3e1c022842b000628c49924487801a204401484869023000c75c47cf801a01a448a4773a6f60f7a3b5d4830f9e46ec9458b911fd23c3c0ca850d290d00360018fd70006397400685c101be000c3b980030b82037c006807f050616d440885e90bce0924388917f11fa3f9c78586490ed523f678494d50f8a44dc10e97971fb91dce3b992431aa91dce848848b0b6a0f84001828324864e8c3e287fb004e13bc117807f03ee1534a9985e90bce341c12486f306be0d5c388815d213a285450787731abd20462da90912372502496b400d80063f5c0018e5d0b82037c001800d0c9e3f748bf86251e121dae013839d043a2042006c3e100064244245828309de193c31283cb11fa1784a99800d0006490c6af8d07004e4e8c8a8815d10221f0c12a9099125e11849f5876b096924bebc383de91fb0a0c00184ef019308bc494400d9aaa3aec0139287007e) (ReplayFast.packedGroup 6 0x194c33742ff85fe14342858f148d3716d438891d90bcd16ce2a696e88b4f02fc06f93af04aa4a2c2d99091004e08bc06384ef0106118c3e285a7226e2014337869b0c4a193c8a880531ec2142c17f9253034205a412a860f07f2439468f45a7921e169c5fe469ba516014c7a78c730cde189432790ab1fde0954bcb92531e1919be2da95ed054a42442f387170e224934bfe856d1525118e84880c71f0e058423146538c4a4542231c463116116ce0638fd68b4f22c40ab84638272241a06fc0c71bc2031c05f8d530b6a41f40638fd72962037c23183fb0ca60a0c094843488c7009c04187c122161f143fd8221280e019c08687a303e61534162920f04863e1c1648e17006a5c0206fc0c71fae52c414181290ca6037c1fd84358b6a5024152841d0bce0f6c1eb800f0d560fd41b6c56d2499037e01380830f8642643e0910b0442501c0338e5f1c56037c08884610f46591470b4273801a02fc6a24237949a54ba0dfc03924a9031e4a680c682272164381949a818f02fc0638d610226031c0df803914f23ffa0dfc0c70d3606fc11b8e6b0226031c34d93af04aa5adc7ab4237818e3ffa100c7110f2d06fea588e6a818f09cc11b8113017e031c1b68509037e009c10041bf8a1206fa1b6d28b1ac5031e11b80c7017e33d2139c0bf1aca08de0638113046e100c11082731602088405f822f06da145471c8e750c961f3a1b6cb5f1c7109ce11b84030226009c56d82370442100c0898b01046e044c063880d04e6009c041822108061efc42d84390822194c01385b50f46153490785e704861bcc905909d02c2213a139c2730a2e38b2139ce2d0ca6088420180270b6a055c640841124161bcc96385e6846f4d342848113018e009c05f85b5046e08bc7378f5b04364e8c49c87bd166a107482c862517ba095498d84ed038508de2da8653281217040368ab107f60a9420e85e707ae0f6c25286ab1f8106fe01384252229031e089869b017e031c0df8237296229246954237817e35920dfc0c70a1210840898027125e1a6c08980c729621234284842109b217049d7825504e606641fd9475285e533c0f784751eb6086c9d190ad0f8a1ef43e1864d0ff6201442a9099227e139435b83ef006a3b2c0ae8462818f02fc0638d65018e1a6c08985c100da52c40df85170a2a08dc78d95ed035a404c5b18800846f145428b93af04aa009c65b8f6b107a32cc9d190ad0f8a10d489b87fb100a554c8af828d03e608dc182836c837f1a6c08993af04aa16d4458819907f650bc22d841c818f044c34d80bf018e52c49d782552d6e34aa0cdc02701061f143df87fb100a216c11c8413222a5d2421e40c78d3657b408985c100da16d40cd851529624ebc12a96b71ec2193c7ac87390c3615b458185b3018d066e20181130d364ebc12a8199804e45b488a81990f89044e6f78df314ae044c34d84030442066c0df955110c244dc6e0864b242e4eba226c47509c90bfe29b8938837f1a6c0898a57033657b42e0806d037e14540fc8df11bf2263450841f98a2e36c20dfc1130d36295c110819b275e09546e0864b22d2489a0cdc5b50ca609c459688c50c3e107427c8df08333104c8fc41138226295c6f98d930442100c01184250072526ca0384530c9629343d888b31b85044e52b81991be6100c6c982210046109401c952f280e191c3d89059013a09546fc81131be1066652b8ef514ae0664aa8885910ba4164885819b1b2a553c6da419b80460884a038d9283331234284842114ae008c2da865328121704036800d2aa2216c42c885d235e416442a910b03f236545d58baf00722ab4a03809d0332066c10f821704aa0b64152861f10d6179c39486f309ca11340df41f9aaa2217488588610f4e216c3fb81bd091a142421080230ca616d4110845315f2501c004803b021a2acc1968243208a483c3378d970a9a191c0fc85a705fe1f8a559cd8d03e60b246c4803503e60b14b804aad884a416442a8ab3282d295e05f8cdc8d371a6c0068fa88d372afc34d8a56931b26341244a57801a4a2c7df469b957e295c05f8aad0d362bec2e0806d001a100c1108b230a2e14544298b8f2d6e457c12a803724a52e3e2da8c191e863d8420e8b63931a0924a0d4b2396462d7e9d19111244d2c8e006928b1e852afe52b80bf157d2c762848421004e24be20191148d37009c5af892f04e21704036800d163a145434d492f95f6100c1108b2322bd1a6e329800d0b6a107434d892f0916090ca9985e70de6427490581611d452d7e57d8b2d091a14242e0806d0ca600342da892f0bce54cc379909d1d652cb62298b23806e236a58ecfbf02263f2a556c0bf001a374c5568afb001a2e5c7274b018072457a57dc00d1a892b6e2848ad988424452560c03922ad2afe0068fad27fe2ac6284842129d522ce82c91eb0225114e4b3840308a502fe05f88ab04de02fc77488b2955b00347d64a57801a374a459c5b520fa2ab405f85b51166295a093c855024d295e4a6800d0b6a295c2e0806d18b637647db8fbf0a2e055c246802f054a47949f44a57929a2ac43258abf27461efc42d947d14ae3ed255fcab1043a192c4a685c100da16d45ce8dd71baa00bc20e82a528fe0f7c42d886108c246bc89b81bf2f2e1bcca098dde9563036c79f4aad817e45fc2da88b310a529263258a2dab8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfe21a9c6350e9a00341a987ab139d0d4e00686350e9a0d4c4e784c9acb21d521a9d3bf139d03ae37492250842143c0068ba71bed032e26484c50d9a246c1b481e106a623fc075897b01963b3a374c647001a4042303c1952a9e4a5446344eb8dd21d0c375841c89cb2204272444d80a61cac210850f10b21134303885504aa158446284eb07f125fe28789b292ef18dc216872b0c0b096c30248d7a35e235a4bac63724e9113602986350a1e10b4395886110b2181c45388550ac23ddc1fc8417089906ae3a4883903562d1a302c5b10c0a41da4b9c27b12d5257682393a292b7009c59a494b80724a9a454c5b104ca414c302c8a90c091dbe37d876e921f4e8c84d8114920f00e413294248f77009cae0477194f61eec55244ef845e13bc49f4761920e243c4a58f5084df2c5c137895b0ee21d845a7495b84de2c5c59287591641252e31b8ff2828f05a40a3492f8c6a3d7a487c62f0c923d52483c64d149a18d47b9475d8bda10723abc7570eba272c3ac89ce8eaf26e44da875713651b5ea5086d68673542419c4867843647b2416c4291059127e24b849e8313219c0c448b395ee3cba3f5c4d910c91b0e36187ea902b2a44006461185ce2052114c41f045115be30586550c223ca40554189831215ba44fc62d14c921b63198a668bb3106c2ec4623801a188a435c00d24bd151617585448d4f012c3534479879e11e2427c9c1294d20561788bf6901b10c496d4503a89a140a26dcf8b09b63e1a3b7c16124151c8633b86850e4108ce17182f304651da64cf89a10b0626723b1c1ad2cd91aee4ac895d12b5146e35d8db084ef36ac13b40bf817e146c4068fdf1e191d563aa87630ed21dbc4e8476393261d8c4ca40bf817e21b478a44d189a25b7c9ea877113a52036289850b1e15200602994cf0c1e02a228dc51b1e62143c79147f5834205123f1c5091c0d1f3ea7987928efb271c288963a8edb272c4e7874f13991d7e4c589b30ebe26e23aec76d0eba274a3adc94b12110da61b4875b0ede1d7c4e9475b93961d6c4e74755939a272c3b389908e2f26044c58333136d1a6600a90e507e5034e4ea80d3281a264a337c94327562502329c38d2491193e36195de8b3b5b7c4ea43eb93de2ae45758ad30d3203da1bac375245e1e4a1b6c36d16322c421b6c36d067a0cdc587436d960a0ccc58343699322264c3ab8996865f2a148ff859d0b2626fa13bcbd704ee187a18bc97512fe0ccc19e8972861b0e341c4861e84e7289450c8a1a84df2c5c59e8b3b0eb62c5205fd0211e050036006826f129a02fa0c3c18705ba0dec3f2836a830f0da41b3830d0fc9031e5f48186817f09cc00680bf06da13bc11783eb018e4244251800d1f0e0c5c15e82bf05ca0b9c094951712062f146398277006e10bc9928a5d065e296a18bc0c72182424425284a30ca60c5c327866e8d3700e42179407223202721f5c0c72122129425384a3001a02fc1b684ef045e014caf696791206194cbb4864f1b660fac1e28a9b14ed00362da95a3001917b637891d6862f1a6c3294273913e031a082c11100724b62006c0c7113e0414139928b062e041406380bf001a3de41b685ec8e07285caa845ed8bda3d047288f751f6d17b62f6937910a517b6114851729924c542a685ed0fea1fec82c88610872100c72a8fbf032a23622f6d6e917a23aca18bd28b018e041405f800d0b6a1c0c6a38d4916ce34dc2e0806d2cf20a942f683168e07003408285c100da031c50e85b52cf20c5c381821b0e2e0e543aa8c531f6a0a94288880907f645ac3258fb68eab59e418b839502b2145c2e0806d0b6a1d541fd84031012316c15247558b8201b42da916b0c4a192ca048fbf054a3bac26d4717818e59e418b85c100da02fc00685b51ef63e2c61c82a5286e202423083fb09b6054ca998ea28e0717040368c191e823cf47a182a50bdb0564a1b8f0510110416945810506da031c84885c100da02fc25286532182193c34d822f0cdd118e45f881523ad041606395ed00a60db484885c100da02fc2da84a5045e00cc32982a50c9e17b423181050cdd1ade1108f5a8d4344f42848b2e8cdf1784a1b8a9b0a6211cc359866e8d3742442da816d0fb61df42388c7d0bc24934082856d002e4722082c033094a129c251917901720e8c45181051881194e2da94092122129401982a507be179c355847302da194a337c977127207c44d74653a81249342b6854b00260232231c139116110d628b964886db489406342ff871a1b8206fc2592431031e06f80c704dd0b163a6853081bf25340638de10b6a02fc06f822f018e13bc231841d058a2dac6ac8b6f1a5233cc152836d0c4a2de2162d28b017e037c11780c709de118c329866f004e031c2da82c518de31c472f8f4d054a00e4a908b79234e24ea162c9292516009c06380830f8a1fec21a86250c9e178c7a5915110620e3c4a1825903e6398473482c505fe1d540b496c5128910d63e0910b0b6a107401380c7281224fc21a86490d3631fc152836c8d371f143fd80270d3519be0138f511cc63fa40418039085e2a1a1b6c93b0b6a24fc54285e70af61a841b6893c8ca7037c05f822f018e13bc2d3c249125110d66128e37086a0feca034463817e031c06f84ef045e169c6948d5916d64ebc12a8653017e031c2318d548b4f031c2d38fd28ca7) (ReplayFast.packedGroup 6 0xb1427784911f5513be001800d02420ddc7df8fc313022fba162c00308420b1424889d31f5a192c21e885b0f7e3ea48b78eac858b1084001800d02420ddc4e984ef0c9610f442d923300060b12277c00325fa3f2211ac23500e23f74249c52d0e1e459a11ac2351e95124620495312afe15742778472846b08d4038802f001a3f6c7eb863303a639744558f9b0ac6270c1fbd4a30ae25e4c1ef4377881254c4abf9635009a11a42ad8a3507ee0cec1788740846b0484038800d1fb63f5c31981d31cba22ac3c78f9b046a557a169cf5b1eae3d7c28495d683a709742d892332d521f2c4d941cb85aa0d92092d31f010901c609280711eb90496548812514ae20f403881cb1e960eec45590c702563b9c21084a902ea127420e85a91eb618f4a3e960110b621642a9854f220a173452e89db11c220742498491184e308c74d81510e01072e0928a9100e220f4524877d077622ac2108d2b150a2a02092ca5710fa01c471c8a910a6620f40388a57024a3b9c3be8195219e43044918aef03a620aca6481371e7a37ec1698716824b2a4452b8071107a307c60d8ee51e9a38dc092882b1f0d0496217850d091a2c4c09288710b565eaa092c195091a2c4c0ac887110f6416442a97ab0fe64a44a57809f09d216b40e580430e620ddc0924a91930e295a543ce3f20a63dca542c4031eb52a06a328f5a94f3469c2e74a778a223b9a534cbed28e528662d78a190105299e0bd81ec94af01c452b883c94cb04ac4788a5d9dce34ac0888e9a94af295c7a58dc10842296e7ad88e31a55295e7a5976f0777000c79f41e58a5a230c0b581a127a207940f483bb21bd0ff61fe8f3e949b189ca3c4a4980e23d2a512c48d0a12427a0ffd137114e41640ff4a1d87f62bf250dc0031b1d26ce000908292370fc4a02891a8e0718fc4d945c5885e1f7a038c7030b8a01c450bc0031f5d23ae80784031acd1c0ebb7870291030d640a147df803e2b02381c0710b8a58bc2e2822f127e086c10e8d7e8dff142480045c580e220f447585c511021c0c3ef8d9110a6000c28886fe8fbf3644429864528fa1444133470380e21c0c3ef49bd8aaa3ffa340c6730d0123ae4ea85c5910201c441e89bd0b8a43440018d4510a614442108a1710a61914a3e885d2216000c4048a3307f6513c75645c5937a2204038883d0e06000c7d488530c8a14442108a17101250dc1fd84610a661712381c98711011bfebfd8e4e8b8b23ac59b87030b8a1bfa50cc0050dfd285e2a69466942b2024a1b846107f629a24f7c00313a714247d449bd910217fc4de482f9aca096441749bd937a01c441e822f13a65fec2d786450842519c4f7855519f527be10d88e50dfe39aa4e9c5090dd22736a9a8ffe937b2204038883d130e1914117897b07f61a8429988eb151a595c7b249958006374a440c88100e12646942918e91db0fec8998d089077144468e47ebaa6a37ca374c5091ac11a9e96197ee8d471e0c197469784362852277c04d2ec503de2968183076a03dca1094df03d901c60388fd8890712342d78c1d00125b3a129c9bd139615f44e1407193a601c20d1c259117501c627789d32ede1fac5c8807081bb00bcad5979323d101c603880dc81ef14b4389918881bb093456f85551fad01c606e87eb079e03dc03881a281ef0fac24180f703473f5c126821d14a503de02d86a301ee53dc0d182531fba50843538de081ef030c1268ad113de2bac569869701ed1a9e351821500b653dc0d182531fa63ae4353815d06be23b2353c32d037a3f741da90ad1322273441d89ca87d719e4bcf40dda1f60fac33b853f01ba1a9c54086e88d4f01ec06ed7672b460fac01787eb01ba0484bc983d881bb00bc9da83eb0d162b2cbc9899501ba0c3c353822c932b030c241805b13290fae01791e883472b444f78ab9019a0faa0a3c1a3064e051a4d7c9af1bc5265e4cb8da094230f2c213848d26111fae4e987ea93ab54c4abf811f08f10bd6023803305ea474c03a912f05e21fe20edcc4303b51fae4ea87eb107926ce2aa941e8fd700cc97a85330fd626ca4ecd3ff1fad27566f087551fad274e31f8fd693a316aca8c49c7891a055c28693e8938342d41048b44915b0e5445649bf82a227623b5d0871a421dac9e146b994664e8c35c87c4935f2f5472f49a1acbe354a4cbc9971c2d267e0238074932f10bc5ea4995849a0faa4c9c5072ad11fae3f58f08907b20f47ac498187fa3eaa41ed0091faa19144c98981045e19146bb883d127d264e7ea80032ede3eaa4c6ce6d084a2f546f84981845e087449f497f8a7e479a4bdc053101256ac99191e6925f10945ea4101805e013420491fd2596040248dd0e52ce907d69a881f48d8704cc36148c780063d0a45bc0031f55220632287768fbf1914301c5330d4226ca0ffc62d0b560974218889d182e420c45b88b925f6534c30181ff0a7a01041bc881a81ab03543ef84b48eab155410e863f004e5f5a374ca391fad1326a2e95d8858b2e9c6ee40ebaafe11e4a9840cb8dd21d3429c800d0e9a13243d580eb2b621ba4006874d09921eac07582c50e2a032a3a1d77315251ba6075897e89930034075874d0dd213243b640eb81d60034326892e86a715742f340eb81d61cac1a946e98e9a0034aa390af2ffa1b4c3668b9b28520f5c17082df0cf2003c20784850ae6)) (q (ReplayFast.packedGroup 6 0x8d62d5862b22990896201863d1e49067e088851702be5fcc201885910ba218c88587f32502019c83381cf001200f401d822507224af40cf41db8a2e04448cd838f22de1efc42d87c122161ef482c8025007210945ee805f297e09548f9419d884a238a08fc6f1083901ce0238b8303b601ca049c4a32bf101e65a8808280d3024c0ce82350e16047c03c806901265f744ca849101265f7403480792ede265208fc11f2ede00342494203a10e41dc6fb411f80d2024cbee899500f301a4049819d046a01e408f84090775047e0ce820300f2047c333806909220eea101c079033a047c333806909260eea03cc19d046a024c08f86670e7e067408f86670eda01a40ce811f00f249ec00186250ba2393a03cc07900d2067408f86670c4a20fc0018ba707fa080c4e983fb073e3efa1fecba700063ec472789ef2f323efa03cc0690006067408f802f0c4a04841fe927b00f2393a1fec19d023e199c034800309de3ec44e992fc823f024c0ce8235001a1c2cbb7811f00d2000c7a28f4707fa314208fd17f00d20034049819d046a1894890811e8c4709542b08622823f000cbee82291f5e26344f78ba680d3067404997dd0c4a01a408f8dbf1ba2379c3c786671bd6124cabf8da10a9a0874014880e8f1f047c04997dd00d2193c6e8411f80d2047c4558f9a823f047c7a54409973e2ed208fc19d046a024c08f86670e7e067408f866700d218943b68fa51f425e64726411f801a01a4204811f0eaa3e8a204c00d00d200bc7d0840922aa15b48f4406980d2024cbee8de080d345fc034449fa606488a034c78f033a08d4049849f1cc23d3c21580688f1f109c7a580698f1e01a4731886d1ccd1e3e8bf800d1fb2331472e473182be4e5442d87bf29ca370223cc509091a285222cc0031ba9080e023802f133e01dc87d83d90ff2157422c8202812745fc04984790126067439886670edb1244249d57f0ab6048424996348e63193c049c0930776024c7a5464f801a5dba23cc40921f654c423c953108ca11ac5cf804d033a047432791d0892728d48aa409393aa024a0d5c4092b21024e0ce80930356124c72780030355124e3128b910e62000c2494731800617467d697991f61124e06b8ddd17d651ba03cc0791f6106ae0ce80930cce08d42498e5d012620447e98f8702c2074c3984093812606ac2a7cb91132906ae049881081671f4cb7a4093833a18940068093046a06ac00180b31186285c7bc80030c4a153c0ad892f1c29153e29680850fce1f141fd912721f615348e785d08167000c0598e45125e3e3a059c0031f5e000c059878e8357067411a81ab118600347ec8f8700fe153c0ad91210fd1153e29680850f8a449c8e7862521c106ae006807f0a9e3e1c0ce82350c4a1db47eb8e5d1f3644840d58fd48edb00347ec41ff83fe4ca23b0c4231c851c5e210900a8cdb11542664669800637622bfc5150fc50fb60ff8082846b19b4006866a83ff1f140ff87bc83c308749a941ab891a10ac0228161213e021409287c50f7a137c893884107da59a42bf8912833b0674334800d01d506760ce8f3f00063d2c0cec669033a06ac93d8235019649ec45b41ab835615c40ce41ab8cd2003404a8235033a000c7d8825d11c10676334819d005e08d43a68b9b0e2e00343b08e5d008e49ec0d587570eda0da438d8d9d03c22294039419d8e2e19a400682350e9a1d8472e927b15360672470c00d0e9a1d844b947178cd2003411a874d0ec22e4404a88e10e2e248c6e8886d1bcd1c1e38385ea9247074c470c00d1bd62ecc7f9407999560fec03c48c7a91e22e2334c9d50cd121ee20b96a88cd321ec3348a1690f719a47ec47779cd624bc6f740d781ae374a334c9870eed0f361e68669082e52cc21b4777aede21ec3bb83ba90f73d2c3bbc7771bc208d43218fd710f6009c9a9487b843a3f5a3bbc2350c9a1dda41ec89321c11fa64cb8ebc8e831fa47ad4235972208d22b8c0031c9d121e31c864b1d0108d62b88235001a03ac1dd8571046a003400180eb1ba6000c4ae8fb080f3097431c93a3215a1ef410a905900f200dc84142358e823d743a08571046a37047b0927b1c720eec612804d0c9e121c5718f5e8e831d042b88235107a31ec6fa8a17202e01348aa85610c9e49ec24395ef118e388443d8e84918f57bc80a9799201d20f62b88235107a26546fc80eb009a193c5d08486907b15c411a927b125e39d411a85710e8224bc93d883d118e45542b086451c3221ec73948c7809a193c93d8bcb090d21ee211802514c520f6001927b1c9d1e3e4978e508e834da411a40b38c8a1bf4a688161229a1f143e18413082e449c84c84af096a59a41fd80b28ae32e442b84731a4523e9238bc431085239322b8c5711e95127e1da85270b59121e29384090e2e015c0909057093e121a2b8c5711bc11c5e39c804d0a4e1024b1a83f300ae4ecc24083a88e030ed42a945719fba08d493d8e5d0ae2074c7ed45ad834a05a40f44571a24208d22a9c12114cd153e7f18f4d1f3a397c21589ae846b2e4411a42c580063ea211ac071001a03ac11a89951bc208d60388235058a0034075800309263eca1bbc0031f610b4e0018fac858b08d4038800d058a0ddc24888c71eb60ff47ab82d31d36057442d802518e90dde038800d02420ddc11a82c51e7e000c11a42c58006) (q (ReplayFast.packedGroup 6 0x6a134c0570292080409482690925047e377811e84d308040a4961d04020524bd88269086608fc458818f0fce3c62134c43304020524bd884a90a661a842f8870b025623ec88084a9086604a4bd886a10a6657b402995cb0756262c45881b1031e4ebc13491b5065a17c4367885b095a0fe490e93bb016e19dcbc987490d9a269c4dc8307136912b625486a1086614cc46f84230be2121422d86790d0e1a2c22a841d0e964eec4d385a9137226c441083070bf212b44da8603136e1e04366470b916205bc0d8870a8927124c219823f2f621db2385c05323062f8438583c907f11f9e315947f10c221644538855054e11d40af476d80fa08d46d841db8aba076a249c4930ed91b3e3678ecb1be63c6c28b87e3822243b23b6d7b1095217f40c68433116206d43b6475da3ae1bbc3ae468980320f2434492b28faf001c469925726f51db6350879e8e1700d485e85f388d21212249d7b10be2124c0a684dba30602e40298be1006a0f241fc90bd08d2121417681b12fb2050a249c053232e014c5f085f129560fec21197b1017212a421986a10872216c3df8ac50afe124c26d84610bf5124e2f894ab07f6108c25486a10872218c3f9885b210e46bc02995ed0afe124c2fd846108e211a425892710be5124e7018db7092634522fdc03522c25f9c98b85fb01d915fe17082df2e9d0f7602993af116209a40d8974e82930f744a5857f2fba052471686999cde1c2c70c457f87ba252c9bc819fa99238b47238bc9179a39bc0cf8e188acb100c78d44efa59a3a4a1ffc46925550f761ee8df3259a364a1eec42307ba25c46528e6e87bb18c44b88e6e840310cc34c83dd01624de41ee83ff0d32080427384ef086602c41e5862b0b5615943f38df089df0f7434c820109ce10cc058862b0b5613bc0d680a7002a55ba277c3cb07fe13ba1eec4330d3208042738dd307ba1b243eb97bc87bb139c3f14201895210cc1ee80b1040248940bc840f0ed908061ee84e71bea080421980b10afe1f9eadf826d0ec515fe2d883ff079637cc31884ef8aca37c2100c43301620ec41ff85b1040256fc12a8df30c6256f2100c5b11be60ffc31884ef105a141c2bf87290cba0802385c1110e151d8e0d680a7002a06dc251872f2e5a22fc343876287bb139c25484330fc6214c36483dd1ba51f8e9bc8dd28fb754746e944e7803e139a3e3c5b122fa08e23c7c85920b2241a3b6ca8f1011139e99784e68d33000c7278003259a3eb228ad2251ba5139e00186cf1f59076e93882a4822718c4a40405780ae044c0ed84e70a2a54d480845158a2a40549128df68a2b57b40948f1f0a2a4dd43e0910b0f8e055c28b9015201640442019377226a118457c811111a6573228ad3750f7e216c409952689cf0ddc0edc0572962015c08981db10a6000c36484a9086626541eecea50a66532409588fb0723044475641db80ae044c0ed885326ea1efc42d91a105a5076ea5881da8637000c3f342258e725a7a0edc003033310cc3f34113b02e044c9bc8df68227044c1bb8127a75e0954a82916c8227049cbd880031f9a000c0d08b1d0225049e0018fc9289a4ebc817825522da1084284848d0f7a049c0cc415f8842142427341139f86465cadf800709460054136972c81eb1b8c18d90db286d015e0af81db00ae37dc04dcb972021015e02b8433001a089404d80f50226448401c84532011044e0de811281eb10cc3b6409b844a015c0ce82d3007210941c893a30f8a1ef43df880520b2216c464809b04aa063c07a9007144a55447c683fb02d24f0c19186990285044e6498c970226405a1c8c01f0f32404a089c403003e109428a86471202510cbe08112844b10cc006815f1bea057c3ed40f58cae03d20edc15f0722364c59f8e6e80af057c02b83910fc610940ed8df710264dda0edc425086600340ed88eb26ed076e219800d1be9015e0af822500ae3c7c28b8039084a37dc00f81db0fbe4ddc9ba815707f61f0c9479099031e3b3c80580350946434c1ee8f9080af0894212815f0006015c42989951a7a4dda02bc15f044a1e3c3ed8057033a3c6a02bc01f007210942e085170fbe4ddc9ba81572b820fec20187bd251e189402b9059031e232412a82af1d96401c25190d304a11f6e5258df28f1f1e3c8b781db0f7e216cb648f1a8f1f36c4010851702223bd4a1a422582be08921eec6fd29760f7459442259b2638b41cf8e6e82bf4de4094815f0f1e089401c87e90fb6532474b47dbaa3a10cc0068c0f1d2a1f6c238846925423ccc2298f2c8fd308943fc87e929923b7a3fcc433001a403c3f4c0390806549442e910b12cd089611294c91c451f9e0068fae8f1f0e443c787e39e3e10cc0068f1c8f1f00842198517022250d420190110edb003480743919ce60896219800d1ce1057e094951d044a10942108a4302be1db40ac83908edb2eec71a8e111c621f6c234847125410e4637e8517072239f470f84a326b5057e2128e2d02be1bf428b83910ed908965219581044a1e3ca8e8f1b044a1bf428b8b7f07f64cfc8c98eca8f1f08943b6cf1b0042145c0888b7f07f650d4737473f8a0e208a385c6cf0de34d2457c45d1891a5eaa277d4fb2682575a249d5a725520ccc8bd440988460ff63188ca482370c9c08d439fa7461efc42d87c5224e18f42aa939d297d0e46201863d0799) (ReplayFast.packedGroup 6 0x10fa07bc65d01ee17bc6e744098b6e13cc204444f87f61352204d01508121864807844f1d99186624b841d2eaa28ca204d44d08123ce22dbcdf509e7125c20e95ed26be16dc24b95ed00a64ebc458977307f211fc27992630e2a1332204c4091e65049e87297830909042e094812702150a9e28887e282171864219810b054e08fca9a8e0a854f54d46da410ba87e0b846fb93af04aa22c42e0810b23160a9a30ccdf7289a10cc11f8db0874b37bc1d2900287cf48fc57c43a588460ff47ff409b80ae04a430c83e7013639ac7398689003e108c73895e5222a0ee41d2409b8c3225c404d43e78c320f9c30c842515c6191a348c1a52c150f9e73983e70d13100c73746478c8e18f4808464790265a2230ccd93129637da2f7c70f0cba186226ac01f2229114e807863120290e961d286310c8e3a1a21cc70f077217bc2f595f50a9a114c26a814d158a1f143df87fb10b610e41fd84030f2202645e88eca8c83100c8088635202518661de852d0f2e1e6c90f94f106d9114e229935e8c1f1894065863115b9032e2198e01019638322fcc9712005135e38d8243104a14e426b8b868653230cacc832908d6119416a82e325aa1f622fad21f2a0e1c441b343b98a0e1c3c32e83b9245a28ec9af93f4860f4e8c18387bf10b6233a26dcb5d0999135e26984d716ba114e1e78b64879311b4bba4307a00e143c809407d87061d7202bc05700fa34aa0afd56f0ec501f602b83bb00ae057c03e41ef8de210fa0bfc1ef2fce217a0afc4db02fe014c9d788b1031e465c2298a85086600342548533060e216442a815f08ea0fe43078619079201c20afc15f1eb1136e0bf8433001a261ca2684da89eb1aa48b044db82fe2a14219800d060e216c3df916d1b810f263a68757218a1d7a183c3072aa212b47b64307a8fe3d620bfc053232e04a40bf803300a64ebc8da819fa5de014caf6827905be08440cf408b8066022c09a8139003610741e485d307f24844a1b408b806655b404586890bae006c09f841c846f00ccab6816d09b505febd8817f086612a43be870b0a6604ac52e88fa82ff3cf402991b5275e2a140bf805317c2082c13c417f8e8205fa0d3c0532bda4ebc45891b5034e4f8cb3d82df033f0fe4872820e82ff3d6421085090e62366c00f8a6080fb015c03e8e39033e58cc0bf819f886600347ae417f950a308c61380f280fb015c183807d02fe08dc7218e25033e3904315848f1e7a432c34c419f860e4304123819e846f015c0bf823688a7145c773423780720c1c03e84f50bea100c9ab885d2992442c4a592811d4105fe02b8e3900ae05fc03e86d71ebe2a143c7843a82ff0c1c019817f02ce17d420184530bf2128c625875d28d208da2fcc94b1edd114e22995508beb252c7b944538072216c8438453150d13d677792cd1dd90c1e1838dc11c7210cc0068f5d033a3d6a256c4330c4a1904038443592e23d7a183cf5f12e238e203ec4250ec1015e02b807d0127000c6a2407d80ae01f4049823580660234458805311b60c1a049c05700fa52c4094805700fa024cb0e807d046a35a21cfc23f1a3908d621197b10e16337411a833989525bb40ae8d0081275ec42548339036a2314049826d0eb90ce6bd8833900a6465c0298be12bda572c089c0530afd042e242845b0d0e1a2cb6c407d80fa044c085426b8dfa155442b411399ea20ac21293791ad2044c21a8493087a216c882888b1a71044e219800d1acd042e03e810b022633741cf843504d50e7e13584ad19d60e7c67d44ad884a604cab18d2284d733f46928d7f0a2e09aa089c07d021612b4089426b884a009c135411380fa044c0858cdd1ad233d41d88d6709ea4e8c2fa87c50cae447c89396868beb009c3cc8d6a89eb359c6b1947f10b61efc50c41138216044c256cd67086b18f46b24113821634e466e89831acd042e219800d1ad101f6085882b021648949bc84932d3601f4211843d10b644148d7811287bb10f4134c85b0403421c82941139a3a1a0c6b3410b82523374100810b04d20f74249969b0846520421a8d1115c6044a21ac4a321a6063c211843d10b2416462f84ac87bb128c1ee84350927145c68e4435894610742d484f5022509a608582010762128cab78169034a459400880c104d2359c5718cf484d3090c20e92a52e1649c41ef85d50d660daa085c10b086a0804249816f04d2055c68e4113884633a40898cfa8217066c100810b0927358c2118d65092618c4a408ce88927108c6b28631092512b65348cfc833714246b1410b82f60ec42f880b9021655c43a58cf5095a17d457182651af214240cd45f5895a18c421185f51afa358c249c43d092621622fac2430e2219743e7836a895b108c6bb849317e500262d58265236e00248f84493a0b20994a7192bc867312a42fe818d04d312a421984350f3d08061008cdd04d241f42d48d09004a5aac67a426989520ce42118235846a358c28487ba846b18c46b2420199ba08d41008cdd00fa058413484a307ba33f4a7287bd20b216c413296a9000250921eecb770fad09a621a8433095214cc46f842304d218c46918cfb0bea35da134c43502c21eea11ac23515c633ba100c16501724da40a4846119ba359469c8d630c6205843484149806a470c8b0405780ae17c4100814900a609a401988b1011a0c1e752813507ba)))) (q (q (ReplayFast.packedGroup 6 0x10cc02b93af04aa00342048435975237da204c05708660c1c1fec00d08dd0e7e2118639073e2fba1f3c6ff20110eee141821b045e24fa1d2c6390c96382a091c0a7001e048a1cfc3fb17e10e4e2498d608657044478f408980a657b404493af11624f8c8da81b7026a0b7c3724307a66a015a16ac003086600347d842abaaa2400a08dc11b24f90a9e12185f50e2219742c880b68337003412182aa815b066c0564171893a05c497441c18b5e4c0caca419d800e06d4b9c872f257602aa07cc49d02ea4bd407c84d281ef18c431a8fca813712344264057813634ac04d8057086600347ae95351eb5015e0e0819d013603dc02b41f5878a31dc4fc40f7877600cc8ba95ed03ea0a9c1178f5d2ec2031c08b8a5d02563d7c7ad8f3d150a088407b89df14ee0b2474f42a783ea57b40948497274a3d749af81752ed507d67af80330866170436b8667045e45d444b8a5d02561adc4f341c18382026c0ce8057077610cc0068f5d1b8210cc006916d0f8a1efc893885b03ea12b41538a8508750a9e20984210b9615547b541f5801a093424b93af2d2e46442c58a648383026c0e041efaf8644ca0e0cf5f084637041fe8f5a833b026c0ce80570866070400685fe838338e44a58f5e833b026c0ce81c11b1610cc71f8403001a314472041c1886600347ae8dc1084a296a0cec09b1c72026c21a40f38306561a02bc09b00ae3d5a04dc09b0126026c02b843301e635840e0800d1ace00cc86387d51aca34240ce8098838303cc02b809b1ac207040f792251acd07be01987d503de36046a08d13033b15540ce41ef8b5634246b280990aaa345c77e41c181e6015c04d90c71ac1067668b92e681e7026c0798cdd086600346b2827f1acd03ce0948057013635840e08307054e33d466e8d692bda03cc2198423065613cc0f7819d04861c6c5ae841d26be113428385390cba02dc1d9855d05aa0b7c2b994cf07f6444a0cec43301e607bc19580250846021c3e287bf0ff6216c1db81f5033a18c41fd8d3f12ca0f5a195c42311da1ed4687419d8846444c9cd819d1aed0c1e6b382a719ea35a4219839e854f5ec467a41c1813607020fac025029257020f7c14d09ae2cc20e0cd6903b233720cec3b90db9052641d8d62828b156c0a480bd21ca1c12079c8c302e22642056c6e91ad9026e056809b00ae03ca089d561013903ce01980f325ea10cc006900081e721f44e640ad8136015c05680f3086600cc08992f5244a02547dc9379188d044e43e8112822f0b5c235832a8227433c0a6937910a6000c7dd862b1b0a3a94a6487c71f6a3abc0c7851128fa044470240f3813608d4056c09b00ae02b443e80f2821f044c9a140f381e6252c08740f3a44a40a2056c19d015a03cc0e085ab028a1a24aa0885b220a045a0a2c62b007258fc966900681e700cc8ba8f1f006645d42b281450faa16ac0794145806645d4519854d2922051471a419d815a125c20e819d038339cc5259010833b16a40ce894b0d110676aa0885b10b2441482c8907022f3bf473740f3822e03cc0a2ca4b1e6903ce2b280f2822f389c7088e3305923bf42aa822103e903ce31584ef00421c7ca4d40ad9b9a205c0568c9b1cf632b407940ad9b9a550442d9105137a5ab204dc09b033a07bc02b8129302e045c13881c110a609c400182c5060e02b40c78fab054e3ab2056c49d060e000c0568015001e00dc0a28c4f1d5a130498992408383000c0da8fa9092e10cc0569165001e566c2cc411780ae026c0f7819d302e045c219800d201e40041f382210f460e4c88041178136067402b81ef302e045c0e083a508422cfc80343a584e223140c7830711c610cc78d86b10fc63b2a0e0c6a11b9a070431e95d5087d07066e686a1003e2b6480d419d80ae026c0f78433001a04a41d2819d1ce21a2400f8e6f0c7a2f3c2d78083229e238c3df86f30842216c736843f092e141c758419d886606741d2800d081223ac0e08f1c881310944718039084a10241fd91331e363b2c6049131029e401c3df87ad10b6063c2ac9199202510260e08f1a833b10cc006819d1ce210cc00688eb051e403a0cec3a5081210e40ce88e3084239b221cce6f084a4e8c3de905911b2063c3e2880527860c8cb054409a7461f1440293c306461a421d2c433001a40046e6801f1ffe18f4ad48e6a83df07bc04d430788da12740b8834b0f9107be219800d0fd637d2085c3bd2fbd026e04d89950006139c7d840f78c6207ba05dc1a10f8d026e04d805702520e940858409017603dcbd883070e2e10e41dc88b2860f10cc211843907720c1c31886b0889b090c38d84da887310ccaf683b7003e1274acc841d089a10e429c9381029a2b14ae087bf0c824d8a21cc65d087111362ed942b22290ede9af95a286c7533c81e83d681ef007c1b188eb01ed0d8e211968081ef114caf240bb825210246fa80f72bda10241db80bb06c637da1dbc5070a361c3c32e811309910d8e77a8db11be6368c318811103dd0b5636882d50f26487c1b1411388d611949af92630ab648b205dd5ed00a600d42368a33092a15742ad92630176006c08985fa81ef03dc6fb430984861c6c0c1830881ef04a4a1f83b700a657ac07b85071be618c46f8850f044237e432e9221127d03de9d782551dea03dc318843f10b6421c95440f79c0203dc3078e0d089a) (q (ReplayFast.packedGroup 6 0x43e31890b6815b03ac00e4057a9aa1efc42d8517087a10442098056812707e46f74057803a00bca6a815727e100760d380ad0126015c209801d0c8a4ccc6b240ad815a084404940ad8006069c6a28057003a19140968507029206f4056810f02c61f1489391cf21c1058e2548057012600740d38645265223b421d885b210e441499485af02c5043e21980570506024c087812d029202b40cf801d0b820aac03884af07f620020cfc1ad092e22d48c893ae815b04b40d380ad1ac2024c9d78255025a052400e81ef2a0a02120a4d61d0291058e97c823d21c2095c0b1412d803a015c9f9885b210e04b2087c1a7021e0b54211819e85ab024c087821180ae00745ea8210821f043c18341ef834e0574b69410f8006069c6a2810f00ad024e0f781a701250aae0d3850f1ac508de12c962b20d507be0f78211034e015c417801c8423069c67a41ef834e07bc1088cdd046e43441558149834e0522155c01d0b8225ec1fd82ab00ad08de11b8057034e02b4155d47110b64414973801c846f0fec404854d034e015c00e8d63015a1084a33421183de069c66e95ed00a6007402b86450b82240c11b82ab2bc2566c1fd94370a9a08442838f0128e10846af680531206566ca1b84971d62133c354818b04210aae00e85c1046e25ec1fd805700a64d9c16a947110b6441443091370f4e007402b8645050610cc2aa821d0556169414885a90c450b560d38392846f08dc16a4307834e35a216ac1a71ad2015c00e942d10c2229c42d910508461914835825b2c121604b1b42ab9dfa007211bc01d0b820fec4bd41ef834e35920e5cdef0a1237c20d3c1a700ae00742e080c6834f10cc0e581a72629072e0f781cb046e015c00e8afd1cdd08de0e5823700721a2211bc1cb07f620242a68689003a015c3228425220d084624b94c11d6211fc36f8c588397072c0f7d5350039072e0e58057003a191410d802303de014c48195ed11765f5c12a854d118a50dc235846515e6474422d83a283df007402b85c112f60fec10d8283130e07bc7c68f1b00ae0074322839522723ffa0f7c01d00ae17044bd83fb04360a0c4c3832d1e36008c00e80570c8a3ffc6458c8f0a2e44ac2d788bb04ae45ac42d885d073644143fb910b0b9a07cc03397a5022250c20e5c01d0b82015c21982830cce19141dd41a78a9a007402b86452ec9022e09984730b7e115c20e408988c2591200ec003011200746a24089803a285c00e830705a90076044801d011610cc0068d6900ae33d431c8425246e4a9c5f58561006e4804a16419f884a33fa00ec01d0113022c6b3401d803a01b4219800d00ae0a0c0198053219e4ebc8da90c10112067a00ec06d0116359c10884f30866003402980570506007438d93af236a59f40cf83d12ae50076219800d2bda08440d38057050608bc279805304924ebc24e8255083a072c9af977306c60fe41fd90e503de00741e995e512a624a44aa858119c5084610880ad086600340d38cdd27461efc42d843d0842358a108c433001a069c9d7825503960aac11b8210855710cc00693af04aa072c00381a72bda0ffcbe4823787f6015cb9f8ce3043a58da108d4cf207a0f5cbc993ba8397069c02b842319ca219c85641a780ae18e43258d80821f48d41cf408b821e022c02b821b2c5e28ac738410f80ae022c219800d021e069c10d881329861a220d3c433001a015c045810f00ae0ae481b410f8c72121c409952a8197096412d8e72816b1af4c08408b811602d40658e7f00ad032e0458057019602d41418433130e086c11783e70a6624e2065c0b5289a022c02b828311d6086cb1780cb10ba442c033834f2201032eb258f1c81930a0c126821b045e294a063c283049a086c06440b58116015c9d78255201e192c8558df4811701b405a80c70866003404595ed01960edca1b40cb80661ea4af6817524a1022e02b8283045e086c219800d019614cc350810f011604ac4f0817f86563b3a045c433001a00cc14180cb0d4214cc10d87a907f6014caf68639285a2a3443088a7034e0fe4872801b02fe15fc17882eb0416022c5ec41a78c7259da087c237019700cc0d340c7816a01b40878057050608bc10d8433001a014c06580c7275e46d4b3e819f07a256642d340cb8866003402b81cb042211bc38b80ca8423204caf48dff05565a220e5c057084618e41d280cb819657b41db40cb80ae0a0c117821b00a6072ca6783f901524394219800d25de121433c8499083a07bc1e982110a0e14b4227866b0d9a2a4c0654211899a5f442ee8a5283df0f7c982801a839757b40f7843300ae0a0c9d7800d2ee64eec81e82110cee21ac13c962504920b741be871b0306072a1d2c6391b9a10e2087c0b5021e12a402b8433001a0aac9d7825508690aae409864b074a40bc9d191110555043e05a80570c722fbc2018ef5145a401a063c4330a661a8449c40b5881251340198433001a57b403680570506086c11780b5266a043c80193a52ec2031c2ec935f022e04ac28f866b078a2a2c53789e714f6033446a8e96821f10cc00686250c9a192c35a810f204902d602b821b289a10cc006843f10260ff42268861226e0a4412a80b4889b44ac78f43fd88660ff221fc05708124ebc10d95ed00da0954860863908465f4c5df96368873108cb448dfd066b088c19a4409860e) (ReplayFast.packedGroup 6 0xc7fa42d580063e7a169c0031d550b160018fa08557000c6e842a780063e7213fc0031f3509a60018fa684cf000c6a94257800634a2114c00316d9080e0018de683f3000c73340d980063972056c0ad03f23c5a03ac075295603620fcc0ad26f237ba0f7c3fb042a16842c6807b29be27120d7d57d081a528c4ce40ad815a06ba0e5c4011a3906be43e8db0815b43440564101a96a21243e992f0815b02b40808d930be233746e091ad04061f2a080cfc5035d02b60d78df317025e3c6e9852b015a197c080844a835f000c7e980031e1206a686880dc834f5d5c44c419b8cc23e020ccca45235200cca2b8187af261b0a096c5550259058e0018fd2821f000c7a5410b80063c22080c40d19ba364ca7d8201108503760018de081af103406e40ad9bea5fac6c940938cc2042a039d5ed173901b6a558a2080af212c16c401d8a424d92001c433003a01b4006976f01ae02b402b800304fe3eb202bc433003a024c0348853132a061c322800300ae01cc28b826722560fec17a4073a9163ea202bc00300ae393a037c1b50ef65d6a02bc0ad01ae0254219801d012601a40b1806f00fe01cc0808057021e1dda02bc073003a10cc0498069020206647ad863d00ad06660498f5680af01bc02b816280e701bc001842501262f5479f406f815a058c4ca806f0a2e5fec0c3406f80de024c0b180031e7e000c03997fa80df024c0018f3f1f52000c219801d012601a4037806d189e2874af041878006024c79f4163886600740498069015a214a052c3b12efa05ec09081af014a06a206bc433063601b2049c0ad000601b40cc801d086601b400681870006024c7d640ad80da0074219864e812709fc219806d001a058ca8e8df5003a10cc036800d030e00740b1951d015a066c04980db01ae19a40e581a71b1d072e212946483370074219806d001a061c00e81632a3a036c6c981cb03de00740b1951d01ae0ec41e0819b176237641e5804504ae369c9e9977c8397058ca8e8df3015a00740b1951d0396036c11480d728c907be00e81632a3a035c1d883c101b607e45d88d951bb20f2c022825703de369a12bc029189a55bc113c323015e159a0fcc01d02c6547406d8d93033710940cd946483df05ecbbe86e7035e029600a80a48337058c1d885070b59058e0b180ad03360074860843300da00346308a17003a430463082c50d92026400e843300da00340f783fb299203720f7c6fd003a430463091bd029a0f3431e82d2834f107c113419b886601b40068df5003a02b40b1843300da00340c3801d01b6214c22c819b0006363c6ec84250c7a123a0cdc0031b8d058e219806d001a00740b18187a2aa15b4a4c41638a9e0072056c43300da003400e976f003a000ca458dd280db02b41bb800300d90526121871b0762060c561832906d501b6056806d01ef3cfcbd38fac80e714447d5406d803a01cc964814900e602b4036854d003a036c07b81630846007406d93df0c62069c0ec8e4e82c73954759812d1efd03de036801d01b610cc38d824301ee214c0c183b12bee061c3f294f705be066a07bc01d27be036c07b863102c6395207bc1ef003a4f7c06d80f71ba6484c4ad8e1481ef035c4ad8e4e80db01b400e90fb07f603da0d3cdd91b3e371c6c781a700520b24132812d296e200c2c085c281ef00749ef80db01ee216ca3740f78f7e421c9d181a680db0074a1485c100da189431880f718b611da0f7c01d27be170403697110772374a0d3d0531b1d05260d380730bfe02b47d781490a9a07ba0a4c14903de15546ec41ef8db2374a0d3c0ad1f5e02b400e80db034e374c6c290531c9d069e9468149803a43ec1fd9740825b34648294073800602b47d4800300e607ba087c64500ad01ce001810f084602b4219801d025a036c0348853034e01ccab181f880e700740a480ad025a036c0d3810f084610cc034802f25ca43048678073219e0534219801d00d214cc86086c910a6180c4c585e108f23e2c1ca8f4283f300740d3843300d21b244298dbd03f2371a0a4c0ad003a04b406d81a7021e108c219806910a6095cab1814884af007409680db021e55720a4c433003a01a44298dbd1b8e45646ed410f800602b4096801d021e036c0d38423086601a4ab18852821f0074017810f2ada0074056812d01b60522087c0ad003a04b406d810f084610cc00e80db00d21b240a482f507f610dc42d908720ee3d1ca328f44829310cc00e80690d924bf46de412d815a0b14096814883df02b47d8412d815a15c4001812c82c707646ec412d82c604b405681d903dd0846153853083df10cc00e851500d1058e056816303dd07e66a892de83df214c2118003034e52fc5f58f3e834f18e43188f44833f4f7c6e94163815a214c211812d02c6067c0018e550c62558a0cfc0ad025a058c00e93df1435058e00e93df03b22652096c0ad06ee02b450b80ad025a214c00e8b91000602b47278003015a2b8c6e9412d825a145c056800302c63d2472c97fb1f99058e00180ad1f5e000c28b80ad28e616ac42d910502c63bf472a41638a2e09a4a39412d825a05260568376825b02b4096862b0c62000c7e3412d815a04b486082410846145c001843d10b646bc88281491cae1a0c72241498846145c1ee412d815a108c28b843d10b6421c00195631b1e09940ec92f91bb5))) (q (ReplayFast.packedGroup 6 0xbb416e812f03c5186e2c685b50c36430cadb477785922c2a350d547215e50da304c6092a9100ae01591bd0d4207749e547738c4a190c03846f98dfa17d2208c6f90dfa10423b6c6592f590c3e21583cb103a16a4933422d805e10347e291cd0242353403d804b045a0c3cb80476380d2562c3afd59d023a1d7a3b0d547215e4fb23afc02f2e2a061cb8c47418b5e1bdc31d914e89ff18ec27f4731a1ae379238ec55504425e5238ccdad2b4515962b281ec8e2f07dcaab91c68e2b4decbc5470b8b6a1634a0482a5148902ce32a80b28e0f007c8b682231446501a059c7390a4602ca304c11d148a101cad586af006611cc0c384570c120fc2382c7c5100a471a37fc6f70c761722378c01f0dfa29e48a646ef8c76372a374c60b0cd613f462c8455255d1b9e32c8448813f027c3de43ef881652ac1f746e58b1a16d42d3835f0bcd1b7e32f95e68dbb00cc2e585b5001a10742c69409092e1b64a1b945728062c0a36cc45703751b5e2da841d097a16621f7d71907de529a367cc3f106a1b82274c4f7081a5444518971887d310bc6a787df1f750d4e7e192d11f750cc624e841d07d2492a0ddd45106a611ca0b6c5b5083a129c945858d017205b423181ba85cf16d4006841d093a1294945858d0d86145cabe84f7081a00bc35a80b90ab6118416d82e70662478c2ba88fd14722eb49688cb4813f10bc2c6905910aa027c27482550e524c6a0ddd605061a06ea364c5b5001a107424e858d0a2e103435a82db05ce0cc48f18889194d1aa62da858d28124114121970b0b9a4e9c354930c8d8755f427b855d08e51ad62da800d0b1a5024152957c8d63118427b46a1881647ea34cd79301151826304841c8d1f09640ca842f013e55643e5468980721a22325c4450c96111a344c21b2a425fb2341d7b309ed1936aa484070c9919f608e9403080e5ed2335c51d092e4774a654669873a1bdc43946678a3a0f22047c667011d049e2aa96e8811f127420e85bd0cb2023c203844316ca28dca2b93ed001e0fac1f99785024d199e761849d083a16ec2038b650afe55cc1eb83eb0e111976a8e8d3a8a7f00cc522840728ae0fac35791e70a7e05b42c588a3123519460198a45119a515a2fdc5bd0b761dca280d4c90bf502ce72d98010836212405985008c9f532483e86452eaa50da278c4072f1600d423484f107b51936222864b8caa14d2278c6af0cb2110c0948b6523ce3f3c29f861b0a2a13c41f8464782ee147445793392b351916bc992dc865308c454941c7838e052a03ac63b065101368de80310816013403a406d881601340364641806629140cc94570aba1a3c239463d806a101ca2b91a92a9252ac5b283db08d2042408e92a5242118e60198a45080e515c8d494ab08d204249528484858319841604635a0a25452089c1550df24f5a000c43104ca28fc00081128c630994a8294d48c57493420e448f829e123a311c14f1a1d186612187068c23101c5b283d726be12e420e43d587aa5e4c58d8a351505061e2039457030e0f6a0f7c1ef00f624f4a6f85891281183e93582d70d6650da301c8ff11f2110447d45ff9452289a2fdd3df01ad17d62aa80230442586a2f9c5ab2b2d0eee02d83ba801310c4004415fac3a057a2f7c05b14b9176621888a88ae31a1c2b84515880e14522e6c41b2f39172ebe3800c8b870b7c308445f894a117a2dbca6b001916b64cd800c8b4f422c00645a5afea00322ccd40f00191646830800c8b1b1944006458b96ca601a2bfc46b15e515c633e8cca858f10c4163456787f6517a114c6e30e3906960d284a3045111de43f844488a304242f944398cb65a921f6c55d08e2458212bc40728ae0f6c4bf978084534f3422885008423095c114847707da10e2052c17b076200b405282110aa51596086818f003e4db22acc52b0895153e39589048a7300bc20691e90cfe440a298c87d095d05d61ca828c822f05d422c8117137d147e01180390436496a28dc42910d912be2578dee8a2f103487b451587ea5e0400794568a23196c58f40fb81f604c2287cbc70a131d44279cabd1f25135e2948718895f037405684af09ad13bebd38ce2840308043e544d79b26135c66e8df31be200e411080232a9e51dc3e683fb221644cc65d97ec89cf1984abd44d789ae136e203945e89af33746f997471ba511463768450895f12bc6f984d5af4e3702257c4af1b25132628e8828895f037405684311be609942578dd3294e56742b08625296d12be02284ad1bea5c1c6f88195101912b62188627058d12668d692330f95000e00189d88927000c4d0448f80062e92243c0032bf911e6001965e88ef000c5b4446f80063fda22dc0031fe511660018f8688a7000c6f4444f80063c4a226c00318d110fe0018ebe887b000c636443b80063fc221cc0031ab510de0018fa2886b000c7fc443380063c42212c0031d81108e0018f528843000c7ec44058006101220fc0031fc5104e0018fe08823000c7f3440980063c32201c0031fa90ffe0018ebc87fb000c75d43e78006341a1eec0031b410f360018ec48783000c5f243b980063a321dbc0031d710e960018fda8747000c7f6439f800635721cdc0031fc90e4e0018f1486fb000c785437780063f721b1c00318cd0cae0018c6a8653000c7a8431b80063f5a183c0031fd10bd60018f0e85b3) (q (ReplayFast.packedGroup 6 0xedc8b787c50f7a201411c82552b7e4ebc201953d04fd0cde06d844d087a5ec40d090d325ae54ca05dd4d10f8a201405d4325874a043cbd3831a85fb007c8238082813f023c37f8d631a3a35840138195013e4dca175c297011e1bbca88894d011e40246b38f1d0072007c94887cd2216403c110909300be0fec899910c852f023c37786592a220a5c01c82eb2d1e54fc1fd82fd0b6a48946f98dd32a8a424a17ec08f26f237d2175c2b7011e1bbca88829700720bac9128df11b6237cc6f78023020a4a441108da30f9651dc01a83fb0fee16cc1ed42eb811e1bbca888297201237d478e90012992041476642b7811e098214bcd67244a3372130c87d2b4616d46fa425f8d6e34aa11ecffd2a9e3c5a0fdc42f032a1b3caa7417d9dce34ac7ac85c51ead02ce08e95492805025e1758ee6811f17040be8097011e02cc11693a30f8a1fec40291c703f505f6047807f0b82025c126817d27461f1411787fb12521b840fdcd2b024e3d6a0bec08f012e170405985af109e55f42a6802727461e8c3e287bd224e1fec402961f20b2173c15b81fb047208f47738c271e7e1b6c19b82fd04c2097c2158325295e209a059c10f0e0a4e8a04bc7170a7e1e4404785af012e5a3c3b68f83069e45b43e287bd0ff6049c3568fad2a7a401a04bc5af011e170438b86590a7e1e4414193a30f8a1ef43e187fb100a41648dd9099016600e400f87970472049c7ff8f1b02ae1dac7d6840709e2110ca948ecb0a0e404c8338341031e025c14b40b38b5e3474059817c852f105414b47178a7e1c5a3c8c53f011e1c5ca7787910072007c8b687c50f7a1f043fd880520b2442c3b5879728be0fec203940704423eb23cbc1272e251e4629f8717011e16bc6b293a30aaa4ccc3de87a30c7621042cf85871ad64f9481d84e68ed741641e5842b212e063c14b4717811e099c8b6868f8f8a1fec323c127063514fe04785c12a225dbc13f804508560f2c01393a30f8a1ef4402905925320a5a228cfc500d10d3e6b08d651a8a358c6b583cb08560bfe246869685d73d5c9688f58852311a41ec40b38b5e35846b280b329aa1bdc31d914082fb35846b194d50ba21ef20b6cd0905fe3512047c08f26f205b404785c10b5e0bac6e08259238e201485187d1101608b466e821b2a565a7414883fb085e18940be8df085d70a0c3b6968f1f0611446f88dd31bf237cc1e5855505d505b6047937901b9023e3cb808f0b8221f43b5834f0d1e008c323876b0d1e1c5c01c85c102523d6c988816d0bea3cfc52e86f7080e5fdc29f471780463d5caf9821b1f521e4438b468f9ac23474695868f208602cc6b1434f869e035a3b5c5c12a22532432890c1219e090404c80f504d6183c35686fd0bea25f41648eca8d5b3ffc9888fa884d73584684826b1ac9191e10d952b1a621c5a047c7971b62023c6f786472be61a3c8218dd31be237e420395288c8f1e5c6e0951119ba5a3c323416d8aaa088453a96e8811f1e5c2e0808f1b8257cc6e984072ede517c0b6408f8f2e36c42e095110cb233743b58da3025604440478dc904a20b244f4926b05ae1ab44f6476baf1a191e6e993111be5023ea888cdd007219645d085c102ee191c0478df11ba6553c1e5876b0f951e5e2e080dd0b5e21f40b187992ede1e5c13f8263021d1e66133882b08b21bf42fa831a8f2f547422c86fd29920edc42b85550635045e08590c7076e04ac2498116816735aca9483fb016640ea3c8c54d148905b666e8df102da37ca3c7c40125fd05b6217816c85a70b4c523843e88c716bc2314297a6061e7414b93c28ef709a416982a704760b123b9c3cb0856127a1f3c43f0bea0f9a3b7c2830252245412185a68e4304ec18b436d82e646f20ebc13703ae0db237fcf1d1ace40242e290008ddf003421046e1843608746b246978c764c0c37b883c882f0114215900922ae4002193c341082e1bfa03ac07500e10c36193830d028511b634b8b4882db18fc2364031830a00c40b642eba14e0baa1acc111003e00e4995835907851b3e28688848d533b242468be7001a0a0c8478f830d523a24283876f1da119a67d581051f51027e246850d013d16de28385a486b3141c1fd85a4833f564c0cf41f5873a190c4fc89db14160d640fa4565a79e5c822a3c56503d111b601c8223298d118e53c90e0839b3d7478e9009039a405a228cdc129de37ba1c0c5190cd1073608881952a9e4a540e642ffaef644c2175c8930dfd08ee2d786ee80eb1dcc03a402b805651520bec525088505161f6823b08da28cc0be83090289095e019825684ef00d4203978b235252ac228420d81fe179a02cc0590b2103fe2c685b504ed0166006852f0b1a14942da841d0b9a14ac20386cf00b21b9439097cd0aea0bac37040598b6a1634006852b0a4a14bc20e84070d9e169c07f85cd0a8e1034371805905fd03fe42383570701016636c920507a202e41ae97db041a039c07f805885ff118c006852f0a4a163420385b50d9e169c3be840d22c20f7c17f80110b6e2f5c87a814288c70034297858d0a4a101c2da86cf0b4e1034295873104861b841c0c7212f9909de61f8835249109160068bb70b1a4ec47c097ad02f216d437188c108c6169c6a1816717220914008827702860bfc186877a84ef0e0413b477daa1a439c2db477ba21216da17fc6e105fe) (ReplayFast.packedGroup 6 0x1b9c13e823907f6101c22486610682400c80a823b20310d061a0810084fb08e41fd8101029a05740ad80990762151cb8e8431085e407c047901c803b08e4080834f029a056c13e94ef01320fec1d88547003a5b4213ed38322ce3d7479e808f2e36135c5ad827d1ec2551c3ab434f84720d3c1bb8f5d011e3d7a1bbd4ef07f6040401284071f6210ac04087bf02d637b21a7c23907f604042038341987600047d7430981021ef442094fb047f101c79f4239824a0fec2038239020208fc1478fac847f567c32f810100b608fc2da8f830e624924078423f82020094808900b250e088434d87b304aa1efc5ac8c5d1f2108e60808039047208fc215822115561ec482c8281058f5a747af42818b1a16d44c2423fa4aa3cfa11ccfad1eb640442c685b5043626120a4d10b212504964b88101829204042068125088e05220a3c43929725f1c2e081bd04ba051cb2c8839277e1eac376896312de25b434a8960828f567421c97c704ba112c04a90bf028e404cabe8633294608120a3c63706d225ac23e977e824b05240808125028e081e21c90bf0cbe52e4be380eb2afa13dca5185e10bbe547c10383251e7e3d847ad872b0ac6268c4e489c50ece59644c7420784ba081cbd39012840f251c41c86ba840b1da44e585891385051e0a48101024a5f1c2068439203203ac7d88045085613dc2309757201640440a38f5f0cbe156422589932005051e12c821d0f0904060928149028e04040ffc07f1a7207fc1248b731ad2163448a85a683ff567c6b18d6929de3e0c6b0890f1ad504060a38149024a00940808d391a56056c91541018cbe567caa48d631a8a02641e596d51ac215641fd81011ac9051e0928149018602545b98b7703fe081c121865f2b3e5694aa48b59040a0844bc981470bd643a486b861b0501051e09282070292197c5ac82432b4a081404a841b0b6a051c1404211a6be5772103c1ff08c2052409280251a5609641038d6102ba2aec43d81d320764fa42db8d68840f0524092852b2e5507fe09281491aca2ddc5b9802503fe35a4bd3949d1a560c246b041ff9aca07fc695821d16f219246b5979b157640ea0ffc58d0edd05261338125001a0e94092806903fe0a0c0948149042107fe18d800d01d609fc163845900d20b2406189bb06360034075827f0ac610f40ff83fb296a210c3fb8a0e83ff00bc1418129220643ec16e855d13821b44586859b16110496012812503fe17c4103823904ce08fc1bb834108b20d3c313831a869f31743de88410b5617c4894854d21f603ac1fd827f296a0c6a1a0c5f104220ef40c1852d2e6a508453e8bb50e2607a4a6f849b04df4e2c3ca423f8b5617c43a686291dee11641d8823f1b96058c0c18341098a43cc0f48da50cc609ba1a0cef708b218a40c1911708061cac2ec423f9dee116411f86f30dee55cc0b1423f8c5217c418d80eb04fe00bc2d583d928520fec2a694b521fa172211cc125084107fe0928421024a023c1d24125847e023c0ff82391ad21034bab84f7034e402c230951f1f62138c801815d091a26649f484df024908fe6b3840d069d07fe2f881ff1ace10340d383a31f5e3d7427188b9291e40020ffc23906822dc45ba81ff1a5608fc81d97eb1ac908fe271823e868316ac2f8802506821034271957d034e153444e83251eae3cfca9e815d24450d06206840884730fec11c8341073e0e8c204c5ab01864734abe854d050604a42ac86250a725c6c89480988747030c64c8283025200bc88191cd0a5605acac6439f873e544480a439f850604a40478ca12afa00bc2a69103073e14ac2ac86251fd60534ac6439f811e069c7d8975720160094801815d091a1dca1a0c23907f600942718341069e023c8018f5f01065d5c3de848320150d3e27190012eae13dc222900908c2264a1a0c3fb0472138c1a090011eba1d7c4638fae8683009419b8f57064a05743af848d0ee63cfa19bd61111390c96bab8f5884730fec271823885ab4414b43423987f608fc11c8d671a562dc45ba81fe847f3584b5882391ace16ac6b586291b9508e66b38227811e35a2108d49d02c5081e0348211073d07ce0e182b31e79078e01385550c6a021a08dc1a1040e29fc0b283b10236078a0f2c46f016210da0d4d27f089d065e20483a3032e0b5208bc62d057102ee06c83a5064a036c05d8181084206a4085823f27ba045a0d4c1a908b24f7406e80db04ce007cbd8827f079600fc9e882271d2106a60d480db10a207941db8ef706ed060605d8325074a0604058827f03e608e49ee80dc847310f438d824300a6042c06d8267089a12545ae83b7092610740a7935f158a13343e180a70a0e46ec97041f38216036c22c81f3022e03720f9c0db04ce008c0aa80870f8a1fec15d83b706360b2411081f283030c9406d82670176060406e801f074a5ec413f83cb007e4f440d080af0f421f1a05dc32501b6099c1d280bb244a1084b3c80b104fe4ebc12a92f91006413432340bb864a058c1d280dd047210842d5823f021602ec22c97b1034205a413f87c711360f2c2148807231a100a11cc163064a036c13383a50472042c058937504fe1f143de87c300a620148dd90992b4e4aa412a88c5031e0cdc22c82432eba100c299886511ce4af219bc16302ae5d742018865229508e60b18325074a16c405d8459066e))))) (q (q (q (ReplayFast.packedGroup 6 0x103409291cb20063c5c04787632f3603fc07541259d8e1144747410981665684092808f021213dc017846125a21b22092c0011d9e13dc8e5846125a2400a084c0010d0603ae76691cb200102ce21780df074a043c12e80eb063609fc319821d008a531204fc41b25d100760ec801d013e40440008ecf074a09dc1d18fb0813f037c04f81090b1a16d4a048001012a568c20e84a5094e02cc6418fff1d8e2454be485e707f6101c02c8fa9211e0a041118f568167037c04f81090b1a16d420e84a5094e502400f8095024a02cc48a97c90bce0fec203805922da130c84787c1047e3eb48858cd8816700d40594125821216d420e84a7094a568c2c69409003e00e40008be706821aa41fd92551d35042604780011d9a037c807828f201e00d464a8c9907f610041ec83db1f5e11a4238858b0ae21c547e78c410a86042204fc08f003e000404f8f1d20123b3437f913305d6403c1fd8c331eb9027e04f859107f625340df817c813f16d420e848b129a163401c800105061dbc0948e89122a179c379809f0f7a1f043e190592216426411e8161096612d428384610b4a45841fd90931d95027ea6894111e2d015e58f84bb0419007600082271ace35a46848b7316ee0074198809e803b089c6b38d6916e60004684805702f6007202bc1ff0019007601a800d0b6a163405c8915061a0f6c2f395b707f603c481d400183de25c400081ef007207341a9816c80030494000840728be07340b681ef022200040928407018606bc00e812b0322111428380570327088411788ee832300040e680c3024a08140c3819127da191483e4191aeaa41f20c3d1a908fe101c1418129030e003c240833b16ca197c95283d527d9015e0e6816d03de044401c814f00020f840128ac50f7a1f043e19059221647548dd888d2e42017ca6e81c9193e101410b821f0322064c02b4205839a3ffca4e901083df07340d78d69024a0004203816d03de56846b141ef839a06bc6b4812528be52746b041cd835e023c0f783bd039a07bc945808f201d073601c801d024a06bc0008407039a023c01280c3044208148868f1d20025fb45119372840b000409284070b2107be00e8125035e0004203864d039b023cb50945f05d616440e68d66835f000409280c32e32102c0d7884f2a6212442d284550a3a13a20d7c1af024a0004205945f0002226409241af83b205b400081252e3211d420580c320065f2c805847f0d86213a0b6c01d03b23c7a000c01d000206bc78f801d00023bec0b681ef0802023c78e8221050107be000801d1e3506be4b8816d803a000468e816d2afa04920b6c001024a00740b682e71dce544478f840d09ee00bc4e08f1b0ac606bc0f793b5138a2b342cd8f1d0cbe0812173c025157505b6000801d1df50006092801d018600041bb816d006e011481d8fab1a8a0654abe802f138201dc8ae8fad276a24844928589124d05b6570830e80030d640928567287204941ac82e72e8a147424b830f01860004bda83fb02d90006092865f0002359a1acc12505ce030c1ac8377073e197c8e68d60873f111c2068d6086ef0c3c218803906ee4b0404e437784ca0c3a1acc30f06b2049418782e706ee00e40008d450a2e3eba1bbc02526e61ef482c830f08622f021acc02506ed0d3e2d5907a861f0b9c012834f073e0c3c215804506b20fa6801915720150d660a78125003a00940479511013e105c1ac878f200d0c3e1cf834f05ce049400e830f2a2219a404f439f869e0b9c1cf8fb1011e4a2c7d7439f824a0e7c0479511077a023c945919f201d0e8e200828e873f0494061907d073e35a427b85170c890e7e2019344869f04941a7839f092e14741d183e91ad21594201c40120210fa628e8497011e517c1fd8565077b4a2c6b343a3892e3ec404790911f5d0e7e1a782e7029e0074175839f1f86353c21781950e650e7e00e82eb008a0d4e604900a869f0b9c0a78125004a5d14a88900b199a3ec2187cfc306a61ac41f442e7861e0b9c1a7430f85ce0c3c0128f5f1e7e3d5c1bbc86926e50b9e0a7808f06ee0c3c00e82e7024a00742da80c320fa107425286c302561b84117931d013d0b9e2da807f1eae0b9c83e817c861f0c3c4a6830f011e053c1bbcf5d24523eba187c30f069f0ddc1a780f686ef0c3c7d8834f829e48a2187cf5f058f4b3c79f427d8c523dda092c0df03b20e9200ec125003a04061d280df811e1bba00ec10100720094187827d011e007406f900316ae3d5a06fc27d000245bc00e827d011e3d7c06f8100803b09f4047830f003a5ac4163815d22de1f0c84c834f20323e14a5c900a869f000413e42c7811e0004801427d861e09f4080801d2002030c6418c85068217e213ec27d020245bc3de9059061e007406182c7190e32248049259068316342da841d054a1b641eb42c7820245bc3de9059003a0d0421782c72d3a3d72163c42f0b2222341634341820245bc3de9059003a54fc87b888d20290c3e00e84e284fb0074a5c42399ebe16347ae401d803a08e4807808f0002404200ec10104fa00741fd870684fb08e41fd81010a5614bc2928441080e09f48008faf201205748b79207091a1ef42b1830f202909f6047827d02ba400c7d490051ffa0c262d58627171109f61fd92fe803b08e4080801d04fa3d7404780251eae3d7c0ae830884fb) (q (ReplayFast.packedGroup 6 0x41c090c9711a55041e206873f1ef901a62d5804500125474744810700d201040048257259e3eaa083c0090be20406254864e81ef086c0ba40d7893216c414180410012035ca64802b04c603da06bd7a71ac9035634384a10166041c27e40b389424e8204ec68b0b7e29b204bcecb02223592022c09d1e36002425480450b82023c04e8097091a193c78c4097808a025c04e85c10166002402084a92a723474a6480d6812f01140478009008212a404e8c011df653240cc4045801201042548097008a03547d780b3202a05e430440d5808a025c004804101aa3c7c600870b1df503560048041095202540bc80d501e3182407540d58c823ec2022c09701aa01140049225013a3c7c773858d0b6a172c68e81cb0dc2008c48f40eb82f209142c685b50dba3e0c10640d5812e00249bc80b2812f025c06a809d1e3903562b184310012489404e8ee70c66489491b8ee6813b4de400440978be2002402084a9012e489404e81790c8203da04ecc0318023bec31c8198809b013401540978be2002402084a91f5e325478e81790331024e43888932b662b5457f40098002024c6d880d51be206542468097013a37dc0048df481ab01040008097013a37dc2188df50b560994829880521461f4444988c92d9a33746fc840d2afa0b042a68df32aee3702049c001012e02746fb84311bea16ac020809319ba1034bab88992afa37c46e9854d091a3034a9e88a1112656cc6fc96b11b8237cc12e85630be5024e0208001012e37d404e8df7012637c424680eb088a101c06a40eb800237c46fb84310b56141c2978df90c521cac6f983091ba646a428a84750ac2139206acdd32a7237ca049c041297201042928001012e02746fb8df50b560fec2038df31ba6189c732882d04aa09743948dc10126069204ec001011e37d204bc09d2516010404e97c7000202746f8848d0b6a163402084a919ba025c6d881fb0c96193439483fb01e2374a04bc001012e02746e08cdd008200e42da858d01aa16941fd84071ba6499c3d897a481ab00046e08cdd1be616342978df90c920eea04ec0011be6000404e809709a9029631b960c813b00046fb40978002025c6fb928b052d025e1328041012e10c483f4097800200e4022819f19b90106020800101b9010e2d5827c800b116437e8033082a002c00285c109520b2406a88e908c245cc95f83de808353241db804308b201040808431063609942d8809727be04b4210409784ce00e4844809c80875474020d4c9021e040412e80430082116406f809502160e541db82c904f6258c167895e80d32c4c2e88870808701a4021803904cd010e08781010402420a020c043021601045db842080870404087825d01be02541db8153012d01060878101086218b41958363246e2b849678605046e068c94d853d008601041bc82191035025e0b9890a8097096483187cd108a01142158395264a4ff42cf837e8093059c9ed926880030764000401d8dc65c5a000c049003a0004080804b011e025c3b6865901d6359c78e817d0072007c33390012d1e055c9ba8faf0f7a10ac82c928f1192063c12a84a32b76434c08c88bf23ae151431040978096023c024801d012e4a2c7ae4097814a04040258049003a0cfc04780eb012e405a075c049003a4a2c02540a580920074025808f0779025e807864928c101ee203807a8097025c7d880011d9e012c00f8101014a3d7c80880eb0cbe198480a90192f1a1d0480140eb8202025caa48fb0814b0a0c04b8fb100023b3c024801d0202101caa4863d08ed025e0258a47202101ee01a82912f91012e6b48049809601240809511194200047678283025201ec78f80972b263ec42158045004e0294be783e8814b012402581012a2200048e58ece812f012c02481012a2201ec78f90150b5e012c000804902025444767957d081a472c2a6900329aa1f14223912723bd01ee0258101009254440008ecf19421034338404b80920a0c09480010be2012c1db843d00f606ac13f831b095a10840a280a502c602640b0949f29c901ee025810b009600041db82650b62485496481628097012c016957d0a9a10340139053100641340fb821500ee00dc570404b800200bc2f8957d0d8e4b3c75640498092012c080840d00f65d5c805808f0b22402203dc0010092012c03d809701d63b3c5f386b481d7172c6508c9d2f9e402a04bc0010166025c0be40b39e3a023c78f409789ee11a48e5957d0a9a025c0479003201653543e29127202255dc2d4907c812f55f427b86af202a325464c92a1201101ee0948f591852043c74d8f5f011e5f3c7ae404b8092000402581d302523d64614810f1d363b9c8e58f572f9e18c47ae404b809201a41928147066e5d5c80440498002136405980eb1d361034abe84f7239615342308f57012e12343b181211a9a3cfca8f804900f6012c10481091ebe04947ae820708723d6cad78f60824b04247af80011d3630a4094965d112656cc1a78f611d1214bc1d485528213023cbe38f5c81d702cc26c810901d612a40e9816d024905f6767808f1d9905b6116957d0a9a10342c88a9d20210496abe84f70d5e10340008e8f18063c7c6008469011e3f3c78e858d0b4a5f242748883187d03ae08480b309b20004abe854d024a227407581471d1e472c78b4147881a081c0a34125aafa) (ReplayFast.packedGroup 6 0x1364026872b09d62a942f08b8d286e2a5c54f95470afa2aa20bcd38b0e96045e1c580aa81d718bc06fcaa515421d3c551404d92ee3e62022c05f1ae500c602685b5083a1294ad1858d0062030c0dd8033009a16d420e84a5094e1634a0480eb008a037ca1b945728064b52075c0450b96074a018c04503a603ac0ec81bd006103ae2c6804501be05e4113954901d5037e00681cc809b074c022d225009a02842f8827b0089033e57a8a2e809b4de412380d90be2033c02680a101be045c1ca825b20ee428c40581850c66079a06fc0d90be201340c8851b01bd045e0d7851b037d033e050816d20ee428c405825b04360a340fc8247072a072a020c0410017002c1038373097e002a034c0290436044498780688017028408b828f095216ac2e085f12992002c327951d045a087c28696171046101c104400baa3a3a2408b85f10b560a0414781ab022212a42e086fd0016193c2fa819e80172c4c43888750016475406741ab89521704327951d0332097428696172076208a08bc2810066350c0ff81ab2a3a045c0fd41ab850200cc6a181ff051e06ac37e85f501bd05e60bc81f8851f21f401c428180b60a0406c840d051e1a74404428f81b212a428080a0850321f402f4207830a227c203840d066a081a13ec6e3156909deaa391f5255d002e005966284cb5dc4aed4181801a0602131c12504cd071e19181c684c3128c0da817325d61072000c001197d097600087f084b300043f6425780022f6a122c00114e108f60008cfe846f000472b422d80023872113c0011c21087e0008e128433000472c4217800238fa104c0011c29081e0008cf0840b00047274201800233ba0ffc00119d507ee0008e2483f3000471641ef8002364a0f0c0011c3d07660008e1883a7000473941cd800207e20e5c0011c8d06fe0008e44835f000472541ab8002389a0d1c0011ca5067e0008e7c8333000467c4195800239520c8c0011c5106160008e6e82fb000467d417580023a0a0b6c00119e9059e0008bcc828f00045e7414580022f2a096c001179102ee00080ba80ef011c06d83891e0e01da092c00101b2036c05d800d0dea048600080bb021e1bbc06e8755063504263899572820f192431d8422820b18fc0f040d980020362080c015001e039a034c02100d103de000800d017503c60008e6c81bf000471940d7800239c2068c0011ce9025604a80a1800238e204acc2903a1017e02f8f57012300041d3408f8002017c1d38d2c80bf358400085f10176017c02382830be247148da827905e6074202fc0012f4e39da022c25b128d010600085f1017500e60008e6a8013010420e4001800203c404785c1001203dc01c864f1ff9000600094c901ed0006000803990fa03da000c03901e2023c0048001012a02b4801403981ee037c00480a1007214046b040398142037c01c866101ee035c010809101a100e607b80a101ae0024022803900420444aa787cd2216017c04883c30a2608848134091850605340a8809104823a22022c0d701ee037c050804505060402022c0f1011e00248158d730bee3e5c812863b0089040608085f7005603c40048105204e12b47de410581e2144c39586290eea3a22080c0f70142035c07880091aea35bc314855510661972050c0f1011e002480180f100123d5c3f080a1001234b410097f88143037c07b802b0402065400497f901423d0207bc0f1011e00240008095095e37da06bc0091d8e03c404780d71d9d03c608380f1020a040406f8009000202542bc90c701ee0424294851d0a623e44767900b20320544303948b1ad1042608080f1020a15e407c410781e2002400080950a6203c408080f721a23c7a07bc0f1020a040436b90ce81e303c4082810101be002400080951ac24f7cb2397c71eae09ec12c8f89200641dc0568805214606f41ca87d11016258c14997f9078a18948e08ffc81e3041408080df001203c42da858d19061c2c7ff8fa9250e1004aa240f1820e03c408281010012042412e851f235a04443e8913701ee3b1c0c28f8882130404082922500123d5a083c009200503c600481070212400c08080df02f2041404a80f08213002478b4107812a002400080ac820b0024000809520020adc2989014820300240008095095e37bc1308df681bf00240b180df074a035e0048095000214c2068c039265604441fd96b907850316a8e872280d30444068404b8b56189c41640458aaa20ca020d055016613f2004c009299201a402281bd00820024254804b0256035c04781010ca205f46b3910d1f5e00e401183cb085603147ae86592a7e23fc1fd900f25065c82080c00901ae00cc020804b095202542da858d2812107436c9457286e500c96b40d7809601a40048ecf1ad2035c08092251ebd040602281110d11035e0348045009635a4767810520160404004404b801201042548501001201a402091bd02e600ac02280d7020e3ec47c8804b2021041e02084a90b96473206bc1091ebd01a600494c900d2035c02281bd024234ac52e81068243035c0348009008200ac1634107808a01a42f881bd012a016c095827b04ca23ca034c069244a0022034c0d7008a06f400480691eba5324a8e8ecd1d120b24083910d0256183c47a410780120104254850080d3002403481071d120db4090410780d201042d580450012))) (q (ReplayFast.packedGroup 6 0x58437e802502324f5a0b5c11921c1057e25494c904d5046631f8d648197009c0b086fd0b52099c0b6808727ae1f0c321862d213235ac6b485bd050207b468e87af1ac501ee0268cdd1aca2ddc5b980491a3a0a0ca7287c5226e5e5c6b5807b2f4e35a203dc04d0aae4242031c00700c605b405d95930409018e00380bb006207bc02481f9014205b40e982050816514c3ee80d0800f032c02d84a9025202ec10280070442018a003c0bb080e2d940c3800700f5032e02d8283044602ec1028063880e2d94aa491a9045e514c499811d08fe1d8495289410b2a24ea024c15f00c601240f74063854a5d5c031807d0232032c921815f0309032e0af8205054a5d5c031807d0232032c0af8525080e110c31282b903a5032e94580638196057c05082a52eae057c031816c813b1ce432a8ef9217618842dd81031d15018e0af818502be490c10282a502d60b04bab80cb013a057c203952900c505ae160815f03a602740af85ab023218b48a681cb054a41f429293cd26d20274254956f0c8a0044a2b81028233032c0af80a081970a9429281190eda111420381a4813b0a9404e818302be032c0f78a7d0062066c48840cb8196057c06c809d02be046405040cb83060a94ba280cb02be05b2065c16b02be035c04e82a502be061431f9243215608142039529019505ae0c18497013a05ac93b418382be00e208cc6612f5902760af809d007103ce86881ee813b0a94a5c809d054a148424b80f309fa182cbd640f38a4202741528277080e5d5c24b841d0b760464a77821322c6057c07981ad0cd646c4305861320be060c1748eb083072f1c549818481e714840c180f3056e0ba487c409d84260a9429094b9080e002624b800901aa027414b42b7892e458c15b42c182be035a15bc8af08aa4bb2109c2a52b6a1a44109875d070a532a152c15f01b10a5e8d8866b05da1d120d6cc590cd9057e1528503035a149ca2681b72b7e057c39e838b2365057e0d698092b7e057c14b8278854b057c05d42978a4e057c54c80ba82bf4d9c00a93b702bd0a4e85984f50e490a4637b81e882b70dec1a2875c82a3054474c81551b5105460a8815b1b750a3e8508f2080d3086c010814f29ca1f143e087fb22164754034846103ee15349f6428d8b864edc32c82710b7a16ec3a385750c410a0620d93c903420054055814b07065cb212ec65f0c3102ce20d8617016614120ddc94d0b5a01f402685990b2214d40dd825d04f7019c48685a684bb163448a83d3228506ee2cc807d0b1a06ec5b989148377003c4a685072122122c02683df08c2337468e94491ac101f603e816d188a140c6b1407d82da4f240d08015015606ec3fa814b02d201f20ddcc4510ee136436a93c9001e06ec106825d16ee129413783df16e6076a12ec6d5008a068405593c900a20054622865f04ba34e4ab8827884df106c0d080ab0daa111c36c83cf095617a4a8685e6837716342da909101fe4e1425283df0bce06ec3be84aa84c34af4438425d8c4a197c6b58d69022a142c46b872b29ae34aa12dc65b2761091e6b28d6b1ad22d2c6a2420d809a337202cc5b50b1a16647c1954900b20832116c39d037a262c4a883c518c60a7c1ab82f724920c649d642278a1a535446f89d0843f1cbc0da8be3070e02acc048278840f0bc4027846683ff1cbc3768be283f7158c59c41b9837257c20f9c1b50e5e5ce403e80aa83db128c0da88ca83d3452487041e78cb6470208bc7450372045a0e6c9b9134a11044e74167829a460c19c4093891a5974049412da9aa426c3d74067a8264242031c0d1014205b437b8643003e2cca01ed243040900ee3a681bd014204b40b3816d003e45b40c287c10c7e490c111910b215620c4102806300ce0dbc203803d00760c1440c979b106e074c52683a0837f196415941af830614ac3328b5b176a4c841da849b035e09bc0f441af83061e2c0f690b129be50820cec0230e3901de02d812a809b03dc0198031244a0134196808d00ee43041178877035e50dca649679256a098430781bf0256073422485e70a6a16d40ce83f7015604dc18b97e115263d6c3708ecb1e364c746b241cd865a175c32d841d078a1c820dfc5dd0bc6132c36c841c835f00c486085db083a178422485e510ee489403b822f009a06bca048c3f09da0a94094923d072e24aa0d7c0312182176c20e8033011a178422484bd2cf2098409c8535033a02aa026c0332ada00c40d7909108b201dc0268f930cb6112491291230a2216d40df8779282650247c0881f045e5324152812b17be2d8498e8bf4837f5f3461f868b0cee50dca648472835f116403b804d1f2600c432d8449238214447c08033244a207c11791232182023479e819d015202ac0e180512fc215dc09c841d0bb62a4c7c6419d8062196c2888033011a48940ce9809014e589413c801505de0b94a64814b08361eda0cec0a308ce04d4105801a80ef00cc0189187238a172c2068076809b01340ce858d1f2106760ce84590066489440f822f0e9a023422490ff03e61a841b481ab871649220cec19d006101360188459244a207c117874d1e7a17c431b804d1f16001c28183c50d4206ac3b88b2703e506ae3a680310d42001c86085d70bc6178420e880908821ffc5a684f90155013601892251e7a18dc2f88459103e08bc3a691232182) (q (ReplayFast.packedGroup 6 0x5d1c10240df89b6036201ec03d014102de0208038814b15341934041808207bc00381d3159a0612043c0f1010b148c0684007801201040f781d3010a00240e98007091a02ec0c2884d010e02462038204810f035c87b80ba810b0bf4050400781ae01040f781d30012021400380f1030a0124a7d88430f7e4dd40fc40078346001c0ca408587c200240c2800701e101060e980410062035a041d3ed28ae1534007964f0b45017e02f8c150342059409197a880f755cc0bb87090ea60304961872680bf12ac9e481a12dfd009633a96f08013009466e8d6500121d5405b4009801234aa021c659010d002603d8d6702da099c43b804301220294012800919c6017c6a584270796037c2468027093d002602f8d690232017c077816d0086099c00482830cb209c46dc81290892020c04240ef82da099c2e18025029a037c5aa8b5319ca09c446d80ab009e03bc68e815902a6335c6688a4107560b340df9125020103bec0b816c81bf05b413382830252055c0ae8d1d01062e2c08d8d12814b017c0b6804304ce00240128ce116f62df46bb8d7b1ada196404182711a3a055c22480858a6a4dfc0df8215004e1554827808480bf00246b18d451aca010c02f848d181a22844218267085a16ac0b686270ac65de430082550e5602a401b904907f6111c3308d6a808705b4077827101be01ec052866302aa0a8c14e800910720954312810510ee059c0af8d6b158e1bcc870889310de010cbbc8d4882cf47d4aa38b42820b05b4077827101be01ec052815505460a8414e862500125afc082883904aa057c6b58d630e56296457885a1159d057e6c18d7700862b1c16a88a082ab05b4077827104b10416857954707ad03be05282630cb209640048d6301be35ac6b280ef02da4ebc6a240ef81de3474289872b001205b406f8263014a4ebc32c84eb171a0464054800f00f6158c06596bf22660f6468484c7029e28f2077cae502d9037ea818266814b099c0048d6302da11242e19503001221dc0438a890aee091a043c44910ee0a0c09485c32a0609c446d8db90156003c082400982da021c13188770011021e0b6804584e24672004c07b0012029402280b7004a037c66e8d690c52021a06fc4490a4635aa05bc07b1acd029603d80091ace1984022802519ba18946b580878092059c1484009aa06559c28e86590011020e13880ab296219640248f830ca60a3430f407d8c5e5ee203dc26702be099c03e80830a46012468e820d014a01140ab80871b02423c695821d00f5021e10680830092347403e8267014a01142918087153234aa043c1572455020e133807d0cb6055401280831a56057c0438d3f1a8218cc12481c0810f01f4388820d014a099c041815f008a009c69580b701be021c3de807d188a347432d922b1af636044e38a9d08c215341eb85e7080e16a4a9e8d4e816f0294133808302be01141178d2b00fa196c0be8199047a0874319848d085a2394b334083841a009c133807d0cb6055407782010e22090c05b8b2b0a9a08f43d18083042a1f14b7288052e6d03be32d815f0132023e2e18711048641141d996f72bf616e4118831d235501f608c816d04ce01f40b58d2b0b8603bc32f81b9009202940478167004e021c3e288050312090c0cd4189ae6e0aba0b5c07d00920294077808f02ce48aa03ec0a501de023c03e8d2b04ce037c915407d84ce0294847807d0a6903be0b5826681bf055c0778d1c814b099c0b581bb1a5600942778267014a14a438781bb1a56568c20d84d3029a48aa052c1bb1a56099c05281192b46175406f89772f4e48ac6bb814d0991037ebd38d82814b06ec695826702be037c052811902aa06ec0e0822f1a5601f468e8a53043a2e140c4862324550706117881f14a506ee0aa809904ce197c36f8447035b0f3cacc407d80fa099a0aac15504cd060e203844282ab05b419681831d5205520cdc75d0e5d05560c1865f2a92057c847807d1a3a046435381550a6a066c054825904aa41948c241a58e5618bc1cc8b2505362bb20cdc00f050604a45bb8187ab461d4c9af81db07bd055608c815f0306540c02294d10f86426432f954921ee0fec03e8d1d02aa009c0cd87af030e1bcc2f3854d04b21f1440287fb2dc5066e3de88411af635dc6a4904920ca00dc95b41878b5253443de953d2075060e08c807d1a3a0554695922b02d7057c6b440ef82be05340d093c90156602400a962502850296052844881bf037c6c186331b0d02960128cdd02be029428e80450092347469581571ad60e7406f844707f603bc4c440df8c6e19246c040a59ad6057c6b48d2b00fa34741ce815f0c6e13ac06f80a51ac5037e86283c506ae08bc37080de82c31b8c84a415fa51606ec0b64119804a3372065c72b03f500a63ae81b3070602aa012c0cb005221f486085c104820092082d53b146e42d41ef4029805234aa00ec01d097500966b08d67004a34e2014c029019701346b340298196432c6848029020a3592065c04d186d00960b68267004a34ac065825904e202ac43b8d450b5e06d40d08d632c2e3472065c02504ae057c66e81610dfa189c0f4402582be337406581610dfa1074245802508c212d443c912702d500960af8cdd0196099c20e848b004a342401a86fd07b20f7c81d854d07960704213907d1ac500962d7815f19ba) (ReplayFast.packedGroup 6 0x4004916d0f8a1f0c8939099007603448f7808915fd00ee06c80412f360fec01d400b81b2035c050958329aa03443e29127030a002c23089c701e200f419f8040807b0364206957d2a52153483681d28017000401a80d909ee515c01e80088003000401c805701b20154005950f0011002e0c281d900b2016c02a800b009204ac088802100b6037c06c80d1010a1ce422183fb080e081401f80610f661ee43df913726ea07bc01880330dce035c04e80a104aa088c31f829513ce0e3c9d940598016016c06f8055009203640ec811102a604ac04183fb088601a4a9f80588107016c005804903b20444095851901b2180c31d80d700d3016c005928b01bd01560ec80570016036402a80df0cb202840a980550012044402a800b01be163406c86550c4a020c80781750dee01a2041c0550016037c2c680d700aa036400580df0caa0344ac18381195e07bc23087ef286e46bc88280a480d332bc8df90e080ab015406c800b2afa174c83e405580aa036400585231ef901560ec80d70c4a015406c957d0a9a13dc230800b009203440fc86f7228a4bca02cc0d90a46012404280d70dee07d405040578246002a02ac14d02ba46f40f7402b82ba127a005c0f1000200e402a802b01b2015c0208899043201640f78031001608da02cc1910412036402084f708c255aa02bc0d900aa0004326802b0409015601582050056015402c806901b2101cbcd968f091a00040ec8057030a028406880830c1207ba041c6490446008406c840702ba4fac040846124161f1489b87a701061d9c8d1406981b2002410295110ec5016606c8041034e081202ac001007100ae02a802b08c2109c1e5800100720764246806901a2142c02c81f927d64de40f7406981b2195423080591f0207e202cc001007212340ec81530a1a55ac0f7803101ae12dc258405781b2141c28593f701a10156015846107960364000803903a60764020848d081a015406b803103de057413084b12bb6142c0fc843901a1015606c800b03de598c1a1402b81b2000427b80b703b20364000802b00aa07bc0189437219e3e0c2a6814d030a034401c84ff01ad0156000802b01b213dc0048021084e0f2c01c848d02ba016424f80d68057036427b8009004200fc000803903f204ac246850d022206140ac80d909ee002403086030f661efc8d7937503de00c406b85510c7e43040e5824101410006000820501b201542958185005655f4004806902b200fc0ec809501a650dc0f7405583b2000410280d9030a00acabe80010012015405e80ad07f6015c0f740d3a48207e205ec0d92afa01a401994372806433c0a384c080ab03cc06c806929de00f2015c0d900aa14ac05e84f7001200ac000803303de076410281f902b24d12015c0d900aa02f427b852b00560f641fd80090002076410280d703f2008401f81110e3902f60348095828a051c51b4055800201a406c80550cb2111420683d3001202540959175007a07ba04ac0d900d2111420680550cb2002400081d9040a0284921822303de43440fc822f2639015e9a281f880ab112406c402b80020364034802b0b3216342da80568003036420380690b220364203802b00d2000404a800f00aa0f6c90891e70ada0fc204acb6507e60fd41b8856d0afd000606c8069109e00ac20396a10ec20f5c1ec83eb001e0fcc1fa88a3090a15b417692bf2492025405e8c6303f20024000811901a605d205ec0d92d1e01a2056c44501b1025627180d880d301a443e81ee80d303640158095113202b409580ef001200040e98069023202f456680d68233064c004406981de036401580951132002408c80bd03c201a410b411981b200ac0e9809501de22640048001015a04ac08c840709ce067c0ba84eb0a9d046606c8407088a111c294866481df02b40fc4095815a07e404a800903a6061410292d303b10256102802b01b213dca8f957d015a528c0fc81d903a6061443e81ef029e158c06c957d0a9a13dc2358465081a05140a3972901ae4d7c96a809503960b5c1648ab70bfe1784263844a812b036412e851b012902b60e98119015a081405080d90a56101c22186250ec60ae400440ad81de074c0c2811903b212a40de80ad0ac60f8406c80a10c661a7c004957d29460364295957d0a9a15640aa825b0bbe178485f80d115ce2b5c3b28ae882ab12a40de80ad01b2035c0d785ab2252072a077c18503a604640de84a901b2103405680ef0011046608c8fc501b1046606c852b02aa198408c954727050566200818482330364015811902aa198406886250a5613ac26882a90d7600240e990d103de007c37980d70b56453a0aad3b101b1046606c852b211d025604a80d8805704641b0802b023203640aa840d0012007c06c851d092e458cab38625023a3ac43798b3301ad0556a2f80d882330364ba280de805703640f7802b2f12037a015c0d903de00c4015849701b210742dd851d03de00c48b180330cfa57842bf8407023222ba091c04903f100ae01591bd0233062cab3851d092e446c37441058aaa5f54093410193fa160c50040eba4921d4205ec0bd03a600241029747030902f632f828301be074c00484070252060c5b284e70c2214542ae855b2b1242bc8d480bd112a493c0c280d1044203aa06fc0df016d03be34f80a081bf00240e9818501be)))) (q (q (ReplayFast.packedGroup 6 0x7600095a3004a1b34baa8029003a0b5c284831515261aec14789ed2071006600081a10016112429a84c7003200549b780290002036c2e1800b034206c42248535098e006400a936f023e028c01b95a3088e0f4404683cf146613141fd88772a8e01843a48011001216fc33f82f707561d44159828f042a00b400f923f00c90066000800b0342112429a95a3088e0f440088019027a152400d4019800206c403080110b86002c0d084490a6a568c02280a9098e111c1e883cf1466131443b85772a8e1d2400c808d006203ac14d86ba8063000406d80091f26054414780308033551c1d5875106ca1cdc54990128023000432f908f21ee002c02c81a1002201a429a81ad0dbd0046000801100b2068400c8efb00af21dc0004011800216b432f800b00b2068400884eb0b86423c29a95a30ae6006402b82830252036c0b8812b00120f84961875303b6061c23d800f0152095414c8063051e3cdc9018f3a80c713ac0318f3502fe590a031c42900c63cac2b1862f296d018e5a58f1a80af020c60940198002423c00580590342004429a8171031e141c2d680db10ee015c5de801880af000402c800b10ee4b0c84781a1002214d432f82830252036c0b8812b0b8616b4ad1857310fa13ac0048cbb005a015c0398dd91b8e375c6ee8187034a5e1a02bcdf300fa37da00cc009158a00243de87c3108246ec0e4811102fe025ca7d8eac802715ec2c78a0680230004a8180590342018487b865f0b5a170c141812910ee15dc00883cf002600641f6846900ae04e420e92711922000435e82e30b5a15dc06d832880af0004030865f00b20684a818011050604a42d685c310ee15dc87b83cf002600641e8804d211e170406d809f0bce1e0c02b8a9327b241d407340578132000406d80090506015c6f94019809a0634959841b0db1004e000950300b206c4005865f0b5a01842e18019017203048e4868108e604cc44882f70d9605e41ba4011800201640058877258616b42e18577009a0a0c09495030052068432f80db08be004c0088015017204d409f83df015217f4935841d249e076c2ed907104e61af41158a131891004e00080590016018443b92c308be16b42e18577009a0a0c0949503034243dc847865f01b6018c8b083df031a003c00992b30152472420d84a7270a179c0bc829905361e0c5498c9106e9018e22f804d07a65f9c0ed855d05c61af45c9823105a203ec076818d1426324202cc0010016018487b908f0cbe16b42e180db00120a0c45880a7015615dc00a800f002e4b8c03180290286052c094806d188a2a541f68059079e01ba02cc00102961274245841b0286053428380db001217a42f3854b05321bcc3c196a71526301402c8bb080df0fb41ef92d705c60b4407d80ec80db0004253849d08365ff429a81df04de0f7c96b88c101d601ba031c06d00c6197c5dc82112b31018e000865f00d2090c84780630bd616e4140853480c7000432f80a700d2423c06d8243002a170c04282b527b2018a036c0010cbe029c12180150b86036c171806d04620ad4042c3471101020e1228c0718222d2c605406fa01a31946638ccf013632c2036c00105c6197c0538243002a170c06d95f504625c9a034c0010b5a036c0474063adb614d2030c00104da06cc0554059803e482a015d00f00023ffc14181291e36068401588d1202100ae000800b01b60024b3c97b11be632447d69007003e046c1e58429091a00ac765405780c2101c7ad805700b1018637780ba80b3000480885ad201d015e000801f07f63d6c7d683cb007e015c78d8049200e5b5436a8ffe80af007c3968ecb0016401cb6a82bb1ffd01569159010808b00042e190e30b7e19fc34690a8807723fc47b828b11dd00e60f980008063000406d9292800f001c000803b04ea00e4972800903da128c0da8049083a464430680b302065d340a5803102b61d74869834d025606dc8d886790d9a1d44020c28f11e100ee8ce80008073000401c872f113605dc014403980020124251806f036a02ac13a8125036e1cbc458889b2362000c2078687129e0d348eb403186a24912005c0010016011405d400b800206d405582710016013c00784a322ca005414381b9041e07ccba6814d0296014c01b80db0012012420e811f2fca1d7430b874502de0d441a28349236243e4095867907b20f7c36689ab07f60c843a88215051e00b400f92ad00c900b66ef8e0d2406383a005d1970001001eb0e8001830a00b400380090002002c0188a4703dd00b60c280d90016197c2c6800103a6146c0504001830a000406c80910016418406c4007aa1e0362000c1d3007600e406c82050be2002c2e08001000e018c01683ee8077000406c978d0409002e005803905760002005c00b007607ba01ec105001100eea6480008017036400580d7030a00ec01e81d300820814206805500925ac4078809301a101560fc815703c50106000806d01b100f6a8880d88077061406b800b01b20024020803b2d1e081201dc0d90cb2007c01f803b03f24dd43e287bd0f82449c88585af0e82118ca9e86f101a21bcc04380f1044a072a01dc3cb01b201247c180f101a21234213869680170364005800103f2035c050804901e2123401d9715081a13dcabe820508c215341e5842714be4c1c068979b03a500ee02480f10142) (q (ReplayFast.packedGroup 6 0xc600880bb007a00440858001093a10742dd80db007a004415d812b050604a432b82711b721c64015845d001a00c4283800b0012124c0218045091201ec3a9825108b2121c7e794110e1a1f0c4f891bb039e0e3c19e82ad291227a2022c001118a063c0848459090e0724875941080870004008845d01b900c60008283002204a4020865704e236e4015800d0062127401e800b01b6002415d87191d6210740959607099e1bcc3868fcf029a1d4c0608489118a04dc021849301ba0004008845901b60024a0887c3237648c412889eb038e27a2021c4330bea0bd2020c011017500f60008011006f068446880ba80634f7407c402dac7a0002015c00105c20bb40d88bd8804b00045208bd8803b041417a4005800259e400880f701b6002411a90cf299254740cb81a9003a053422c8005004a1be41cd40258002189c2d580b1228e0a9a00ec1e5000100163078459087e10ec209845b000a4a5a00ac1b5015609c40ff40118002005c00885c301b60a0c00a95030cc204a400e8c9911223e040128df5299254740958ecd221a3a2401482c90c1e433c4fa89f301ea0ccc4fb402580020054a818011003a400406d80090cc200947c08f1d26ea1ef401590152962291c7d7402b80022104a7d88771f5d0096008900f003b000400a95030016036c004802d007e00ac2008025003a3ff42138031198637ba018c00101b60024a64917103390076000802b005a036c004828300620074a8e86f91d1100c6000802b004a036c004802d080200fc9ba81490f81007600083cb0016036c004801d1be100ae000802d07960054a81800b0022036c004802b200e3ffc213848d0b5e2074b0b87bd01324dd401b402d805a000443b8fac805b00f40168030807b000401280152a06036c00494b11f52049c2fa87fb0dfa1f1404c93750fb500c600088771f6100b6313800101b600f2012c001002a19847c09503002200ac01288771df50096000800b01b600241e58f171e320076213848d0b5e1ff40934019803a00644f2859313f9007650289e70b0227fa00cc57b0b0e278a00ac0010016005413880ab0342000432c804300610056000801101b6002400a8625023a006400e81bd03425ec401580ab04aa009480b90191f6616ac20095bc804b000400881bd00565ec4b3c800b01b60024016811b004a3ff48048df104763b22012c025202a13ec7d74025804a0f2c213830905fe400a012cfa91ba608ec756401d8002006400a800b002e0044141801d00a622c49d782a3053a009424283f927765dcc33b841d045204e40a083670eb63a2200ec0010016006400880db001200748069013202e40648028fb3091a54e200ec0010b8615dc00580190a6a007478c900b200e3eacbf18a72803b002c00c853500c21d2400e8f1b20225f8cb994037aa3a37ca00ec0010b8615dc00580190a6a01843a48011003a3c7480a8faf2fc6032a00ec00100161a9c00a85c30aee006429a862500c21d2400880db001200dc7d88fa90e5616ac28586f71682031400e40378002005c2e18015023a018406d80090022002c01682f7003214d43a483092006142c37b89b70e4647d41d584d0805b324464c8c4f19120c246504025800257b408e86790d0e1a2c2df862a80330004008800b002a1894ad185a90b8615cc00c80db001221dc012900f201240545c48fae804b0004005801510ee1a9c00886250daa21f4ad185a90b8615cc00c80610e92036c0048025003a3c647d590070802158c969899d1d9211041e440258002036c00490111bee3ec478f801f233e044c767834b013100760008877003a37cc1848dd2803b0004395887726663c6c7d68513135a27241f181cc8033000406d8009201a404c80b901910ee1a9c7d98563105a54e427089a8802f000402781b1014d00561418129000200640538015001e112400e80170e4e131c1ef40178002007400c80ab014e112400b800f002a170c458857700c2002c3a480110a6a0f7caa3802d0836129c2a58ab5004a050c255816903be077404586810d6644b419082990a1100960008019014e112400e800f00c2002c2e188b10aee14d41ef8011002a02ac01684a7156a551c0de804f01b604ec2f683b12db615ac1b5829915260092016c14b023e5cb200ec001002200640538015003a42bc224806100161d2420e95a3094e14d4b3c802d028612ac0b481df24d60944287402d8002002c00c80a70892004400a801d2b4614d4b3c81bd1162036c20e90af0b8615dc0308009027617b41d896db021a00dc33f8677023608a49ec802c806f00040088019014e005400e800b0892568c29a8037023619cc2af40378002002c00c80a70892004400a801d2b4614d420e80610bda0ec4b6d810d027659e40de84a5215e013c00b800f0b8622c42bb80db001204bc03582e302c200b6075802d004a0c2c5094025802200aa00ec41b0a82563c0a54019800200640d0800b057600c200cc001003206840d8801101b604ac00e80372b460114ad18011008200943664045801e5d541ef4041800221f4ad1801100c202a4022829905360944190835d2ae500de0058030803b000406d81a10362002c2e182af01460074018c5350891007600080db0b8604ac030800b0e92004400495a3089215cc02280250d9a00741d583690002036c09580410011) (ReplayFast.packedGroup 6 0x1cabe800908c200dc0098035058617ec36086bd04662a4c01240138002000c016852f2afa04ac01b85b50b7614a432a8007001200542038aa70aea013c86c80271daa004c2f791010c7e094a013c0270009013e294852f025619540048043800609344848ed5152600643c1804322010056001852f2afa04ac2948009049a08bc00a85fd1daa2a0cbf083130f060daa01eca83000900de20e802d0caa1184294852f000e55f42239549002e129c01b80b90082011401e801c808b000c13d4041800608ba00ec0030012093400e8221125100f600080030d8a2a9ca0483d105860bdc23880c30e9a170401e804129be4334071824d00861c94196832f12b20c044a440438006170412689568083000c2e080e7059a0a4c12789ec807b000c2e0810d01ce0b34149824f12ad00de0008003002e2a9c22b940902565e4c23997cd0aea19ec35986a50efe1874a4692b88027004c5028a090afa27fa009c013020100be65d8db0805b0004003802d08820f6c1eb800f0152183420e84b9005d00b60008003000e55f401693ed07be003c1178aa7236a492401b803d0b76568a01ed7cd0aea5c148fa8038806f0004017d3c90a6900b60008007005a1a142de841d0b9a1bac5eb88770ae900b601880072afa00dc29a800304fa551c0178a37057a0afc16d82e5078e4924016402f80060b8c11990ef005d00de0008037000e14ac9db95492f26492414097cc806f001c51980370a6900e65498004806f000c000805f2816491a018c0030002001c84885b50972502c36c805f0a6900be36086bf15261d44663402d80062ad412683650a1100ae7d98f61248637e2013c919123a15f448b4025976232a460580251971008670690311e6e0094813401d9e66408c70489c7205900565068a1f00ba275a008c0030499002e0008003237200bc0238ffb05e641ca002c001000a002c6f992b5001637cc9cb80048017002c0028c91191a0044198900e8023000c7ad800b004e1ae4002400b8002000c7ad807f19220c6c765801100163c6c12681d1045e1b84095809713b900460058f1b029e000c0028f5b129a0152005c0010daa0016001800b1be6009c7ad80051e363ffc00a900f29aa1ef43e28011200e271c230831b0b5e587ca9e854d27da3eb200ac0030002004400280150a6a401c78d8fff001637cc0ab8f5b19220c6ca6a812d0f8a1bcc3fd802724564044033854d03ee074437040158006001478d8fff1eb6002c6f98015202200743ee9012803b005480880051e363ffc0089007001637cc18d8227201e196c2244015802a112418d40158002000c0028f1b1ffe0044803850d063632446468f5b0caa2a9c11690128023004480780152516404200ac003000a3c6c7ad831b0022403c0f390131ffe002c3ee8df28023000c00080051e363ffc0058df31eb60c6cac190130a460cfc10f400b8072000c000804d201e0c6c0028f1b1ffe32447ad900729920744867809702e622b47c6400580020014b3c8df2800b000c0008fff0092401c246831b19223d6c0028f8d03a221dc0048fad07960044807800b22da40443e287c31f06449c84c90131f0a2bfc8f7815d08c215348b08eca8023000418d8c91009232346229013002240448488815276e5ea42c6888f075a0da2008c00300020c6c622901310ee3eb4024900712ea3d6a005c0031eb600147c68049200e123418d9663085a15a43de86f722da45bc80980091d9614bc380400580060004648800500be3b2a002c0031eb60124803831b18ba1f143e19127213204548098c45201e5bf47c19010800700040088037002a00b400e82bb0002002c00880db0012010c00080050022036c004800305a60f72001c001000a004406d800900420444001820308a60aac01f84010e39000e000801101b600c4001401d800200440c04015802203dc015800b0e46004422c8015003a10d420f86fb25450056000800b0022141c00a80be803b0044005853b0022002c015845908225efa002c001002200ac22c800b01b6002407b967910fa53248678ea50c1e1c8c29b80bf007a104400e83e7022200144fd81d711a100f621a841f084a1bec3bb402b8002010401588db02e60904a56402b8056004406e402b80020104c0b80410056011415d803c808b0004008800d0016036c0048043803a10ca01ec001005600b40208011001a036c004801f00160a0c0948003007a0f041e684250c762ccc38c94f4807b0034018c0092262467c3e284370ff6049a001c00101b6002400882c5087e00fc001924080570004016804104e2004400680db0012007c0058031007a123c04087c32132010c022802b009e00fcbae8413087610fc00786f725e614649208b2908c24fba027c01f233e0ff43a084248057007c04087c3213200ac8cf8413060e3e1421d402b80561092022c77b086d010e16c8269233e0f3201ec39305ea0df41dc823b086500c6000802d0022002c06d94850a6e02fc00188bc805b0004a58804080570f341ff8f8507f900761c982f50c760072012c01f04c9002e000800b002200c405d800d007a036c004842101ba042c0b1868f26e9002e0008283002204a401880bb0cae09c46dc802b001a00f4005853301b6236ca5888d1154e4dfc158802d0366009412093b3063a103c39a879b077e45cc18d85750b09))) (q (ReplayFast.packedGroup 6 0x374c00580410002000c00b800b001200546e0863f009237c420386a7127e24dc220893909ba012c4a28df71f0600b200bc0030036005a00ec0030037433c860804d2c25005e0058009002a36c2005c40d0015005600280152486000c00a83e1003e3b9c00b96c71ebd005e0018049001e15347c180ff1ec23d7431d8078802b001400a801704460066963800e802f000c0008f5f047e508c79f40158006000400a88771e7d0056000800300b6003c2a682230c662abc43b8faf045e0eec2f089288027000c6e0400f800a00040018015001e14bc00e801b2afa08bc0098877002e0064a64800100060054007852f003a55f4117801310ee005c54994f30036006401a916129be5bac16e802105be1e0c3c68969000604dc0b782491591008605c80e68033000c004812b0bde0062007c0010006007400d957d045e004c43b801700120014549954721625e441ef8019001e4f242f7401d8002000cabe822f002621dc00b8015088220241ed83d7006a0074aa3888700090076004852f0039006e00080032afa08bc0098877002e0054002801b08820f5c44387892a8d006e0008003000a55f4004821b045e004c43b8017002a2a4c00d91b5015209e416f96eb0da64584297812b003205fc31983ba80370004001801310ee005c5498015001e01441ef96eb05120b7413c81c2802f0004b45857700a202a200ac0010006004cabe8009088a11242038b8d002a08cc00b801b043602d4002401b800630646168c35295230c200bc003088a55f400a86bf002611242038021185100560098449002a55f422284070cb6006c00b80218002000c32d8b8d001208bc10d800512722514c0894f32a8e42c486286d30d9a47d4496893511de24c417c86931286033417d833d0605005e00b80048037000427580d5022d005e2248015088a000c2e0957d001208e4ba3823e802b000400184452afa08bc00984490cca101c5c68009002a003c01991b5014e093400b878b0f02006ca7995b880371d740104017800a08845278a550afa294200ac003002655f411784490cca0f7c00b824b2182006c16e875d002a0086001824b001253cc3c58781018e2b2200dd6eb0029005e000800300260f7cabe822f002e029c054846704160b7c00d96eb026a023401440178002000c0098445080e1124332957d0012014400b82dd075e09e40558021004e20ac12695b90d660a1434c81af004a23c2010c00100060144009957d002e0b7413c80ab089219941d790cb059a093401087812b710086001824d045e005200bc003002e08bc2248665023a5bac17b8021004e432c014c24d00290086000829f0041009e0018b5b0d561a62010d6230f2a0e3405540178002000c1034013800655f41178012802b254c49489590b2e0012009c001000e005400988771f0655f400086a7276e49240048017000a088449c8941128a24dc3ac84dd2019005e00090b1218a06840f540158002005400980072afa446c43b8017004e00b42cc916108e208a42309791001200a401093ad2fc61c7a010c0031ec2088c010402980060014015800100061674014866e805b000432981ab015500a614f94bc804f0004abe8009002a21dc00ec0250256000c00481930009005e0008003002621dc2cc80152afa0024519812b002e093400e4025805e000c2f780052486009200ec8f1000617bc002802512a2242492181c51b61005e00180011466004c2cc911b0892005424e95a302ee00a4305860d078a093c054800f07be2e6c2658ca3158e13ca00ac03325ea000c00090cf0026446c860937929b20534a1b8461000e291422495470ade0134864859d201a405c7d990051e420f2c21384188027000c009804d130e0004001957d0026013440490c1148a50dc8678aa70496000c26384410012432c1aa835f06b604acbc9822f0aea005400b801d007644043818004803b000c2f7801913c6171c4f340178006002410d825e802b000c4a1821b0bde280c0f889f68027001c00a8a33005a14d40228007002a28cc0168535006a0f6c2208013002e1e1c0b7800322c2001c2308a332afa033c12789570039005e0018007002a28cc0168535006a458400980e52afa00c400b86bd0f0617ec20e813b049a009c5644017802a45842388a330026005c371816f0e49005e00080032afa005401a83db08822a9c0188007146600b429a801322c2039407090710f261cec00b948d05ed00c60138128805b00040018015006a0f6c220801322c203942388a33000e05ec0ef93b71f061d749249791006208a41278508802b00040018013000e55f400a81df276e3e0c0ea9249014e003c1ed83df0882551c018827d0ea23d84013c0c70011005600180132afa005426384bd07ae42441268441045e009a012c3911df50056001957d045e004c0c686e5000e14d432a957d002a00941a68027800a04ac004802704422772013c003001217bc880863f01910096001818d2fc253cc29a878307c9005600080070a6a195400a9793004a0f6c2038aa70aea00e2012c3d100790056000801307be003c05480a7027210743a1800480270004001957d001200b429786550a52004c9f6916107be04ac007822f154e02a40538045049a010c48486c10c2a15d42fe8ed5083a1a3487883af02821a8c1b34013800600b429486550a5e) (q (ReplayFast.packedGroup 4 0x8600082628033000407b401580020372004c0210011003e855800e8027002c23c400f8002009a001c625005e10ec31280030059002ea6480308003007400080190025000600580090082086c0078935000200740128928801f007400580090436010400c800f079e24cc02b8df30802374a000c4610016002410d804112520cb400580090436010400a81bd0046000409581fd0262030c49882f9063e0c441ce8941059624b2011c01500160024020821b11de237400e8019001e153465d8057004600d40748dd3015e00fc3d24019800a006400582210011000e00181068063000c090402f800601d2016c00300e1000607e80008057494c00040298daa0002013c003021d009600182488043011c000401f814e000200dc1a10001005e0298000802b005c9bc8001002e01240058009002a003c2a6801b088e138c312801f0042508c6e98df11bea28446f740218006007c00b801b088a14bc3328446803f000400d800f088e18940058009002a153443b8591004200146e989791bed006e001800b001200546e08005001e002c00480150042005c024840707f6153400d8c4501fe37e43248dd3003e37da00dc00b0012005400d8df48043000c236401b8006002c0048015003600141118dc0803f4e4ca7d401b880e002c0048015000a) (ReplayFast.packedGroup 2 0x10176001c0088003037a0004005826300ee004c299886511f5000e0008003003a0052001c0190006002400d801e8007000c0028a4704fd000e00b8019017601240068003000a003c12a802a803300040854011800200a4010800b00ee008c478801d00320042011c0130215)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39748 : (runProg 6 (evenMask 217) (s39748,get4 s39748 0) p39748).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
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
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [58] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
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
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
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
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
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
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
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
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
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
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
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
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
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
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h18 h21 h22 h38 h44 h72 h77 h82 h85 h98 h102 h103 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s39748 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3519,(R (R Z7820 u44 44) u108 108),(R u1 Z3 1)⟩,⟨(R u27 Z954 27),Z5044,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1828,(R (R Z6322 u44 44) u108 108),Z1828,Z1828⟩,⟨Z2827,(R Z7027 u116 116),Z2827,Z2827⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3754,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1200 u85 85),Z5372,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2214,Z6628,Z2214,Z2214⟩,⟨(R u121 Z2937 121),(R Z7168 u116 116),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4748 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1398 27),Z5576,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2432 u103 103),Z6749,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3181,(R Z7457 u116 116),Z3181,Z3181⟩⟩,⟨⟨Z712,(R (R Z4842 u8 8) u72 72),Z712,Z712⟩,⟨(R u91 Z1586 91),(R Z6014 u116 116),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2651,(R Z6879 u116 116),Z2651,Z2651⟩,⟨Z3301,Z7702,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3578,Z7836,(R u1 Z37 1)⟩,⟨(R u18 Z1005 18),(R Z5095 u22 22),(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨(R u37 Z1960 37),Z6464,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2857 u103 103),Z7050,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R Z326 u5 5),Z3820,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1234,Z5412,Z1234,Z1234⟩,⟨(R u101 Z2316 101),(R (R Z6648 u44 44) u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2973 121),Z7236,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z602,(R (R Z4774 u8 8) u72 72),Z602,Z602⟩,⟨Z1446,Z5747,Z1446,Z1446⟩,⟨Z2465,Z6788,Z2465,Z2465⟩,⟨Z3207,(R (R Z7473 u44 44) u108 108),Z3207,Z3207⟩⟩,⟨⟨(R u77 Z752 77),(R (R Z4865 u8 8) u72 72),(R u77 Z752 77),(R u77 Z752 77)⟩,⟨Z1629,(R (R Z6074 u44 44) u108 108),Z1629,Z1629⟩,⟨Z2667,Z6909,Z2667,Z2667⟩,⟨Z3321,(R Z7772 u116 116),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3642,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1135,(R Z5211 u22 22),Z1135,Z1135⟩,⟨Z2054,(R (R Z6508 u44 44) u108 108),Z2054,Z2054⟩,⟨Z2873,Z7115,Z2873,Z2873⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z3863,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5443 u22 22),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2362,(R Z6690 u116 116),Z2362,Z2362⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7269,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u77 Z660 77),(R (R Z4796 u8 8) u72 72),(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R Z1524 u22 22),Z5852,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u121 Z2519 121),Z6837,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3257,Z7654,Z3257,Z3257⟩⟩,⟨⟨Z784,(R (R Z4892 u8 8) u72 72),Z784,Z784⟩,⟨Z1654,Z6134,Z1654,Z1654⟩,⟨Z2753,(R (R Z6975 u44 44) u108 108),Z2753,Z2753⟩,⟨Z3375,Z7788,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3694,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u21 Z1162 21),Z5334,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2117,Z6596,Z2117,Z2117⟩,⟨Z2905,Z7147,Z2905,Z2905⟩⟩,⟨⟨Z498,Z4107,Z498,Z498⟩,⟨(R u91 Z1381 91),(R Z5496 u22 22),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2394,Z6726,Z2394,Z2394⟩,⟨(R u121 Z3132 121),Z7290,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z691,(R (R Z4814 u8 8) u72 72),Z691,Z691⟩,⟨Z1547,Z5986,Z1547,Z1547⟩,⟨Z2594,(R (R Z6863 u44 44) u108 108),Z2594,Z2594⟩,⟨Z3274,(R (R Z7672 u44 44) u108 108),Z3274,Z3274⟩⟩,⟨⟨Z822,Z4945,Z822,Z822⟩,⟨Z1765,Z6198,Z1765,Z1765⟩,⟨Z2792,(R (R Z7009 u44 44) u108 108),Z2792,Z2792⟩,⟨Z3432,(R Z7804 u116 116),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3539,(R (R Z7824 u44 44) u108 108),(R u1 Z11 1)⟩,⟨(R u91 Z971 91),Z5051,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u98 Z1848 98),(R Z6334 u116 116),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2833,(R Z7031 u116 116),Z2833,Z2833⟩⟩,⟨⟨Z290,Z3780,Z290,Z290⟩,⟨Z1210,Z5379,Z1210,Z1210⟩,⟨(R Z2221 u108 108),(R (R Z6636 u44 44) u108 108),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2941 121),Z7191,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z558 91),(R (R (R Z4753 u8 8) u22 22) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1402 27),Z5612,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2437,(R (R Z6757 u44 44) u108 108),Z2437,Z2437⟩,⟨Z3194,(R (R Z7461 u44 44) u108 108),Z3194,Z3194⟩⟩,⟨⟨Z716,(R (R Z4849 u8 8) u72 72),Z716,Z716⟩,⟨(R u91 Z1596 91),Z6022,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2655,Z6884,Z2655,Z2655⟩,⟨Z3307,(R (R Z7712 u44 44) u108 108),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3595,Z7840,(R u18 (R u1 Z43 1) 18)⟩,⟨Z1032,Z5119,Z1032,Z1032⟩,⟨(R u37 Z1970 37),(R (R Z6468 u44 44) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2861,Z7073,Z2861,Z2861⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z3825,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨Z1242,Z5416,Z1242,Z1242⟩,⟨Z2329,(R Z6660 u116 116),Z2329,Z2329⟩,⟨(R u121 Z2977 121),(R Z7244 u116 116),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z612,(R (R (R Z4784 u8 8) u22 22) u72 72),Z612,Z612⟩,⟨(R u77 Z1483 77),Z5751,(R u77 Z1483 77),(R u77 Z1483 77)⟩,⟨Z2475,Z6821,Z2475,Z2475⟩,⟨Z3211,Z7478,Z3211,Z3211⟩⟩,⟨⟨Z757,(R (R Z4878 u8 8) u72 72),Z757,Z757⟩,⟨Z1642,Z6082,Z1642,Z1642⟩,⟨Z2700,Z6916,Z2700,Z2700⟩,⟨Z3327,(R (R Z7776 u44 44) u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3651,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1142 u82 82) u85 85),(R Z5316 u22 22),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),(R Z6520 u116 116),(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,⟨Z2877,Z7122,Z2877,Z2877⟩⟩,⟨⟨Z465,Z3875,Z465,Z465⟩,⟨(R u18 Z1324 18),(R Z5462 u22 22),(R u18 Z1324 18),(R u18 Z1324 18)⟩,⟨Z2371,Z6702,Z2371,Z2371⟩,⟨(R Z3075 u44 44),(R (R Z7273 u44 44) u108 108),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u77 (R Z669 u69 69) 77),(R (R (R Z4800 u8 8) u22 22) u72 72),(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨Z1532,Z5863,Z1532,Z1532⟩,⟨(R u121 Z2532 121),Z6851,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3262,Z7658,Z3262,Z3262⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4897 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1658,(R (R Z6141 u44 44) u108 108),Z1658,Z1658⟩,⟨(R Z2774 u38 38),(R (R Z6985 u44 44) u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3382,(R Z7792 u116 116),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3719,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1180,Z5339,Z1180,Z1180⟩,⟨(R u98 Z2152 98),(R (R Z6602 u44 44) u108 108),(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨Z2909,Z7151,Z2909,Z2909⟩⟩,⟨⟨Z507,Z4463,Z507,Z507⟩,⟨(R u91 Z1385 91),(R Z5501 u22 22),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2406,Z6731,Z2406,Z2406⟩,⟨(R u121 Z3142 121),Z7428,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u77 Z700 77),(R (R Z4821 u8 8) u72 72),(R u77 Z700 77),(R u77 Z700 77)⟩,⟨Z1551,Z5997,Z1551,Z1551⟩,⟨Z2616,(R (R Z6867 u44 44) u108 108),Z2616,Z2616⟩,⟨Z3279,Z7676,Z3279,Z3279⟩⟩,⟨⟨(R Z827 u72 72),(R Z4953 u22 22),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1787,Z6214,Z1787,Z1787⟩,⟨(R Z2802 u102 102),Z7013,(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3463,(R Z7808 u116 116),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3550,(R (R (R Z7828 u44 44) u108 108) u116 116),(R u65 Z21 65)⟩,⟨(R u91 Z980 91),Z5082,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1879 37),Z6344,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2841,Z7038,Z2841,Z2841⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3799,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R (R Z1224 u8 8) u22 22),Z5403,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u37 Z2287 37),(R (R (R Z6640 u44 44) u108 108) u116 116),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2945 121),Z7196,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z576,(R (R Z4757 u8 8) u72 72),Z576,Z576⟩,⟨(R u91 Z1423 91),Z5691,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2444,Z6761,Z2444,Z2444⟩,⟨Z3199,Z7465,Z3199,Z3199⟩⟩,⟨⟨Z729,(R (R Z4855 u8 8) u72 72),Z729,Z729⟩,⟨Z1609,Z6034,Z1609,Z1609⟩,⟨Z2659,Z6893,Z2659,Z2659⟩,⟨Z3311,(R (R Z7716 u44 44) u108 108),Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3602,(R Z7845 u116 116),(R u65 Z66 65)⟩,⟨(R (R Z1039 u82 82) u116 116),Z5143,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R u37 Z1974 37),Z6484,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2865,Z7077,Z2865,Z2865⟩⟩,⟨⟨(R u1 Z408 1),Z3837,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1251 u72 72),(R Z5428 u22 22),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2351 u38 38),Z6672,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2981 121),Z7260,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4788 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1503,Z5779,Z1503,Z1503⟩,⟨(R Z2482 u108 108),(R Z6825 u116 116),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3233,Z7482,Z3233,Z3233⟩⟩,⟨⟨(R u77 Z761 77),(R (R Z4884 u8 8) u72 72),(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z1646,(R Z6088 u116 116),Z1646,Z1646⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z6939 u44 44) u108 108),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3351,(R (R Z7780 u44 44) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3665,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1146 u82 82) u85 85),(R Z5322 u22 22),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u57 Z2080 57),Z6578,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨Z2888,Z7139,Z2888,Z2888⟩⟩,⟨⟨Z481,Z3881,Z481,Z481⟩,⟨(R Z1355 u82 82),(R Z5477 u22 22),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2378,Z6714,Z2378,Z2378⟩,⟨(R (R Z3102 u108 108) u116 116),(R (R Z7277 u44 44) u108 108),(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z683,(R (R (R Z4806 u8 8) u22 22) u72 72),Z683,Z683⟩,⟨Z1536,Z5871,Z1536,Z1536⟩,⟨(R u18 Z2548 18),Z6855,(R u18 Z2548 18),(R u18 Z2548 18)⟩,⟨Z3266,(R Z7663 u116 116),Z3266,Z3266⟩⟩,⟨⟨Z804,(R (R Z4901 u8 8) u72 72),Z804,Z804⟩,⟨(R u98 Z1753 98),Z6146,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R (R Z2779 u22 22) u38 38),Z7001,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3388,Z7796,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z187,Z3742,Z187,Z187⟩,⟨Z1184,Z5350,Z1184,Z1184⟩,⟨(R u98 Z2163 98),Z6608,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u57 Z2929 57),(R (R Z7155 u44 44) u108 108),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z511,(R (R (R Z4736 u8 8) u22 22) u72 72),Z511,Z511⟩,⟨(R u91 Z1390 91),(R Z5507 u22 22),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2414,Z6739,Z2414,Z2414⟩,⟨(R u121 Z3150 121),Z7435,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u77 Z704 77),(R (R Z4825 u8 8) u72 72),(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R u27 Z1560 27),(R (R Z6001 u44 44) u108 108),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2641 u116 116),Z6871,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3283,(R Z7682 u116 116),Z3283,Z3283⟩⟩,⟨⟨(R u18 Z898 18),(R Z4964 u22 22),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6224,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2806,(R (R Z7017 u44 44) u108 108),Z2806,Z2806⟩,⟨Z3472,(R Z7812 u116 116),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3572,(R (R Z7832 u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R u18 Z1000 18),(R Z5089 u22 22),(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6460,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2850,(R (R Z7046 u44 44) u108 108),Z2850,Z2850⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3814,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1228,Z5408,Z1228,Z1228⟩,⟨(R u101 Z2307 101),(R (R Z6644 u44 44) u108 108),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2950 57),Z7201,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4763 u8 8) u72 72),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1427 91),Z5736,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2451,Z6784,Z2451,Z2451⟩,⟨Z3203,(R (R Z7469 u44 44) u108 108),Z3203,Z3203⟩⟩,⟨⟨Z742,(R (R Z4860 u8 8) u72 72),Z742,Z742⟩,⟨Z1622,Z6060,Z1622,Z1622⟩,⟨Z2663,Z6902,Z2663,Z2663⟩,⟨Z3315,(R Z7728 u116 116),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3615,(R Z7850 u116 116),(R u1 Z89 1)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),Z5183,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6500,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2869,(R (R Z7111 u44 44) u108 108),Z2869,Z2869⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z3854,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5439 u22 22),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2356,(R Z6676 u116 116),Z2356,Z2356⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7265 u44 44) u108 108),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u77 Z648 77),(R (R Z4792 u8 8) u72 72),(R u77 Z648 77),(R u77 Z648 77)⟩,⟨Z1510,Z5846,Z1510,Z1510⟩,⟨(R Z2486 u108 108),(R (R Z6832 u44 44) u108 108),(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3245,Z7486,Z3245,Z3245⟩⟩,⟨⟨Z770,(R (R Z4888 u8 8) u72 72),Z770,Z770⟩,⟨Z1650,Z6102,Z1650,Z1650⟩,⟨(R u101 Z2734 101),Z6944,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3357,Z7784,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z139,Z3689,Z139,Z139⟩,⟨(R u21 Z1151 21),(R Z5326 u22 22),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u121 Z2100 121),(R Z6586 u116 116),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2895,Z7143,Z2895,Z2895⟩⟩,⟨⟨Z486,Z3890,Z486,Z486⟩,⟨(R u27 Z1377 27),(R Z5490 u22 22),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2382,Z6722,Z2382,Z2382⟩,⟨(R u57 Z3111 57),Z7281,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z687,(R (R (R Z4810 u8 8) u22 22) u72 72),Z687,Z687⟩,⟨Z1542,Z5962,Z1542,Z1542⟩,⟨(R Z2562 u34 34),(R Z6859 u116 116),(R Z2562 u34 34),(R Z2562 u34 34)⟩,⟨Z3270,(R (R Z7668 u44 44) u108 108),Z3270,Z3270⟩⟩,⟨⟨Z810,Z4908,Z810,Z810⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z6162,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨Z2784,(R Z7005 u116 116),Z2784,Z2784⟩,⟨Z3410,(R (R Z7800 u44 44) u108 108),Z3410,Z3410⟩⟩⟩,⟨⟨⟨Z191,Z3747,Z191,Z191⟩,⟨(R Z1196 u85 85),Z5367,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2188,(R Z6616 u116 116),Z2188,Z2188⟩,⟨(R u121 Z2933 121),Z7160,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4741 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1394,Z5546,Z1394,Z1394⟩,⟨Z2424,Z6743,Z2424,Z2424⟩,⟨Z3173,Z7453,Z3173,Z3173⟩⟩,⟨⟨Z708,(R (R Z4832 u8 8) u72 72),Z708,Z708⟩,⟨(R u27 Z1572 27),Z6006,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2646,Z6875,Z2646,Z2646⟩,⟨Z3293,(R (R Z7698 u44 44) u108 108),Z3293,Z3293⟩⟩,⟨⟨(R u18 (R Z907 u17 17) 18),Z5008,(R u18 (R Z907 u17 17) 18),(R u18 (R Z907 u17 17) 18)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6316,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2811,(R (R Z7021 u44 44) u108 108),Z2811,Z2811⟩,⟨Z3491,Z7816,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3521,(R (R Z7821 u44 44) u108 108),(R u1 Z5 1)⟩,⟨(R u91 Z964 91),Z5045,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1837,(R (R Z6324 u44 44) u108 108),Z1837,Z1837⟩,⟨Z2829,Z7028,Z2829,Z2829⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3756,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1201,Z5376,Z1201,Z1201⟩,⟨(R Z2217 u108 108),(R (R Z6630 u44 44) u108 108),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2938 121),(R Z7169 u116 116),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4749 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1399 27),Z5578,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2433 u103 103),Z6752,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3186,Z7458,Z3186,Z3186⟩⟩,⟨⟨Z713,(R (R Z4843 u8 8) u72 72),Z713,Z713⟩,⟨(R u91 Z1590 91),(R Z6015 u116 116),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2652,(R Z6880 u116 116),Z2652,Z2652⟩,⟨Z3302,Z7703,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3579,(R Z7837 u116 116),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1008,(R Z5098 u22 22),Z1008,Z1008⟩,⟨(R u37 Z1961 37),(R (R Z6465 u44 44) u108 108),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2858 u103 103),Z7051,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z343,Z3822,Z343,Z343⟩,⟨Z1236,Z5413,Z1236,Z1236⟩,⟨(R u101 (R u77 Z2317 77) 101),(R (R Z6650 u44 44) u108 108),(R u101 (R u77 Z2317 77) 101),(R u101 (R u77 Z2317 77) 101)⟩,⟨(R u121 Z2974 121),Z7239,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z603,(R (R Z4777 u8 8) u72 72),Z603,Z603⟩,⟨Z1447,Z5748,Z1447,Z1447⟩,⟨Z2469,(R Z6789 u116 116),Z2469,Z2469⟩,⟨Z3208,Z7474,Z3208,Z3208⟩⟩,⟨⟨(R u77 Z753 77),(R (R Z4866 u8 8) u72 72),(R u77 Z753 77),(R u77 Z753 77)⟩,⟨Z1631,(R (R Z6076 u44 44) u108 108),Z1631,Z1631⟩,⟨Z2669,(R (R Z6910 u44 44) u108 108),Z2669,Z2669⟩,⟨Z3322,Z7773,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3644,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1136,Z5294,Z1136,Z1136⟩,⟨(R (R Z2058 u102 102) u103 103),Z6512,(R (R Z2058 u102 102) u103 103),(R (R Z2058 u102 102) u103 103)⟩,⟨Z2874,Z7116,Z2874,Z2874⟩⟩,⟨⟨Z459,Z3866,Z459,Z459⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5452 u22 22),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2365,(R Z6694 u116 116),Z2365,Z2365⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7270,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u77 (R Z665 u69 69) 77),(R (R Z4797 u8 8) u72 72),(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨(R Z1526 u22 22),Z5853,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u121 Z2523 121),Z6848,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3258,Z7655,Z3258,Z3258⟩⟩,⟨⟨Z789,(R (R Z4894 u8 8) u72 72),Z789,Z789⟩,⟨Z1655,Z6136,Z1655,Z1655⟩,⟨Z2755,Z6977,Z2755,Z2755⟩,⟨Z3376,Z7789,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3696,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u21 Z1163 21),Z5335,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2124,Z6598,Z2124,Z2124⟩,⟨(R Z2906 u116 116),(R Z7148 u116 116),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨Z501,Z4115,Z501,Z501⟩,⟨(R u91 Z1382 91),(R Z5497 u22 22),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2402,(R Z6727 u116 116),Z2402,Z2402⟩,⟨(R u121 Z3136 121),Z7425,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z694 u13 13),(R (R Z4815 u8 8) u72 72),(R Z694 u13 13),(R Z694 u13 13)⟩,⟨Z1548,Z5988,Z1548,Z1548⟩,⟨Z2600,(R (R Z6864 u44 44) u108 108),Z2600,Z2600⟩,⟨Z3275,Z7673,Z3275,Z3275⟩⟩,⟨⟨(R Z824 u72 72),Z4946,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1773,Z6202,Z1773,Z1773⟩,⟨Z2794,Z7010,Z2794,Z2794⟩,⟨Z3433,Z7805,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3545,(R (R Z7825 u44 44) u108 108),(R u1 Z16 1)⟩,⟨(R u91 Z973 91),Z5052,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1851,(R Z6336 u116 116),Z1851,Z1851⟩,⟨Z2834,(R Z7032 u116 116),Z2834,Z2834⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3787,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1219,Z5386,Z1219,Z1219⟩,⟨Z2276,(R (R (R Z6637 u44 44) u108 108) u116 116),Z2276,Z2276⟩,⟨(R u121 Z2942 121),Z7193,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z560,(R (R Z4754 u8 8) u72 72),Z560,Z560⟩,⟨(R u27 Z1404 27),Z5636,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2438,Z6758,Z2438,Z2438⟩,⟨Z3195,Z7462,Z3195,Z3195⟩⟩,⟨⟨Z717,(R (R Z4852 u8 8) u72 72),Z717,Z717⟩,⟨(R u91 Z1597 91),Z6024,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2656,Z6889,Z2656,Z2656⟩,⟨Z3308,(R (R Z7713 u44 44) u108 108),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3596,Z7842,(R u65 Z62 65)⟩,⟨(R Z1036 u82 82),Z5122,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u37 Z1971 37),(R Z6478 u116 116),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2862,Z7074,Z2862,Z2862⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z3830,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R Z1248 u72 72),Z5417,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2332,Z6666,Z2332,Z2332⟩,⟨(R u121 Z2978 121),Z7257,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4785 u8 8) u72 72),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1495 u85 85),Z5774,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2476,(R (R Z6822 u44 44) u108 108),Z2476,Z2476⟩,⟨Z3219,(R Z7479 u116 116),Z3219,Z3219⟩⟩,⟨⟨Z758,(R (R Z4881 u8 8) u72 72),Z758,Z758⟩,⟨Z1643,(R Z6085 u116 116),Z1643,Z1643⟩,⟨(R u37 Z2703 37),Z6935,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3337,(R (R Z7777 u44 44) u108 108),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3658,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1143 u82 82) u85 85),(R Z5317 u22 22),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R (R Z2063 u72 72) u102 102),Z6570,(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,⟨Z2878,(R Z7124 u116 116),Z2878,Z2878⟩⟩,⟨⟨Z471,Z3876,Z471,Z471⟩,⟨Z1330,(R Z5463 u22 22),Z1330,Z1330⟩,⟨Z2374,Z6704,Z2374,Z2374⟩,⟨Z3091,(R (R (R Z7274 u44 44) u108 108) u116 116),Z3091,Z3091⟩⟩,⟨⟨(R u77 (R Z670 u69 69) 77),(R (R (R Z4801 u8 8) u22 22) u72 72),(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨Z1533,Z5865,Z1533,Z1533⟩,⟨(R Z2537 u97 97),(R Z6852 u116 116),(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3263,(R (R Z7660 u44 44) u108 108),Z3263,Z3263⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4898 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6142 u44 44) u108 108),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6986,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3384,(R Z7793 u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z175,Z3722,Z175,Z175⟩,⟨Z1181,Z5340,Z1181,Z1181⟩,⟨(R u98 Z2160 98),(R (R Z6603 u44 44) u108 108),(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R Z2910 u116 116),(R (R Z7152 u44 44) u108 108),(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨Z508,Z4659,Z508,Z508⟩,⟨(R u91 Z1387 91),(R Z5503 u22 22),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2407,Z6733,Z2407,Z2407⟩,⟨(R u121 Z3143 121),Z7429,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u77 Z701 77),(R (R Z4822 u8 8) u72 72),(R u77 Z701 77),(R u77 Z701 77)⟩,⟨Z1552,Z5998,Z1552,Z1552⟩,⟨Z2618,(R (R Z6868 u44 44) u108 108),Z2618,Z2618⟩,⟨Z3280,(R Z7678 u116 116),Z3280,Z3280⟩⟩,⟨⟨(R Z828 u72 72),(R Z4954 u22 22),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1788,(R Z6217 u116 116),Z1788,Z1788⟩,⟨(R Z2803 u102 102),Z7014,(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3465,Z7809,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3563,(R (R (R Z7829 u44 44) u108 108) u116 116),(R u65 Z22 65)⟩,⟨(R u91 Z982 91),Z5083,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1880 37),Z6348,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2843,Z7042,Z2843,Z2843⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3810,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R (R Z1225 u8 8) u22 22),Z5404,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u37 Z2290 37),(R (R Z6641 u44 44) u108 108),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z2946,(R Z7198 u116 116),Z2946,Z2946⟩⟩,⟨⟨Z577,(R (R Z4759 u8 8) u72 72),Z577,Z577⟩,⟨(R u91 Z1424 91),Z5730,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2445,Z6762,Z2445,Z2445⟩,⟨Z3200,Z7466,Z3200,Z3200⟩⟩,⟨⟨Z732,(R (R Z4856 u8 8) u72 72),Z732,Z732⟩,⟨Z1618,Z6044,Z1618,Z1618⟩,⟨Z2660,(R (R Z6894 u44 44) u108 108),Z2660,Z2660⟩,⟨Z3312,(R (R Z7717 u44 44) u108 108),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3604,Z7846,(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z1040 u116 116),Z5144,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z2011,Z6486,Z2011,Z2011⟩,⟨Z2866,(R Z7078 u116 116),Z2866,Z2866⟩⟩,⟨⟨(R u1 Z415 1),Z3839,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1252 u72 72),(R Z5431 u22 22),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2353 u38 38),(R Z6673 u116 116),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z2982 121),(R Z7261 u116 116),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4789 u8 8) u72 72),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1504,Z5780,Z1504,Z1504⟩,⟨(R Z2483 u108 108),Z6826,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3234,(R Z7483 u116 116),Z3234,Z3234⟩⟩,⟨⟨(R u77 Z764 77),(R (R Z4885 u8 8) u72 72),(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1647,Z6090,Z1647,Z1647⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6940,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3352,(R (R Z7781 u44 44) u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3666,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1147 u82 82),(R Z5323 u22 22),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u57 Z2083 57),Z6580,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨Z2889,Z7140,Z2889,Z2889⟩⟩,⟨⟨Z482,Z3883,Z482,Z482⟩,⟨Z1356,(R Z5484 u22 22),Z1356,Z1356⟩,⟨(R Z2379 u102 102),Z6716,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R (R Z3103 u108 108) u116 116),Z7278,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨Z684,(R (R (R Z4807 u8 8) u22 22) u72 72),Z684,Z684⟩,⟨Z1539,Z5954,Z1539,Z1539⟩,⟨Z2552,(R (R Z6856 u44 44) u108 108),Z2552,Z2552⟩,⟨Z3267,Z7664,Z3267,Z3267⟩⟩,⟨⟨Z806,(R (R Z4902 u8 8) u72 72),Z806,Z806⟩,⟨(R u98 Z1754 98),Z6150,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2780,(R (R Z7002 u44 44) u108 108),Z2780,Z2780⟩,⟨Z3390,(R (R Z7797 u44 44) u108 108),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3743,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1193,Z5352,Z1193,Z1193⟩,⟨(R Z2166 u108 108),Z6610,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2930 121),(R (R Z7156 u44 44) u108 108),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z512,(R (R Z4737 u8 8) u72 72),Z512,Z512⟩,⟨(R u91 Z1391 91),(R Z5508 u22 22),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2415,Z6740,Z2415,Z2415⟩,⟨Z3158,(R (R Z7437 u44 44) u108 108),Z3158,Z3158⟩⟩,⟨⟨(R u77 Z705 77),(R (R Z4826 u8 8) u72 72),(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u27 Z1564 27),(R (R Z6002 u44 44) u108 108),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2642 u116 116),Z6872,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3284,(R Z7683 u116 116),Z3284,Z3284⟩⟩,⟨⟨(R (R u18 (R Z904 u17 17) 18) u22 22),Z4979,(R (R u18 (R Z904 u17 17) 18) u22 22),(R (R u18 (R Z904 u17 17) 18) u22 22)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6226,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2807,(R (R (R Z7018 u44 44) u108 108) u116 116),Z2807,Z2807⟩,⟨Z3475,(R Z7813 u116 116),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3574,(R Z7833 u116 116),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u18 Z1001 18),(R Z5090 u22 22),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u101 Z1901 101),Z6461,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2853 u103 103),Z7047,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3816,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1229,Z5409,Z1229,Z1229⟩,⟨(R u101 Z2310 101),(R (R Z6645 u44 44) u108 108),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2951 57),(R (R Z7231 u44 44) u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z592,(R (R Z4764 u8 8) u72 72),Z592,Z592⟩,⟨(R u91 Z1428 91),Z5737,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2455,Z6785,Z2455,Z2455⟩,⟨Z3204,(R (R (R Z7470 u44 44) u108 108) u116 116),Z3204,Z3204⟩⟩,⟨⟨Z744,(R (R Z4861 u8 8) u72 72),Z744,Z744⟩,⟨Z1623,Z6066,Z1623,Z1623⟩,⟨Z2664,Z6905,Z2664,Z2664⟩,⟨Z3316,(R (R Z7769 u44 44) u108 108),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3616,(R Z7851 u116 116),(R u1 Z90 1)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z5184,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R Z6505 u44 44) u108 108),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨Z2870,Z7112,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z441 65),Z3859,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5440 u22 22),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2358,Z6678,Z2358,Z2358⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7266,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u77 Z654 77),(R (R Z4793 u8 8) u72 72),(R u77 Z654 77),(R u77 Z654 77)⟩,⟨Z1512,Z5847,Z1512,Z1512⟩,⟨(R Z2487 u108 108),Z6833,(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3246,Z7488,Z3246,Z3246⟩⟩,⟨⟨Z775,(R (R Z4889 u8 8) u72 72),Z775,Z775⟩,⟨Z1651,Z6112,Z1651,Z1651⟩,⟨(R u101 Z2738 101),Z6945,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3359,Z7785,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z141,Z3690,Z141,Z141⟩,⟨(R u21 Z1152 21),Z5327,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u121 Z2102 121),(R Z6588 u116 116),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2899,Z7144,Z2899,Z2899⟩⟩,⟨⟨Z492,Z3891,Z492,Z492⟩,⟨(R u91 Z1378 91),(R Z5491 u22 22),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2383,Z6723,Z2383,Z2383⟩,⟨(R u57 Z3112 57),Z7284,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z688,(R (R (R Z4811 u8 8) u22 22) u72 72),Z688,Z688⟩,⟨Z1543,Z5970,Z1543,Z1543⟩,⟨(R u98 Z2573 98),Z6860,(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3271,(R (R (R Z7669 u44 44) u108 108) u116 116),Z3271,Z3271⟩⟩,⟨⟨Z815,Z4917,Z815,Z815⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z6166,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2786,Z7006,Z2786,Z2786⟩,⟨Z3413,(R (R Z7801 u44 44) u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3749,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1197 u85 85),Z5369,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z2193 u44 44),Z6618,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2934 121),Z7161,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4744 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1395 27),Z5548,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2427,(R Z6744 u116 116),Z2427,Z2427⟩,⟨Z3174,(R (R Z7454 u44 44) u108 108),Z3174,Z3174⟩⟩,⟨⟨Z709,(R (R Z4834 u8 8) u72 72),Z709,Z709⟩,⟨(R u91 Z1580 91),Z6010,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2648,Z6876,Z2648,Z2648⟩,⟨Z3294,Z7699,Z3294,Z3294⟩⟩,⟨⟨(R (R u18 (R Z908 u17 17) 18) u22 22),Z5040,(R (R u18 (R Z908 u17 17) 18) u22 22),(R (R u18 (R Z908 u17 17) 18) u22 22)⟩,⟨Z1818,Z6317,Z1818,Z1818⟩,⟨Z2813,Z7022,Z2813,Z2813⟩,⟨Z3495,Z7817,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3524,(R (R Z7822 u44 44) u108 108),(R u1 Z7 1)⟩,⟨(R u91 Z967 91),Z5047,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1839 u34 34) u44 44),Z6328,(R (R Z1839 u34 34) u44 44),(R (R Z1839 u34 34) u44 44)⟩,⟨Z2830,Z7029,Z2830,Z2830⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3757,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1206,Z5377,Z1206,Z1206⟩,⟨(R Z2219 u108 108),(R (R Z6632 u44 44) u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2939 121),Z7170,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4750 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1400 27),Z5591,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2434 u103 103),Z6753,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3192,Z7459,Z3192,Z3192⟩⟩,⟨⟨Z714,(R (R Z4845 u8 8) u72 72),Z714,Z714⟩,⟨(R u91 Z1591 91),(R Z6016 u116 116),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2653,Z6881,Z2653,Z2653⟩,⟨Z3303,Z7704,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3589,(R Z7838 u116 116),(R u1 Z40 1)⟩,⟨Z1009,(R Z5100 u22 22),Z1009,Z1009⟩,⟨(R u37 Z1962 37),(R (R Z6466 u44 44) u108 108),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2859,Z7070,Z2859,Z2859⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3823,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1238,Z5414,Z1238,Z1238⟩,⟨(R u101 (R u77 Z2320 77) 101),Z6654,(R u101 (R u77 Z2320 77) 101),(R u101 (R u77 Z2320 77) 101)⟩,⟨(R u121 Z2975 121),(R (R Z7241 u44 44) u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z605,(R (R Z4779 u8 8) u72 72),Z605,Z605⟩,⟨(R Z1470 u13 13),Z5749,(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨Z2470,Z6790,Z2470,Z2470⟩,⟨Z3209,(R Z7475 u116 116),Z3209,Z3209⟩⟩,⟨⟨(R u77 Z754 77),(R (R Z4867 u8 8) u72 72),(R u77 Z754 77),(R u77 Z754 77)⟩,⟨Z1640,Z6078,Z1640,Z1640⟩,⟨Z2670,Z6911,Z2670,Z2670⟩,⟨Z3325,Z7774,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3645,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1137,Z5297,Z1137,Z1137⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z6514,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨Z2875,Z7119,Z2875,Z2875⟩⟩,⟨⟨Z462,Z3868,Z462,Z462⟩,⟨Z1307,(R Z5460 u22 22),Z1307,Z1307⟩,⟨Z2367,(R Z6698 u116 116),Z2367,Z2367⟩,⟨Z3052,Z7271,Z3052,Z3052⟩⟩,⟨⟨(R u77 (R Z666 u69 69) 77),(R (R Z4798 u8 8) u72 72),(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨Z1529,Z5854,Z1529,Z1529⟩,⟨(R u121 Z2525 121),(R (R Z6849 u44 44) u108 108),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3259,(R Z7656 u116 116),Z3259,Z3259⟩⟩,⟨⟨Z790,(R (R Z4895 u8 8) u72 72),Z790,Z790⟩,⟨Z1656,Z6138,Z1656,Z1656⟩,⟨Z2758,(R Z6978 u116 116),Z2758,Z2758⟩,⟨Z3378,Z7790,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z165,Z3716,Z165,Z165⟩,⟨(R u21 Z1164 21),Z5337,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u98 Z2148 98),Z6600,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R Z2907 u116 116),Z7149,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z504,Z4299,Z504,Z504⟩,⟨(R u91 Z1383 91),(R Z5498 u22 22),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2403,Z6729,Z2403,Z2403⟩,⟨(R u121 Z3137 121),Z7426,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u77 Z698 77),(R (R Z4819 u8 8) u72 72),(R u77 Z698 77),(R u77 Z698 77)⟩,⟨Z1549,Z5994,Z1549,Z1549⟩,⟨Z2606,(R (R (R Z6865 u44 44) u108 108) u116 116),Z2606,Z2606⟩,⟨Z3276,(R Z7674 u116 116),Z3276,Z3276⟩⟩,⟨⟨(R Z825 u72 72),Z4947,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1782,Z6204,Z1782,Z1782⟩,⟨Z2797,Z7011,Z2797,Z2797⟩,⟨Z3437,Z7806,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3546,(R (R Z7826 u44 44) u108 108),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨(R u91 Z977 91),(R Z5073 u22 22),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u98 Z1857 98),Z6338,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2836,(R Z7033 u116 116),Z2836,Z2836⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3789,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R (R Z1222 u8 8) u22 22),Z5399,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u37 Z2278 37),(R (R (R Z6638 u44 44) u108 108) u116 116),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2943 121),Z7194,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z565,(R (R Z4755 u8 8) u72 72),Z565,Z565⟩,⟨(R u91 Z1421 91),Z5644,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2439,Z6759,Z2439,Z2439⟩,⟨Z3196,Z7463,Z3196,Z3196⟩⟩,⟨⟨Z723,(R (R Z4853 u8 8) u72 72),Z723,Z723⟩,⟨(R u91 Z1598 91),Z6026,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2657,Z6890,Z2657,Z2657⟩,⟨Z3309,(R (R (R Z7714 u44 44) u108 108) u116 116),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3598,(R Z7843 u116 116),(R u65 Z63 65)⟩,⟨(R (R Z1037 u82 82) u116 116),Z5123,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R u37 Z1972 37),(R Z6480 u116 116),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2863,(R (R Z7075 u44 44) u108 108),Z2863,Z2863⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3833,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1249,(R Z5421 u22 22),Z1249,Z1249⟩,⟨Z2335,Z6667,Z2335,Z2335⟩,⟨(R u121 Z2979 121),(R (R Z7258 u44 44) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4786 u8 8) u72 72),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1500,Z5775,Z1500,Z1500⟩,⟨Z2477,Z6823,Z2477,Z2477⟩,⟨Z3231,Z7480,Z3231,Z3231⟩⟩,⟨⟨Z759,(R (R Z4882 u8 8) u72 72),Z759,Z759⟩,⟨Z1644,(R Z6086 u116 116),Z1644,Z1644⟩,⟨(R u37 Z2708 37),Z6937,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3339,(R (R (R Z7778 u44 44) u108 108) u116 116),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3661,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1144 u82 82) u85 85),(R Z5320 u22 22),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u57 Z2067 57),(R (R Z6574 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2879,Z7137,Z2879,Z2879⟩⟩,⟨⟨Z475,Z3879,Z475,Z475⟩,⟨Z1345,(R Z5468 u22 22),Z1345,Z1345⟩,⟨(R Z2376 u102 102),Z6710,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R (R Z3099 u108 108) u116 116),(R (R Z7275 u44 44) u108 108),(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨Z671,(R (R (R Z4802 u8 8) u22 22) u72 72),Z671,Z671⟩,⟨Z1534,Z5869,Z1534,Z1534⟩,⟨Z2541,Z6853,Z2541,Z2541⟩,⟨Z3264,Z7661,Z3264,Z3264⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4899 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6143 u44 44) u108 108),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6987,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3385,Z7794,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z177,Z3724,Z177,Z177⟩,⟨Z1182,Z5341,Z1182,Z1182⟩,⟨(R u98 Z2161 98),(R (R Z6604 u44 44) u108 108),(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨(R Z2911 u116 116),(R (R Z7153 u44 44) u108 108),(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨Z509,(R (R Z4733 u8 8) u72 72),Z509,Z509⟩,⟨(R u91 Z1388 91),(R Z5505 u22 22),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2411,Z6736,Z2411,Z2411⟩,⟨(R u121 Z3144 121),(R Z7430 u116 116),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u77 Z702 77),(R (R Z4823 u8 8) u72 72),(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R u27 Z1554 27),Z5999,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2632,Z6869,Z2632,Z2632⟩,⟨Z3281,Z7679,Z3281,Z3281⟩⟩,⟨⟨(R Z829 u72 72),(R Z4960 u22 22),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1791,(R Z6219 u116 116),Z1791,Z1791⟩,⟨(R Z2804 u102 102),Z7015,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3469,Z7810,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3564,(R (R Z7830 u44 44) u108 108),(R u65 Z25 65)⟩,⟨Z989,Z5084,Z989,Z989⟩,⟨(R u37 Z1882 37),Z6450,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2845,Z7044,Z2845,Z2845⟩⟩,⟨⟨Z300,Z3811,Z300,Z300⟩,⟨(R Z1226 u8 8),Z5405,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R Z2299 u13 13),(R (R Z6642 u44 44) u108 108),(R Z2299 u13 13),(R Z2299 u13 13)⟩,⟨(R u57 Z2947 57),Z7199,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z582,(R (R Z4761 u8 8) u72 72),Z582,Z582⟩,⟨(R u91 Z1425 91),Z5734,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2449,Z6781,Z2449,Z2449⟩,⟨Z3201,Z7467,Z3201,Z3201⟩⟩,⟨⟨Z733,(R (R Z4857 u8 8) u72 72),Z733,Z733⟩,⟨Z1620,Z6054,Z1620,Z1620⟩,⟨Z2661,(R Z6897 u116 116),Z2661,Z2661⟩,⟨Z3313,(R Z7719 u116 116),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3613,Z7848,(R u98 (R u65 Z70 65) 98)⟩,⟨(R (R Z1041 u82 82) u116 116),Z5146,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z2028,Z6488,Z2028,Z2028⟩,⟨Z2867,Z7080,Z2867,Z2867⟩⟩,⟨⟨(R Z429 u13 13),Z3840,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R Z1253 u72 72),(R Z5432 u22 22),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2354 u38 38),(R Z6674 u116 116),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7262,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u77 Z645 77),(R (R Z4790 u8 8) u72 72),(R u77 Z645 77),(R u77 Z645 77)⟩,⟨Z1506,Z5783,Z1506,Z1506⟩,⟨(R Z2484 u108 108),Z6827,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3239,(R Z7484 u116 116),Z3239,Z3239⟩⟩,⟨⟨(R u77 Z765 77),(R (R Z4886 u8 8) u72 72),(R u77 Z765 77),(R u77 Z765 77)⟩,⟨Z1648,Z6094,Z1648,Z1648⟩,⟨(R u101 Z2729 101),(R Z6942 u116 116),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3353,Z7782,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3668,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1148,(R Z5324 u22 22),Z1148,Z1148⟩,⟨(R u121 Z2093 121),Z6582,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2893,(R Z7141 u116 116),Z2893,Z2893⟩⟩,⟨⟨Z484,Z3885,Z484,Z484⟩,⟨(R Z1357 u82 82),(R Z5488 u22 22),(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R Z2380 u102 102),Z6719,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3105,(R Z7279 u116 116),Z3105,Z3105⟩⟩,⟨⟨Z685,(R (R (R Z4808 u8 8) u22 22) u72 72),Z685,Z685⟩,⟨Z1540,Z5956,Z1540,Z1540⟩,⟨(R u18 Z2554 18),Z6857,(R u18 Z2554 18),(R u18 Z2554 18)⟩,⟨Z3268,Z7665,Z3268,Z3268⟩⟩,⟨⟨Z807,(R (R Z4903 u8 8) u72 72),Z807,Z807⟩,⟨(R u98 Z1758 98),(R Z6154 u116 116),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2781,Z7003,Z2781,Z2781⟩,⟨Z3401,(R (R Z7798 u44 44) u108 108),Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3745,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1194,Z5361,Z1194,Z1194⟩,⟨Z2170,Z6612,Z2170,Z2170⟩,⟨(R u121 Z2931 121),(R (R Z7157 u44 44) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4738 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1392 91),Z5536,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2418,(R (R Z6741 u44 44) u108 108),Z2418,Z2418⟩,⟨Z3166,Z7438,Z3166,Z3166⟩⟩,⟨⟨(R u77 Z706 77),(R (R Z4827 u8 8) u72 72),(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u27 Z1570 27),(R (R Z6003 u44 44) u108 108),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2644 u116 116),Z6873,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3288,Z7685,Z3288,Z3288⟩⟩,⟨⟨(R (R u18 (R Z905 u17 17) 18) u22 22),Z4980,(R (R u18 (R Z905 u17 17) 18) u22 22),(R (R u18 (R Z905 u17 17) 18) u22 22)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6306,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2808,(R (R Z7019 u44 44) u108 108),Z2808,Z2808⟩,⟨Z3488,(R Z7814 u116 116),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3575,Z7834,Z35⟩,⟨(R u18 Z1002 18),(R Z5091 u22 22),(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),Z6462,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,⟨(R Z2855 u103 103),Z7048,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3817,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1231,Z5410,Z1231,Z1231⟩,⟨(R u101 (R u77 Z2311 77) 101),(R (R Z6646 u44 44) u108 108),(R u101 (R u77 Z2311 77) 101),(R u101 (R u77 Z2311 77) 101)⟩,⟨(R u57 Z2952 57),Z7232,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z593,(R (R Z4765 u8 8) u72 72),Z593,Z593⟩,⟨(R u91 Z1429 91),Z5740,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2463,(R (R Z6786 u44 44) u108 108),Z2463,Z2463⟩,⟨Z3205,(R (R Z7471 u44 44) u108 108),Z3205,Z3205⟩⟩,⟨⟨(R Z747 u13 13),(R (R Z4863 u8 8) u72 72),(R Z747 u13 13),(R Z747 u13 13)⟩,⟨Z1626,Z6068,Z1626,Z1626⟩,⟨Z2665,Z6906,Z2665,Z2665⟩,⟨Z3317,Z7770,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),Z5186,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22)⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z6506 u44 44) u108 108),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2871,Z7113,Z2871,Z2871⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z3860,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5441 u22 22),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2359,Z6682,Z2359,Z2359⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7267,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u77 Z656 77),(R (R Z4794 u8 8) u72 72),(R u77 Z656 77),(R u77 Z656 77)⟩,⟨Z1513,Z5849,Z1513,Z1513⟩,⟨(R u57 Z2490 57),Z6834,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3247,(R (R Z7636 u44 44) u108 108),Z3247,Z3247⟩⟩,⟨⟨Z777,(R (R Z4890 u8 8) u72 72),Z777,Z777⟩,⟨Z1652,Z6122,Z1652,Z1652⟩,⟨(R u101 Z2740 101),Z6973,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3372,Z7786,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z161,Z3691,Z161,Z161⟩,⟨Z1158,Z5328,Z1158,Z1158⟩,⟨(R u121 Z2106 121),Z6590,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2900,(R (R Z7145 u44 44) u108 108),Z2900,Z2900⟩⟩,⟨⟨Z495,(R (R Z3987 u8 8) u72 72),Z495,Z495⟩,⟨(R u91 Z1379 91),(R Z5494 u22 22),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2388,(R (R Z6724 u44 44) u108 108),Z2388,Z2388⟩,⟨(R u57 Z3123 57),(R Z7287 u116 116),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z689,(R (R (R Z4812 u8 8) u22 22) u72 72),Z689,Z689⟩,⟨Z1544,Z5982,Z1544,Z1544⟩,⟨(R u98 Z2584 98),Z6861,(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3272,(R (R Z7670 u44 44) u108 108),Z3272,Z3272⟩⟩,⟨⟨Z816,(R Z4937 u22 22),Z816,Z816⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6186,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2788,Z7007,Z2788,Z2788⟩,⟨Z3415,(R (R Z7802 u44 44) u108 108),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3750,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1198 u85 85),Z5370,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2194 u44 44),Z6622,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2935 121),(R Z7163 u116 116),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4746 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1396 27),Z5572,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2429 u103 103),Z6745,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3178,Z7455,Z3178,Z3178⟩⟩,⟨⟨Z710,(R (R Z4836 u8 8) u72 72),Z710,Z710⟩,⟨(R u91 Z1584 91),Z6012,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2649,Z6877,Z2649,Z2649⟩,⟨Z3296,Z7700,Z3296,Z3296⟩⟩,⟨⟨(R u27 Z941 27),Z5042,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1824,Z6318,Z1824,Z1824⟩,⟨Z2815,(R Z7023 u116 116),Z2815,Z2815⟩,⟨Z3496,(R (R Z7818 u44 44) u108 108),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3525,(R (R (R Z7823 u44 44) u108 108) u116 116),(R u1 Z9 1)⟩,⟨(R u91 Z970 91),Z5048,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u98 Z1845 98),Z6332,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2831,Z7030,Z2831,Z2831⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3763,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1208,Z5378,Z1208,Z1208⟩,⟨(R Z2220 u108 108),(R (R Z6634 u44 44) u108 108),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2940 121),Z7172,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4752 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1401 27),Z5601,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2435,Z6756,Z2435,Z2435⟩,⟨Z3193,Z7460,Z3193,Z3193⟩⟩,⟨⟨Z715,(R (R Z4847 u8 8) u72 72),Z715,Z715⟩,⟨(R u91 Z1592 91),Z6018,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2654,Z6883,Z2654,Z2654⟩,⟨Z3306,(R (R Z7705 u44 44) u108 108),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3591,(R Z7839 u116 116),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1021,Z5117,Z1021,Z1021⟩,⟨(R u37 Z1969 37),(R (R Z6467 u44 44) u108 108),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2860,Z7071,Z2860,Z2860⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z3824,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨Z1240,Z5415,Z1240,Z1240⟩,⟨(R u101 (R u77 Z2322 77) 101),(R Z6658 u116 116),(R u101 (R u77 Z2322 77) 101),(R u101 (R u77 Z2322 77) 101)⟩,⟨(R u121 Z2976 121),Z7242,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z608,(R (R Z4781 u8 8) u72 72),Z608,Z608⟩,⟨(R u77 Z1476 77),Z5750,(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨Z2471,Z6791,Z2471,Z2471⟩,⟨Z3210,Z7476,Z3210,Z3210⟩⟩,⟨⟨Z755,(R (R Z4869 u8 8) u72 72),Z755,Z755⟩,⟨Z1641,Z6080,Z1641,Z1641⟩,⟨Z2673,(R Z6913 u116 116),Z2673,Z2673⟩,⟨Z3326,Z7775,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3649,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1141,(R Z5313 u22 22),Z1141,Z1141⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),(R Z6518 u116 116),(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,⟨Z2876,(R (R Z7121 u44 44) u108 108),Z2876,Z2876⟩⟩,⟨⟨Z463,Z3873,Z463,Z463⟩,⟨(R u18 Z1321 18),(R Z5461 u22 22),(R u18 Z1321 18),(R u18 Z1321 18)⟩,⟨Z2368,(R Z6700 u116 116),Z2368,Z2368⟩,⟨Z3074,(R (R Z7272 u44 44) u108 108),Z3074,Z3074⟩⟩,⟨⟨(R u77 (R Z668 u69 69) 77),(R (R (R Z4799 u8 8) u22 22) u72 72),(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨Z1530,Z5857,Z1530,Z1530⟩,⟨(R u121 Z2529 121),Z6850,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3260,Z7657,Z3260,Z3260⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4896 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1657,Z6140,Z1657,Z1657⟩,⟨Z2764,Z6983,Z2764,Z2764⟩,⟨Z3380,(R Z7791 u116 116),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3718,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1173,Z5338,Z1173,Z1173⟩,⟨Z2150,(R (R Z6601 u44 44) u108 108),Z2150,Z2150⟩,⟨(R Z2908 u116 116),Z7150,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨Z506,(R Z4343 u22 22),Z506,Z506⟩,⟨(R u91 Z1384 91),(R Z5500 u22 22),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2404,Z6730,Z2404,Z2404⟩,⟨(R u121 Z3138 121),(R (R Z7427 u44 44) u108 108),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u77 Z699 77),(R (R Z4820 u8 8) u72 72),(R u77 Z699 77),(R u77 Z699 77)⟩,⟨Z1550,Z5996,Z1550,Z1550⟩,⟨Z2613,(R (R Z6866 u44 44) u108 108),Z2613,Z2613⟩,⟨Z3277,Z7675,Z3277,Z3277⟩⟩,⟨⟨Z826,Z4948,Z826,Z826⟩,⟨Z1786,(R (R Z6206 u44 44) u108 108),Z1786,Z1786⟩,⟨(R Z2800 u102 102),(R Z7012 u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3456,Z7807,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3547,(R (R (R Z7827 u44 44) u108 108) u116 116),(R u65 Z19 65)⟩,⟨(R u91 Z979 91),Z5077,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z1869 u108 108) u116 116),Z6340,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2839,Z7036,Z2839,Z2839⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3794,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R Z1223 u22 22),Z5401,(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R u37 Z2281 37),(R (R (R Z6639 u44 44) u108 108) u116 116),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2944 121),(R (R Z7195 u44 44) u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z570,(R (R Z4756 u8 8) u72 72),Z570,Z570⟩,⟨(R u91 Z1422 91),Z5656,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2443,(R Z6760 u116 116),Z2443,Z2443⟩,⟨Z3198,(R Z7464 u116 116),Z3198,Z3198⟩⟩,⟨⟨Z724,(R (R Z4854 u8 8) u72 72),Z724,Z724⟩,⟨Z1606,Z6030,Z1606,Z1606⟩,⟨Z2658,Z6892,Z2658,Z2658⟩,⟨Z3310,(R (R Z7715 u44 44) u108 108),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3599,(R Z7844 u116 116),(R u98 (R u65 Z65 65) 98)⟩,⟨(R (R Z1038 u82 82) u116 116),Z5140,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R u37 Z1973 37),Z6482,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2864,Z7076,Z2864,Z2864⟩⟩,⟨⟨Z406,Z3835,Z406,Z406⟩,⟨(R Z1250 u72 72),(R Z5426 u22 22),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R Z2350 u38 38),Z6670,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2980 121),Z7259,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4787 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1501,Z5776,Z1501,Z1501⟩,⟨Z2481,Z6824,Z2481,Z2481⟩,⟨Z3232,Z7481,Z3232,Z3232⟩⟩,⟨⟨Z760,(R (R Z4883 u8 8) u72 72),Z760,Z760⟩,⟨Z1645,(R Z6087 u116 116),Z1645,Z1645⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6938,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3341,(R (R Z7779 u44 44) u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3663,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1145 u85 85),(R Z5321 u22 22),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u57 Z2076 57),(R (R Z6576 u44 44) u108 108),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2887,(R (R Z7138 u44 44) u108 108),Z2887,Z2887⟩⟩,⟨⟨Z480,Z3880,Z480,Z480⟩,⟨(R Z1354 u82 82),(R Z5472 u22 22),(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R Z2377 u102 102),Z6712,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R Z3101 u108 108),(R (R Z7276 u44 44) u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z682,(R (R (R Z4803 u8 8) u22 22) u72 72),Z682,Z682⟩,⟨Z1535,Z5870,Z1535,Z1535⟩,⟨Z2542,Z6854,Z2542,Z2542⟩,⟨Z3265,Z7662,Z3265,Z3265⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4900 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u98 Z1752 98),(R (R Z6144 u44 44) u108 108),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6988 u116 116),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3386,Z7795,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z181,Z3739,Z181,Z181⟩,⟨Z1183,Z5348,Z1183,Z1183⟩,⟨Z2162,Z6606,Z2162,Z2162⟩,⟨(R u57 Z2926 57),(R (R (R Z7154 u44 44) u108 108) u116 116),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z510,(R (R Z4735 u8 8) u72 72),Z510,Z510⟩,⟨(R u91 Z1389 91),(R Z5506 u22 22),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2412,Z6737,Z2412,Z2412⟩,⟨(R u121 Z3149 121),Z7432,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u77 Z703 77),(R (R Z4824 u8 8) u72 72),(R u77 Z703 77),(R u77 Z703 77)⟩,⟨(R u27 Z1558 27),Z6000,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2639,(R Z6870 u116 116),Z2639,Z2639⟩,⟨Z3282,Z7680,Z3282,Z3282⟩⟩,⟨⟨(R (R Z878 u82 82) u85 85),(R Z4962 u22 22),(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨Z1811,Z6222,Z1811,Z1811⟩,⟨(R Z2805 u102 102),(R (R Z7016 u44 44) u108 108),(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3470,Z7811,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3570,(R (R Z7831 u44 44) u108 108),(R u65 Z26 65)⟩,⟨(R u18 Z992 18),Z5085,(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R u37 Z1885 37),Z6458,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2847,Z7045,Z2847,Z2847⟩⟩,⟨⟨Z320,Z3813,Z320,Z320⟩,⟨(R (R Z1227 u8 8) u22 22),Z5407,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u101 Z2304 101),(R (R Z6643 u44 44) u108 108),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2949 57),Z7200,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4762 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1426 91),Z5735,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2450,Z6782,Z2450,Z2450⟩,⟨Z3202,(R (R Z7468 u44 44) u108 108),Z3202,Z3202⟩⟩,⟨⟨Z734,(R (R Z4858 u8 8) u72 72),Z734,Z734⟩,⟨Z1621,Z6058,Z1621,Z1621⟩,⟨Z2662,Z6900,Z2662,Z2662⟩,⟨Z3314,Z7721,Z3314,Z3314⟩⟩⟩,⟨⟨⟨Z88,Z3614,(R Z7849 u116 116),Z88⟩,⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),Z5179,(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22)⟩,⟨(R Z2032 u38 38),Z6498,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨Z2868,Z7110,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z434 65),Z3841,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5438 u22 22),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2355 u38 38),(R Z6675 u116 116),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7264,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u77 Z647 77),(R (R Z4791 u8 8) u72 72),(R u77 Z647 77),(R u77 Z647 77)⟩,⟨Z1507,Z5839,Z1507,Z1507⟩,⟨Z2485,Z6830,Z2485,Z2485⟩,⟨Z3240,(R Z7485 u116 116),Z3240,Z3240⟩⟩,⟨⟨Z768,(R (R Z4887 u8 8) u72 72),Z768,Z768⟩,⟨Z1649,Z6098,Z1649,Z1649⟩,⟨(R u101 Z2732 101),Z6943,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3355,(R Z7783 u116 116),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3670,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1150 21),(R Z5325 u22 22),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u121 Z2096 121),Z6584,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2894,Z7142,Z2894,Z2894⟩⟩,⟨⟨Z485,Z3888,Z485,Z485⟩,⟨(R Z1358 u82 82),(R Z5489 u22 22),(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨(R Z2381 u102 102),Z6720,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u57 Z3106 57),Z7280,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z686,(R (R (R Z4809 u8 8) u22 22) u72 72),Z686,Z686⟩,⟨Z1541,Z5958,Z1541,Z1541⟩,⟨(R u18 Z2559 18),Z6858,(R u18 Z2559 18),(R u18 Z2559 18)⟩,⟨Z3269,(R (R Z7667 u44 44) u108 108),Z3269,Z3269⟩⟩,⟨⟨Z809,(R Z4906 u22 22),Z809,Z809⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z6158,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2783,Z7004,Z2783,Z2783⟩,⟨Z3403,(R (R (R Z7799 u44 44) u108 108) u116 116),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3746,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1195 u85 85),Z5366,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2181,(R Z6614 u116 116),Z2181,Z2181⟩,⟨(R u121 Z2932 121),(R Z7159 u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4740 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1393 91),Z5545,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2421,Z6742,Z2421,Z2421⟩,⟨Z3172,Z7439,Z3172,Z3172⟩⟩,⟨⟨(R u77 Z707 77),(R (R Z4831 u8 8) u72 72),(R u77 Z707 77),(R u77 Z707 77)⟩,⟨(R u27 Z1571 27),(R (R Z6004 u44 44) u108 108),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2645 u116 116),(R Z6874 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3289,Z7697,Z3289,Z3289⟩⟩,⟨⟨(R (R u18 (R Z906 u17 17) 18) u22 22),Z4989,(R (R u18 (R Z906 u17 17) 18) u22 22),(R (R u18 (R Z906 u17 17) 18) u22 22)⟩,⟨(R Z1815 u97 97),Z6308,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2810,(R (R Z7020 u44 44) u108 108),Z2810,Z2810⟩,⟨Z3489,Z7815,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3577,Z7835,(R u1 Z36 1)⟩,⟨(R u18 Z1003 18),(R Z5092 u22 22),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R u37 Z1959 37),Z6463,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2856 u103 103),(R Z7049 u116 116),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3818,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1232,Z5411,Z1232,Z1232⟩,⟨(R u101 Z2313 101),(R (R Z6647 u44 44) u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2953 57),Z7233,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z596,(R (R Z4766 u8 8) u72 72),Z596,Z596⟩,⟨(R u91 Z1430 91),Z5745,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2464,Z6787,Z2464,Z2464⟩,⟨Z3206,(R (R Z7472 u44 44) u108 108),Z3206,Z3206⟩⟩,⟨⟨(R Z750 u13 13),(R (R Z4864 u8 8) u72 72),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1628,Z6070,Z1628,Z1628⟩,⟨Z2666,Z6908,Z2666,Z2666⟩,⟨Z3319,Z7771,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),Z5187,(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨(R (R Z2037 u8 8) u38 38),(R (R Z6507 u44 44) u108 108),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨Z2872,(R Z7114 u116 116),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z447 65),Z3861,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5442 u22 22),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2361,(R Z6689 u116 116),Z2361,Z2361⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7268 u116 116),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u77 Z657 77),(R (R Z4795 u8 8) u72 72),(R u77 Z657 77),(R u77 Z657 77)⟩,⟨Z1516,Z5851,Z1516,Z1516⟩,⟨(R u121 Z2516 121),(R Z6835 u116 116),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3252,(R (R Z7653 u44 44) u108 108),Z3252,Z3252⟩⟩,⟨⟨Z778,(R (R Z4891 u8 8) u72 72),Z778,Z778⟩,⟨Z1653,Z6126,Z1653,Z1653⟩,⟨(R Z2748 u85 85),Z6974,(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3373,(R Z7787 u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3692,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u21 Z1160 21),Z5333,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z2112 u97 97),Z6594,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨Z2901,Z7146,Z2901,Z2901⟩⟩,⟨⟨Z496,(R (R Z4023 u8 8) u72 72),Z496,Z496⟩,⟨(R u91 Z1380 91),(R Z5495 u22 22),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2389,Z6725,Z2389,Z2389⟩,⟨(R u57 Z3124 57),(R Z7288 u116 116),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z690,(R (R Z4813 u8 8) u72 72),Z690,Z690⟩,⟨Z1546,Z5984,Z1546,Z1546⟩,⟨(R (R Z2589 u82 82) u116 116),Z6862,(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,⟨Z3273,(R (R Z7671 u44 44) u108 108),Z3273,Z3273⟩⟩,⟨⟨Z819,Z4939,Z819,Z819⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6190,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2790,Z7008,Z2790,Z2790⟩,⟨Z3420,Z7803,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z247,Z3752,Z247,Z247⟩,⟨Z1199,Z5371,Z1199,Z1199⟩,⟨Z2207,Z6626,Z2207,Z2207⟩,⟨(R u121 Z2936 121),(R Z7167 u116 116),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4747 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1397 27),Z5574,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2430 u103 103),Z6746,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3180,Z7456,Z3180,Z3180⟩⟩,⟨⟨Z711,(R (R Z4838 u8 8) u72 72),Z711,Z711⟩,⟨(R u91 Z1585 91),(R Z6013 u116 116),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2650,(R Z6878 u116 116),Z2650,Z2650⟩,⟨Z3300,(R Z7701 u116 116),Z3300,Z3300⟩⟩,⟨⟨(R u27 Z945 27),Z5043,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1825,Z6319,Z1825,Z1825⟩,⟨Z2824,Z7025,Z2824,Z2824⟩,⟨Z3517,(R (R (R Z7819 u44 44) u108 108) u116 116),Z3517,Z3517⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39748 ok39748)
