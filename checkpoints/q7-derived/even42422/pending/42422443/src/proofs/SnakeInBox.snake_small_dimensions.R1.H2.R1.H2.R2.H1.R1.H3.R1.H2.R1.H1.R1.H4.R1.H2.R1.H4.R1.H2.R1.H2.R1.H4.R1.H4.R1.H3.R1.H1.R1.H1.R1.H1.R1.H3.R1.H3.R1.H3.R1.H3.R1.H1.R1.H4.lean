import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s27120 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1026907585788018718) (lf 57349) (lf 57349)) (node (lf 1466535) (lf 1135043460572610680) (lf 1466535) (lf 1466535)) (node (lf 17181712604) (lf 9445615755937240875034) (lf 17181712604) (lf 17181712604)) (lf 114852675792889672658288700)) (node (node (lf 12147990681) (lf 1116999922052169780) (lf 12147990681) (lf 12147990681)) (node (lf 4228341791) (lf 135805658841148) (lf 4228341791) (lf 4228341791)) (node (lf 66527500738601) (lf 127556503011396) (lf 66527500738601) (lf 66527500738601)) (lf 141303956119745)) (node (node (lf 122056462254230) (lf 138553498624124) (lf 122056462254230) (lf 122056462254230)) (node (lf 1925325) (lf 13153894412) (lf 1925325) (lf 1925325)) (node (lf 9298226494919463764140) (lf 9445777908613570691140) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3547567)) (node (node (lf 15637749925) (lf 9298275991627431346204) (lf 15637749925) (lf 15637749925)) (node (lf 1108007568553951382) (lf 491534) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8121131109) (lf 3219847))) (node (node (node (lf 1335443) (lf 1026913083346157608) (lf 1335443) (lf 1335443)) (node (lf 8120639513) (lf 122057803939852) (lf 8120639513) (lf 8120639513)) (node (lf 130307766132963) (lf 108862657576996) (lf 130307766132963) (lf 130307766132963)) (lf 115457138711704186634747966)) (node (node (lf 14429659287) (lf 109964250579008) (lf 14429659287) (lf 14429659287)) (node (lf 4362575929) (lf 1112516664597741638) (lf 4362575929) (lf 4362575929)) (node (lf 132506789388489) (lf 122060555403356) (lf 132506789388489) (lf 132506789388489)) (lf 3260685)) (node (node (lf 1351717) (lf 1144040762276560998) (lf 1351717) (lf 1351717)) (node (lf 1695823) (lf 990899676335603724) (lf 1695823) (lf 1695823)) (node (lf 9372026984762366017742) (lf 8781695123058330501190) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3211601)) (node (node (lf 1360147564766552102) (lf 8855473075661373751336) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 6376087635) (lf 990899676335603726) (lf 6376087635) (lf 6376087635)) (lf 16443547861) (lf 702645114081869848))) (node (node (node (lf 13356032135) (lf 1026915282369413164) (lf 13356032135) (lf 13356032135)) (node (lf 104466155454618) (lf 1112516661644951578) (lf 104466155454618) (lf 104466155454618)) (node (lf 9003074085041039229124) (lf 8191237164420267802660) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 9408965512754617893054)) (node (node (lf 102815008776339) (lf 125357748478052) (lf 102815008776339) (lf 102815008776339)) (node (lf 1459221260487139394) (lf 108856348885004) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 8255283307) (lf 1153029265336860732) (lf 8255283307) (lf 8255283307)) (lf 3326241)) (node (node (lf 1026915284316102818) (lf 900812294920142876) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 184725470322766) (lf 129749620490252) (lf 184725470322766) (lf 184725470322766)) (node (lf 111225898279995991999184976) (lf 9445804943405474496604) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3318163)) (node (node (lf 16174817453) (lf 9150422825756193669166) (lf 16174817453) (lf 16174817453)) (node (lf 1567320846287716436) (lf 130849266335758) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 113643749955258445950943288) (lf 1144021517937393688))) (node (node (node (lf 9961448981879698046982) (lf 1035935128356700206) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 68723839311925) (lf 1466448) (lf 68723839311925) (lf 68723839311925)) (node (lf 131407143526599) (lf 8781650068370359042084) (lf 131407143526599) (lf 131407143526599)) (lf 141304359002361)) (node (node (lf 6241624093) (lf 1135023667417153620) (lf 6241624093) (lf 6241624093)) (node (lf 7896134315035445444742) (lf 1044919782924828684) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13429734148749317144620) (lf 999906875724660804) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3408183)) (node (node (lf 57728185999397) (lf 1008911880116764700) (lf 57728185999397) (lf 57728185999397)) (node (lf 14832804051) (lf 1153052355081388044) (lf 14832804051) (lf 14832804051)) (lf 111830139851395718072385586) (lf 3309935)) (node (node (lf 93091568025198314593337380) (lf 1144037463540351040) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 69825364418591) (lf 8191093043734633545754) (lf 69825364418591) (lf 69825364418591)) (lf 16980598971) (lf 963856091493089308)))) (node (node (node (node (lf 90119) (lf 1135014319085289502) (lf 90119) (lf 90119)) (node (lf 2023615) (lf 9150666049822886068324) (lf 2023615) (lf 2023615)) (node (lf 15369789603) (lf 1044919782925271066) (lf 15369789603) (lf 15369789603)) (lf 141304224719085)) (node (node (lf 98966516727954) (lf 109964250529850) (lf 98966516727954) (lf 98966516727954)) (node (lf 12953575611) (lf 999906881429028932) (lf 12953575611) (lf 12953575611)) (node (lf 13282196226605860028456) (lf 13288210502) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 9482770506746634698944)) (node (node (lf 2080612377) (lf 1035953271707844708) (lf 2080612377) (lf 2080612377)) (node (lf 1925327) (lf 14898937868) (lf 1925327) (lf 1925327)) (node (lf 62129856929839) (lf 999907975236288582) (lf 62129856929839) (lf 62129856929839)) (lf 3260741)) (node (node (lf 15637881001) (lf 900814494748737576) (lf 15637881001) (lf 15637881001)) (node (lf 8120885333) (lf 14764703758) (lf 8120885333) (lf 8120885333)) (lf 8389566549) (lf 3539325))) (node (node (node (lf 2483134469) (lf 1116999921246863400) (lf 2483134469) (lf 2483134469)) (node (lf 12416622745) (lf 135805658841100) (lf 12416622745) (lf 12416622745)) (node (lf 130307497681061) (lf 127554355527716) (lf 130307497681061) (lf 130307497681061)) (lf 141304358985951)) (node (node (lf 14429708439) (lf 123158390112320) (lf 14429708439) (lf 14429708439)) (node (lf 17248559289) (lf 129754385449040) (lf 17248559289) (lf 17248559289)) (node (lf 136905372803273) (lf 127558247841886) (lf 136905372803273) (lf 136905372803273)) (lf 3211535)) (node (node (lf 55528894308389) (lf 1144046259834699888) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436465167) (lf 1071964470836232204) (lf 5436465167) (lf 5436465167)) (node (lf 9372026984762097385646) (lf 1062970465587003472) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3342673)) (node (node (lf 11745468585) (lf 7084360466799689891884) (lf 11745468585) (lf 11745468585)) (node (lf 14967087323) (lf 1071964470836232206) (lf 14967087323) (lf 14967087323)) (lf 991351) (lf 878300893584719896))) (node (node (node (lf 1384601) (lf 1116987274916986924) (lf 1384601) (lf 1384601)) (node (lf 35738222026805) (lf 882803944261713956) (lf 35738222026805) (lf 35738222026805)) (node (lf 9003074083391570215076) (lf 891802891542118436) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 70927023841345)) (node (node (lf 8043618172539944263818) (lf 131954818703472) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 954875284611965122) (lf 127550328258572) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 16846266603) (lf 1044956066809086012) (lf 16846266603) (lf 16846266603)) (lf 3424553)) (node (node (lf 1368103) (lf 9150341751067296202780) (lf 1368103) (lf 1368103)) (node (lf 5839167571) (lf 1062970465587003404) (lf 5839167571) (lf 5839167571)) (node (lf 141303419363565) (lf 9445795937305731367006) (lf 141303419363565) (lf 141303419363565)) (lf 3457381)) (node (node (lf 1974465) (lf 9298023803242437673012) (lf 1974465) (lf 1974465)) (node (lf 139103322218709) (lf 1044957166320730126) (lf 139103322218709) (lf 139103322218709)) (lf 9445854497302812360888) (lf 878294296783290396))) (node (node (node (lf 1204243) (lf 1135014320159031342) (lf 1204243) (lf 1204243)) (node (lf 33538661785629) (lf 14765416540) (lf 33538661785629) (lf 33538661785629)) (node (lf 9076843046387410583718) (lf 13288128572) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 141304358969537)) (node (node (lf 1302559) (lf 1026938375871692886) (lf 1302559) (lf 1302559)) (node (lf 128106595147973) (lf 11006148620) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127639781) (lf 1153029265336959044) (lf 139104127639781) (lf 139104127639781)) (lf 3326265)) (node (node (lf 10920940896786378440740) (lf 1117002669220626460) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 16443482325) (lf 84667764260878) (lf 16443482325) (lf 16443482325)) (lf 2007219) (lf 3359091)) (node (node (lf 16443154597) (lf 1080989268317175908) (lf 16443154597) (lf 16443154597)) (node (lf 123710025162911) (lf 10335420442) (lf 123710025162911) (lf 123710025162911)) (lf 16846119099) (lf 1026906486276390940)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878300894658461736) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4362543157) (lf 135800692178956) (lf 4362543157) (lf 4362543157)) (node (lf 59930162520133) (lf 8707854079378573721626) (lf 59930162520133) (lf 59930162520133)) (lf 9445872513900345131228)) (node (node (lf 116560313417880) (lf 1026927929907249210) (lf 116560313417880) (lf 116560313417880)) (node (lf 12819325103) (lf 1071964470836232243) (lf 12819325103) (lf 12819325103)) (node (lf 128108608659625) (lf 130855172161606) (lf 128108608659625) (lf 128108608659625)) (lf 3227907)) (node (node (lf 1297071879068287000) (lf 1117018065000661092) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 1925339) (lf 17180917772) (lf 1925339) (lf 1925339)) (node (lf 69826438324271) (lf 1153030364848586822) (lf 69826438324271) (lf 69826438324271)) (lf 3211591)) (node (node (lf 59926403915789) (lf 123158725460008) (lf 59926403915789) (lf 59926403915789)) (node (lf 189124053745748) (lf 15972810766) (lf 189124053745748) (lf 189124053745748)) (lf 7852433461) (lf 3441023))) (node (node (node (lf 1543626759) (lf 810742500255236140) (lf 1543626759) (lf 1543626759)) (node (lf 16711622825) (lf 135805256138766) (lf 16711622825) (lf 16711622825)) (node (lf 130307766132901) (lf 882795691481989156) (lf 130307766132901) (lf 130307766132901)) (lf 141304358756543)) (node (node (lf 466969) (lf 1080971125838446656) (lf 466969) (lf 466969)) (node (lf 581699) (lf 1112516666074136668) (lf 581699) (lf 581699)) (node (lf 9150666052579048063176) (lf 130857453863016) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3424531)) (node (node (lf 125905424130211) (lf 6198808653873847435288) (lf 125905424130211) (lf 125905424130211)) (node (lf 7449862223) (lf 999907975236206604) (lf 7449862223) (lf 7449862223)) (node (lf 70926084202605) (lf 1071984262045827152) (lf 70926084202605) (lf 70926084202605)) (lf 3178845)) (node (node (lf 16174669993) (lf 7084387488397454164012) (lf 16174669993) (lf 16174669993)) (node (lf 14967070931) (lf 999907975236206606) (lf 14967070931) (lf 14967070931)) (lf 2040055) (lf 963877532842246168))) (node (node (node (lf 106507) (lf 1144021519279570988) (lf 106507) (lf 106507)) (node (lf 33539064504365) (lf 90167940087844) (lf 33539064504365) (lf 33539064504365)) (node (lf 61029942616135) (lf 1044925280483409956) (lf 61029942616135) (lf 61029942616135)) (lf 70926889590897)) (node (node (lf 1946378253) (lf 139651400097918) (lf 1946378253) (lf 1946378253)) (node (lf 1630279) (lf 738675003700232204) (lf 1630279) (lf 1630279)) (node (lf 68727060930667) (lf 1071984262045827132) (lf 68727060930667) (lf 68727060930667)) (lf 3440943)) (node (node (lf 11342766243) (lf 900814493943431196) (lf 11342766243) (lf 11342766243)) (node (lf 14430134419) (lf 1062971565098647564) (lf 14430134419) (lf 14430134419)) (lf 17248952559) (lf 3457383)) (node (node (lf 483379) (lf 1135030263480287284) (lf 483379) (lf 483379)) (node (lf 9298167940976811344076) (lf 1071984262045827086) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 2056315) (lf 878300893853155356))) (node (node (node (lf 1728659) (lf 109964250480692) (lf 1728659) (lf 1728659)) (node (lf 95509714830349899919622172) (lf 15972810803) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 62129454243941) (lf 15570108476) (lf 62129454243941) (lf 62129454243941)) (lf 141304224751857)) (node (node (lf 2080563215) (lf 1135024766928781398) (lf 2080563215) (lf 2080563215)) (node (lf 127556839325892) (lf 90165322481676) (lf 127556839325892) (lf 127556839325892)) (node (lf 139104396091565) (lf 8781641078763290329156) (lf 139104396091565) (lf 139104396091565)) (lf 3473723)) (node (node (lf 128104447402149) (lf 1135030261869674524) (lf 128104447402149) (lf 128104447402149)) (node (lf 5839151175) (lf 882795691481792526) (lf 5839151175) (lf 5839151175)) (lf 2056419) (lf 3252619)) (node (node (lf 516135) (lf 1117024662405972080) (lf 516135) (lf 516135)) (node (lf 9371954918371161194702) (lf 882790193923850266) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 68727732019293) (lf 1116999920441557020)))) (node (node (node (node (lf 1597575) (lf 109964250382376) (lf 1597575) (lf 1597575)) (node (lf 4362543145) (lf 107764152565772) (lf 4362543145) (lf 4362543145)) (node (lf 64328745918533) (lf 8781713113267584204826) (lf 64328745918533) (lf 64328745918533)) (lf 1139548161054703836)) (node (node (lf 5838725143) (lf 1116999922454822970) (lf 5838725143) (lf 5838725143)) (node (lf 17114325167) (lf 108863664291910) (lf 17114325167) (lf 17114325167)) (node (lf 136904835915977) (lf 15570108496) (lf 136904835915977) (lf 136904835915977)) (lf 3383707)) (node (node (lf 158333969596440) (lf 1144039662764933220) (lf 158333969596440) (lf 158333969596440)) (node (lf 14832738501) (lf 127550328635404) (lf 14832738501) (lf 14832738501)) (node (lf 140203907735783) (lf 8560289158177139441734) (lf 140203907735783) (lf 140203907735783)) (lf 3162443)) (node (node (lf 1433647) (lf 1117002670025932840) (lf 1433647) (lf 1433647)) (node (lf 189124053729304) (lf 120952453562382) (lf 189124053729304) (lf 189124053729304)) (lf 16712114357) (lf 3277185))) (node (node (node (lf 1237127) (lf 109962706640940) (lf 1237127) (lf 1237127)) (node (lf 11584834534455804051482) (lf 98416625942554) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 134706081079493) (lf 1071946878650122276) (lf 134706081079493) (lf 134706081079493)) (lf 9445881521099734106334)) (node (node (lf 32437673631771) (lf 116561655914580) (lf 32437673631771) (lf 32437673631771)) (node (lf 1630403) (lf 90162369511436) (lf 1630403) (lf 1630403)) (node (lf 9150666052579047833768) (lf 891820483057057852) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3326235)) (node (node (lf 125905692598437) (lf 1008922874964770840) (lf 125905692598437) (lf 125905692598437)) (node (lf 16040714439) (lf 1153030364848504844) (lf 16040714439) (lf 16040714439)) (node (lf 70926084186217) (lf 8707863122861712195676) (lf 70926084186217) (lf 70926084186217)) (lf 3342685)) (node (node (lf 12953428137) (lf 9298023798844391161900) (lf 12953428137) (lf 12953428137)) (node (lf 16846119067) (lf 1153030364848504846) (lf 16846119067) (lf 16846119067)) (lf 2039929) (lf 1035935126880305176))) (node (node (node (lf 1206980094170578948) (lf 109964250431534) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 68723570860077) (lf 16577495108) (lf 68723570860077) (lf 68723570860077)) (node (lf 128108608643271) (lf 8191345250811324891172) (lf 128108608643271) (lf 128108608643271)) (lf 14167680482238421467200)) (node (node (lf 51129237069837) (lf 1035944475614822484) (lf 51129237069837) (lf 51129237069837)) (node (lf 127008023060679) (lf 891797393312530444) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129722662957) (lf 8707755023276515573828) (lf 62129722662957) (lf 62129722662957)) (lf 3424565)) (node (node (lf 15503581351) (lf 900818891990007836) (lf 15503581351) (lf 15503581351)) (node (lf 6241820741) (lf 1071984262045827084) (lf 6241820741) (lf 6241820741)) (lf 17248952553) (lf 3195245)) (node (node (lf 1532083) (lf 1080973874617516096) (lf 1532083) (lf 1532083)) (node (lf 9298154428528259072156) (lf 738675005310926874) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 8523833435) (lf 878307490923020316))) (node (node (node (lf 10537345171) (lf 1026919680415924276) (lf 10537345171) (lf 10537345171)) (node (lf 4362592303) (lf 107760126033980) (lf 4362592303) (lf 4362592303)) (node (lf 62129454243881) (lf 108864805060676) (lf 62129454243881) (lf 62129454243881)) (lf 141304224686273)) (node (node (lf 52228882915343) (lf 126458871177318) (lf 52228882915343) (lf 52228882915343)) (node (lf 12175328519692063621130) (lf 1062939679260966924) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 9298240007368016167116) (lf 8781650085962545086532) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3375425)) (node (node (lf 1384613) (lf 9150611967044938924060) (lf 1384613) (lf 1384613)) (node (lf 122609976631447) (lf 999889283538255886) (lf 122609976631447) (lf 122609976631447)) (lf 1728691) (lf 3449251)) (node (node (lf 1515687) (lf 9150621006130030886998) (lf 1515687) (lf 1515687)) (node (lf 141302345490653) (lf 1071941381091983386) (lf 141302345490653) (lf 141302345490653)) (lf 68727329366109) (lf 878294296917508126))))) (node (node (node (node (node (lf 90117) (lf 1026927928028200990) (lf 90117) (lf 90117)) (node (lf 1466519) (lf 1144050659827368056) (lf 1466519) (lf 1466519)) (node (lf 6913040483) (lf 8707755000186771390490) (lf 6913040483) (lf 6913040483)) (lf 141304224768237)) (node (node (lf 14295474329) (lf 1135014320561684532) (lf 14295474329) (lf 14295474329)) (node (lf 4228243487) (lf 1112497972765573188) (lf 4228243487) (lf 4228243487)) (node (lf 66528037642281) (lf 129755526299716) (lf 66528037642281) (lf 66528037642281)) (lf 141303419248833)) (node (node (lf 999903581552459926) (lf 138553499082876) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1679499) (lf 13288128524) (lf 1679499) (lf 1679499)) (node (lf 9298240007367613317292) (lf 8781713136357328388164) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3178821)) (node (node (lf 1515689) (lf 9372080982320913285148) (lf 1515689) (lf 1515689)) (node (lf 1108003719927611542) (lf 13153894414) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8121131093) (lf 3391869))) (node (node (node (lf 1597587) (lf 1026927928699289640) (lf 1597587) (lf 1597587)) (node (lf 94300641436780481642561560) (lf 135804584968204) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 128108474425541) (lf 11006509092) (lf 128108474425541) (lf 128108474425541)) (lf 115457138711704186634616894)) (node (node (lf 10671546515) (lf 954870336271843392) (lf 10671546515) (lf 10671546515)) (node (lf 8657575997) (lf 120952453726259) (lf 8657575997) (lf 8657575997)) (node (lf 136904835899593) (lf 127558113624156) (lf 136904835899593) (lf 136904835899593)) (lf 3293453)) (node (node (lf 29140078338083) (lf 1117024658312331376) (lf 29140078338083) (lf 29140078338083)) (node (lf 5436465223) (lf 999906875724562444) (lf 5436465223) (lf 5436465223)) (node (lf 9372026984762366017710) (lf 8781713137456840015942) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3244369)) (node (node (lf 16040452263) (lf 9150620980841263448104) (lf 16040452263) (lf 16040452263)) (node (lf 8255168603) (lf 999906875724562446) (lf 8255168603) (lf 8255168603)) (lf 16443547829) (lf 878287699444989976))) (node (node (node (lf 1253511) (lf 1026927928967725100) (lf 1253511) (lf 1253511)) (node (lf 137451705688242) (lf 1062947928685772826) (lf 137451705688242) (lf 137451705688242)) (node (lf 9003074085041039229092) (lf 8707745998485074772004) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 2105473)) (node (node (lf 120409073901723) (lf 125357748936804) (lf 120409073901723) (lf 120409073901723)) (node (lf 1459212463387459588) (lf 5368823820) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 13355992209000642732130) (lf 990900775847247932) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3309861)) (node (node (lf 1026919682362613922) (lf 8412471988117571960860) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 184725470322766) (lf 140746078945292) (lf 184725470322766) (lf 184725470322766)) (node (lf 13577380161132323242088) (lf 8707908159957497610334) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3342687)) (node (node (lf 1974445) (lf 7084387492795500675124) (lf 1974445) (lf 1974445)) (node (lf 1567303803656110108) (lf 1044956066809085966) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 141303956283625) (lf 711654512359882780))) (node (node (node (lf 9961593097067773902854) (lf 1080971124630487086) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 35738221912093) (lf 974928) (lf 35738221912093) (lf 35738221912093)) (node (lf 131407143297191) (lf 8781713118765142343716) (lf 131407143297191) (lf 131407143297191)) (lf 141304359002337)) (node (node (lf 51131384569869) (lf 1144030866671910996) (lf 51131384569869) (lf 51131384569869)) (node (lf 8486430125394151096454) (lf 1062934181702746124) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13429788193594314407980) (lf 1044942872669454404) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3424567)) (node (node (lf 1333096278779019300) (lf 123158725361692) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 14295916741) (lf 738675003700232206) (lf 14295916741) (lf 14295916741)) (lf 2023669) (lf 3441009)) (node (node (lf 11363716799950966136882) (lf 131956429357168) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12913148743045081579550) (lf 8707601877799440515098) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 17114816747) (lf 963877533110681628)))) (node (node (node (node (lf 155655) (lf 1144001176099864606) (lf 155655) (lf 155655)) (node (lf 1368215) (lf 9150666050922397696102) (lf 1368215) (lf 1368215)) (node (lf 15504007331) (lf 1062934181703188506) (lf 15504007331) (lf 15504007331)) (lf 141304224719069)) (node (node (lf 116558702772370) (lf 954865384912748602) (lf 116558702772370) (lf 116558702772370)) (node (lf 12953575599) (lf 1044942877702815812) (lf 12953575599) (lf 12953575599)) (node (lf 132506789404901) (lf 120959567364166) (lf 132506789404901) (lf 132506789404901)) (lf 9482770504547611443392)) (node (node (lf 4362330141) (lf 1080989264223535204) (lf 4362330141) (lf 4362330141)) (node (lf 1695883) (lf 15570108428) (lf 1695883) (lf 1695883)) (node (lf 69826572574823) (lf 1044943972181082182) (lf 69826572574823) (lf 69826572574823)) (lf 3293509)) (node (node (lf 1417261) (lf 900818892795314216) (lf 1417261) (lf 1417261)) (node (lf 5839167513) (lf 14898937870) (lf 5839167513) (lf 5839167513)) (lf 8389566517) (lf 3359103))) (node (node (node (lf 4630618117) (lf 1135014319756378152) (lf 4630618117) (lf 4630618117)) (node (lf 16711622837) (lf 417806) (lf 16711622837) (lf 16711622837)) (node (lf 125909316706469) (lf 129753378816036) (lf 125909316706469) (lf 125909316706469)) (lf 141304358985919)) (node (node (lf 14429642887) (lf 1026926277485690944) (lf 14429642887) (lf 14429642887)) (node (lf 140750441922744) (lf 135805524607056) (lf 140750441922744) (lf 140750441922744)) (node (lf 136905372803241) (lf 129757271130206) (lf 136905372803241) (lf 136905372803241)) (lf 3244303)) (node (node (lf 55528894341157) (lf 1135043458626453624) (lf 55528894341157) (lf 55528894341157)) (node (lf 6375989319) (lf 1153029265336860684) (lf 6375989319) (lf 6375989319)) (node (lf 9372022478413690945710) (lf 1071977664975962192) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3424597)) (node (node (lf 1433773) (lf 900818893063749676) (lf 1433773) (lf 1433773)) (node (lf 14832853203) (lf 1153029265336860686) (lf 14832853203) (lf 14832853203)) (lf 1040503) (lf 878307490654584856))) (node (node (node (lf 1646745) (lf 1116999921515298860) (lf 1646745) (lf 1646745)) (node (lf 35738222026797) (lf 1112496871106445348) (lf 35738222026797) (lf 35738222026797)) (node (lf 9003074085041038983332) (lf 9445624768634053771300) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 70927023808625)) (node (node (lf 8043618171440365453450) (lf 136352864755832) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1026932878649893058) (lf 129749619949580) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16040943843) (lf 1062970465587003452) (lf 16040943843) (lf 16040943843)) (lf 3457321)) (node (node (lf 3154452519) (lf 6641602571436743295004) (lf 3154452519) (lf 3154452519)) (node (lf 6107603027) (lf 1071977664975962124) (lf 6107603027) (lf 6107603027)) (node (lf 16175194349) (lf 8781713156148537688168) (lf 16175194349) (lf 16175194349)) (lf 3359079)) (node (node (lf 1080969475363537064) (lf 123158725558324) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 123709890928797) (lf 1062971565098647566) (lf 123709890928797) (lf 123709890928797)) (lf 1153058410315284664) (lf 774704907143184412))) (node (node (node (lf 10109185075051814371347) (lf 1144021519413788718) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 68723570810925) (lf 15570108467) (lf 68723570810925) (lf 68723570810925)) (node (lf 9076870068535266164902) (lf 655420) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 141304358904033)) (node (node (lf 2080595991) (lf 1035945575126450262) (lf 2080595991) (lf 2080595991)) (node (lf 13490512069) (lf 90163980304396) (lf 13490512069) (lf 13490512069)) (node (lf 139104396091621) (lf 8191345268403510935620) (lf 139104396091621) (lf 139104396091621)) (lf 3359035)) (node (node (lf 1333122668064743462) (lf 1135017067730141212) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 16443416773) (lf 1062934181702746126) (lf 16443416773) (lf 16443416773)) (lf 2056439) (lf 3391859)) (node (node (lf 1098979476296319140) (lf 1117018065336205412) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 140202833862815) (lf 120956614574106) (lf 140202833862815) (lf 140202833862815)) (lf 9372081034554964132026) (lf 1026927927893983260)))) (node (node (node (node (lf 1138823) (lf 878304193193394216) (lf 1138823) (lf 1138823)) (node (lf 3825639465) (lf 417804) (lf 3825639465) (lf 3825639465)) (node (lf 59930430971973) (lf 8781641055673546145818) (lf 59930430971973) (lf 59930430971973)) (lf 1153060609606975724)) (node (node (lf 1237015) (lf 1035935129162006586) (lf 1237015) (lf 1237015)) (node (lf 12819325087) (lf 1071964475467087940) (lf 12819325087) (lf 12819325087)) (node (lf 136905372803303) (lf 140750776959046) (lf 136905372803303) (lf 136905372803303)) (lf 3252619)) (node (node (lf 158331687895064) (lf 1135032459752079460) (lf 158331687895064) (lf 158331687895064)) (node (lf 1794187) (lf 107756703416332) (lf 1794187) (lf 1794187)) (node (lf 69826438291503) (lf 8560280150977884684358) (lf 69826438291503) (lf 69826438291503)) (lf 3227975)) (node (node (lf 59927477723149) (lf 1026930677478359080) (lf 59927477723149) (lf 59927477723149)) (node (lf 189121772027928) (lf 17180917774) (lf 189121772027928) (lf 189121772027928)) (lf 16980582645) (lf 3473791))) (node (node (node (lf 2617368583) (lf 878300894926897196) (lf 2617368583) (lf 2617368583)) (node (lf 16711622809) (lf 806234503587856410) (lf 16711622809) (lf 16711622809)) (node (lf 134705812644037) (lf 891802890870947876) (lf 134705812644037) (lf 134705812644037)) (lf 140204578824415)) (node (node (lf 1253527) (lf 1116999922857476160) (lf 1253527) (lf 1253527)) (node (lf 680003) (lf 1062970470351863900) (lf 680003) (lf 680003)) (node (lf 9150666052579048063144) (lf 130857722298476) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3162395)) (node (node (lf 99517413499043) (lf 1008892088638734360) (lf 99517413499043) (lf 99517413499043)) (node (lf 6375989263) (lf 1044943972181000204) (lf 6375989263) (lf 6375989263)) (node (lf 62129856946257) (lf 1071986461069115472) (lf 62129856946257) (lf 62129856946257)) (lf 3195229)) (node (node (lf 1581231) (lf 900822191598682156) (lf 1581231) (lf 1581231)) (node (lf 16846151899) (lf 1044943972181000206) (lf 16846151899) (lf 16846151899)) (lf 2089207) (lf 123158389784600))) (node (node (node (lf 122891) (lf 878300895061114926) (lf 122891) (lf 122891)) (node (lf 33539064504349) (lf 999897534573559844) (lf 33539064504349) (lf 33539064504349)) (node (lf 57731273252903) (lf 1062939679261327396) (lf 57731273252903) (lf 57731273252903)) (lf 70926889590849)) (node (node (lf 4093878299) (lf 123159530987604) (lf 4093878299) (lf 4093878299)) (node (lf 12027736550504854511682) (lf 10334978060) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 68726792478821) (lf 891820483728162884) (lf 68726792478821) (lf 68726792478821)) (lf 3457327)) (node (node (lf 11342766215) (lf 9297933718055750565916) (lf 11342766215) (lf 11342766215)) (node (lf 8043744303020015894674) (lf 1071978764487606284) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 141303419347177) (lf 3539303)) (node (node (lf 417827) (lf 9298023806540972556346) (lf 417827) (lf 417827)) (node (lf 8265136760400524181660) (lf 1071986461069115406) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 8523849851) (lf 837755301926486044))) (node (node (node (lf 10403111059) (lf 963877534721294388) (lf 10403111059) (lf 10403111059)) (node (lf 95509714830349899516968988) (lf 17180917811) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 66527500755045) (lf 15838576700) (lf 66527500755045) (lf 66527500755045)) (lf 141304224751841)) (node (node (lf 4228112399) (lf 1144031966183538774) (lf 4228112399) (lf 4228112399)) (node (lf 745551) (lf 990882084149297164) (lf 745551) (lf 745551)) (node (lf 139104127590605) (lf 9445723865418042146884) (lf 139104127590605) (lf 139104127590605)) (lf 3522875)) (node (node (lf 1384615) (lf 1144037461124431900) (lf 1384615) (lf 1384615)) (node (lf 6376054855) (lf 891802890870751246) (lf 6376054855) (lf 6376054855)) (lf 2056403) (lf 3375481)) (node (node (lf 93696104730989123072213014) (lf 1008923978502946900) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8265145767599913156766) (lf 990876586591354906) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70926889492573) (lf 1135014318951071772)))) (node (node (node (node (lf 1204363) (lf 954870334661230632) (lf 1204363) (lf 1204363)) (node (lf 4362543129) (lf 108856349188108) (lf 4362543129) (lf 4362543129)) (node (lf 59930162274341) (lf 9445795899922336022554) (lf 59930162274341) (lf 59930162274341)) (lf 1153060609204256988)) (node (node (lf 10268893331) (lf 1135014320964337722) (lf 10268893331) (lf 10268893331)) (node (lf 17114325151) (lf 135802974240838) (lf 17114325151) (lf 17114325151)) (node (lf 136904835915945) (lf 15838576720) (lf 136904835915945) (lf 136904835915945)) (lf 3178765)) (node (node (lf 11208532131) (lf 1080990367493259366) (lf 11208532131) (lf 11208532131)) (node (lf 15906480325) (lf 130849266171916) (lf 15906480325) (lf 15906480325)) (node (lf 132507192058031) (lf 8707863110767084290118) (lf 132507192058031) (lf 132507192058031)) (lf 3195211)) (node (node (lf 61026049777679) (lf 8486529186987256873000) (lf 61026049777679) (lf 61026049777679)) (node (lf 1794139) (lf 127550328635406) (lf 1794139) (lf 1794139)) (lf 16980549861) (lf 3309953))) (node (node (node (lf 1368199) (lf 109964250415148) (lf 1368199) (lf 1368199)) (node (lf 11585104751533025091634) (lf 882803943590625306) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 134706081079461) (lf 7305793448880598712356) (lf 134706081079461) (lf 134706081079461)) (lf 9445881521099734106302)) (node (node (lf 85231410240267290920763402) (lf 117661167542358) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1728707) (lf 114700) (lf 1728707) (lf 1728707)) (node (lf 9150666052578913616040) (lf 990899676335603772) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3178785)) (node (node (lf 125906229469349) (lf 1008923974476415000) (lf 125906229469349) (lf 125906229469349)) (node (lf 16040845519) (lf 120952453726220) (lf 16040845519) (lf 16040845519)) (node (lf 62129722695761) (lf 8781650099156684619868) (lf 62129722695761) (lf 62129722695761)) (lf 3162463)) (node (node (lf 1417385) (lf 1080973873275338796) (lf 1417385) (lf 1417385)) (node (lf 1810525) (lf 120952453726222) (lf 1810525) (lf 1810525)) (lf 8121131113) (lf 1080971123154092056))) (node (node (node (lf 1206988890263601156) (lf 963877534318641198) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 68723570860061) (lf 13288128563) (lf 68723570860061) (lf 68723570860061)) (node (lf 131407277777095) (lf 8707854084876131860516) (lf 131407277777095) (lf 131407277777095)) (lf 14167680482238421401664)) (node (node (lf 51131384569883) (lf 1080980468130512980) (lf 51131384569883) (lf 51131384569883)) (node (lf 127007083520135) (lf 84667764260876) (lf 127007083520135) (lf 127007083520135)) (node (lf 68727060930605) (lf 8781541999571487998020) (lf 68727060930605) (lf 68727060930605)) (lf 3473717)) (node (node (lf 15503515783) (lf 7084387479601361141788) (lf 15503515783) (lf 15503515783)) (node (lf 7852433477) (lf 1153049056546455564) (lf 7852433477) (lf 7852433477)) (lf 1153054011731837160) (lf 3260781)) (node (node (lf 1466531) (lf 1080987068757049408) (lf 1466531) (lf 1466531)) (node (lf 9298167940976408625308) (lf 7231862351899992031258) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 8523833403) (lf 109961632899100))) (node (node (node (lf 12147957907) (lf 1026927929504596020) (lf 12147957907) (lf 12147957907)) (node (lf 4362592287) (lf 135802839924796) (lf 4362592287) (lf 4362592287)) (node (lf 66527500754985) (lf 13153992772) (lf 66527500754985) (lf 66527500754985)) (lf 141304224555201)) (node (node (lf 122606218076311) (lf 131956429316208) (lf 122606218076311) (lf 122606218076311)) (node (lf 1695949) (lf 1071946878649925644) (lf 1695949) (lf 1695949)) (node (lf 9298240007368016167084) (lf 9445732872617296904260) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3408193)) (node (node (lf 15637749925) (lf 9150620974244193681436) (lf 15637749925) (lf 15637749925)) (node (lf 118211661586583) (lf 1062939679260966926) (lf 118211661586583) (lf 118211661586583)) (lf 9224480056518695862450) (lf 3473785)) (node (node (lf 1515671) (lf 1117024664016584816) (lf 1515671) (lf 1515671)) (node (lf 15101313244) (lf 882790194729222170) (lf 15101313244) (lf 15101313244)) (lf 68726792364093) (lf 878300893987373086))))) (node (node (node (node (node (lf 155653) (lf 1080971123556745246) (lf 155653) (lf 155653)) (node (lf 1564839) (lf 8855473108646722584676) (lf 1564839) (lf 1564839)) (node (lf 15504023779) (lf 990876586591518746) (lf 15504023779) (lf 15504023779)) (lf 141304224768221)) (node (node (lf 14295670937) (lf 1144021519816441908) (lf 14295670937) (lf 14295670937)) (node (lf 8523341871) (lf 107764152664132) (lf 8523341871) (lf 8523341871)) (node (lf 13282196226605860044900) (lf 130855037943876) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 9482770506747171700960)) (node (node (lf 122058542669978) (lf 139653010710654) (lf 122058542669978) (lf 122058542669978)) (node (lf 1695939) (lf 655372) (lf 1695939) (lf 1695939)) (node (lf 1957999) (lf 9445795923012080205892) (lf 1957999) (lf 1957999)) (lf 3195205)) (node (node (lf 15637881001) (lf 1080987066475347998) (lf 15637881001) (lf 15637881001)) (node (lf 1108007568553853078) (lf 13288128526) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8121131061) (lf 3416479))) (node (node (node (lf 1597603) (lf 1035935127954047016) (lf 1597603) (lf 1597603)) (node (lf 12953526453) (lf 135805256138764) (lf 12953526453) (lf 12953526453)) (node (lf 128108474425509) (lf 120957285662756) (lf 128108474425509) (lf 128108474425509)) (lf 115457138711701987074490430)) (node (node (lf 14429642899) (lf 963877535526600768) (lf 14429642899) (lf 14429642899)) (node (lf 11806492703664705601592) (lf 127555362160720) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 136904835899561) (lf 129757136912476) (lf 136904835899561) (lf 136904835899561)) (lf 3326221)) (node (node (lf 29140078370853) (lf 1117024662070427760) (lf 29140078370853) (lf 29140078370853)) (node (lf 6376005711) (lf 1044942872669356044) (lf 6376005711) (lf 6376005711)) (node (lf 8855513644349823500462) (lf 999920069864292432) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3260753)) (node (node (lf 16040583343) (lf 9150666016837537234984) (lf 16040583343) (lf 16040583343)) (node (lf 6376087579) (lf 1044942872669356046) (lf 6376087579) (lf 6376087579)) (lf 16443416757) (lf 878294296514854936))) (node (node (node (lf 1646727) (lf 1035935128222482476) (lf 1646727) (lf 1646727)) (node (lf 1126004372998078618) (lf 11006271524) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8707908163813707907236) (lf 8781532974780047196196) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 70927023841401)) (node (node (lf 6862900449933387776138) (lf 126457260564582) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1459221259480481796) (lf 120952453185548) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040960235) (lf 1044943972181000252) (lf 16040960235) (lf 16040960235)) (lf 3375401)) (node (node (lf 1026919682631049378) (lf 8486258964412544385052) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 184725470322766) (lf 999920069864292364) (lf 184725470322766) (lf 184725470322766)) (node (lf 13577380161132323209296) (lf 8781695136252470034526) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3375461)) (node (node (lf 1581225) (lf 8855274923874838855732) (lf 1581225) (lf 1581225)) (node (lf 1567320846287716380) (lf 1062970465587003406) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 141303956185273) (lf 878288799225069596))) (node (node (node (lf 9961593105863866925062) (lf 1116988374428614702) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 68723839311917) (lf 2023504) (lf 68723839311917) (lf 68723839311917)) (node (lf 9076870068535266394310) (lf 9445795905419894161444) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 141304359002305)) (node (node (lf 14832345243) (lf 123159665205334) (lf 14832345243) (lf 14832345243)) (node (lf 8486466154191170060422) (lf 1071941381091704844) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13429788191944845590572) (lf 1062957271447371844) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3473719)) (node (node (lf 10920940896786378440740) (lf 1026930676673052700) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 134705007206597) (lf 84666422083598) (lf 134705007206597) (lf 134705007206597)) (lf 2056437) (lf 3457393)) (node (node (lf 11363716797751741530148) (lf 138553499123836) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12913288357382577569822) (lf 10335256602) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 17114816699) (lf 123155772432412)))) (node (node (node (node (lf 548871) (lf 878296496611885096) (lf 548871) (lf 548871)) (node (lf 2023575) (lf 16576004108) (lf 2023575) (lf 2023575)) (node (lf 8634112179769926238370) (lf 1071941381092147226) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141304224653533)) (node (node (lf 116560313385106) (lf 123158390063162) (lf 116560313385106) (lf 116560313385106)) (node (lf 12953575583) (lf 1112516664463523908) (lf 12953575583) (lf 12953575583)) (node (lf 136904835916005) (lf 127556637229126) (lf 136904835916005) (lf 136904835916005)) (lf 9482761497348356702400)) (node (node (lf 4362330137) (lf 1080989267981631588) (lf 4362330137) (lf 4362330137)) (node (lf 1794243) (lf 15838576652) (lf 1794243) (lf 1794243)) (node (lf 62129856897071) (lf 1062958370958999622) (lf 62129856897071) (lf 62129856897071)) (lf 3342661)) (node (node (lf 33538124849165) (lf 9297969753449839362088) (lf 33538124849165) (lf 33538124849165)) (node (lf 8120885273) (lf 15570108430) (lf 8120885273) (lf 8120885273)) (lf 7852564565) (lf 3383707))) (node (node (node (lf 4630814725) (lf 1144021519011135528) (lf 4630814725) (lf 4630814725)) (node (lf 12953526425) (lf 1466382) (lf 12953526425) (lf 12953526425)) (node (lf 134706081112293) (lf 130852890460196) (lf 134706081112293) (lf 134706081112293)) (lf 141304358887647)) (node (node (lf 7895918115861830975622) (lf 1026927930309902400) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1597507) (lf 999920075568562268) (lf 1597507) (lf 1597507)) (node (lf 132506789159081) (lf 130856782774366) (lf 132506789159081) (lf 132506789159081)) (lf 3260687)) (node (node (lf 88255274414894044026257412) (lf 1144050657881211000) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7449731143) (lf 108857020432396) (lf 7449731143) (lf 7449731143)) (node (lf 1974385) (lf 1062971565098647632) (lf 1974385) (lf 1974385)) (lf 3211609)) (node (node (lf 12953444521) (lf 8855247897879028072492) (lf 12953444521) (lf 12953444521)) (node (lf 16846135515) (lf 108857020432398) (lf 16846135515) (lf 16846135515)) (lf 974951) (lf 109964250251288))) (node (node (node (lf 1646761) (lf 1135014320024813612) (lf 1646761) (lf 1646761)) (node (lf 35738222026781) (lf 90165322604580) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892455) (lf 990882084149657636) (lf 1892455) (lf 1892455)) (lf 70927023808577)) (node (node (lf 8043618172539877081226) (lf 136352865214584) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1026937276696404162) (lf 130849265795084) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16846282987) (lf 1071977664975962172) (lf 16846282987) (lf 16846282987)) (lf 3522857)) (node (node (lf 6912548903) (lf 6862963500321660567580) (lf 6912548903) (lf 6912548903)) (node (lf 14430150867) (lf 1153042459476590604) (lf 14430150867) (lf 14430150867)) (node (lf 141303419363561) (lf 9445804952201567518828) (lf 141303419363561) (lf 141303419363561)) (lf 3408231)) (node (node (lf 1466419) (lf 1035937877538422836) (lf 1466419) (lf 1466419)) (node (lf 139103322218653) (lf 1071978764487606286) (lf 139103322218653) (lf 139103322218653)) (lf 1121531563521933496) (lf 878296495806578716))) (node (node (node (lf 1237139) (lf 878304193998700596) (lf 1237139) (lf 1237139)) (node (lf 68723570810909) (lf 16577790056) (lf 68723570810909) (lf 68723570810909)) (node (lf 9076870067985174806694) (lf 14764703804) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 141304358904001)) (node (node (lf 2080595983) (lf 1080981571400237142) (lf 2080595983) (lf 2080595983)) (node (lf 15638012103) (lf 882795691481792524) (lf 15638012103) (lf 15638012103)) (node (lf 132507057823949) (lf 8560280149878373056580) (lf 132507057823949) (lf 132507057823949)) (lf 3391803)) (node (node (lf 1333122668064743460) (lf 1008923974744850460) (lf 1333122668064743460) (lf 1333122668064743460)) (node (lf 1098999269653364932) (lf 11006148622) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2023651) (lf 3424627)) (node (node (lf 466983) (lf 1080990367828803686) (lf 466983) (lf 466983)) (node (lf 140202699612319) (lf 127553684439066) (lf 140202699612319) (lf 140202699612319)) (lf 2072701) (lf 1080971123422527516)))) (node (node (node (node (lf 1204359) (lf 878307491728326696) (lf 1204359) (lf 1204359)) (node (lf 3825639449) (lf 1466380) (lf 3825639449) (lf 3825639449)) (node (lf 59930430971941) (lf 8707908122574102265882) (lf 59930430971941) (lf 59930430971941)) (lf 1153060609606975708)) (node (node (lf 2080579607) (lf 1080971125435793466) (lf 2080579607) (lf 2080579607)) (node (lf 17114325179) (lf 1112519962998456388) (lf 17114325179) (lf 17114325179)) (node (lf 132506789404873) (lf 14764703824) (lf 132506789404873) (lf 132506789404873)) (lf 3318163)) (node (node (lf 158333969612828) (lf 1135032463510175844) (lf 158333969612828) (lf 158333969612828)) (node (lf 1925259) (lf 108856349261836) (lf 1925259) (lf 1925259)) (node (lf 110621361578709332567834702) (lf 8707854103567829532742) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3293511)) (node (node (lf 15906218149) (lf 1035937876733116456) (lf 15906218149) (lf 15906218149)) (node (lf 1549304248285167640) (lf 107756703416334) (lf 1549304248285167640) (lf 1549304248285167640)) (lf 16712114405) (lf 3539327))) (node (node (node (lf 4764852231) (lf 878304193461829676) (lf 4764852231) (lf 4764852231)) (node (lf 9150449853405299277976) (lf 10335182874) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 134705812644005) (lf 990882084149493796) (lf 134705812644005) (lf 134705812644005)) (lf 140204578693311)) (node (node (lf 1515673) (lf 1135014321366990912) (lf 1515673) (lf 1515673)) (node (lf 811075) (lf 1112519965414375528) (lf 811075) (lf 811075)) (node (lf 8855486620552901755048) (lf 140753327095916) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3195163)) (node (node (lf 125906229436579) (lf 9150395792063801491480) (lf 125906229436579) (lf 125906229436579)) (node (lf 7449731087) (lf 1062958370958917644) (lf 7449731087) (lf 7449731087)) (node (lf 62129856913489) (lf 1153051255569743952) (lf 62129856913489) (lf 62129856913489)) (lf 3244381)) (node (node (lf 16174817455) (lf 9297996777246626889772) (lf 16174817455) (lf 16174817455)) (node (lf 14967070875) (lf 1062958370958917646) (lf 14967070875) (lf 14967070875)) (lf 2023655) (lf 1026904287253135384))) (node (node (node (lf 221195) (lf 878307492130979886) (lf 221195) (lf 221195)) (node (lf 68723570860085) (lf 491571) (lf 68723570860085) (lf 68723570860085)) (node (lf 108203214782563847118798886) (lf 1071946878650286116) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 70926889525313)) (node (node (lf 6241361947) (lf 1026937272601968724) (lf 6241361947) (lf 6241361947)) (node (lf 12027664488512300269574) (lf 84666422083596) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 68726792478765) (lf 8117459212916736180292) (lf 68726792478765) (lf 68726792478765)) (lf 3375413)) (node (node (lf 15503532199) (lf 6862999529118679597084) (lf 15503532199) (lf 15503532199)) (node (lf 1744981) (lf 1153043558988234764) (lf 1744981) (lf 1744981)) (lf 16175177961) (lf 3309929)) (node (node (lf 417811) (lf 1035937877941076026) (lf 417811) (lf 417811)) (node (lf 9298167940976811344028) (lf 1153051255569743886) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 8389615723) (lf 878304192388087836))) (node (node (node (lf 14161207443) (lf 123157383045172) (lf 14161207443) (lf 14161207443)) (node (lf 1564735) (lf 107756703416371) (lf 1564735) (lf 1564735)) (node (lf 57731273498665) (lf 15972810812) (lf 57731273498665) (lf 57731273498665)) (lf 141304224751809)) (node (node (lf 6375596047) (lf 125359359090788) (lf 6375596047) (lf 6375596047)) (node (lf 876623) (lf 999889283538255884) (lf 876623) (lf 876623)) (node (lf 139104127590573) (lf 8560289157077627813956) (lf 139104127590573) (lf 139104127590573)) (lf 3309885)) (node (node (lf 15637749927) (lf 8486529180390187106332) (lf 15637749927) (lf 15637749927)) (node (lf 52232641470535) (lf 90165322481678) (lf 52232641470535) (lf 52232641470535)) (lf 2056371) (lf 3408249)) (node (node (lf 1515699) (lf 1117015867118256212) (lf 1515699) (lf 1515699)) (node (lf 9371954918371161129118) (lf 1044919782925107226) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70926889492541) (lf 1144000076588236828)))) (node (node (node (node (lf 1335435) (lf 963877533915988008) (lf 1335435) (lf 1335435)) (node (lf 8120705081) (lf 108859637678092) (lf 8120705081) (lf 8120705081)) (node (lf 107598678076773038304280612) (lf 11006345252) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 2089087)) (node (node (lf 10671562903) (lf 1144016569262653498) (lf 10671562903) (lf 10671562903)) (node (lf 1581121) (lf 990900781685899334) (lf 1581121) (lf 1581121)) (node (lf 128108608430249) (lf 15972810832) (lf 128108608430249) (lf 128108608430249)) (lf 3195149)) (node (node (lf 15235063971) (lf 1117019164512288870) (lf 15235063971) (lf 15235063971)) (node (lf 15906611405) (lf 891820483057057804) (lf 15906611405) (lf 15906611405)) (node (lf 140203907735727) (lf 8781650087062056714310) (lf 140203907735727) (lf 140203907735727)) (lf 3244363)) (node (node (lf 61027123585039) (lf 8855464068462118993960) (lf 61027123585039) (lf 61027123585039)) (node (lf 6376104027) (lf 891820483057057806) (lf 6376104027) (lf 6376104027)) (lf 16980549845) (lf 107215269134347))) (node (node (node (lf 1630343) (lf 954857688331354156) (lf 1630343) (lf 1630343)) (node (lf 94905178124558541550665754) (lf 84667764465690) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 130307497435301) (lf 882795692287361060) (lf 130307497435301) (lf 130307497435301)) (lf 9445881521099733975230)) (node (node (lf 85232590831888008332066826) (lf 15034024075) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1859779) (lf 4026646540) (lf 1859779) (lf 1859779)) (node (lf 1925227) (lf 1044942872669356092) (lf 1925227) (lf 1925227)) (lf 3211553)) (node (node (lf 125906229502117) (lf 1117015863091724312) (lf 125906229502117) (lf 125906229502117)) (node (lf 184725470322766) (lf 122052099571724) (lf 184725470322766) (lf 184725470322766)) (node (lf 70926084186193) (lf 8781695135152958406748) (lf 70926084186193) (lf 70926084186193)) (lf 3211615)) (node (node (lf 16174653609) (lf 1135017068803883052) (lf 16174653609) (lf 16174653609)) (node (lf 68725718605853) (lf 127550328799246) (lf 68725718605853) (lf 68725718605853)) (lf 8658034793) (lf 1116999920173121560))) (node (node (node (lf 1206988891270258698) (lf 1026916381881040942) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 35738221977645) (lf 16577511494) (lf 35738221977645) (lf 35738221977645)) (node (lf 131407277777063) (lf 8781641061171104284708) (lf 131407277777063) (lf 131407277777063)) (lf 14167680482238152966208)) (node (node (lf 4093878285) (lf 1080980471888609364) (lf 4093878285) (lf 4093878285)) (node (lf 127008023044231) (lf 990876586591076364) (lf 127008023044231) (lf 127008023044231)) (node (lf 68726792429613) (lf 9445624786226239815748) (lf 68726792429613) (lf 68726792429613)) (lf 3522869)) (node (node (lf 8486285992611741450374) (lf 900822190524940316) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12544308438262509879364) (lf 1071986461069115404) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 958563) (lf 3309933)) (node (node (lf 1466515) (lf 1117015865776078912) (lf 1466515) (lf 1466515)) (node (lf 1826911) (lf 7305649328194964455450) (lf 1826911) (lf 1826911)) (lf 17114833147) (lf 109964250284060))) (node (node (node (lf 14295441555) (lf 1035935128759353396) (lf 14295441555) (lf 14295441555)) (node (lf 8523358271) (lf 129754385449020) (lf 8523358271) (lf 8523358271)) (node (lf 66528037642341) (lf 120959433146436) (lf 66528037642341) (lf 66528037642341)) (lf 141303956250849)) (node (node (lf 122608365592731) (lf 136354475368568) (lf 122608365592731) (lf 122608365592731)) (node (lf 1679555) (lf 1153011673150554124) (lf 1679555) (lf 1679555)) (node (lf 8855504637150434525356) (lf 8707908145663846449220) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3440961)) (node (node (lf 12416524453) (lf 9150666010240467468316) (lf 12416524453) (lf 12416524453)) (node (lf 122609976533143) (lf 1071946878649925646) (lf 122609976533143) (lf 122609976533143)) (lf 2007157) (lf 3539321)) (node (node (lf 2023609) (lf 1135039062526099568) (lf 2023609) (lf 2023609)) (node (lf 140752589668572) (lf 8117450182627737239578) (lf 140752589668572) (lf 140752589668572)) (lf 114852675792889672658419804) (lf 837756401438113822))))) (node (node (node (node (node (lf 548869) (lf 1116999920575774750) (lf 548869) (lf 548869)) (node (lf 1564823) (lf 9150621013826612281444) (lf 1564823) (lf 1564823)) (node (lf 15772459235) (lf 999883785980477466) (lf 15772459235) (lf 15772459235)) (lf 139105067180253)) (node (node (lf 14295670941) (lf 878307492936286266) (lf 14295670941) (lf 14295670941)) (node (lf 8523341855) (lf 135802840023108) (lf 8523341855) (lf 8523341855)) (node (lf 13282196226605860044840) (lf 140750642741316) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 9482770506747171700928)) (node (node (lf 122058542669974) (lf 1035953267949748324) (lf 122058542669974) (lf 122058542669974)) (node (lf 1794255) (lf 14764703756) (lf 1794255) (lf 1794255)) (node (lf 69826572574827) (lf 990900775847329862) (lf 69826572574827) (lf 69826572574827)) (lf 3227973)) (node (node (lf 1908905) (lf 1117015863494377502) (lf 1908905) (lf 1908905)) (node (lf 9076798001593970114710) (lf 655374) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8389566565) (lf 3441021))) (node (node (node (lf 873787397950750854) (lf 1080971124227833896) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 12416622761) (lf 135805524606988) (lf 12416622761) (lf 12416622761)) (node (lf 130307497681093) (lf 122056797306916) (lf 130307497681093) (lf 130307497681093)) (lf 141304358985967)) (node (node (lf 10671546503) (lf 123158188351552) (lf 10671546503) (lf 10671546503)) (node (lf 17248559295) (lf 135805256138832) (lf 17248559295) (lf 17248559295)) (node (lf 128108474212521) (lf 130856648556636) (lf 128108474212521) (lf 128108474212521)) (lf 3162383)) (node (node (lf 55528357437477) (lf 1135039060579942512) (lf 55528357437477) (lf 55528357437477)) (node (lf 7449747535) (lf 1062957271447273484) (lf 7449747535) (lf 7449747535)) (node (lf 9372026984762365821102) (lf 1044956066809086032) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3293521)) (node (node (lf 130854635823270) (lf 6862999537914772619308) (lf 130854635823270) (lf 130854635823270)) (node (lf 8255135771) (lf 1062957271447273486) (lf 8255135771) (lf 8255135771)) (lf 9298276040562678857908) (lf 878296495538143256))) (node (node (node (lf 13490135175) (lf 1080971124496269356) (lf 13490135175) (lf 13490135175)) (node (lf 137451504287898) (lf 12013830180) (lf 137451504287898) (lf 137451504287898)) (node (lf 9003056068993060733092) (lf 9445615761434799013924) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 70927023841393)) (node (node (lf 8043492070650799079562) (lf 131954818244720) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11953940565910645915652) (lf 122052099031052) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726115) (lf 1062958370958917692) (lf 15906726115) (lf 15906726115)) (lf 3408169)) (node (node (lf 1026919682631073957) (lf 8855193845887406506012) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 22549495889) (lf 1044956066809085964) (lf 22549495889) (lf 22549495889)) (node (lf 132507192107241) (lf 8781713150650979549278) (lf 132507192107241) (lf 132507192107241)) (lf 3391845)) (node (node (lf 1974441) (lf 9297996781644673400884) (lf 1974441) (lf 1974441)) (node (lf 1567320846287667228) (lf 1071977664975962126) (lf 1567320846287667228) (lf 1567320846287667228)) (lf 1153058410315284712) (lf 756690508633669660))) (node (node (node (lf 9961593105864873598986) (lf 1116999921649516590) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 68723839311901) (lf 14764703795) (lf 68723839311901) (lf 68723839311901)) (node (lf 9076870068535266394278) (lf 13153894460) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 141304358969569)) (node (node (lf 14765236378) (lf 1026938372113596502) (lf 14765236378) (lf 14765236378)) (node (lf 8486466157489704943750) (lf 1153006175592333324) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104396091627) (lf 1071964470836330564) (lf 139104396091627) (lf 139104396091627)) (lf 3522871)) (node (node (lf 1333122667058085924) (lf 1080973872201596956) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 14832804037) (lf 882790193923571726) (lf 14832804037) (lf 14832804037)) (lf 2007267) (lf 3482023)) (node (node (lf 12416622757) (lf 1035953272043389028) (lf 12416622757) (lf 12416622757)) (node (lf 140202833862871) (lf 107762474844186) (lf 140202833862871) (lf 140202833862871)) (lf 16846250171) (lf 123158389817372)))) (node (node (node (node (lf 548883) (lf 878297596123529256) (lf 548883) (lf 548883)) (node (lf 9076653869361316282518) (lf 98416625664012) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1876069) (lf 8560280126788628873242) (lf 1876069) (lf 1876069)) (lf 139104664527069)) (node (node (lf 116560313417874) (lf 1026922978950807610) (lf 116560313417874) (lf 116560313417874)) (node (lf 17114341567) (lf 1112518863486812228) (lf 17114341567) (lf 17114341567)) (node (lf 128108608659657) (lf 129755660517446) (lf 128108608659657) (lf 128108608659657)) (lf 3162371)) (node (node (lf 4362313753) (lf 1117018061242564708) (lf 4362313753) (lf 4362313753)) (node (lf 1925315) (lf 15972810764) (lf 1925315) (lf 1925315)) (node (lf 69826572574767) (lf 1071965570347958342) (lf 69826572574767) (lf 69826572574767)) (lf 3162439)) (node (node (lf 59927477723173) (lf 900825489865179176) (lf 59927477723173) (lf 59927477723173)) (node (lf 8120868889) (lf 15838576654) (lf 8120868889) (lf 8120868889)) (lf 7852564533) (lf 3408255))) (node (node (node (lf 1105927) (lf 878297596391964716) (lf 1105927) (lf 1105927)) (node (lf 16711688377) (lf 16576380942) (lf 16711688377) (lf 16711688377)) (node (lf 130307766132933) (lf 140748495257636) (lf 130307766132933) (lf 130307766132933)) (lf 141304358887615)) (node (node (lf 1253401) (lf 1035935129564659776) (lf 1253401) (lf 1253401)) (node (lf 565315) (lf 1044956067815817308) (lf 565315) (lf 565315)) (node (lf 136904835670185) (lf 129757942218856) (lf 136904835670185) (lf 136904835670185)) (lf 3326223)) (node (node (lf 99517145063587) (lf 1144052856904466556) (lf 99517145063587) (lf 99517145063587)) (node (lf 5302181903) (lf 990900775847247884) (lf 5302181903) (lf 5302181903)) (node (lf 62129856946281) (lf 1071978764487606352) (lf 62129856946281) (lf 62129856946281)) (lf 3227993)) (node (node (lf 1433769) (lf 9297969755648862617644) (lf 1433769) (lf 1433769)) (node (lf 14832853147) (lf 990900775847247886) (lf 14832853147) (lf 14832853147)) (lf 974935) (lf 954870333587488792))) (node (node (node (lf 109962438312070) (lf 1144008872681259052) (lf 109962438312070) (lf 109962438312070)) (node (lf 68723839311931) (lf 98417297195044) (lf 68723839311931) (lf 68723839311931)) (node (lf 57731273482311) (lf 999889283538616356) (lf 57731273482311) (lf 57731273482311)) (lf 70927023743041)) (node (node (lf 1286173) (lf 138551888470140) (lf 1286173) (lf 1286173)) (node (lf 1026937276964839618) (lf 140746078404620) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1941613) (lf 1062971565098647612) (lf 1941613) (lf 1941613)) (lf 3408175)) (node (node (lf 6912598055) (lf 7084324429206577840156) (lf 6912598055) (lf 6912598055)) (node (lf 14698586323) (lf 1044957166320730124) (lf 14698586323) (lf 14698586323)) (lf 16175194345) (lf 3424615)) (node (node (lf 434227) (lf 1080973873812209716) (lf 434227) (lf 434227)) (node (lf 139103053717661) (lf 1062977062656868366) (lf 139103053717661) (lf 139103053717661)) (lf 1153058410315186360) (lf 810733704162213916))) (node (node (node (lf 1269907) (lf 878307492533633076) (lf 1269907) (lf 1269907)) (node (lf 68723570745373) (lf 15839158380) (lf 68723570745373) (lf 68723570745373)) (node (lf 1908841) (lf 14898937916) (lf 1908841) (lf 1908841)) (lf 141304358772929)) (node (node (lf 6375596059) (lf 1117010368419266646) (lf 6375596059) (lf 6375596059)) (node (lf 15638012101) (lf 891802890870751244) (lf 15638012101) (lf 15638012101)) (node (lf 132507057823917) (lf 8707854102468317904964) (lf 132507057823917) (lf 132507057823917)) (lf 3440955)) (node (node (lf 11342766245) (lf 1080987066341130268) (lf 11342766245) (lf 11342766245)) (node (lf 1761367) (lf 90163980304398) (lf 1761367) (lf 1761367)) (lf 2023635) (lf 3539315)) (node (node (lf 417831) (lf 1117019164847833190) (lf 417831) (lf 417831)) (node (lf 140202699579551) (lf 129752707727386) (lf 140202699579551) (lf 140202699579551)) (lf 70926889607277) (lf 1116978478823964700)))) (node (node (node (node (lf 1335431) (lf 109962438205480) (lf 1335431) (lf 1335431)) (node (lf 8120639541) (lf 2023436) (lf 8120639541) (lf 8120639541)) (node (lf 57731139018789) (lf 8781695098869074690074) (lf 57731139018789) (lf 57731139018789)) (lf 1153060609606910172)) (node (node (lf 5838675991) (lf 1116994971498381370) (lf 5838675991) (lf 5838675991)) (node (lf 12819226783) (lf 108857020432435) (lf 12819226783) (lf 12819226783)) (node (lf 132506789404841) (lf 14898937936) (lf 132506789404841) (lf 132506789404841)) (lf 3547567)) (node (node (lf 158333969612824) (lf 1144039659006836836) (lf 158333969612824) (lf 158333969612824)) (node (lf 8634058124478226382986) (lf 120952453562380) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 110620845065368920025317422) (lf 9445723866517553774662) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3342663)) (node (node (lf 15839109284) (lf 1080973873006903336) (lf 15839109284) (lf 15839109284)) (node (lf 189124053745688) (lf 108856349261838) (lf 189124053745688) (lf 189124053745688)) (lf 16712114389) (lf 3178881))) (node (node (node (lf 4765048839) (lf 878307491996762156) (lf 4765048839) (lf 4765048839)) (node (lf 1531963) (lf 12013748250) (lf 1531963) (lf 1531963)) (node (lf 128108474179749) (lf 1062939679261163556) (lf 128108474179749) (lf 128108474179749)) (lf 140203773386943)) (node (node (lf 1269787) (lf 1144021520621748288) (lf 1269787) (lf 1269787)) (node (lf 1614019) (lf 84664140283916) (lf 1614019) (lf 1614019)) (node (lf 9150634525732254580904) (lf 140753461313646) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3277083)) (node (node (lf 99517413531813) (lf 1008911879848329240) (lf 99517413531813) (lf 99517413531813)) (node (lf 14966972615) (lf 1071965570347876364) (lf 14966972615) (lf 14966972615)) (node (lf 70926084202577) (lf 8560289170271767347292) (lf 70926084202577) (lf 70926084202577)) (lf 3277149)) (node (node (lf 1974447) (lf 900825490133614636) (lf 1974447) (lf 1974447)) (node (lf 14698569883) (lf 1071965570347876366) (lf 14698569883) (lf 14698569883)) (lf 2023639) (lf 1026927927625547800))) (node (node (node (lf 1269899) (lf 109962840858670) (lf 1269899) (lf 1269899)) (node (lf 33539064438813) (lf 2023484) (lf 33539064438813) (lf 33539064438813)) (node (lf 131407277777123) (lf 1153011673150914596) (lf 131407277777123) (lf 131407277777123)) (lf 70926621089857)) (node (node (lf 33537051025421) (lf 1026937276360065108) (lf 33537051025421) (lf 33537051025421)) (node (lf 12027736546106338197510) (lf 882790193923571724) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68727060930661) (lf 8560181070686570725444) (lf 68727060930661) (lf 68727060930661)) (lf 3391797)) (node (node (lf 15503515811) (lf 7084360458003596869660) (lf 15503515811) (lf 15503515811)) (node (lf 5704933445) (lf 1062977062656868364) (lf 5704933445) (lf 5704933445)) (lf 17248952557) (lf 3391851)) (node (node (lf 1482931) (lf 1135030263882940474) (lf 1482931) (lf 1482931)) (node (lf 9298167940976811278492) (lf 90170288537626) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 8389615675) (lf 864776899690758172))) (node (node (node (lf 14161240211) (lf 123158390014004) (lf 14161240211) (lf 14161240211)) (node (lf 4362592315) (lf 107764152565820) (lf 4362592315) (lf 4362592315)) (node (lf 66528037642343) (lf 17180917820) (lf 66528037642343) (lf 66528037642343)) (lf 141304224686305)) (node (node (lf 17044242358287) (lf 125359359549540) (lf 17044242358287) (lf 17044242358287)) (node (lf 876635) (lf 1044925280483049484) (lf 876635) (lf 876635)) (node (lf 130307497500845) (lf 8707863109667572662340) (lf 130307497500845) (lf 130307497500845)) (lf 3350935)) (node (node (lf 12416524453) (lf 8855464061865049227292) (lf 12416524453) (lf 12416524453)) (node (lf 122609976631495) (lf 990882084149297166) (lf 122609976631495) (lf 122609976631495)) (lf 1859795) (lf 3424633)) (node (node (lf 1564857) (lf 1117015867252473942) (lf 1564857) (lf 1564857)) (node (lf 9371950412022486253726) (lf 1062934181703024666) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70926889361469) (lf 1144021518205829148)))) (node (node (node (node (lf 1597579) (lf 123158389915688) (lf 1597579) (lf 1597579)) (node (lf 8120639529) (lf 135802974158860) (lf 8120639529) (lf 8120639529)) (node (lf 107598678058756990325784612) (lf 107763145932836) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 70927023726687)) (node (node (lf 10268893319) (lf 1144021520219095098) (lf 10268893319) (lf 10268893319)) (node (lf 4362592317) (lf 1112511167039520838) (lf 4362592317) (lf 4362592317)) (node (lf 136905372803301) (lf 17180917840) (lf 136905372803301) (lf 136905372803301)) (lf 3244301)) (node (node (lf 1017911383462019235) (lf 1135033563021803622) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 129757137707204) (lf 107757508788236) (lf 129757137707204) (lf 129757137707204)) (node (lf 140203773452463) (lf 9445732873716808532038) (lf 140203773452463) (lf 140203773452463)) (lf 3178833)) (node (node (lf 1360121175480778766) (lf 9150611973642008690728) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 6241869851) (lf 107757508788238) (lf 6241869851) (lf 6241869851)) (lf 16980549813) (lf 131954482479115))) (node (node (node (lf 13355901063) (lf 954870334929666092) (lf 13355901063) (lf 13355901063)) (node (lf 138001528610971) (lf 990890334647713818) (lf 138001528610971) (lf 138001528610971)) (node (lf 134705543946405) (lf 8117450188125295378468) (lf 134705543946405) (lf 134705543946405)) (lf 9445881518900173848766)) (node (node (lf 85232590957988797898440714) (lf 15034024131) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1613893) (lf 107756703039500) (lf 1613893) (lf 1613893)) (node (lf 7449976939) (lf 1071964470836232252) (lf 7449976939) (lf 7449976939)) (lf 3277089)) (node (node (lf 810742502202319010) (lf 1008893188418813980) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 22549241934) (lf 127550328799244) (lf 22549241934) (lf 22549241934)) (node (lf 70926084153425) (lf 9445777921807710224476) (lf 70926084153425) (lf 70926084153425)) (lf 3277151)) (node (node (lf 1581229) (lf 1135030262943416364) (lf 1581229) (lf 1581229)) (node (lf 68725718556701) (lf 129749620490254) (lf 68725718556701) (lf 68725718556701)) (lf 8121032761) (lf 1135014318682636312))) (node (node (node (lf 9887652997285959254020) (lf 1026927929101942830) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 35738221977629) (lf 655411) (lf 35738221977629) (lf 35738221977629)) (node (lf 128108608413863) (lf 8707863092075386617892) (lf 128108608413863) (lf 128108608413863)) (lf 14167680481138641338432)) (node (node (lf 6241361933) (lf 1117009268907638868) (lf 6241361933) (lf 6241361933)) (node (lf 8486466157489772093634) (lf 999883785980035084) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13429788193594314408036) (lf 990899676335702084) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3359031)) (node (node (lf 1384489) (lf 900825489059872796) (lf 1384489) (lf 1384489)) (node (lf 121510330785989) (lf 1153051255569743884) (lf 121510330785989) (lf 121510330785989)) (lf 1007667) (lf 3285391)) (node (node (lf 1482805) (lf 1135030264285593664) (lf 1482805) (lf 1482805)) (node (lf 69825364451415) (lf 738675006653104154) (lf 69825364451415) (lf 69825364451415)) (lf 16980599019) (lf 954870333855924252))) (node (node (node (lf 14295670931) (lf 1080971125033140276) (lf 14295670931) (lf 14295670931)) (node (lf 4228341807) (lf 135805524607036) (lf 4228341807) (lf 4228341807)) (node (lf 62129454227497) (lf 122058944790596) (lf 62129454227497) (lf 62129454227497)) (lf 141303956250817)) (node (node (lf 104464276209814) (lf 136354475827320) (lf 104464276209814) (lf 104464276209814)) (node (lf 1794253) (lf 491532) (lf 1794253) (lf 1794253)) (node (lf 9298240007368015970476) (lf 8781695121958818873412) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3522881)) (node (node (lf 128105521160357) (lf 9298239962830412316700) (lf 128105521160357) (lf 128105521160357)) (node (lf 1108007568553951430) (lf 1153011673150554126) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8389599349) (lf 3187075)) (node (node (lf 1564851) (lf 1144046261780856944) (lf 1564851) (lf 1564851)) (node (lf 17181712606) (lf 8191237158922709663770) (lf 17181712606) (lf 17181712606)) (lf 114852675792889672658419772) (lf 878307491057238046))))))
set_option maxRecDepth 524288 in
private def p27120 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11a24d2c5b5134911b62da846c88cb16d42324d558b6a3552233c5b508cd0b9615c82e485c30ae4170440d857a1032166c2b70599047e0ed811e830b16dc0c2437f8b6e0dfa1c3c5b7070d0e062db8380870b16dc1c247fd84f61ff26ccc4a51b3127e62d489f89ceb0d541e9473f8ebe1cfa739c46302b939c622c857a875b0ce418b43ab875a0eaa3b0c7410ec1108e21184330af51a4e015819108361a4a737c0390076083a736c4510909368e6d181649c330adc70c46a58d4a1bdc39483409cd7064460e4e698bf60f126b8c1f30ac235c43704e6782fe083a697c59b0c310eae1d5857a866300ac349432b86620cac1968d2e9cab037472a46e783e61c0437346b58f021ad2732c0210119398e25d84b9080a11b2730c5c30d192b565f98ad501aa2c5a5f9c0d101be2fca34ec7810d39397e15d831685970adc1654cc1997617cc66047378e6e1d7c384424583b20a4c1224add81ba034c0708adc8eb70bd417985fb0eb539760ec82448e9f1de43a74e5b83ce04fa72cc34d0af51d6e3ad84e28ed71dac2b04e57802e050272ac0d315b5394e15b82ef1c31394601584130d25393e1798359068e39361e18e4b8e661c823acc7590f021c82724c3591bdd0b3e15b82ce9bdb16dc6f6424383b2090a359c6b30efe1aea723c7290d831bdc3604deb8b6e37aa722cd970bd5390e26684cb0af50cc668e8d0f0662342268ec327064a3472720c62d0a4d38fe2f082429c7b0af42bd4e3b816a083a71cc6f70d4938de2a686270a4d38d608a86bf8ebe1afa399c7810e650e0e2db83828eb71d6c6bd83c49c630ea43168e309c670ea4718c3f907e938be07083c49c5b015c0378d9e9c571a9437b8729068d38a62db85b307ed389e0be804e8d6f1d7c35b4e258aa2149a711c03d05d60b8a710c5fb0326038c2718d6300b9387e0ee81db004d38766b184e29c371ca439c833f05e60f0a0c4c189016a013a70cc31906ce0b2270bc14d1a9d1d763a0875c9c2b02941c0484f8b660a54427463d8b6618f2120c5e10c2507ae0ec81eb048204cc709c06f004d38462e985ab0c8e143c3104dd180ae07646e84105820a23f2707c05702013836157802b067e0b0c705c7050e4138260158e0780b6381619f8e038d4a1bdc3944e01845602226e8c2930481172e2d885ca9b1716c46c545cf8b6208bc25485ce8f1737443c54dff8f021d626b9c5b11ae5227644e81e29bfb08cc6b94dfb80ae0a3405480fe9beb12ac6fa423d83a202e411e4df983a208f2405c1fb03ee03fa3fec27704fa1ff436e880a9bef1be43c6c78d0f1537d62d882310b9137ce1d280f901791c163c087049be3359c34d4def855e379e0158de700b1362e2578d8a9bdb02a46f5c34d070537a6157805b1bcf0b0c6f2c6a50dee1c326f1c7130ee21aaa6f0c73b0efe1c7a37fc6ff0e021e2236cc7790db11bae3c686ea892f125c6ee4ddf80ae36726eec15508d11086210857a9bb7370c0f14dd98b6212942e44d598532149236ec2951ab11a5e34b86dc83c7073c0f14dd78b66177431c4dd58906231a6e9c0e7011537463c687729b9f37140b546cb8ece1b2a6e6c05707d604026d5c3eb1b55356602b81d91ab1372e58380d515a513c627886169b931bf43bbc7790eed36de02b81d91b6d371e2ee86129b8b1b2c3b3877a9b871b5c3ba41059202194c45341018202081c0824dc18d3a1e0435e4dbf8b3e18526dec59f1b5936ee34b86fe9b7310142204db7851209023a8c7670ea136d62d885951b6607e42e447698b62166411585c88d331a643b485609b671014234489d8df61b5e3c286d6909f179431e46df8d321b7c0f946c98ef21b223a5c78d0e951d963b387648feb015c3fa880b109e227405c825717c936c62ba820e9b5f17742bd4dad8bba18526d5c0ad041d356e0ec8d5a9b5307642d985e50af520c64188127024a21e2418c841025220c26d3c1d703d536962eb823b83a208ea6d1c74b0f1a1b126d0c5dd0c75367e1d780c68c370764121856b041d185e30d85650c2d36760ec85e1048d366e2db80a1069a0e026ccc5b10b2a24f26cbc1d9048135b60f98d6d0df124ee2d8893a889716d40ab840b08cd11162228567089536564f089ff0cae280a6c9c5a108813646337828f0c791d5615482a7041d1a5634a87548e0f1dc43834d8f845e173a171c2b905c536362d88d8b8462173a6c4c5650ae60db26c3c7930da71d9c369446b82aa11aa49ec2310b9924e649c893c9b0b08cc2e7493b8466173249cc93b071224e26c1c159080a119a6c0c5950b8d1a4e02d869f0d261c1c1624d7f844a0aaa6bec6a11af71d7c39b4d79855e106c01682c48d871d043614d77876215ea6bac3b5062d016e028805a9ae7164c2e5406580a601926b8c7850ed51c3e3bf870e9adf07cc36a8d6d8f1a1b7a6b5c03500c9357e14d85dd1abd35a634d86a78efe1a9a6b3c77f0d65359635a87810d51358e3ae87410d45358613b81d1049608ea6afc5b307d6198c31e407980f2009a6aec33b0a5108e60e8824b0471356e14a8d598bca09126abc131004d282e2d9851f134b056423649a3934a282c23f89a2934b11c423a89a49aab05542334d5388e2100c20e418581420e020bac18502ea083a4fcc5ad0b5e27e24e0c27704f227026a8c21104920a926a7c40308a924d6108821b1269) (q (ReplayFast.packedGroup 6 0x31ca7c5c0110d3d3e26390833e9f0f3a4c38f4f858d5e1ca27c1c6e10e3d3e0607680629eff1c7c19e4f7d8c1a0f4278ec43d1e393dee39580cc9ef31c4c3914f779c0601627bace4b078d3dce3ae872706813dc62708d6300b53dbe701805a9edb0e7c371440985721024202802705ca0b8c19b83509c4f02d47134f6b87f20f5a7b4c45f041d3d9e19b82e29ecb1a9c7a94f63876a041a7b0c4c50a4d3d262d18f489ebf01b41074f4386b23d0a7aec5ed0a013d6e1ac8f359e6a1cdc1614f5987660ec479c4f57805a106c1634f55873e3cd27a9c035065e018a7a8cf350e621cd46b38707017a00141614f4f866600d41b98f4d87c61d0c7a5c6af1e0d3d2609e8da69def0bbc77b4f4787c60dbc1704f4581963bfc0634f4385861cdc74f4f41842e170279fc5e5052a18ea79ec29301953cee39d85fe876f0ee41db8f39884e10e42bd4f379d3e3c1c35787389e6b0d641e14f3382ae102c08f4f3185d63862745c3671c6e022c04785a31d153cbe0748e3e9e5b02a41c24f2b8b36110a774cee900bd3ca61c581129e4f039403780ca9e4b0c5c06585e704853c8e03886f386ee0d4a09ac135004d158637985609e43046c1074efd86363bf278fc42b059d39261968e489e3b06540a34f1b9dca0c5a6d1c14d1b461d7a78cc79b01991ace1cf80ed017a1acc08946b7873e03b435b80bc9e2f0ac47794f15802e050a789c527091614aa788c62d08010eb615c83ac9e1f03d478381130d7e1ab26a8c0e51aa13c360bc804e9e1702cc1074f098082083a783c33301ea018a782c29304853c0e01a832f01da03446b4c0631ad201621b4c31d0c1e0da41ec4f01898a35d602b8d749dff0a4c3954efd887a3a8a77dcee900b11e0e19c8782875b13141d64ef98c1a35ca768c5991da13bde18d842f05953bd61b98eee9de70d643bf4ef1811216940454eef865a11441694eed882e3bae02d8ee99bca0b12773c6a90d3a016a772c4c91dc7131c2bd4ee18112022c76fc5a51b4d3b762ab860d09fd3b6e16b8199089a149276cc3ab0af6132418b4ed7885e38da76ac40f05893b4e15b831b062d385626283390a8e385275fc3331d7d3b4611585ca9d9f01c41a94ecd80420502765c2d71bc635aa764c18b00b53b1e1db857a9cbf183c30383ab1cbe15ea762c19502f63b0e0a0802101153b06148872a9d4713140ca8ea29d7f03e40314ebd887a38da75dc6090af53ae618e8eb78c1a13e275ac31b05d610f41654eb38d521a7402e4eb18d36017a757c43d059d190614a85e50c81108621684209d5b10142334eab8cc21852754c2fb061213f2753c34d07013a962628ea38a9613f205fc39f017d3a861be80ac9d3f0e741e1412382461a3a74ece3900b13a6e161870f0e053a6620b82c4890f155421884fc890b121c09384849d2f167430a4e958c5a0fc2122c5e904893a4e35380628d6f1adc35680629d23116c16f4d75867635d2747c5a108853a366cd82e09d1708a46d34def823a37ba744c7410e993a1e2dc80af07293a16015835905853a0e08d80269d030d8c2bd4e7f89c639f617b83c4885710ac21f857a9cf716542468405088539466b3839f1ca202f273cc6b10f2139de6b3839f017e394600786e09c93114416b4e3f80de031a71bc31906ce0b3a718c02b0585385e1b987809c2b116c2924df386720b826f7c42508ae10326f3c6ff0c013546037808a9a9f11740ae4d1d800201923cdc5e5052a090a3ccc0f90ece1e1600580628f07116c171417382e6060c1074781806a0b523bfc0511bcd1de619183408ee30144724476f855e39423b6c0511bdd1a4e15786928ed7133471b476780aa37ca3afc5ad1c2d1d5e2d68d4e88ab16b422a42c3855e0b0a163c2af058d0b0615782c0858b0abc16245c18b521702311c5ab0c4518962d586248c4316ac31040bb80aa02ea05fc055017d0b4e15882d285af0ac416b40bd80aa02f2033c05300cd07860e781e083cb073c0f2406180a60182031c05300c50b5615882d48e9309dc6a8423984fe08e202cc05100b10176028805c80bf014402f472b83b238fa195c32b06463472380c33b1c611bce38086f28d9b1c0436646e58ef21b92358c7790d6101ae3bc806a8def1de439542238dee088a35cc6f70d711abe37b86ae8dc71e0437147478ece1d223a0c7850ed5130e3c284c28e771e143c1472f8f0a1d1a376c7850dd91c763a0879a8deb1d0437a471b8ebe1e62008c77100211c663b8872e8e271dc438946e18efe1b82347c77f0d1d1ba63bf873a8ac31dbc2b046e58eda1582261c75709850be638e82f88dc71c6c17c46e18e320be2111c6e9044507ce37281f28d631b8c0f946918dc207ca035c6b100d5004634880108d1f1a3c0084d6b865e014c6b54dfd8b6237f22e7c67f0b9d38461428e109bbb16d46ee44978b6a125a1a8c3511c2936862d98da09bb308c46ec4db5891a36d26d9c5b51b6536462d98d909b3f015c6cf4d858b6236126c0c5b11b01363e2d88d8e927b16c449e4d838b6a360a235c5b508d5032602b80c8818b015c06240cb80ae032a066c05701990b9e15c82e685bf0ae416f46398b6618e249ac21d1269091e0ec82468c8316cc320463b8b6618ea063c057018d0d4e15d83528b9b16c42e645c98b6217222e3c5b10b8d0b2615b82c88c7f16cc31f44698b6a) (ReplayFast.packedGroup 6 0x176c4558795037e210400e81c503920504485907f20e91e562ed88ab037e422483b45db8bb6210412582770c861e544108219054a1be4375878d11ea092c13b86431f72373440080b90fd2417448985d71ac137366e68e0f20be245a7dccfb91bf2245c2eb866312251e5602688c08bb7176c0e1890a8bb742242ed908b0f2a1be437582770dfa1b248498da51225425e8478878a12b15fc24185c0a1271984487821d2123065c09081bb0356208442e8483211b052c0b2508b849e244c33188f48f2b09dc321908c8bb709dc32189170bb61e546dd908b0fd20934846508b84ee190c47a908b1226093c846508f8b16078a846c1bb054a0864410508b879a422a2edc5db03562172844c057062a0c0c2ab84f91b3a223c30690891156422e02b80e70fd2093456a5089862a0c0c2ab81bf09f91bfe37f85fea10f015c6cb824703ee15942e6508589563632841c21f10f220c4840c58503c141fe112907d8b3e369a83dc675045e35ca3dac7b5071e235283cc3cd080141de43c801d108205141288f8d983a3e3457f50759226136c12c8c72a0e7099412589131bbe223a838c01d20df05e40a045db8a1e193c2ed8fbea0db1b640f1504b80ae412a835c6490ba6188a834c2910a4d419e00e90659da236340a14dad8b2636b2831c30320c3126424682caa0bf0f7482f4dfb80ae0404189830b1bf619ec33283f0858f0f642078355058d417e2ed8622a0bb015c1e680e697df152c5f750578b32415a82dc03100661ac282cc28d0555415e11585cca0ab08ac2cc8da6a0a70cbc0325051862a0c0c0ca84fea09f1ac436881a0a09b1e34362504b8522365a3e1c0d101da1f0a805c2b90576402a824c6611ae5411e2cb893aa08b00d46f18e488e871abc3a150438f021c7a80dd01b00b9410606f805ca07b40f41c9503f806a3922725ce4b078940f638c8722a07700c40788062a0730f2404750379de20db40455035802e112c1715033807a0b8a818c40508c940be0b7811b027d40b603680b3011940ae6be805ca05310ec214857a9f2f0bfc7cb4e1d8bf612fc70e5027864e14cc1a14781865e1e02812c32706813b6e7f28ff280cb00d4353870f1db601927a5ce17006a3d2c38b40bd873e035405e502381c20e7473450218eb213827edc2ef05953a26201841309823a243ab4f47873a1ba43538f0701ea00bc7a347818e1e1a9c01a878100c60dbc7ed44e7863a0c4427383d89ceb033c73a473785861cdc1e0501f886213ea74ec3c51d3a1ce239ac735203b1c1c1604f7d87520fe47be4fd581be3f5402e4f09807e3c2280dce030ef1406629f8346a02f05e40a35015851a08b2809c24301954046392833ea01f401402c4d71880635c2806c0d11f893a4619c8e90845b08b4155500b81420e0a804ce47022d401e7e2900586523812801c2d71ef20d02782c0cb1e0a031a800c323067d3ffe0468ffd8042050a7b3c32f0f013986194833e93df063402f46118792167430849a987d60a6c31f494f87ce19ac1ff426987063d9c1c0407d80fa009a01dc11b061a0c4c01d802684c7098c1348257138525364a68253129609244a74253929a093412989a8935f064c4d7499993de266423b899497df06547d749b9995e064c63849b195a6064c5f749a7864a0cfa4a6c94d134e097c4d849b58c1639824d7c18d1855027e04f89b9135e09244da409f813e26c412a89a8813f093c13089a68137027c04d80269ff7382c19f4ff98056016a7fbc32900c93fd620d841516491e666b386a706661e627f9c41305893fc62a48fae9df700ac77d4fef806a3ec27f6c0a5004d2bde57b841b16ad157e3c685ab050a3efc2af86de9fd7180439d878e9fd30ca40334345864a0d127f3c32906813f9670583409fc70c4417f854909f13d062c28f409fc31a5c3c449ef890611e44f74de9805637a27afc5b50b6614826b2c0d700b927de01f82e293eb12642e649f38d4e35aa3b3cd650ecd24e649c89f313ee0e2c4fa49f3871e0e344f949eb8122022c0eb8f5e93d339bc0274993932627ac4f4848113e127ae23f848313d5264e4cb899908fa264a7efc4bf064e1b827eec62d1c493e0e7c183429fb703a41f94fd98f0a02f27ebc0d9073e02f27eacd7d07853f4e1ce83250dc53f467018fc487b700d416b43d587aa0bfc1ed4fcb8d3a1a9c7e580589f9f00ac7c74fcd8c3e0f9270ece1d00bd3f2e00080629f930d6419f8fc79c160b0a7e2c02b00b13f0e09f8141093e1da27e0c63f0c7207dc2b285ca8a0712bc49e44fb89f60c042814d918bba0f9c6c840c9876a03227dfc2850c413ef623987569f770bb401e87829ee300a420a8f7086630abc1984fb98bb637e27dbc589077e18027dac5d30c413ece28c863e93cf279c4cc899508e6264a4f3cfb3090211ec4f34fb393de11d44f54fb186520d047c280649f5f131427f4fad8bba18f27d5c39d07893ea61d4833b062d3e9e014819100b53e9600080589f470c9c29a83409f433e146b54d5d8c5a35727cfce490a6a3de43bc4f9d81be3ddc19f4f9b8a6e0cf225ec4bd0bda13fa7ccc6cb0db53cf679e8e3e8d8f0594363841c9f2f0c4427e4f95833235aa363c72f0d8d3e4e1fc8e949f233e1419f4e8186d63a027c7c0df00b13a5619d8e949d8b10c47624ee38b6212ca2efc50309fa177c7714f8d8322))) (q (q (ReplayFast.packedGroup 6 0x5a3dac2170f6929166c09066947b194484a4a35865e385a4fac1931cd526b60168e98807f00fc7504487832a121a035c1d500d51ff610b90808ebf09f483543db865e0f6a361c59713e9132e23a875e86d319cc6fe4351899637ba0e6c5b706a1058e2ca8dd8825b0c2427f40bb92960d02008c369005600440c5819502c629543618a6b025a2912008ca67063a0da452a80bb039a00443fe8a5b135a29c4262854b06722fbc7528f5f0c1e10a41d583ad00ae28d24d6ca6b135a3e8c52f49ad8e421a7406e8fc49297382c16247fd86d2295452287fd14d5004605d802b055e014c0ea81d3006a0cbc0088d590d56033c03180e91c5a28d23fec4171b850da63fe8555030e0da40c5819514e60abc015805303aa074c02d869b0d1e00bc52a8a451b86103c05d84b514b60ae422c845f023e28d402b8e1286d31ff452a80bb039e2a8c00b89ad147a2a5c52683af007a0bb40c680e503120da46d380dd1295005e18e81870aaa10c40a38ea30282046c08e84fb0c1a3b6c00b8df09db70bb42368ec99da212ca6f8cedb009d26b63fe8187154629144d68a7385da296a4d6c31d0aaa29540e7818d1b86103c75284fb097629c4306905514e614dc4d64dc3805606346e1805a9547295447a8aa301ba401a3fec02b055e014c0ea81d3006a1a3c34d8ec900560abc02981d503a600d400886ab0d1e1c0c19780bb14ce0c743fe8311146a356403180cf1e5d1ff62aa802b0ff902ee0ea81d101a203b47e28df10175299e47a8a669db737f425d4dc38d461b0c6e14ed5858a3abe7058fa287c70e741f14de18a1e0f92288c39d0a1214441a28de107c93a0e050837b206d04b601581d3039e105c0c6812c9ceb168c22040bf83aa074405f4d5983aa074c0158f8b1f8935566ac8520892310142488d549c7b00ac707c3291f91377e29d8eda9ba310dc1664dcd8a760d026e1c1d3039e00a40964da19c6239d47e24d9d81ca38b26c8c2eb0595353620b8efa98cb08cc2e54ad58686380c820494f9dca3d7248bc337062d244e1948f88921f3f7c7bf490b80f6009a483c36f072d23d606f877091cf0aec71e48d585e60cfa460c5970b8d22ae292852305361334447c3eb0c7921e6391833e90bb0f0c1928d7b202121061998f4690630c6c757424585d60b22061c0c30489208607a8333073a3d32400c06f01991ff676a84fc8fd312fc29784e08a5314ec3bc45238a520c2429147b5a102370c7a046dd80de031236cc2b900823a0a2edc0570b032b7456a455b8b021204123c21f0b81058e351805a81ef058c48780f71042071445581c71216195c18183150bb613f44208247162232d40c98c7681ef176c4208247062a0c0c36c87b501ee13f411ccb11032232d207bc5db0db2058c487821f1082091c18a8303039206dc455885d04f241cc15286fd0df21ddc3c680f7111e1b746ef8917122614042bf8fb50b821414237855a81ef06dc42e81c9115609e436c8163121e087c2ed884120e60a9437c878d0dd61bf40a588f50b52091c0e882391b9a1ac45c980f710011ed636c85db003a057c0a08247185d1b662ed801d02be05040b1890f043e16a44208247062a0c0c36c8ea509fa14040e481b7115621743268279029623d448b8d5f0dba375c6d08801111e0f9c0fb81d10496239c04c86910dae41f484146d982c6243c12386d91216072445586530c9a244c47a89170bba184446a894f0712239a36cc163121e091c32b86510c9622ac48988f5122e36442ee88e70c220e2446a41638bb6091c18a8303003a3b440a28163121613f436c891320f6164c6b988ab046220844188c2f0c9e371c48b46d986060c542ed816309fa242c42082470616136c36c87b5104207140d7849b1156217448385250caa14346a647b58db211bc2ed884102c6242c26d82471da221e42c5826b06060c5427e801d028a084c41881e118ca1b6c32a86cb115605940d9814b10b91b662ed884102c6242c26d8303062a13f400e82471da205146c68d8f104222ac418865518c9058e1238ed110f2176c42081c7039206dc41088ab10ba0864418825d02961b64489858b03c21b6c36581628db3091c2c985c7095223022edc247037e22ac2ed89131bbe223c36c8249049a21e43f48ed10102021c3da890e8db306fc45581c31216091c36c890f0cae31da36cc5db122606fc45581c3121606ac1238c770c9e1b6448b47958eca150a36cc247062a0c2c2c98d730b8e07dc6d08525093223022edc1bf115606ac42e82790376208410c81c31216091c32a85db054a1bf436c8777212a243c76890968bb70c540e183030bda13e40df88ab0376208410c890b03562174123824f04c2223c43c86dd1da2245c4878e11209a4242123d0890bb6223c36e8917048e377c48981bb037e06ac0e188211156217448586870432052c70887910d92065c843812108de0592123c5db111e36dc45588412096217402b8d9d122609946e887fd0dba245c321824710f21e5410881c7054a242c37c878d1c21091e2ed888f00ae091c2b28d9703ee210400e8e0f0282369a72ec3bb07f5383e2ed888f1bbe244c36e891721120c5418581c7035e242c293885d09b6143c659479591561b7448b827d0c8621e410882a50dfa1b6402b88211062420c0f0890f0b16244c2f086711cba0a440e545dba112) (ReplayFast.packedGroup 6 0x1c844838fbb1cc22e12483c02b0662103c741802b00b61a74390869f0e323824730834706422edc29682ed007a12ec78682e10b7202bc48349bb8c0a1a22349c19318d61a4c39081931cc22e02349c19b030e062c88b819300561a743828fcf00b20b1416180cf01a2103c1aa901102823b3484b811b14ae2f94636820f075e3cf20cdc9f51376066c237802b18d6037402f869b0d3e1a9c3838d7918a22dd47a98f171a9e31320cdc69313ea26ec5be81870056016c19886a30d36103c3ae870f189612e425a84bb089a4154526819b18a929365ba83db1891066e4fa8de906aa40b4015805b0d421afc34d86a7066210644dd818708de00f422f804f031231ac5ba8a4f14a2293405780dd066a083c1ac903b04ea31346a7811100ce0a840cd81f30d221b2c36b816703ca262a6a7c0e901da36745ef4c4b8ab2315463590af18ad2df601582ed18aa31ac5ba8c491bca098c19a8f03006a016c6268c4f17be1a6c1da806f01ca3a4c06349bb899e065c4dd4065865e0cec03249bb8d2600ac4fa8e831bd20d5402d869d0e422df42a78331081e061c41c89bb009e12ec00a89bda0aa02324ddc9f51bd20d54198869300563a0c02d869d0e4243fc5be8839213a26ec7dd854f0d461bd42078187008a312c4de8d4f205a077c82a907d21ce072c14e8e6116de431c88650e78a9e06cc28f86869a9f153c70b90a503961d546a7845d1cca415425950a58346443a4dec9f50d2600ac741805b0d3a1c845be869313ea00ac02d869d0e4243fc7dd8c4b0a9e061c4de82a90395312e6258b7f065e0cfa4dec54f13ea00ac02d869d0e4243fc4d38693036639845b790e716f242945bf49bb819e034406e808b00de2f6241cc187081e153c70b80b3016a010c025883b107226ec25a84bb1c3e135c22e89bd041e41ec0d281ca96fb39845be5119866e3da225cc5b50b6212e288bc1d703b604fa88acd9d01d23d4a889c2c522231c1c3918e60a21f06941074f91865236740748f911ea5380e7018fcea21b2dd45be87791f762dca885cd6b0a1a0f6a884cd730b96165c1ec4eff9b3a3c9c77f905ca187075c861510781a22fb2882c70f0d35440e3398ed0a20336745eb50ff8a7a0d1a87ec413193142be2fa90aea1f7064461649f788b63a444fb85211aaa0e042b9863ca1f317cc85750f7807a0b9287acf0906fa0b9a879c53b1fcd43c625f853109bd43be25f852f09bd399e7339026a1db3b440a150eb8a7a1c2a874c3291c11439e6f28b76a1cb064c5c050e383ce3c22857c531215d3b261988de9081e0d547648ffe9dd7103c77550d58b6216cc345470b86523dba1dec0510e161c0c386875d0dc238e427283bd00bd1e0e2ac833908b61e0c4fb90d502e9438625f853309c5437e25f853309c11e0e2ac8782a1bb3b1c0664fc79f8e0d026f2c02b06b2038c6f2456d81c615b286dc3591a5543661ac8c94a1af10d42cf81469d2703a474947838672116c3c184b913ee01042e2820f21ab06943178522a1a7065c0e550d18b5616b428a505d81ca4172757ceaf13593f9629983271fc93a0e2998e8298a331447dd8c48a19f034408950cd81d2412a865c3231c114326144872aa18f135c1394977890225da862c59b0891430e112820e8a3f147428f84b2a183079c04840db8bf6036c1e250ad86b20abc1a287210e0a42b416180031fa542fe3918344a0db41b437750bd8e820a8434850bb81d2367285cc5a106d93a26157870f0dc23a2416b50b786e622ea85ac28f0c7d42ce79383faa16304742064f6b87523daa857c4bf09c515362a68d5c9cff038473f50ad85ee1c1439982c109a60f023b5c76b0af542962e290a4a1571d043a684caa10702d48414f559af63d52854c359073e035479a50a7871a23b2852c62d07f21a2a3dac2610f6901ce0398026a14737142e050a19b8a05a284fc1d703b6050a84ec1dd03ae023284dc005017942660168fc8a12f02cc036808aa12b000416a50939b3a2b8a848c17d02de083a845cd7921131c1c3919000a10f0274107508383ce0222840c02d1bbd41de059806d015941d620b90739e5e0b12835cd790e0e1c8c833c53b068d3da617681891ed20b8a72dc17d1cb5417e1cf80d50785367e04e80731b3d399e7ef871e82e305c4733505d875e0f62826c3b5100140868108344a097037408a4f27875e3c9a81bc2a3022940460bb81e7028d2fce56e8bf2a00f06346114fb99002039a7cdc39f01b20f127c5c2ff062213fa273c31d09f6139c2804f89869a0db26f2c05f1bca0b0a7b7cf6f06813dfe2da82e69db30c7476c4f7181be3a7a7aec31d09f20c441e8412d85f604b27a6c555203d3d2e0ee81d90195028e051809d011128ae1ac8de8802300445154ec787723b1a797ce0b068d393e7e780df0d3a1c8472783429dc71c841a24edb86b20f1a750c6a500b13a0e02d83270d4939de012813e9cd70bec18485009ca3168c6d34e2d8aca15c42234e2187fe0f5a70ec5b70152083a70bc5b51dc537f60688efa9bdf1d540e54dd98b36111a6e1c0dd1df5252e015894b0ef12a8e06f8efa952f0b1470589a68a230bd428840a5814a3a0a2b6c1931c3910262b684088d6f035435b46b381aa1aca539c0551ced29ae02a8e5084c70cbc7a5425384c6094a533c1911ee1296e1938f9a94ab01447104017832a)) (q (ReplayFast.packedGroup 6 0x3984131871f074a2ab20edc3291cc2037c390871f0d3a1a9c02c805d000200a40c58f0700c603a451d8a0f03b6075c21e8144941f0764519904d14a500be19481d9141e286402b8e611a9e1c7c01786a71e0e018c51080e9209929a610081ff03ea080c50a8a2d1c7a29a251dc1d903ba03a407680f514763bd45444aad83b2077451f8ef515593d5607681129e4305e488b43ad863a0eb278bc20103fe07d41018a149df33d543504e1f857200f470f4749849222743a44ef5876a0332779c08b0452023a6b1c1911f4e358c86f4009801200347ef4eeb81a22fc24dac55906fa0ddc22c845f13693b8e35d81129bb303846ec49bb8d1a1a242e28631041d26d63aa83f9136a15ec31489ba9dbb168c2bd4e89886e3a2232dc5f70546196a764c0291f3911ae23590311d8b112c0a0472586de3b3a38dc65f0e361c92749cfd31dc53a2618c82ca9d07155c30684fa9cf3155c2004e25846e0332701c5f321e137a610f81649bb317ec1e342a1854239e26d8c085028d356639090009a9f0adc70f49ef805227ba667c535198f331c77a4ccb86120bec76e4cc78e2642fa62acc1f03222c02628c8330252210a625c0a1070930de1ff89fe985f319c0c68c1e97ef1d6486f4bcd9fca35e250bc7031359285650b8a15041d2e6615e82fd061e13fc6ec84fc93e3034c58c46918d2230a2273c02b0d3a1c1402c82c50586033c27349ed9c0640024ccc56b1b6125664fa89588eff037c06e8b98874f26644f889ed08f6265a149c2930efe0e9a5e0d0911d992e063cd85e10e56184c0d28e2494ff3d8c06549afa07e32ca4acc9af18e520e629f8c76852725641d3807908de02c40158839031605e488b82bf01a22df406e8a7f17ee3c9c6ce8293048615942b88441202241bc08d820f01f6333c1998c6b057e062c0678b7d01a205e488b8a7f17ee3c9c6ce8293048615942b88e0d08820d54808906f212e3c823c2c0ed0f0a02f25bec0dd01be332a527c0dd18d525660588a4f12b129f688889ac949f06346394959816226bc61b4691831a31c2273c40f06aa139a0fcd00718d5066e0fc8b7c80f3066c53e807921d2326203cca7d033601e401590e918d6037402f869f0e0e4364161409184c2256203cc19b00563bac0cd869100f2155452b8a7d012243a40158f0317d102468748c8880f30c742aa8017030e0ae4176803d096a12ec027818908b2117c6f4811f06aa3be47ae84f901220c5403c40918aaa02441b48a4e96fb07dc0d34a7d83362e3453e8b87172238247dd8323170929f65c383271c11298e2fb8faa94af0c747938d9d0526295a52fc0fb041d295e121872b099213e2528c3231c09024676290550121293e27c831107b1241e1938bcc8d23066c348877f816243a464d4691833602c45e780b1177e3824193832317a63eec5da419b8d221dfc06e802b00b21a74390819b19311dfe483869100560abc527801714a203743bf8059200a4362528c2af171203747794a4f8aaa06340c5802b055e2db406e877f1df60164207869d09f61c841ac8a4f063a18347528c2f185a296c8034a4f9cc23132498c5f7078d241e34880b1005603741d3883980b21a744898c9a8d232e043488c708dcf103c54b4691816200ac63586e7107215540c5802b0d22403c0158bf3222201bc162840f0edf3e5c7a284fa8d2300ac348876f17c91a462aa818b1b3a3c9c14986910e5613ea373ce3d0056332c3738839819e403a373c02b0dce2fdc3b7c0d1201d1b9e53e8a7f0652367479380e90526383419f83550e3e425c6a886a7020e02d47a98e6f2232331a349c2ed05c11a4620791128adf15bc1b6456d8aaa3aa21d3c0b1171d0e960748f6486630cd41d280f91f9907ae07a8f5282231a9c88a40b1822202c401581eb18d6037402f869f0e0e43f416241eb822200ac02d869d0e4202c43b7819b9cc22e32088c19318d6064c058802b0336382c088419b8326133c4dc90f3170104467f98c70816300ac349890718d6037402f869f0e0e0b1420c840f05861a6c38786a7033604442a785050242061c23782af00a20cc40f583a7065e00d41ed8f671ea635ac81d8d59089a16b40a78757069203a407981990a4612d474487530f36012c1cd86cd0dce3ee40b380b112610e9e01580dd00be1a7c383869083d70cc40158693120e31ac06e805f0d3e1c1c1618355058a103c34d870f0d4e066c088854f030e07ac5c38f03006a0f6c7a98f07089a03a460384b50e02012c7644331920e04447dd8c8883d701bc02b8d5101ca367479380b50086012c41c87dd011e0a4c0f481ea8223241c349819b0056016c1988de918d61a6c207841908221a9c08883a717823c0c7a98c0d01d2367486d43a7830e1a4c198840f0056016c34d870f0d4e1a8c3ae8de906aa241c63590af193e15641d38b871e06442c5f4856d1aa23252348ce8517750e9e015805b0d361c3c02584b5089a0f6c5c34111993a061c84f802b00b61a8c3ae90af193e1564644827506ae044486c427585da00f478641119c2e12fc015805b0d421afc34d86a701ba0abc02880af016602d402584b5170e0cd46448a6314be1b8422f820f04ea04445278be8822340ec07683a70222018c3a082a100661a42527cd9d05263c9a526c28f0a4d241e349819b030e00ac02d869d0e424004015805b0d3a) (ReplayFast.packedGroup 6 0x15ec301862712990a3614685628c3716cc14790c28ad7248c49281348ac7031407f43bf851a1b742c042db881e15ac1df4151810a08a4728905520fe02040a88303062603dc1ec81c50bb61fbc24087c682a308a46d3856720aa39442378151038a25ec23482b90392264c16d8f33121505461148da70ac601ec83f90551ca203040eb861b02a207044bdc1c90771216e4bd84751291031653f80c48383055c0e0461b840a05cc0e4830f05fa13e40df83bf0ad62244421891504b23e322b5c48108fa209a1dfc829124a11fc48840c184520a2406090db1b4d0ee64cd89a31412267450341c182b6242a060c2890452075c121856b1cde0302061c5331a7903060d98db704520a24121899901020ee46cb80c10db2075c2b590910bce15c43cd872b018608b430d80851216057418282fd07b2070429390d9077d07060e085590aa240c40a043bf860a075c848822d010a149c23290f3037e050424781070d0a0f741f490e721d20efc2bf885b071222e21dfc8df125a212c4928867077e143c1378ccc90b723cc42d881d11da43f610f8624a1e7424424690f1837e0502874c8e111e20e2449550e78fc61f7c1c487f092a7064c2fd89529c7f064c2fd84e487730a241dc8e3f1b2d0ee6183830d0771437e144824292db24fc4b683e112e5436e2b28242a1b311bc232461b8236186a0a9c1351ca105460a981508ddb1bb436750c78ef242fe7bc8f66a15703b43cc8ee29f9700ac7e5509d805a24da84bc0291c0d37860168e0e8e7b03d41ce83290d521c8439e80671bc20d0a83bc0011edd40f61ac903d067d3f2e06f89369f5713447d543b985fe0ee2410c3331041392601a8e490a6a3f2a773c02b1dce3c1a822c02b01be3d0a50cc07916311b8601a832f0dc1171e2e38d810b2613e2007c32901da1adc031800f0d521a9c38f8a189fcf0c8c19d8ecb20a631dc38f853f0ef13df663380b115fd3dd609b8f7c82a3054401346258a1e192c14285c10f1618922f1c5e30c7124de1ac89371f913cee18e83a90c1a387c1eb83551fcd3cb67ba833e940b18c414b83f493433cec3ba473587d23cb21e3c3590e6a0f1a2bbc5770ace0db24cfc09d07d6040a4cec479133d266e4cd8a05133a11cc4d04a05890211ec502499b890611dc23e899a8e93126c6ee45458a1615121c2c21d0b0a1d2216ec1cd004e0b740558384a027143c2a2c6210a8a403e3b28792a00f04a461443b99b2e090c03783b91e493c6e15b8f591e35177e1b1836b0bbd283e1948a0e9feb00ac5288a6e9fe73d4c7c290009fcf033c3b64fe58322381a7efc4c506763b4a7eec31b04893ce679c82ca9f9b00046ef4fcb9ef23f9a7d2d0451bd92fde5fb90268f6b120409487b49efb089c83e49c384d609644e14ddb8b0a376c7a049c78496099412e89c69edf269c7c28f069ed33c1c7c283449ecb0bac01e804e97330adc5cc440d8852103279ec06f1e793c8e1d88f229ec700e483b4f4d832a3d3251ec21f14793a9e0548ea6955300bc5544f2580ae3c927a8c0ed06b20e7c7a8456f80de3cf42b74dc19b823f127a3c43703020b340a38085009d20867a388210d363e927aec6270a413b2e01a862d06761b8629385210332113476544438652110a006c33300a61a9c370800d1e0d3d3e01e8f6894d7036419a80ed14d61a6c7c78001000a1ada7a5c33b1fb93cde0c58e089e6b0bac01e8181086e013c746cd91059a0bec7464e8f8e423a3c38f440d823a1184206478385d21e0a795c4eb1e553a9e1f48ea69e433b440444de39bc63d9a78bc52f08a212fc196851681f30e7c07c8f4e8c77104c58542998a3a0a6431d4ef59fea2bb2778cb1d006a2afa57bcaf70826105c57c4e8b9ee2037c79b8739000238e47c744099b220bac01e84091cf92ab603780e51d15110e19f8f791469101e16582c90b42101c221430989920c2401e8245155a0d3417040c99f72032248bc3b500ae0ae448b4e8f8d6a1a9c3c24e7d9b223a3c1224e1f863a3df2205c157081611a26f6c0ed1ea5139602e86a30d421d746bd8e7d09c9280e2418f4092b708bc2ca86810b951ed632987b492af07847cc816892ab16b420190aa929b04b4293456f80de420c02b856f0af23624737894d010a02cc10790910236050c01385a111cd25360378d891de20db41a790128adf158c2b745798af215a41b64253929a094c4ad89550496255a4adc25d04a2256a4f0c9e113ba193c50149e18cae192c4f0440d898e1032556cf391b212a761d48e951bda1c02544cf15009d2a1618e860d1fe129be06c805894d3165c2e54a53805e2a12523c0290e15290e14782890bd528fe29d80290322299c17a8f6e947706540bd8431028d28b6262831d1f5125867238114926f0bcc79a43a5926e04244b0402f805e28b41948f17074a28e607680d11cc228ce3908fcb0e3d0e9651c8f17200a28cc02e80cf074928e678b8a6f031606447908a469467290c7d38a331e42062c51c80dd00b9283e507820094331ccc194805301aa0e7c1a186e309a20f1250ac6a704031c7c730402f840207fc0fa8203005e285451680d1143228de0c58a21a00a017250cc0d11e42291c014900e941f1a9c6b38784874b07fc10181d903ba03147b18f4a83b70654790402f83b200bc7938a36805f29a4516802f03b628fc02b8e1f153a)))) (q (q (ReplayFast.packedGroup 6 0x3e160ac8db30a41312e625831b05953d7601e815b08d13a460d28f4a8dcb0ba474841ef88061d3c37281ef0ead379e10c8de71c813d662ee85930cc2184a79dc6450ba63eda6e4cdc904f13ce62f086189e3721a432988669e27396c010908280e7428c0b6403980ae00e403942f9a03a0be2744c09d05360fac081884f1e4e0ff24c6c21f042e2632731c58b024a07847cc908c869b07841a68d5283cb1b5c0f24e418caa0a92278c3cd0cee13c2697c4f51a5d243e193890e84f309e41524de5829a05aa352c6a500b9376e78482e6842b08548474d6f9ade423a3f5c7c90fa204a43f549578b1e04a44ab4dcb89420bc20acc52102b2149a6dcc31b087a13f26dbc029031a016a3a1c31b1e7114262058469057a009a283c39d0652014c39e8fd30a12141c033874307c934fe1948e8f0685341626285470a41300e07480ed1b3a300a4fec9fb13fa194c4ed42df8b6e16d416f4d018a963eba660c461216131560fd81f7020d13a627484f3062d312e7ac8fde981f0ea41fc8a9d07a12fd6130887e974b0c3c15e82bb060a10d42478f5d0af52d6e301860911cd2ac66c588a094ff0bdc26f4a67829637a2530c14f0a261d5a46ac329142a018a1e0c7090e0e35ec39188d5078112f639986e3097a0f12520c3291c1e0cfc0008f8690bb0e7442e499d897e2672518c03d05da013a50cc3af00de3d12504cf531f0a14a2503c219054927c61bb82e688c70fe479d40418082118c17149a385de3a224cec52f14cd177e21e85df1061266e1cf80d900a20ac419f87210d3a1ccc371805d09aa3e6a4c1c4c507f610044c0c33b0a9239024bfc1cf04f635bc4b7497b8cc23eb24bac22f0b9125ce117868114d125c614b908692df162c13081e092db165c63240ab81563fb204dc09b00250d363a386da84d30d3413445e38bc6375c27f49698bf643824b3c329064e2b324b2c0e9206d25761e5836c92a70f241b64951a0a61a6a4a6c46f00f125161ce8e9c928311d480348db8d9a1df41234897842e376a445c6a71fed21960178a608ae70fbc14d80a90c7a15cc1c3485b85d23a4418084cd05920b2c1a68422887310e478d485792d22504241896690930adc15e830f088e11242a987c6907b17ac47347f581be372a3e3c2b705fa13fc224423b84fe08ea36ec5b51c2e0ee4558456b81da28ca0b7cc55190500ee0b7803a85030c6c167423d850208f207bc7eb01ee009a212c7db0fba009a1e9c3d310b625e21e9c3d3128611cc4a243d388f612044ba43158a1e3efa189c4d7201e150a146c483048d08b6116825781a60374569422d95fe03445f2415181c231ca08dcc6701c231f2060c2fb05fe0fd2021cac900f22e9201dc11b0281004e025803b01820214114804300360c2c009801d00ae0c0c1898315010207140df81b303920a340a885db03820f641e984b90b3e41f41b4867b02821acc1168613040a0a3c2b98f130fea398c170818507ba109412b8583118e215c87e881684af222c46d883d0c96095c63b44258026006c2b5889710ca2124287825718e9054602180810fb501ee50c8cbc8087072401d80c1008616642d18151010201ec79386dd037e071425d842518511b760e081870975185672a8c6a80f7010c2d18151010201ec2cc803b018207140df84bb18521094233828d0db910964a08965024e25421eac2fb05c505460f48042818b01e46404043807608a406080c50102369c042807b051a010c70c815119010efe87b82e10672112a021c229077e05e403d81d7097212ec21283ab008604d418282fd11ce402c1e983d90cf617741fb83fe877f172c83d868107a9070688389f115c1054603c8b0a818b08a403d80811b4e00ec0608085018a4054116828f02a23b441df894d0382065402184010d661f740a984fb1f2e3aa430a83f50ae606144b68ca88d6710c425d41c18182020411682291b4e0efc7688151051e00ec0e086b30f8d253615b82cd008604d23e3c7c71a0204f425d46b38c2e1aca0e0c6170182020411682291b4e0efc0a8828f00760704359c4010d65070630b8ed118ee07040c5813d097634fc6f28b5a8f8f185c3e3894d12a6330463949538bee17d4677494d92fe260432589828f8f185c63b8cf31a0a254c59546b392de25c432389728c37064c641446788ce2fd406a8cc882a308a40bc8da6818b08a46d38179054e01ec040803b018202bc0a885b70b6a12e455890f7018a28c45128aa114823c0c00286b282a305441148da703ae1d5408d808100861f744854151854e01ec04080c102a1119e07080d3181d00ee237905700750d4e2ed87da838325ac4ae825912a10546062858080770d4c0e281c902a206cc01d81e900960204237808513261f1c1d3840508820adc16481c105f60c0430d852708cd0d4e0a881e9007607240e2846f06a6012c4c98e191b710d4e0e48352807707240e2803b06a7012c1d3403b82a207140df81c9129a0c744bd8429010207a403d81b308de02140eb85b507560f64306822d040a00ec1a9846692f711bc1dc81411d4a112a4a6c1c9038a020402589930f8e25341d347c78bb61f1a4a6c151085207a403d81c9036611bc04281d700760d4c36c84668f8f1fbc6ea87c686a7118c26283390c36149a01dc5b5085207240d981bf08d636cc2628205045a3d2c625803b06a6) (q (ReplayFast.packedGroup 6 0x23a8a5c2d3056e452c29e8c7aa29b05ec73b514b8352146a8a4c30f060a29361458a4c9087135c421514790961944423514587d60ffa8a1c59d011d45061f5884ea21f0af415c910ea27f06fc0e481a905a60adc89f91410a7214f4671514199fa14fc672513f856e211c89ecb010c37186c63350f3921a1374493451b856e320a16dc2db21e507b63dd838f11b905b615e82b90a36269205cc0b917e1059e0b681ed02cd31466288125024e21ea89dc8a1226e128c7c351398946233a88cd119226f128424f81dea26b240c3248904a23344647c35121a242240a899c023011936166c2808c92a716744a95131925a1924495512f85a644843298649135224b2896c2d3116a22cc32288b7135222a2895cf87095a077a894c2311ae5449e1c687a4a2470e2445151218ca623fa88fc7bd0ca61eaa88ac3891149443e28c8464a19b0f9c1bf5059923a11f448447cda21e1f344924fc388e211d44134f198b6617744734dad916611cc456496f842225ba61dc04b01192a1e23d88cc90ab0adc15c8a8308a22a522e5cf1b10a906a654381a90b9630ea11bc237105530ee13982b7057231e42288c84950f0ae40d482bd0b9611945434bfd857a0adc0128fc317eb16542234a87856e0ae417888c4937b230c23988cc8fd7144c64247cd88f6209a2e5c1a9056e320416981a90b9614fc15b8c7a8b97152c15b82b905e22322119c233123d10b6425884508f62032139c2b7190108de40a8653105108ce48e8653115d077e45088cd0ca6233a0dcd0591252249432688b083531554169830f056e0c140d481fd041216c42d98a871ebe2a5429b8929124a193415588b083530adc63d81df0aaa0c3c17e848705a60adc1198b13035213e40dc81bf124e3e1c458905517e906e615b830f060a14dc59481bf1f0e12340d5852483530adc0ef82d304662c4c18782fd090e2bb44328555057a007c1828e5f09ea06e429b8b29037e0adc5898aed061e0c141398237085a149c76081a91b5a205409488ac885b0c3401185dd0f363a5c6d6808f222a22a2139c2d31b7e41542ee9058846f0b4c890886e83730b4c48681b9116208dc492864d125217743cd8dbf1b5a21fa11bd0550b2621fc47385e11b5906e60dc907f104e04a443f423390ca155418782fd090e0aec27e84ff084217841198237108e22541258251116241fc43f4237861e0bf42aa84ff057613f421085dd060a14dc11b85271a0a12340d99058846f0adc6424233856e2c4a0efc1df056e319a0efc2b710ca155418782fd090e0b4c0ef8c3d046613fc27c81bf1f0e41542518871119e09844504233861e0bf424382b7057a007c18285ed1cbe30fc071823316e20c3c17e8487056e0ae461d8555061a0c14011805d0d361a8434e86a71af61c846b58f531f36296c0cc80e917b6311478c852684670adc61741df85a60c1417e8865057a0c3c00f82331cbe06340148555090e10b411b82a303bd08de18782fd057613f488f85dd0841077e02d86a10d7e1a8c37a85ed09ea2ff413982712096077c11b80e90fd510b6169830505fa219415e830f003e08cc72f85ed031a00a42aa84870b7241542c988e70bc2177406e805f0d461a8437a871d0d7e448c6d6865f0f9a13d486687ea8467155418782fd090e13fc27c842d224e0b4c0119129094641542e58233137a02241e588be94870c3c186822f14860aaa894c1bf1f0f3e1c49389250ca622c2893c2d3056e0aec011840106da449463289bca24b23fc481865111f536b61698249112a193c32b889f1b5a2262891c5ed05a609cc43f91218c9e195c4428dad1101447e42888470c96212a82cd0590c9e195c496511d837612ca88dd11b0c9e1954497511b9252192449351198946232288acd5f1f711fae18682b71f721f6460f81b90fd5416645b864b11653e1e67d88b50ca222ca67dc6570caa24aa600c65711fd2ff618682b70046033c5fe8f45197603645f84bfd861a0adc01180cf01c6035c7a28bfc8f9b0b4c18688510f9a20dc3258fb920b208bc4254ae781ea35a2169c2b91926327c6008ae7056e0ae403c846f05e24454466832300564004390871f1c1a1c143878389058a11cc1694c01856e0c341828ce906460cfc38f86a71756098c7a98ded19f603a46008f871b3a100288ac0191b0a36340274ae7a22a2b9c5a190010e3e1a9c6f68acea22b2b3c88a8f9116854456567830d060a098c5aa8b43222710047c3510f88ee11e4414510d82aa11b2885c0dd0d49441e06e8a20a1ff167c0a150fd90de095444350f3921a208c2418910a1d343a4125824f109943a641b8259116920ce419883704a221ba419c24b049220ca873d0e71066220c12c886ca1cf439c41a826b1135439e12882551099436e45987ab071a229286cc33f2187414c38f4201a0a60802858ce0f1699428e5288fc4a11f0ae415b82f0a10f22d444182491135410e45d900b0f5940762cd8440a02b3fb4477900f87161ef27f6c389071e1ec212dc7d9110e096c45a4439863610e201fc0b3007d3f4e0b98dee826704cc0134693807a1a4a203c301080d3c1602b83af075907760ee8f049f6f0f4404383d69f1b10c421e8b25081e2cfc5648f8d168e3e661ac911105813e361948e610e421c7c38286a7058a00047c0806321762b827c3d0431cc107760ee80772051) (ReplayFast.packedGroup 6 0x33c3f582d30046023c2ce834b079222a429c841f8b6617741e7c86511cd0d2e07580cf0046023c120c59d056e0aec1b641bd849a02e209bc3c9011e03ac3f588b3035204dc0a2c59f048104de067830d056e008c0658899049a2fc40688b1281d71fac16987a31abe0d2c1e7841f01d604dc0a283cd0a7216cc2ee886511ce05ec87f4145804a3e1c8959137028504de075841f079e04841a587eb03520b4c15e82b7026e11042b2859b1f0e320c0a28881125644c42fa85ef12de0a6436a8f1b0dd608ec3cd8898828b06a415b82d3083e1fac09b82bd0882166c7c3834b079e194c0e19108826f03ac20f83cf0696357c3d187eb05a600940a181450a6204dc32b83cd037a23ea298c41f1abe1e8c29883cd11fd14c61e780eb004a050c20f81450fd60b4c09bc1bd1f0d03ae20f834b1abe1e8c3f581a905a60adc2988f87190604dc11b857501d6194c2fa9131221e08cc3e8891108ea32f23e8c2bd056e39d2075c2d3083e1fac0d487a31abe0d2c29881371f0e0f3c0e180ea8aeb04dc169834b083e06a43d18d5f0a621fac7c383cf004a1f442d18574826f06a415b82d3083e1e8c6af834b0a62320c1e7813b026e4424329891109ba212a3e8c46f03520adc169841f0fd61e8c6af834b0a623e1c64183cf02420af415d823704321f4409e848b01d608cc32985ef029a44c44258da91132059436286eb1ac11f467c380250aeb070c0a0441f879e06a4012841f0aea43b4327c2bd056e165424f84408aeb0d2c6af87a303520b4c2ba83cd1eb2169e47d864f120915d620f83cf06961fac0d482d3057a0adc0128ed102861f442ca86550b4d107e16990850696057c2ba841e8b4f4464220441f879e1f4432a914e879f0f3c82a83cf0696357c3d187eb03520b4c15b841f0ca614c47c387e3109a071c41587f7183d14c629882d2883f0f3c1a58d5f0f4606a4169841f0a630f342cf8dc70a71107e16981a9056e320c49585f518cd0f3e3f581a905a60adc20f8531079e3e1c64185a71256220426e85f5109630c409481bd046d169e298841f081e0f3c3d18d5f05a60d2c89083cb0b4e1fac7c382bd0576194c3268883125e36a444d8249056e30c4094812b105606f442647fd980223ea1e7c5310f46357c1e683cf0c27234c47f838f07121ecc80588e48a73241432688fe8a6314c429c85758f46357c1e69129103d14e629885930f46357c1e6841f069606a429c85750c2514e62c985b1056e239c2f08877025230c4124888c8a63107c3fe8883119e14c46c5882a8a630d2c10881a905a60adc0948c430a7230a42548499124e247c2988da28a730b4c29c84d3124d1ff620f834b05a61ff441b81a9056e320c20f84dd14eb134c0e1883a906f195415b887f04c204a461847fd86960b4c32a9151210a134c40c441f9abe1e8c0d4841f057a0adc1e690c511ed107e1a582d3083e245432a8653121a24443cec8c309a70adc15c84a905e1107e16982b7035211143f5834b0f8a33ec88c434b8fd606a416982bd056e0d2c20f8449088a166c89d441f9abe1e8c3f588ad083e455445a441f83520adc641834b1abe1e8c3f582d30bea137441b841f116622a41e588a303762054618812910de0204257c38f0f55107e3f581a9056e107c64182d30bea0d2c2579085102912be15b84af1861107e1a58d5f0f461fac0d482d3056e22c48aa88b51f0e135c621841f102a12be094905510dd107e3f58ab086971fac8a988ad02421e746af87a303520b4c15b82ad0572455c45a858720ca320c2fa85ef09ba134c65c8a7514f220dc25788b311520f2c45187fd026e20542408cbd069622bc24a88a0869714b4201841f0e8a31ac34c832306963e0a3fec8ad02420af401282b910de050c3fe84970db622bc3a384730806107a257d15720ca454c6af830d05fa009425783d10b2e3b446fa8142895f1fac8a98d5f0f46008c1e584af0ed23612257c025095e43b2832c7eb22a60b4c7c390651da244e2832c02520c9455e6af87a30fd645528a9cd5f0f461fac8a99155879a22a28a9c7eb03520b4c89d88b5056e320c2fa82bd197a11042ca85bd116512be25788a0a2730b4c012913b114212bc0a14d5fa272357a8a8c827229f362c46450cd85760ae4866513985a606a415b8c830be631f26afc1a90c2e357a884c17901d70484169892b0c9a24bc2d9821d0b521fac7c38865120606a415e82b7004a0aec4158141027e168c22088e71b5211bc24585d1113608cc0e8827721d205340b286c50dd61b7c6fc823b0b9603ac28e89a91011357e20089028fef0af415b8125024e220c48a87e78b4611223f1c1c31f0d1f7e3a5853109951f562cb836c8f8b0af415b87c48fa306a415e82b70fa2165489c84408fa3009476881431b16233a3e2c59508911e8e3d184010fcd1e8e3f587d905a60c3415b8023229a1e8c3f8864d0fce1fdc2d98d5f0bba219406387c511ce356c2cf87d50fa209245f880ed17291e8e3f387eb0fb245341b487a307921f7c18682fd05760ae488481fb07060e2c3f1514d85a60c3417e80230fe60f6432987f112da3c828a5c38b11d944fe49289290c8a249a3f5d14b039244fc15e82b7057206fc0d98863038a209c8a68225055608141479149125211b43f5891aa29b211c15b914d10fe049460f50ff804a166c87f46118c22))) (q (q (ReplayFast.packedGroup 6 0x5163a98a61036a216209bc09505a622d432388b101d7134c450409585a6025430e86490dd6446c26988ce812b0a741698095125e04dc7c3892b028a2454075846f08e6443c11940eb812a24bc169813722420a74495821d028a24540ef90cd11e23e1c15b82b901d614740db85cb0ea61b341c6838905e21efc47084ad010a08dc4418129211903ae04a892f05a604dc890829d125608740a2891503be43344788f87056e0ae479f889b071a0e2417887bf11c212542568085046608dc0758882836f3e1c282851d0a32172c119814f0ead0516169829d026e077c09b82d3053a3e1c15b82b91b9504de04a8137119e128c8474137812a0b4c48a8145026e249c0d888e10b1a233c8478d8b08de12644158ed1123e08640a68883080604a40b286c70fbe1b120d8c02312da29a40d48e00828b02540a284a9119d051604a892f028a247c3b488cf1b16220c48a80251056050c4a041458926443a093c4a9118103ae23a814d0492255a04ac2d3028a02540758127226a04dc14c85651bea06c2093c0eb028a02541268127036e134c0b688d1219a0a642b285d10bca31946fa88191172230c3d688bb1112231410c814d0b12025c2d7834903a209dc6b841b7824e0b4c32a82bd0572446c46e890d219a282c2c488c911da246c6c585af06923f0c20188271da221fc0e7812912de1b5436d86990e8e17bc20e412785a619542ca8c6502c6446c46e87bb219a452a075c145012a0b4c32a8127036e09340de80eb2236134c46840eb85a619541878305057243348a089a901d6174412d82111b6a058c292425b860a423c26984991155084628288c9103222e446188bb111214642c4834903a2255446241bd9b16234407585651bea23220dbc1b705a506c60de81b0824f051404a82d3024e06de89a8137210a08440d8c1b711ee058e0d8816284230b4c09b81bd895222fa0dbc40f103e00943b4910f028621dc4a088f8824f051404a81bd210a051404a81bd036e062c0b1826509a608442378493024e217c41182191cc63b4443d41278b0e1374093424d856e0aec2cb81a9229a0db2093c81910b2231410c814b024e08ee20186c6842305140de81b7031602540b184d30ed2230c13288d110322164438910f0432398c23a88c482c7058c24f8bfc837b025416986552236218c40290cd11da16bc04c81bd121a1654632810d0f7506f616986551192362c4138ed10432052c43f812912fd06de0a28a75012906c6277864e83530adc15d83cb0fa903c615e82b9118a125c40c409585a6194c3f8809511321e6c375409583520b4c14e86530bae093c04a911f01e20844040888081e30b4c890829d0dd6093407882d3053a06dc7c340f183620744403827b053a0af415c85cb04761bbc37886d301e205240a7846d046503c635880f1033d06c6403827b0dd60a747c385050a32147411985cb029e08ec37681a0812b074414e82d30ca64484375824d0352201c13d8f87043602540de86b10362146428e8233029e172a0d8c14905a63e1c15e82b908da08cc0a7814d0b9606c411b424d85a63e1c15e82b90b5a16bc11988ef0a3211b41f382050c7d06f616986530352201c127827b0dde36920d4c2d30dd6448414e8f87053644bc1f58fb30a3a08cc2e5814f05360fac16986532282226412781d1225e14744e082b90ae63ecc4fc88ef03523a241698653201e237a0d4c083010e1ef449a8881012e35ba0a2c2d30ca606a40a2810f0f79051606782d30352448437580c70ca6051408588068353033c01181a912da3b4404741a9819e008c79041458536267a075c29b111d032e1c588ba8173032c05c80eb019e008c047896d011104de481865511f5032e76880b981d60b4c0a28137017206a429891211132093401180cf061a032c15b82b9037a32e439a83eb11de0dcc63741a98a6202e41698653026e1e8c3f582b705723e1c8878233035211cc48a8dcb03bd06a605c80eb028a226c12687a3056e32f205cc137004603ac067830d028a032c3d187eb03520b4c15e82b7057222cc44385a903a214c47c388b504b6320c887857f0bde08cc45480b90ffe44b414d857307d6141428e88a50c7a172c2b2814f088222b46d684030eae335c67a874d06ea1d0209bc7eb05a604dc45988b70c8a22d42ba834b0fd604dc2ba88b305a622dc32288b50a7203ac0678023207115d616987eb026e22cc45b86450aea22d209bc2d301d605143d182b7026e193444f824d0b7a32f209bc2d30dd61fac29c80eb019e06a401181370c2d051607580cf0fd606a416980230fc614e430881450dd5184616987eb0fc614e407580cf0352008c45988b70c8a22d40a2c5e1028a184229cc53911511f8e3f582d3057a0aec6d487e30fee448445447f781d6033c0d48023028a450a3f1c0eb019e031c6ad47a381d6033c3f582d30a621e8c45988b50c8a22dc45480c71ab603ac06787eb0a621e8c45a82d31166191445b81a9056e320c2fa88a9018e02e48a287fe8173221c15b80b88f4703ac06782d30a62448437580c71ab603ac06782d30a62448437580c70fd63e1c0de854f135106f615b87a30ca622640de88068f470adc44d81bd1011031e18680230196450406346eba262194c326892e8a6314c42bac1a9028a03ac01180cf061a032c15b8be7056e034c633453181d6) (ReplayFast.packedGroup 6 0x100e3a284030df5032e06581c710311d1606386430afe0af415b82bb0f1e1cec0da88b90b420db46c983bb099e17f237dc1af10b1032e06588cd043e009400c80230e8e1d2446780c70d0619ac45088d10df610943a286fd856e0aec2d0895c8df709f42e980c70c8615fc15e82b704ce0a9437e86fb0eee1cec2e08f3b0bfe11bc45c84cf1b251d2643286770b360b4c78c88d10c9a072445047478196233446187470e9219b44674749843e009400c8023018e190c341866b0ab62284468877d0f6a09f46dd8871054a021c13384248e8f032c4668745917206d61c4838f2085032e15d82b90cfa06d406388cf06d235cc3d681fb0706032a3a0c4eb09421102378c5931e3207d48244155857a0ae40aa46ed83ae167c2bd46eb84ba20d236ec5dd0b263aaa36dc4d30482124a18ac2bd05720c5431088530a0a142c4d2887c8dab227c12588508da709f413b889e8d8f1ff445445a78b4e22a234cc8fb0c9623fa336c2b70576254a329c59d1e31193e0af8025027e0af415b812b0b361124275887f024a211a2c8c2bd0576164416d85b50c8a166c6d746498c962412322c2bd0572007c23243e78a260f9c49445138a1e144c48d447b922211ec4844495856e0ae424a82f08c7b087c0a6847b11b605aa308c2b70572154c1784473905211cc41144cb8e96142c26545f5856e0aec2d2836c8bdf238426b88dc8baf244447485730712021446b45cf827a15f207bc0f70fe5172e18782fd09f23d2427f45a980563ba22cac92710fe09844584299853220aa2c8c7cd104a246c241891c869b0d34843401f861e007c00c830500460ae40ac85090a411636423826b10fd03de0128019004603dc26b87ec8afb0af415b87e68aeb0af415d81d71db90d361a690fc8a6316c42d9868683c3078447644a5894a14c4492457392221edc1c688e88a63129448d84731219129682c847108ee2442144c4a50511127615e82b9221905560aa849d08d1147646987b3071e23fa249c8e50926234a28cc67f0cda1376269849f8f66127c47244d3861a0aec18282b906fe0e0c05483f4870f0aec15c80a9070d12b6110821b116512ae2c5857f1101127e1c688fe89270e2c3d9441d937a2312201c5131f7d025604a80c7116904de0638137125d0a2618782fd057a0adc1448595027213fc22043eb87d62134421884687d743cc26d84d9122909560638643119a22244388255112d0f2e10f83ca87cf143449043d98a1621821a6c261049e21b20f8c219069a1bf41a581f111320f2e0b58dc514790d2e10c834a83e308640f8814d1c82093c44943bf916622bc1bac21f147a05346e7434d8eee1b2451e816b029a24721a5c277049e3902189c46f018e190c15e82b9134a123428288c306261882184c277049e0a9214cc81104c22052144c2bd056e2fd213dc2852025079610181e482c70a3c0b1403f80da00fa0f1c59103c5096e2418a66849b16c436e423d807a0efa11dc265138508de01582c480830ce402040c78bda031a119d0d51375084e1978eca84230ce44fb41f386020c220f2c1fb21e9077e1778f46839f03547a8414f87f22a720a2c0e1206d03ae15e82b90e91031e06382d301d605140e49124828b051416981df0ca2053c3dd804b039d053e0ef82d3026e03ac0a790cd0ca2429a0f0c38d0f75077e16980eb124a04dc0a780c7061e0bf40df914709fe136c0ef41cf81d6073c46641df8f3631cc12c8898839f0b4c0a286511191053e4968651125105160e480c681d7031c0e480c7045e16c409b82bd0572290c15581ff040a0a3c144914911ce3b44442889f08da15f42ca825511a2362c075412b98a2208c408812b101903ae494882d1242246444284d7042604a41a640c7828a0254063886f0b1603ac45888a1211e362c251846f0932205445688af042604a40a684d70475051604a88a907fe025445988a9018e21bc10b81cf026e22dc1f383eb114a1ffc0a788870bae09540a2838d0f55053e04c8095116616a41698f87026e22dc15e82bb0bca36a479f82990a0a14642e582330506053c0f987511f7a0e2445685a11145051604a8137116e22cc45483e7114a0fac0a280832245051604a87ff1166031c43782170b1605143ec40c7826e025445b8ed1116622a40ef87d903c2229406383eb0ffe04243d580852245031e04a8137116e3b4445481df018e079408087fe83cb025476888a903be1f6418682fd02121eac04283d907f9078615d8137012a22dc76888a903be1f6415c83e70ae606143ff81090f55077e04a8137116e021c45188b3219a44520dbc13908890516836823c826f04dc04a82d3036e19140a288b2837b0e3c3df41b7826e025445a82d3028b18740a281c9227d058e187830d04120a2441e41458c96191c495413785a604dc0a28163036206f476881df110616446c7895b08de06dc46741df85a605140b181b1037a162432381371b1e256c23788c9036f362c24c81b6837b238432388dc836f0b4c0db8915124e220c415891f042604a428584cb03ca1d320dbc5ab0c8e174c43f890d104e246c0e782130252100c0db900b11da0d2434c86d50e8a07842fa841c836f0d5489941639206191c47d414582c61e7409b85cf028906d645f81b11171051609b8d8f08de124c25588c510323b444388129042605340a286cd02c9)) (q (ReplayFast.packedGroup 6 0x8bc33482aa851319bc28e427b856e39dc222828883db0c3c17e81c904f506e615b82b9003e0bc416981b900e604dc340801f00961a0c0df81ed070d10962218b5083db05940de81ed09b60f3641f838f0f4d06f60de88e0870f11bc03c8b0c85a706e403981370d060c3c17e827b837e13fa0dcc01f0096147403981370cfe08bc0128023011a16642e59055054a07148784167857a0ae42528ddd05b5049e15e82b7203902de251801e80e7008c00f84cb00e6059c05b82d30a72169c25481270ed230ea05bc0730996007c02580b70c1a1b6a05bc01f099601cc0dc816704f2013413d8593054a427c3248605016d0a9615e82b70946110213dc0730996059c0dc827904be007c026862120aa065c323812b1839097e0ec85e10c91093623d848108ea24720a4c59b029106e600f8073009619c40dc41678392059a0b5c04d003d059e03984cb02ce0b4c83d827a82cf219418284cb00e60c3412f86752192059c039801f061a008c025816b019a0e1c24f416b809619d407386050c1605ac4734167803e008c0b3804b049a16c404481e30c0a3b42126c073003e012c0dcc4cb09b905ae2db849e82cf007c025807309961b6a05bc04b0db501ce00f8023009619b40458167095a02dc0eb807303fa079c2124073803e12b488180b7079a033c0b3867b0cee3dd4336859f03ae132c2f6830f061a0c1415c8da71e92048416d816b16b63ce47dc81ab0a4e0fec16d908f09661134321804b07d201e40dc824d16762d042eb8359083201ca126c967067d06e615c87210e3e1ccc3878edb0bc905ae1268e17154e2a844f68a2482cf12b400f9103016e19b402584cb00460b4c04584f1037e06e205bc023016e007c025866d0115052615e82b70e8102de256801f0096021c83c867b0ce612bc83c86730cf619dc32184ad0b3e021c1e680cf003e012c26582b70572160c79c86190ba20bc41fd846f009a0f74369830d0572072c0738fb9016e03f439a81490f221bbc311889f0daa37e20a4c7770d92164410c816702d604840a4857d034e1414152855b0bad16464148fed1035160e0eb830f05fa2d6c27e81fd081e394477d8431027616447c644ad8b060f3400f804b0046090404640738f5e237c40d84ad00e512be45184af1165192e15b82b905e2013425946498b62164c47346479066221c375886c8c430af415b90c48bcb2cbc1ed8ac48b07007c2a0c02300960222265c01f056e0ae42658653040607d46f5804b209215e41e4849e8997007c02585b30bba078c899449da11e007a1f8c30d060a18a41f8442596b6065a20fc58b12de3f842ff41ff888a1f4473b416383fe058a152c92d1166212c44c86d3049618846fb8a0682cb05944954289825630a213dc699125a192449442798d8e1a2c1694267861a0c1412fc4d307e108c625d849d0961078e15e82bb0dd906be15b82bb2171059649284db1095050e2bf821d13421702075c57f043a37242e040cb8b363c6200fc8bf0196007c07588cd02ca050c10e8221042e22843d68871010a004c45c80a1071222ea0a1c143119a2324468864b05a606c415e82bb053a1a1c2c187730efa1d2c6dd81af03c622240ec85e1046221c42cf857b04121caa118c1e311121784468830f004a0064182802304be0974212883b079a3b04697852710b2230c24e8a611189078e124824b10e23dd441d41af84fa192c15241658196232400f80eb119a06c40b286430cc619bc46788a10afe08742e0877d1b7606ec0d7883b10b2099413c41b1857a0ae423784771bba23120b2c2d30cae050e0e288a081d703ac4688667018e1bc446740eb803e08c407588cf0ce635ca075c0cb003e03ac46488c50a1617b406386470ba60a2434088c31142135c2c3847104fa3ed43c787930e5e1cec3b28d530bfe17f42a0802d04ce24da00fc0cb11920ae440c8143119a06c446780c70c861a0433388a111a208642e9827d03c6191400f88c50a1611e40a685451f6a348480087910f261c8436487650e0a05946bc854283c7050c46681b1119e031c34088a10cce234413e85d31032032c46482190c86078c72086f90f1a384431088590a160c4c46241e38196232440c81b1119e050c46680c70d02228433388d10ba609f40f188710b8a11bc321830f060a0ae413290550b9620ec09e88c3096a135c189852710b2143c13d8b5d2196348a0f1c2190b16098444e8e408363050c466802306d219cc0d891030119050e40c80cb119200942dc848303c612ec461841f119e132c16986570c962284468828f1afe21c40a190068997232432186630ab6234432287730996231220fc8c301962324241830f05fa17b40638a3d09ae13e43be8dbb083e19bc450834b0f36222220fc8c911a2191400f88c50a16352a0f1c1e30196232416980c70c96233c468859b083d078e06588c91032078c450867b0cde233c4688a3d0ee61e3470881b310b1078e3218819043e032c4648483057a0aec43281e3119e166c33188d104fa160c3be8dbb054a1b5c5ad857b0c0a166c2f288710b9e3ce441d824b11111b5e464830f060a16d47af84b9156a142c46245e58b36092412e8889107613d479c45838b82160c33688b883c70a7410f85b911920af415d85ed147a14c434387750efa1b5c6dd834b111217946d485750b4221c445c826103c5) (ReplayFast.packedGroup 6 0x31c14a801f0096229408687b0852b01cc06380950372199c186830501d20dbc1fb80f7093a0bf4187809702ca13e415c801f0932012c290821507c2346c6a38d2d1796144c13bcfa12001085606388b7021a1f020e8c1d1042a07be03980c7012a06e433380f705fa0c3c04b816509f20aec15c835903de0dfc1fc8d151a522f1410ed0bf200107be1ad835706b203dc0dc849d08de059404b8073018e025432188ed11e223a447985ab0ba6007c2fe84990f0e23ac28581ee842b0d5407480f7093a01cc06380950372170c17e830f012e059427c8531061a0af415d80230d120f446d480cd06b22acc60888e70c5203bc69c41d186b20d241aa80e901ee127403980c7012a06e42e182fd061e025c0b284f90a620c140e88667003e126402585211552239c2e8838b06b61eec3d287b90f821edc0f0c50b14e225520e8c36f01ee01cc17e830f012e059427c830d060a0ae41e883f31a2a0dcc69c40f7888a0594039849d018e02540dc85c30a620adc15d8305057203dc1bf8383040602a447386291c660db40588b0703a20d642f741d1812e031c45687b7021a200a07bc1e101ee059404b80c71162135c45640f783c201cc0638095093a06e42e18165012e0af415d80f704fa09dc0e884d7123236a444840f782ca025c0f081bd093a01cc06380950372170c23781650a62025c321830f056e0aec18282b910ca239c2e880f7121a23a41c5801f11ee235c16084990cce0db438389090a4224641fc87230a8a0cac19f40f78372059403984d711da043c1c588fb01ee06a42f741e180e6031c0dc88b50f7e23c41c5890311c2043c0d487f283a30af415d827d04ee24a46d488948373059404b8073018e025400f868d0d0e012c866857302ca01cc06380950d0e025c00f868d219a012c0dc81d1037a135c476838d124907460b2849d012e12cc226801f00e6031c04a868d0d0e433402581d103c2085480087210e0a40541614215803e059403980c7012a1a3434390cd00960bf4187809709f22efc80a8e9b07b5078624e81d102ca025c259844d00e60bf418784f9000200ac5a0832303b340047bc82d683a3007c0b28073018e02543468687219a012c17e830f012e13e415c8d0d176a0ca480a8e0d166906e60b28073018e0254343801f0d1a4334025847481ef059404b807301ed059615b82b9003e0bc403980c70ab202520a5c21d0b821e2c3af40b79a5a34341318bbe812f127404b84a1003d025e24e8097029602dc03980c7012a007c3468925009643340f04097857a025c2d082bb029636a424e846f00e6031c04a801f0096129c251848f0d1a43340b281b903e20c5441441b9818e436a0b2c07308e9052e24e8073018e025405b8686812f01cc06380950a62127415e82bb003e129c251848f0d1a1a1c02590cd13f2052c2d185751b5217443148165070e06e44598829124a1ef44778899123a086404b81d1069609dc0a68d6c8373173c267849d00e6007c253846f018e025432181b9102a204c1278142837315fc2e784cf00e6127423780c7012a190c12387750e7639742fe4165857a01cc0638095093a007c25186870576052c2d18da903720c3c17e84ff0a6215d431482b90c4e0cac34690cd0096103c6358c73067e059439087051fda0b020dcc0c700e643a4443889b04ca20d20b1c29503b20c3c0128019060a008c292815d1b5619020a5c0231876007a09bc0c700e60d32063c14b042a031c00f8137009614620a5c2fd061e01cc0dc83cb0b4213e409b814b042a031c0b18685037e0fac639879b21cd0f2e03981b9026e085406381630d0a16cc18682fd056e0aec15c836d07ae020c43288e70c520dfc24f4163842a031c09b81b900e60c3c18682fd056e0aec2d885970cd2058c1b683d701ca219472288e6842b04dc0e4c0731205052e18682fd010e0f5c2fa4137837201cc15d82b912e6007c025814b0bea072449587bf071a23c4866837f07f204da0e4c1b912e6007c0a585f5077601cc2d282b705720bc402681c908de031c3378215124a24b441484a50f1e1e4439d874f079615742c38911091e2474285814d08a90f2e063866f125a174c321822503ae11ec2fe8f4902c908560dc801f05760ae40a585f5018e0fe41bf804d0392012c18a821503c10c56893881c842b15fc0dc801f05760ae40a585f5018e0fe41bf866f077616940eb8073056e0bc402681c908de012c10f8a3d0ef61dd4365873b08f6123c10a838d1bca1ee210acde511d5052e03981b912e6007c02681c9009612b406384ab0c8619bc0a5888510fe1ea440888810ba60a341c6877310e61e347538315050e1fea0a5c073037225cc00f82b705720bc402681c9095a031c337846f042a09ac0d981bf105e1634425880d02960f2a10ac0c70c8612ac02584af124a24b43de85d3042a1a5c3c485ff0c02135c1dd81af122112be0638643056e0ae4178846f112d12b615b82b905e201340e4846f009625cc15d892712561efc441898d071a161447890cd06fe24bc1ee8625036621a2252ce110366219a23dc1370c86385c47385d10bfa06fc1f5447591e224ac1c687be888318a421042898bde235a0dec7bb09ae1eda0dcc441037201cc22281bd0512031a222c04b003d110611781b8870f01cc0dec1bd12550b4e0b38cae83ff0adc0ff422f851e))))) (q (q (q (ReplayFast.packedGroup 6 0x3c60398025031603c4092815f009a06f60a0814f803e0adc0a78c6682bf007c28d414f803e0adc0c78c1e82931134039824d009a11ca09bc18b003e0adc0128cfd197a063c8378c28824b007c05c830f05fa0adc28084fd14a615242a98b5b10aa2a32078c18b00e6007c05c830f05fa04dc0a7813701e2057c0c58073003e02e415b82bb0292180c09287cd222e10c45469028824b007c05c860300e605240c5830f056e0aec1828b99018e108406581fd1ebe2a54525907d024a193c2858884829f184427f4137803e0adc89e4127857a0adc2b49117089103c60c58073003e0c3c15e82b701e204dc09381b9029e15a454587c7094e445a0dcc073009a12840ff414f80e6013409b8827024e20ac26d8c73003e0adc41381271056136c547818b03fe01cc05c82bd057609ac12c88111026168c2be8da9174a053c416412783161134039801f061e0adc1828149024e18842539117104e032c290882d0a16321209bc0f1031601cc00f80b9061e0bf415b81af09fe04dc2538a8b151a2d6a09bc30f05fa062c27f80c7104e113400f80b9061e0adc18280cb16b6148409b882c8363007c05c82b714ee29ec5ad41af80e6007c30880b881e301cc00f80b901e218440b6c7cd01ef013403940f188de062c039804d03fd01ce039801f017206c403982bd057205b424b80f708de107407884eb024d03c60b6807302be03dc23782bd0572125c20e88cd035e2344078801f0172190c46785d3080506d600f80b90b4604ec424416d836a03dc2378073003e02e432182b9103223345438481118a230c0b6910f2062216446885050a920a1409388cf0ba61d147da41b580e6007c05c81b18cfa22fa0b5c01f04e5052e06e819300b903de0b5801f056e0aec15c837f029603dc039801f0ab202e20a5c073003e02e445f86770cfa19ac341801f0172190c0a541af80e6007c0d780b882d701cc00f80b902d606be33588be82d70f74039801f0172190c13386770cfa1a0c0a5c8d1119e2334450857f029503de85b8cd6816f037c57340a987ce218c1f383d910d501ce03988b9015222fc464801f0172190c18783050d02199c33988a111a2233c13e80b71b3220640b588c50a42142c23c8fb50f2603dc3ca416b891a191205bc01f017219cc467866711a2174c34088a104fa232418782fd056e0c1427c88c309ae02dc67e816b06262164293850f1a0505ae46888c9003e0c3c15b8305118a14840a7c50b1a0502de464846f08e2191446240a9836a233204bc60511cd025607a850680e7025c04a80730776007c05c8643061a0bf400c88c9029e02dc06388e71b321744302804f1032233c042808310e20f5c3ee858b12e6199c13688a111a209f46f34097812a01cc00f80b9061e0adc15c8eb9029e025c06388e719b202a445d837319ee0fe41f840a9803e02e415d830505720dfc1c180a90c5238ca0b2c1bd0f7d02562d08597012903de00f82b7099e136c3e2883b037e04f44508cbf04c221c205bc14f00e6031c47380b701ed053e464801f061e0adc18285b50b663d7c46288d1026f142c54a40f7919a23241dd801f0172190c2e88605119e15fc2fe87870eee28f440c81b10b823d041108871010a1eb205bc073016e0f2445f40b79192233415b82bd099e364c23785a100e6007c05c8643119e02dc26d86fd10761f742e7887104da225a063c01f056e294a05bc01f01720c3417e82bd0576233c3428fb71b52095204ac073003e0adc04a80b702ce2a3404b40b7812a01cc25885b5012f007c05c82b71186232426b88cf0b3a181452988e6812b01cc00f80b9061e3ae415b82bb0572336446688c3119211f467e8231029e0dfc85b8cf680e7007c05c8643056e0aec12081af06da17d42cb88cf119a230c464887108fa225c130826b114206fc41d401f82d61114063807302ca025400f868901ee12740dc85c305fa0c3c04b84f90a620aec15c8aa911ce18a41bf8493057a01cc0638095093a06e42e182bb02ca007c3448da901ee0bf4187809709f20c3415b836d1f6e04dc639401f839203dc24e8073018e02540dc85c30b720bf4187809702ca13e415b82bb060a0ae433381d106aa0db41fc801f0932148419580b7067e1c8438f87230e0a1a9c38c82c3072200040318bb506e62f2a05bc2b9016d07462228073018e02540dc866703a21274187809702ca0c140f787bb0f5a1efc3e087b70f5e12642e9858906ae14840f087b883df01cc06380950372199c0e480f7093a11bc17e830f012e059427c8643060a0ae40f788e111ba228c47185d304fa007c24c852111b2142c2a28bd31fe6348a0f7c38b03dd07460e482b90ff2074439a881d042a206c00f804b07161e9210ac0c70372074440a844503521e9408787c883a301cc4158097018e20540b280f7093a02540dc85c305fa0c3c27c82bd05761a246d48813049e31ca0e4c1d1042a072440f421583a2031c45441c984320af403980c7012a12740dc85c3057605940e886891b5203dc298864310ca239c2e8888d0392093c10a83090b0e1bfa10ac09711ed080e31483830406239a0e8c1d101ee127403980c7012a06e42e1846f05fa0c3c04b816509f214c432182b705760ae4333801f0932012c55488e7042a1744143829506fe0f741fc862306da1e4440d88a311b21b2410c8de4852b) (q (ReplayFast.packedGroup 6 0x8c33e830f0cce0c1403982b705720bc424c8521094600941f581ab0152336c5d4821d19cd008e012801900e6007c05c830f05fa0adc04984a30952170c27c8097009a33dc0128022809b0bf4187801900e6024c2548025094613e400f82b7057201341b9802319b1013600f80b90032024c2e1804d11c9025e02680190b62007c05c83f1079d013600c85b1003e02e415d82b906fe080c2694025803201cc00f80b9061e0adc18286610cea19c42c980250a06013424c8521012e075c549909f015229240d5812a812f0064039801f017219cc33084d30b62025c0258492809b007c05c80190ce6198426985930b6201342e6849303ea025a026c04b00e5009600c859304be16c4039801f01720a9430181b109ea078c323402391f6240c26b88f6803301cc18782fd056e0ae4011804d0032009427c848f05e1009600c8023003e02e415e82b90a92154c2324019809a00940118073003e02e400c86110d1900660118073003e02e4308801900e6012c3dc891d004a013400f80b90d0e43341c688ea809b006402688f90032013448e8023003e02e415b866d14a623645ad85b7071223aa026c023003e02e415b85b514a62d6a012c023003e02e4012867b0c1a031c2da804c818f007c05c80250cca008c306867b0cf206cc054815d03a22d6a026c15d16b500960f6802380e6008c24a8023003200940e18844804b01cc026801f056e320c012818b037206f2011c01900e6008c07580c7094e055448d8845121213640af40c781d6008c00c807301e2123c093891b108a057c26d891f019603dc0d9802301e200640758073091e211448d815f09b6247c0128621027e2474063804b0cda1ee41c788d881ef0c3c1828521003e0adc0548c8481e3008c07883eb02bd03c600f82b71906008c012814101e2167c83f8da7018e08a4336814f0f4e20fc1c7884a81e3008c0128141003e0adc0958c1e81d7008c00f80b9057a0adc15c80f703fe0b6c16980eb151a09ec1f584650c8a189c0f140eb8032008c4228167026d008e01182b7003e0ae4669801903162c7c075869b0e1e0f6c5cf40eb949e0172063c1d7003e02e40f7868c8047008c00f82b70572031c58e80eb06522e72075c01f056e0ae419f87210d3a052c65c40c78316006419181d900020c8c00f82b70572381c77840238316006400f82b7057233646728323164e008c16b80011c0d008e15b801f05723364191871310f100660a480c7004603c4039801f0172190c18782fd057a0adc07580191096213409284ff036a15fc25085a3101a111c0a6821f048e0484850401981d6007c05c80190aa605aa00cc0eb018e008c00f80b9061e0bf415e82bb09f2168c0b185750ba2172c11286871b52040c49388b1112a093c00c4103818e007c05c80230b96089417e830f09f204f40b185750d0e189c15c8629065603c415b810318d630c484b8b128207008c17e830f018e13e40b18575003e02e42e582250d0e18a415e85a3057636a434690b3018e007c05c80230b96089415e82fd061e13e42d182bb0d0e36a409e81630aea18a4039822903ee07ec15b8447094e03ac08180c7003e02e43468687219a05a486d80c702da093c08687be8033031c00c801f0172190c4928927028622c20b6c0c7089a226c0f8881282d3031c22688090ffe07c43fc416383fa172a063c02303ae113400f80b9056e05240758b5b03fa2a3483e8553086204947ba84b2804705240638023089a007c05c830f056e0c143068609035e05745ad8f191ebe2a5486a81b30151057615b81e0804701cc011866d1875031e06380cf01e2007c05c82b705720524075815d0a5a154c6718cd720362c920aec0c7029201cc0118c3b05fa0c3c27c86fd003e02e40f6868c8293007c15b8019190503ae0a480f1089a01cc0b6804d09de10b2063c54100e5024e15b82b905e201ca00cc073056e0ae40e48dcb0392133c078801f0172190c00c8925108e173c43f80930f9a031c3108897037e1652063c4cf0392006449280f1108e173c04987cd104e053443f801f0172190c7a0877b0d96085c0908168812701cc15b84a7036d0066039804d0392133c06380f100e600640d981ab1096049c06582790cda012c1e640198392133c06386210242166c3e6844d003e0c3c15b83050a4a00642e781bf01d6024c407850d190903ae187844d060a149400f82b711662204433850d03a232fc54988e70492178444c4093829a007c05c86431bd21b14366874b0efa280c14688530aba143422a4019804a0064226815d0392133c0638621024203c400f80b90c86212c4068127105e072c10f814d0196143412d82a7055221440e886c5041e024c2af40c781e216b4226801f01720c3c15b802500320c1406380eb0d0a1a342d981b3037e14940ae884b109a20344178755147a087c0a6850d0f36024c3b98a91106a09fc36f40eb80e6012c3e681c9099e113400f80b90c8608542e781ab037e1a1c2988235219a058c10c882910560a6440a80eb101d0866226801f0172190c10c892b1106161431e421983e20efa10ac0f1109621341ba880c839311340e48149003e09cc078844d003e02e42ac911d108d07be2cf8f1904f1072629681c8812f007c05c82b70576167404b836c83c315e430941d1803e0c3c15b83051ebe2a520e4c64b00e5) (ReplayFast.packedGroup 6 0x29440b7805a8533037c7964289950a31da135c5330a6e2d7a133c4431611003e007807904ce30a41358323067e1c8434e82891dee394c62d829592b24102144c323067e1c8434e826704d6052c6148e53186a09fe4fa904084d70c8c19f8b710e421c7c34e86a71ea637b40748bdb1b3a30fc617904084cf00a4133826b04fe09f4651427f86463e745e1426b84ce00a4135827f04fa00a414481d6851b046405789e885130644143cef7194909fe133826b18fa00a413ed0051f1d09ee059804e84d7099c13d802904d60c8c7ce426b80523bdc1358bc484f7099c0148323067e1c8434e8f8f18f9099e014826704f63c0c730871f0d4e3d4c0748d9d17d909ee5c6826784ce06440c68c2f1dee31ca13cc18d1c1109de7e48b4484e7180c343426d81be3a82135c3231fc9099e01481d684c31a747c7425f898a260207bc40f01ed096e17f83b108463f6a12cc39d1c960d1212ac417152d093e38f901882af055c4d3415d806a0572126c4c50a963bf4829833b17fd091e84489ac845343044f541638826058a0a6c33b0299085e19d821682d30ecc0b64045801e05a45838229008908be3c08d6b07b610040cc844d0aa23572114cb0b086e0bbc77b8fdb059a0bec18083550a9e08041918acb067e1c843998dd915790116583800f02d22c2c1148e610a9e08a438f86a71ea603a46b5819906461c3c7478351005e0f6c2268523048e011421a85b300de1e6c86e40458b66060425a84b30f3608bc0e580450096015c03790dd0032165c7ff4229864608a419f424185363d82114c7210e66090455f8229157909061918acb1e9a2afc2f68abd04330d6410c42358f364132110c0e11579085e1d984cd02d905a60078169042e2c1c58790270e421ccc585843705de0b341aa8dd915fd085e5838217204e1c843998b0104522bfa10bcb2920021c843998229163505a65868b0b001e0c8c7c68abb030206542aa8f4d147641bc01d811d08da12cc7688675067e072c0b4871e841b17ec53f82208413083410480ff1c51003e585800f1ca6003c10b8b0120021c8438f87050d4e35e455c8ff31bda087e074821e842f003c10b8abb001e39847f9872101d203b4382821f005a0b0c1aa9093044f032c569421f9b3a2b4210bc21716ae394c5934039898a3ada007c21f157608d45838227001e098c584400f806a003c1238241161609dc0cc833b076a444c316802f0a9e09340c382ef0972065c0c3854f0396148c15482a708ba3ccc01c820e849b422c580424795c2153c1318e6115be1c7c19d86a70e1e414c6b583db0622066422687811e22148a120c035001e30a456882631cc22bd438f833b076a1a9c38787811ad60f6c2008199089a1532113c235160e2ba458790270e4237fc1138afe83ab07541fb4235843e2c32118c5fb06861c843998dff1cfd08a61ac8dd8844f063c4b442218bf638ba0d8c06f1e7a06c210fcb071616087c77b8b00843f0c8c84c8ae8843b0d540fe4217842e2c0210cc0e11e59085e77b8b0a842b03844984203823204541c780e90cba187406041ff86763d7c6bb816c83fb17b479641f18252273a0f7c33b194107b602a8f6c83c707840d581df9cae077a0f0c2ef1fb60b3425a82fb06c60dac22b876a83b3398419d90c283af0c8c70341d58c5a10043c041338b6a16c425b4019803204ca01cc0190071074e00c84e88137006404d40ab803202aa0e8c0191215054e00c81528393006416e41bd80323c020dcc019145904d600c8134836f006476c407d803201f20dac0191f5106c600c8f24835f00646ba41a98032355a0b6c019062d009e00c802682d70c8c79b84e71ab105a63538f9482cf06542188f4d1d9a3e5c7a24165a18e0d84392416386b20b020afc417031a16a20aec7671d7d056e3cd852282af1e6438f414f898a053a0aac3591f8d053e2a48212829b18b47c241498cc2147a0a1c3a91f2504f621e84fa8277038c73441378bf6138c3ad8f72825702cc00941278032384a092c1d303aa1a3a087c4c71da615da086c3a5021a042c49941038b42396207bc355059903ce07480ed220103c601a832f0d6e001478140eb9bda3082065c31d1dfd031e29a807881733ddc52d40a9844e04ec72840978032055c0ad802681270c8c8014073932636cc1d3404d81a23acc6f64025865e40ec7a98d6b01e6413a011c53b1412431c7f780990506413a00fc261083d006600c8073003e02e418782fd056e0aec18282b9004a008c33e866705e2128c24c84f90a42024c1ee837f009a3364681837311da23ac28588f2809b024c00f80b90032008c33e830f0cce0c1403982b705720bc424c8521055a01341b98cdb19a614cc3cf892907be243a049c01f01720064011867d061e199c1828073056e0ae417884990a42170c25186810096009415d809702ca024c0d4836d07f233e467085331162043c3f640938126007c05c8019004619f403982b705720bc425180250096025c0b2838b0511025e00f80b90032008c33e830f0cce0c1403982b705720bc424c852105fa009425184f919b2340c672832d07ce0cfc38f89f3174d024e00f80b90032008c33e830f0cce0c1403982b705720bc424c852105fa009425184f9009a336467b8d0319ca0cb41fc833f19de2c9c390871f01be1a74387909500b1013600f80b90032))) (q (q (ReplayFast.packedGroup 6 0x5ac50c8bf8824b04240358099820e003a035c025032a003c0358017063a3a8c207809901ba03440e08bf1051214fc4a5406b8a9600940678179001e03743bf806b02ce2fca035c0350a961314007812500f23dbc03541098212003c8518c84821300940ca8179001e152c0848017063a2a14751840f0286428c64090a3006a0b447b78c7f0372291417888cb1baa205a0a1c00f1df62e0a084c54b098a00940ca800f0212428c09284310ada0802092c0350a9613147b7812519d633b419d814f20a6093c6794125801e03c401a854b004a13147308f6f11aa1c7c07486a70e1e09348298d6b07b601bc091c30703320492084cb89001e27b45c1410781be037466640a789f21404296818b0d490266262831d035e0062022c0dd18d9003e0538abb006a011401289a30132003a053cabb001e029c813871f0d4e3d4c0748ded008a03ce6ce8ad2814f2aec022802501e6005c05340f385a20bc40128179001e2aec01a80451f3e2d5c18e81951f1a3fcc72b814701da3c340428eff15c1003e587800f04ce2aea007cabb008a003c0a1810701e614f458840f395760c8c1a0871f0e1e0f6c2268f6706de1a9c7a980e91bda00d47d8819901e5041e02280a79fe603a40769092801f0114012831d020e029c01a84c5008a0eec01281090a5a14fc0ca8a851ede003c1858200821311bc0538035008a0c74017802505a23da42a58efd1d462fbc21d84290c0e042451183ab02ca40a2084c1b905e2231a053c025008a0c7405381079f1a3a8a053c045063a00bc01283231dfa06547518bef150a103c21d84290c0e283455f8acf20520eac80c853f0e421c7c83987050e1e000416082d506aa1c9200cc4c5063a015c1d780e51b3a01bc0b68f3d020e029c0518019026a3d14735404582122aec01a82d1008a3e7c5874109960e2aec01a8323141e0cfc46a8f6f0e3e03a4353870f1ad63d9c1ed819906de113458480f395a6008e11a802281b713142a4852080730c742a4803881b30e7c06d40999f3e2c2a04bc4c902d100de04b8508804b00240128ae8801f2d540dc8b4c80130c8c004833f0e3e003c262854b0212110c829833b006d003e0078323067e1c7c3878109207e00945874037804a2c22004c0090131008e19d83f7062214aa004c009004a003c29d8529082a1c9c38f86950e1e03cc01185290e3e1c3c39387610e4237fc29d832308a240fc25f8f9f01b243bc7018f170a2a00dc2f882850c46361c0cf4009804a003c0048b491596048c29a853f16ba2d7c21281438e02050c074836f1bc63d4a091c0251596009400787790e421c7c38286a7135a37b45938aad15c500260078009001e14ec20a85290e4e1a54079871f0e1e0094011c109218e0f6c2d784531426008a084c025157503ce0b085bf0911002629487270d2a1d843908dff0e3e105429d832308a2331c25f8f9f0fd243bc78b8e6d0a2a00240c785bd0b7617641428feb0c450366294871f0e1e1c9c3b0853b0646114425f8f9f1dde14541ef800881332c34012c02500a20c8c15880f3021202640b7854b0246056c7fa80d9073e055c6208e6106361c8425e869d031601720adc123013205bc2a584c50212009473084430e3e2f8403786a70e1e414c6b58f5307b60c1c0cc80e9024b11340ad80cc824702640b7854b098a07640844099801e04240798e610e3e1c3c1ed8453089e1a9c6b58f5305061c843998e4906460ac40d086cf0132266c0f68f9b0baa130a04cc10901e6398438f87210e661a7404c81250776009402883230562037c820812307360ed437183c509aa2f8a091c70f1ece0dbc3538f5301d20cec0ea409982460262092c00f021239240128c631cc21c8434e814b187103ce091810901e604942a584c5004a0c8c613833b21b104960128125001d03ce0128c25004a30ac0848025001e03cc504416f804a003c08481259c9230b2091c443021300945b64099984e009619180291f3a003c04c8025021213142a58b890886398438f81ef20a504265c48e49194d00960b780990636003c017802908de0094262854b03ae062c15b8a851a023a9429f85bd0b8e166c3038427124627ec0ff83fe80d73f9c6374025864600a402882b1024a00d47248a711e06075c73087210e3e1ca434e86a70e1e01646b58f5320760f6c7b382830212042c2d6845306e2068401286d102c216fc111806b0245049618d80290646075c19f87210e4e1a7434a8059019e2e442288535199e12142de8b930c1a3dac5c54099801e28fc652816f0052003c51f80990a7e049410980351ede075c730871f0d4e3d4c07482390e0232aa109c247001d04960078535005228fc5e98f03155a306204cc16f057e003c014805105621de439087270e3e1c8c394869d0d2a1a9c387871900b2084c2828247006a3fbc8638f5307b6049414185af0132114c0d086d10dee1ac40b0810902160dc42df8399044612242c7835c848f28fc5c742138052003c3bc87210d3a016451f871f0e1e26bc0688aad16d505be007816f054a14b429f82ad048e131415c8cf31742110c1098cea857300a40eb82b78316063414442ad8a6a0c8c6428ffb13590a960b7800f0ef21c8438f87050e1e26b415284c50a962e0c51a9053067631fa152c7790e421c144d68c850ef21c8438289ad1c922e0a0b7c2930052) (ReplayFast.packedGroup 6 0x24e0cc852a80cb13ec7cb8f7a8033003c00c8ac3001e019477e8019032a0b4426280cb01262cfc178831d150a2d0c2de8161036a0682065c00f00ca00640ca854b098a10c4243901f147605ec2b6831d0dc2177413186dd1b7e2cf428f8f4a8033019477e800f18d600640658093063a3a8c2078dc3173d032e77e80f88033003c63580651dfa00640658093063a3a8c0de840f1caa3bec63d40cb801e019477e894d18f500660078c6b00ca3bf426281230196006404940cb801e121c18e80dd01ae1a6c34f86a70e0e032a091c00f034e3954354869d01af3f1463d40cb806a003c06b8e850245022e0148f8f1929019604580cb01263bdc065800f00ca03e404940658196024c77b80cb001e31ac03280dd006a0cbc049846f0a960574014818d13de35a40a7869b01d21a9c6b581990221057603c8c3c829f00d4007815d0d361a9c0a780d682230cec1da8f610f36200206bcf071a49032e0458065001e152c06b81f9019604445de8aad02dd032e1d780cf14ae3c9c79e80cb04860d9c7164111955a003c0ae81110d35035e06b8ef7001e03e623781c081af003c63580dd1dae00d40328057098a0c741d7816d064206d40078c6b01ae06346278c3d00562b9a06bc03508de0c7403284c500ae06d400780d70d361a9c03c812281af3b5c0ae4065801e31ac06b8adb17be0634014854b098a395402f869b16d21a9c03240d7801e03e458284c50676152c0078c6b01ae07e45c390530d36017c0148c2282bb3fe402f8029187903e60078c6b1caa2c1400781f9170e003c0ae80f9189d07065618079173d05760ae8799000a3ac20b4c02d21522b6a0b0ca451195053e01a800f1456048e7838ce081f300a47814093801e3254007809302d2053c77e812302c203e40e0869b0e1e3d9c1b98c9681f32f7c07c8c4e82c33bf42a584c5001e0cec0b08951038300a45378be8824705a418d81bd0126053c77e826300de152c01a832f098a003c627802901be3e3c6b4869b01d21a9c38790531ad6048c1ed414f82d20c6c04984c5001e07042a58b3f15b603e459e833b029e1b845a185c70b7a100407688fd130e0fb47ef41c182d20c6c049800f037a06861318b3c80cb01940d341698342003c0cf81a1012605a42a58035098a003c63580e31f8a3bec34d840f082e414c17d833b1d523a8c0c58ee7189d068600781a1167d069e01a800f1e0e37b460341a18126003c58f854b065e014c26282b103421c0c39889ad15e2065463580e1034e1aa435586ad0e261cfc1ed844d03822cf41ce80f514c612f41f28b4305f6187406d41c1898a06843cb800f0676053c3708b430c3a0a8c32d85f708ee19620d3c035001e3d4c7838ded01d22cf456d833b209a1e6c37041a1806a003c35390531e0e0cec59e419f80f2338a0b7c00f173e35345ba416b882e2a8a0b4c00f18f505965dd8aa3173d05860078c22824f015c07383528237015c09341098cc63eb2061c057076e05b2058c947128611f44a44093801e2e1a045c00f160901ae1028db31aa9009629d80c28047064c636400f801e009403581790046022c4d1810d03162944820814b18d9022e007806b0162022c06f80dd01a22e5465d8f9117e1022e007806b0162133c08d861b1441011e802814a8047009400781090126008c06780df01ba0704664805700de38dc1b38e192106022c047804702a5008e03585290e3e1c3c0b083db089a003c29d8fef0332431c1b78a091c9200d404980dd004505860498109001e0374068877f16ca056e18c812586ce3bfa049c125001e2884092809300d6133c4dc800e812700d4035800f064614ec5048e49218e3fbc04986a506de06642268193004703a47b480ed18de31d40118be4824b003c0358323024a029c5cd412580d6003c191853b21ca1a92084c00f00d602c4084411b801e01ac0588b8282133df40a5869d0e4214a464040a79c0a052a035c00f014e0494084802502f2029c007806b171e28dc086c43703bd04260538099001d01ae053806b021232ba053c0a7004a005c75e819500d6003c08680cf01ba034408d80791979046e0128ebd001e3e8c7248721172a2d9450c84e6821b029c01280171d7a01ac007810900f20592053c025032a05e40358505001e0b44053846f1dee10c42aa8a3b1e9a01e4837803b1f2e047423684b50966012c881907b0396069c14b82911f72046c086893e814f00940bc806b001e056c78e843d10620c6c0f4835506c6029c3bf80dd01be392466440a7805e003c1918109194629b4053415b80d6056c0b0416580d604246404161801e3204724810901be2e820adc00f00f239243bf8108814f3b940fe80a68287037c63e4109801e3e7c7d180011eed01ae017800f00d60424092c0dd18e50426017806b196600bc035800f06460494084831906ce2e3c6398eff1cc21c84519869d01da26c402e4125805e01ac652802f00d6003c1918f9d067e0004390871f0d3a1a9c387805d05ae0b54226836f171e3dbc6b58f5301e206640748c731362008c6554109801e00bc03580998526320a035c02500d63af4084802500d63bf404c4109804a01ac75e802502f201ac78e8ef720ae3bf4168819508d620c42d28355087a0c6c007832306c6021c1e98d3d156a253c14c406b801e0424067806b024a03740688cbf001e)) (q (ReplayFast.packedGroup 6 0x31ea005c00b002200e47dd804900c2313459d8d27180a105c6fe40618092002c00880391f7601846148b3f1812119c0168ef91f1d0186024800b0022018401580df02d62f7c1cf8f5a80c30124005801102d22bc2024c00b002200e47dd8049189a2cec69389ad0e1a38e404540498016004401c8fbb009223d459f40498016004403080490ee22bc2030c01101c231aa024c00b082e3bec0058417009200e4008803d078e046c635803900220ce42fb8b430c5a3ccc06d4049801600440248af1208a313a024c00b057e004420b804902ca2b0a024c00b002200e419c803d0092037c59e80f5073a046c50b8333098a1a9c374806707ca066430e8f330a55012600584171df6002c01680111e862cf2005c01100723eec19c84c5001630a45528aa71a4e338c59f831b048a030c6358355181206341cf8fd48017004401c809300922c7c5cf8bfb187a337c07680df1f7600a47c7869b0d42053c3538d670d7e35ec6708fd700d2002c03081991f36417c089811504be260c2f68355015e0a74674808d0caa415c2a589fc809300e418d824505d63eec2c080e70152411c2a5804910ad02a60088c6b00720ce417582df007a37cc18d8d91084e09147b280a9037607144328d0104a6178408140938022131401c8339012631ea0a7c6a11af61afc34d86e901be03d419981d51ee1024e02b803d0636353c0498ed282471af435d86b50d4e3f62049cd9105d60b7c1db4011807200440498123029e3eec7828b8d02ba2d8c0af8b6482bb03448068efb01f21a7420b872120322dfa0a7c0931575048e0088093029e2e0a049c03900223c147dd80930246057419486911c110576194815d14722f5a0aec02b065206d479b8a848247024c01c8fbb161629f45744093807200447828093029e30bc802812300ba0374618414f9e6200e2091c0291b6e3bac02c409380720044049802f16020ce478283a904120c741228d9106ca0d7c213857b0c0e18cc2a58d0103563d82049c03900223c147988ad71646048c58940118022024c0a78fcb1711053e049801115722b140168221126d024e01c8093002200bc0eb8b82812700440498abf16e22e845d18029064a3e72049c15d00710046049832900723eec008814f034207646148279199107660ec891283432bcc53e8b46829f3eec7e5814f1bc230a20a7ce610e3e1a9c39087050e6626b4707835915d600040708ff71262066412f8afc8023024c01c8fbb099e14140a781a1002200ac0f68c291a6e3324557818d1b6e03d477380dd0e161a8435f9037022604542a1829f0436416c3b141ed83b21c844d38c6f18b2057e06e815e83b31a743828fc5135a070606e8c3483432bcc5a38b45005a09520a7c0931c7a378457a80f50341024e19480390382024c0ec8cbb029e2c820ecc02f03ad024e01c81c1005e3eec0eb809303b207b41948ec9185107b606f83291cc203047ce8a0f0e421c9c394819900522f6c399871d0d82097c61881bd188e14fc1518203126107664c1819901830ca47308f9d0e3e00044454093807200bc0e081d706520ce401e8b131cc2038438f87291d1e1a9c3608ad7076a07640ef81cd037a131406080e907de024c7f440c1876a03043cd80c883bf3a541f989651655076619480391cc23a3c56b8339007a100431681cd01b5075e19c803d098a0c6c1228d9105d6245c2138df305be1604073810318961f9420089830c0606ac68041c183ae0ca401c83fb03b2057465d814f829e30fa0aec02f0382176c0ae41d9805e076459041d78072077c19481d701be05746208e6101ea28ca0efc3291d92075e01c83fb065200bc73087210e3e1ca439986e90d8207645898b2301c203d40eb41d985d622f40e041cd9e66046a0e0c339007a131418d82451b220bac7698df305be0d3c1db81cd030a0e0407381fb1dc1057619c803d063609141758e231be63ccc0e48d9b1eca071c175802f067213147af80c301ce1f6a061c31b0186364201cc03902b906be83b8a9682af28547f4405b81da2b6201cc0191842006402d8ef708de00e45608079173900e600c816f1dee131419481c102ae0c7401c81d9019e034c06e8ad9035e0ebc0378f451c41076618e832918f2077c0de8e0916722b6473080ed03b1077e1948e0916622ce407a8e6103b3391c81b4039863a00e4306840f181e0ca463c802d1c122a5c5984157803205bc77b8019065207040ab80e1213a3b2458e4157965e382466a405f882e02ea02dc0191912006402f816f1606016c0148b7318662f748028d6480b7016c8028b848247034c0ab405f803213140b7812318922eb45968c6b1a1600a406e805f01961a6c3508cd30dd21afc6bd831b155a06bc6838d0901ea0ccc0ebc1d51d3d05be0b78c20824700640918b7315de441c61941238032048c0eb8b9715822ecc5ce80dd0195075e1949097166629f458e4123898a0c6c55681af0246075c84b8ac083af425c58a8b2f16620384730885d01ea1c7c39486e90d82075679483e282df05bc58141c19972382458a41b59dda0ca40158417031a20e405d41a79c1e2d1a0d0caf314822ae20c1cdb30a4505be0c68c6882c30e74726834482bb0064644414f805206347034123864a0ca45d840f980722a14207818b0b5102a60c180a91dbe0a0203ace6f00ea009a065c4170b51) (ReplayFast.packedGroup 6 0x2c0098549098a04b47af84fb002a3fc40108627205201ac181809f055206cc7378525006f01c401b409f80160054009854909f63fc4010879b098a04b47af8627205201ac181840f1b72006400e809f00e2079c05840cb845601c4058ce6f0269008626282fb09da3e1200dca1f15062a6c00d8a9e802700540058019098a152c77e819517de04b427d831d081e10a421d8f85109e05e41fe8021016206cc292840b08d23d7409f820b05e2004c78640b18122344459c8cdd0036347a010c0210039024e599807919ad00863b48975013d00766358b1518de32e400dc02b152d005600580150036219419c845b1a0a17742a384c51aaa3d7c218840d003a0794316817109663b442c98f1513e215ea00ec5470672131422d8d551a0a3d7c2188e15081a3eb4084897b0cca147c010817f02e20dec6ed401b802a3d34005401590ca005400e81b90016024c19c86070c1e006c1d4803d00ca10342bd83610de5024e00a831d17de002a00fc01f114d007619c803d00ca002c00a8f05063a1034262854b032a05e40ed8ea317de02c40e581010876181c72f857b0036007485280b30125007600e8e5a81630c7419c84c50a9606547518f5f149a2a1421d82ab02ee10340fa8225075602c41d640bd815a2e8c0768bfe815b03d40778b6681531da46c68146814b0dbc410403f807e276204ec9b7135609244d9409386f602b2048c9fd0122280432b89de8123195432889dc811b25ac048895e803f21d400f890080cb16dc7bf406184e63aec343403f84ba092c4e240218d1a189c75d4015867213142a58f5f10ca002c0ca840d007e0054073805700de1b640108087010207a40f38ec71e12054c27d806502223874767857b0c061da41fe89388043002c00a80e700ae01bc36c80cf007e00846358339098a152c7af8865032a3bf4206808d081e10ec07c8ec7027e074c0af8d8906aa018486e815d01d205a458f80d70d421afc825408d8016065480b403f867202a200ac3390152002c0108c6b067213142a58f5f10ca065477e840d002a00fc049808d03ce39546cb8f09026a41443e987cb04961f5c6bf86651bf605640524093801606544328339098a152c7af801501123c4c8178f0a807f002c0ca8865067213142a58f5f002a00846358efd1d461dbc80883031caa3c2406586d9004e040407f809d012608a40f280a30d8604bc01f819f167d02c600e813e811f27846ca89fb0c9a276a036c54b034a3d843178dbc807f02c401f848312ed00fe4be847f12f10086047800b067202a46cb80e70b0213142a58f5f10ca065477e80bd002a0084036803d02f23c4c01f80cb014a429400e8e7280db002c0ca8865067213142a58f5f0152005440585631e12082c1be81e5013a028c0498dd3026a1b0c3f787e1071a1e82010c10101f5005600a802100da424409f81e7041e429473940fb90ca3c4c06583fb0fc902f600583390152023c0738581098a152c7af8865032a3bf4751901109f60c0c2f680fb0db2032c10780e9020202746e983551b123a5c12f819901fa02f470d80050d5e3fa455f40bd82ae2b12002ce1b07821abc35c82c31fd2001405e8ab681fb1db407e87291c3639845d040fd8d5e3fa45c140fb80da2f02065c6d9014902a6005819502f2040a052c20f014a3d8a047c00b019603f402b8339098a152c7af886500de1b6408880a90016219419c84c50a963d7c02b80cb01fa01bc36c811101f2103477e8195076a023c06781bd09e610ec207813f02be36247c4835500c2437407480fb028a0a740d987551306053c0b281691642077c3608e1a82d30b0471a870882cb3bec0b48165174105a60b485f7137e275c12889d082d305945d5414f829e3bec5ca81659cc20ca45194145839606640a2809f82ba027c11d89c904a2274a0a2c145029f2c5c5898a411579051677d8cbb01822e52047c06f011a07746c4808e822301bc0ca9011028903f62a581a501fa04420a2ca5f00c903e60bb8f090351032e0658339098a152c7af88650016065420683fb01f2051404640f98672002c0ca8179020600f408d805700de1b64262854b1ebe219407c815e8207152c0d2810281f3002c77e8179081a219419c84c50a963d7c0ca814708763b1c07c80cf00ae074c207806f029d057e732902d1c75053e7af83551b12018486e80e902ba053c1928961067d053e0a7811482bb0a744e3809e829f1af436087051c360b0467540f980de15bc04740cb801631bc43280cb019e0fec07c81458016015c03786d9007a21940ca854b067213140f38081010e04d482b8f0d12720b646aa8e1d00c903e601e811b00ae01bc36c8179064a0ce4262854b1ebe065477e8147081e0cfc390870501f20d54732902d016a429410781039ec20a3c0e540f990ba0b0465d40cb80de0ce4262854b1ebe0654206808d011e02246cd8339007a012c17040a9a1c604d2049c339098a152c7af8093034a0902049ce1d1e1237ca046c06f00ae07a40f38ec71e7a3d14784813509f5022e4c4898f04ba262a034c5e9048501863cd9069048501262fb8145054603a47128270807303d406e9036802300b483a400b8072002c78280110c2a012401c800b1e0a00447dd806117be2bc45ba8fc501da03e43508c570d7e40dc6354061960a07e40658c98809300e400580111e62)))) (q (q (q (ReplayFast.packedGroup 6 0x3b444b68a88826304dc3ad82f71c960cf2097c00f15dd04b61948325158d049e1948ac0824316f438d901882230bd4352410f801e2cda086c329120d01a634e870500d104267e88fa282070ccc1ce902302061cc425f800c820703d41ce902301c21cc439c86a70dd200343608f072076019c1f284c1022a00cc7df82850541000e06f832515aa3a8412c84d5000504062da82e481fb0c2c2028e2281f30c9429d80f881f7003c63c40f99f9a3da2077c68d051e1a1206dc00f191d000e00180071d25035e0a5800f18d1032e42d82108173003c58140b185f60912056c0e3205604ea054c39d1fa90276177809d1eca027c6cd869321ee0bec830409f848a0b3417d8e7b1c45027601e82ef1b32126c1ea8fda813718ac34540919c863302047c73709a20be2045ce2b2081022681a81c880eb065409e406d81ba0242005c00b192e022c0058005011e015c63782a300ea022404d80cf01ba01bc52b8d9d01d231bc151800f14b62cc439486c1022e02bc01e8c5500d9026e00580050116023c63780750546022452d87290d8242ec08a408998de2d4c01580dd0112016203ac2a3164633e452d87290d8201d2047c00b000a31bc0478cad013603740698ade813731bc151809115be2b1c049c0ed12c2296a048c02b0171023e1518b2319f2296c39486c1017a412a045c00b192e002c002808b064e14dc637808f168a2c8c0708a5b0e421ccc1ac8930811f0374750802b18fd022e67c8b531f9634ea044c6a10d7e01d685d904a8017002c03a8c6b160a01cc5c34075801631ea034c31d00563fe47e2818b019e13ec7c582c680733f3c653400b801600e40358643000a187c1ff864300d101b60a980888073002c01c406b800a2c3a01cc0050a7e14dc5ac8acd01ea061c58d82a3001e2cdc51880af20123982005c00b00d601b401c861f063a0c94321800506861c8434e8ff9031601d201cc00b00d601b4192800506861c7c39486e90d8200e45ca80dd206e03a46ce80bc8073187c321833100722fc47938f3f186d01d62f18c3680db0014036802b064a001475080dd01a22fe43738a5680db0c945d4834301ea28cc06e8cbe80d701ac0364073807203746e0406d8a6e14fc0058005175233fc65f803901ba1af434e89ef002e3112005c643000a0ff4036861f0a6e27fc31f8641216a18e46eb8091001611bc29b861f13fe0a6c4c285b3005e01cc03c80ac80e715c42b2806f21b901b6192800500da01cc01581071d4101ce1928ba919e20d1407a80df146501b629f800500f22ea46788cff001e037c66d818704fa000478780af146101ae29f807880d301a44ff829d1bae3f04048406993fe42d44ed401380d2365c02b816c801718fc31c81f70aca1722002c01300161314002831d090d00fe1d9825a806f034485540219b0202a200ec1810219006e19b81e480130484004401987761fd200ac2eb03e50016002800b002610c40ca8f4d147615b40368d7f0026002c2188547032a3d342b6866503663d82002c0131dee002c00980170026002c0c084310a8e06547a681cb003a0524005801306a2006400a80210862151c0c08e171e9a065486b801d0c0615ec72b803b0ada040c0e581990bda3b342378d05006e12ec345804b07f6006c01f90110222429456e8dd306f20d547b180e901fa2c740028b2e807f2c5403c8cb8806f171424c827b2149007600c80150016004c2188181032a151c0e58f4d08de0074200851f0036023c68b8b39177238f466e401d9da235cc0bf814680372cb403c8cd28027002c0ca8019002a0084009806b0a92131400e866500363aa42908f61081606b40a0401b80d6007400c801500163bf42a484c5081e053400d806b0032005401080130cca13142a48f850616002c15482a70c0640a40d98e6f006e148a00ec06b0a9213140058195003a3aa400a803f0c5a1484205906e807f01ac2a4800b032a00747548efd0032005401080130c1a17b40bc906f0816036c36e83b900ea331200ec06b0a920054262814d0016006400a80210026103c0ca8efd00d6180c30685490bda05e40e581a503461cac00d801d205201d41788db3024e01cc065803e80eb346466b8b331a260e7401580e31d3901ae03a833b00d6005400584c50a9606545268179036635fc292840b027d01d6035800b098a152c0ca817900ea3aa40a38a4d1afd01d60058179032a152c0358019002a008400980751f5a35fc09f840b0366148a035c06b1dfa002a038c0e704a501ae0358019002a002c2a5819502f241bc0a3840b0ed20ee4049406b80320054010801309d6002c27a843d02f2072c0d182f109d605e421e809e807f0274045803f08f2275412889cc804300bc54c401380162fbc00580b100160c0c0098015004218dc2d98633205201c403584ed09ee10a418d833b098a06cc292840b1eba04fc04d82f11e1902c62a580b080d7004c19d80150016131403585490c5a1a243438f8502b214841fc90571fc613e423483030ace043c49d893d1ffd01ae2a5806a80ff01fc7fe406b801601ac058c19509f501ae00a800b087a0bc42a5800b00260cec00a84c51ebe3e140358633205202c409c807106063eba058c00b002a10f400c81950396068c04fcd8100e6024a03ac205051e0a2c0c1401380160654009407182fa04c403a90908027) (ReplayFast.packedGroup 6 0x37c00f852d0a6e14d40288491009e02bc038903518523ab46c18029040a3e3c34d86a102361a9c6b386bf02320a740e5818b00fe3f7418d8439010a020c823801302fd01fe0d68785182901c6175803d066e388c1938023003e14d402882e106ee00bc080842f0866108c24683371c46117c29682eb007a0b841be8019005e0404038807d8a6e32d2028c01f066e006401e82eb05960c6c02881ad035240d40148f8f0d361a9c6b3878502363052028c2eb05960c0c166803d066e388c0c3804f1e6601f200fc0df05d600f419b82e106ee388c00c802f02020d0c56a826d0e421ca40c580290e661b040288491080a013c0578119053a022481a8d8303963cac08d807f1fba1d0c21c8e79010a411c2e88105003d0226217814f00ff2dec69f8be280a30cdc175803d05960b3418d835520be2f8c0a7815280470cdc00c802f004614d458582eb007a0cdc711801900a214b4170837706fa00bc080842f0866117c211848d04d601c63aa862901b21a1c79c814f18e6065c83e807080a314d419b8e231e660bac01e82cb059a0c0c18d8b57030e01f40274023864e0bac01e810106861c843998b0d002a3f7406181ec803301fc653807f00320bac01e80511e1a00942078b070a6612fc650802320410146044807f00320324612819100a10326175803d030e013c012840f1ac63092044cb0700ff006403f8089161e3cd465680d5196102265878089019206446308c2901ab14ec00140c981be4104045869b0d4214ec6bd8d4502222f42044c2eb007a061c02780af01be43ec82086a10d7e044c65680f5172101fe00c807f02b214cc0c1407f8032043429983430e3e2c240be8aba80a300f41758bf7081e0b2c17d83031c4602241704025807a0bac746401985d600f419b82e106de00640288b4b039a009405f81c3199a052c34f869d0e321c840f78dcd1a79009600c8051178e00bc5a582eb007a0cdc170837706fa0dbc71184cf020231747d3802903221a7c350870b21d61c6435f852d004a350422f81870eaa013c0578123097610cc21186290d161a1c1f48f39020e032408980ed1825014606a80bf0316014400c810700ba1a7c38c808b0a7601fc5e8804719a101fe21b807e81ab014400c90fb20821a6c3538d67011614ec06a813f182e05545e8413f805e006402890fb2082022c29686a10d7e037c19b8e231e660bac01e82e106ee0df42678101007e061c02780af02260464074829d1e9e04fc04f906300f904fe25d840f0846139431a85ed07ea1a1c200412385d616e404f83550729035619b814d1c45014600c80510032259c175803d066e0b841b780bf0316070c58d82310a762d646e881ef06aa05ec3964051959a259c175803d066e388c79980510a762d640c3804f015e046c57280ed073e035409140d9866e388c22f82eb007a0b841be810103ee066c0cb8fd280a334fc08d8ae48033014400c80d90316064405f8c2481b300640288bf7204e103c39087230d3a1c647d38c2500ff0bac1658303059a00f419b82e106de388c0bc80bf00fe070c01381ef0895014658380198a660064193803d066e388c06f826d15aa0144014818b073e02fc799811b17ad00660f9818b003202fe175803d066e05e47868055086e40d409f808503a20c0c122405585d636c41664019864e12fc29983371c46113481387270ec2145428b8285007a3ccc08d84bf064e14cc81387270ec2434439086b50e6600645698055017e03620f9d0270e4237fc87085fb15fd07be1758181086e374413a84bb06aa3a1a0f6c35520be2b4a0f3c083059102460bb82ff076602420f2d0ad168d06fe19481be83bf0ebc02b80e500de3cf436c8ef31aa2367c10741db88c632da0aac3290f09023e1ac82af005a106c047815483b344446bc41b1875e03940d8409381a60a8c0494109821201e20ebc69d1f8a037463b41d581ba2dba0e9cca5000a329a0e6c329064e2f1a0e2cb0b1d5e2ba20dfc155160d06f6068856a8377063c5fb41b9801e2cd20dac55907f21d5411941018b6e04020d9cbd30a6e2f520d6cbd30a6a2f3a0d4cc630a6a30a20d2cac90a6a2b320d1ce171ce212d20bac5011cd60194772415f82be0d1a048cf1f08560dac0488e80820703840ba810282fb1a9c0be41a1a00a41020cfc69d0d6a426c7c74183800631ba03ac831043a01d2088cfab0019038e0718a5503260442091c123022505f607a817d001901460288533064e399c0038ea082ff1fbc3e587cf0fa606fc1c287d682fb14447f440138486179c009417b8e6637620afc75909bd036606c815e82ef0d8c7914145832605120bac5f30a7a09620b8c00f1921032e0b8833905d20b7c06541718a9e0cec17486e508b60b7c1be837710b614846aa863302ea108c25a416d961605b458140cb8a9e0ba43c180ca82db153c174845b086e05ec25a416b83262aea0b4c5f70a7e0a8c0904165976e00145da415f897e0e7c19390271cce1c8438f82b505661ccc53983c51b4a17e42f8856082bb063c118400d873a0032098c53b0261056625f853314a9055e0028c8482a740d408d414f866e0bb4819814d807a0732064c3b5019105260078b2e81630bac01e8e2321ee09a4058414594aa0bdc056413d877a3d5a086c325021904ee7058e988273003c645413785de060421b8dd10976)) (q (ReplayFast.packedGroup 6 0x77c7c08ad2808314cc25f8bf709be09941378118806f000c58040238006008c5948acd03b22bea011c967017200f4011803705da061c0a7804f015e14cc1a08bcd0e522bac55c8ad10d82034c7aa40378a66259c57b834101762f3438f80011572009e35380631f02087a011c03d066e0194017800315da2c4c0119027031e0bb4349872120660df46ff845f21c242bc2f681b51655008e0018aed1dea06ec5894013800603ea004c0cf1e7a1602001c013000a00240018b8e8013009c0098fbb000600146578013000a000c63980090046009c01e82eb006e3c34057817901be00140b480c11cc2066439087290d3a1b04820811903160a7465a8551039500de00980090046001473087210d3a0a52013c013000a000c06d40238006004c0028505004e2f147988022804f004c0018505004e3cc40e940278012003c19480030026001468a80271cc1009607690ce800700240098005004a3eec01b8003137201040228b9a8083000c0048013004a3eec19480a718e1000e01b80090a76000c872808a800714ec01b80090652011c56a8009004a00dc194801305d6010401e8df301c63c340508179020221940c580df1a7e000c1a18be518de28cc04881771c4e01bc02a80e9041e033411f842a808f14ec4fa8ad4806f00dc00980251f763cc46514037804a00dc7988b88806f009401b8f3118d900de0048193065214ec8854025801200dc0078025172e4394022c0a705e602b201bc0370012003c5d78047198500de004800f004a2e5c0a5869d0e42419c7298bb2804b002480280d6801300240bc8013004a21940028037169231cc5138acb01c206e419482eb007a3eec19c80411be63d945ab836f015e028473081690e3e1c8c3948e8f16be210438c86c115c615443aa8b5107260e5c089862d06aa16e40748687048a0b348268301087e2e0201bc009004a21940098037019610dc00e854f02923f6c09b83010356003c7a58a1b143a2b0458a8103166100de57f8025160e17ec0708037159205ac09840378012009458380b905d60b4419480e10bf6004c7308f2d0e420d543998dff059a103c106853b02d900260098005161a004c4328009019602e2004caff004a2c1c0098005001200f41758df30672388c79984611cfa0c0c0e480ab080e21942fd803705d600f40808f4b1d2242940b980b51ec900de30b840113c900260a48009001e2b045998aef065214ec0ae400995d6002458a40259e6202e200fcc290a762be2009c01f02e2003c012801f00263af4193816f1606381c0148c20804b007c0128c8e804f2ed463980dd180628ca012c01f0026009471b840f17ee064c63440258a6612fc18c8ac1204a1c843948dff0d8238dc1b3840f162a13840af82650bda09bc08a905d00b5007e7988012802b0c646c8840901fa39f2009c0130272005400f4023801e059200ac01500260c9c01380df0046009456a831b0316003c0178ef702de31a46468a5d0bbe05a42ab8c928047003c1938ef70045009e00980b8804b0c9c77b852d0a6a01d46144023805209b429a8c8c802b005400fc01302e1006614e82a705520a3200ac013064e003c05c8c8f014e31a2009c01f002a004c086801900462e240e98ef7194203d401283450a6a328a012c0451465008e00a80191949007e58380158026006400a801f00463f741aa8b911d1632b2011c0df007a0bac5e98d471d160d5412282fb014a0b8200fc0150026043400f8ef71fba3ad41aa8023004a14d46148bc9015206345cd402581be09b40b0802916f1008e7ee83551dee3a2c01185351951008e7ee83551d163ad41368029184d007e00a80130032007c5c780df021a00f417580231e1a02bc01285351a8605f407a8ee2804b0d0c38f817d1955008e01185350352350c01482610e79007e00a80df0026043400c803d05d63cd40c3804f015e007c5e58b7b00523e3c13689450d4214b40d985ed0d7e35ec08c8e9f053a0d5404f83fb0d19007e00982eb007a061c0278025015e3cd400a810d003200bc080818901660fec04e80b108be008c29b801f004e352401b8c1a804f083c24584330eaa03bc04d8618803f043479a802305d600f40c48101030e013c05980b108be083c00f802480470d0c136871f005205f462f401f80ae1234296807d1e661d54013809b00ee108a00ac013003200545a98b5d1fba0d5442e80e1163500560098019002a3bdc7ee8355003e2b1c0d2822102c1007e1758fdd06aa3bdc01e83fb06c6007c29a8fa31a7e1c7c0be8adf0236278c11e81c7030a013a00fcb4f073a1cf439983c301c22c6200ac2eb007a2d44565817d01ea1aec38f8fa316ae061c02780af02a2044a009c0190026074c00c8013002a0bac01e833705c20ddc711802f0202037c00f831b0e860b2c04b8491009e079c3ed401f8032004c00a8bd3003e02fc0c581a0803f00640098bd3065200547648c62802b0cdc01782eb007a04044b38acd16ba00540618e611d1e2b92009c013160e0bac01e833705c20ddc1be8e23003200bc0808287194a005418d874301860b2c04b84911d5a013c10281e701fe2e243e18bea8027004c05f818b0032070c00f8eb516fa017434e87210d3e1c647d18caf05d600f419b82e106de07ba00fceb51619004e011832705d600f419b82e106ee388c00c802f0202) (ReplayFast.packedGroup 6 0x1a9c68e8058803f000c640801f1cc2002c0088007032a0ca400981bd007a0044214843b005e000c52c83ab17ce015c6ce806f01ca1b6409a8f1303ba3cf40518998803f00440038195000a41bc741844b0042001c0bc8011032a3a0c0058003190e319c06e809307a603945f3400b806e002c004c011000e065421885551f2e3d342f681791c2e00ec51d80170652007c176827500be1acc040800906d2258a00fc00f0292086458a400b961600dc0058329067e1c84382801f081e0b041ac8b06803f00440058007032a05e4002906f028e112c82b83b90aae2c1c588816915fd002e58580370022001c0ca8fa30e3e1a9c00f80011daa103c741800a803f0ca47c0806301d203ca005cfa30e421c14161835500222c4457f8093044d001e00f800b01be1dc40038329002200140018ec91889002e00f8011004614b41948003004e0114018800b008f00ac0088e07067e062c39084e70c1a075a022c01f004e00ac0038011000a3174730813b00f100c600f80070046004400280790a7e076a016c0af0049009e00880050006001c642401f802201ac003c0230a6a00b403c8027005a000c0038029003e3e3c34d817d18fd007e001801f18f9001e013802d003e008c0018c3f188202540be80070d363e3a013c0230a6a00b403c80230a6a007c016804500060ca402a8029001e31f463c8f8f0d361a9c6b38785004d00b600f80230a6a14b41948037055e013c01883fb008e00b413b81a7030e0bb40d78991081e04a425d90551395011e00f802315e6025457a40318022007c01b804f007a008c29b85350a5a00bc19b8065006200b40d3818705da1a4c171837d06ee1164858845f0eaa014c0fb863100c212342e181a31dca369c30183b30bd608fc2c080e71c1e023458b4031803e013c011853506522bcc614833f1d1e016a00fc01f008e007c02280290652000c6178e06803f007c01b8011004614b458489a7035e1c7c2078a5715fe2b4c12b8798803f007c011853500f200c2023c0c7004500c60118537005e000c009803d066e01940288031190d007e00f80230a6e0ca40088037005a0cfc390870505860d5470f8b10803f008c29b8535185200bc508812f003e2bf2013c14f17cd008e033802700460ca4023802b0022001475080dd1871019e008806b004f008c03380470046019c0168027037d013e027814880cf009c5748329004600ac13681c10211009e0118027008e008c013802b065201c403483431d421c8406e80d10d3a1c1403a83ff00cd01d606880dd066e004418e81b117b101a600885570c1a0d0c034872080e3008c013800f065205bc704406780220c746d083af17b1009e011800f15d20044013840f00ce15540c38b0305da12ec4cb905503e1019e0e28022803f0bb400f4023804600da02fc2ed007a00bc0c48f0b1461014e0c382ed007a004401783370d260b8c1be837708b21d5410785c5097611040304051800614d4640404780560ca402f80788067000c0ab80108047000c60f8c2f148d007e01e80228023007c1498011161900c61768023866e0b8c4da82e0803f000c641801180220a4c02880110526007c01180111f76000c6428003204e1c8434e814b18cd008e0088329000632046e680470e421a740a5401f80220a4c0094011806e0044011801f157600c405c8fbb161d00c609680f5204e1c7c3538067033a12fc29987270ec2434439486c1030e00c408b80af146202e2018c5331ed200cc01882af00a6399c1d083a3035e10642088aff142642f200fc0231611004643280110a762c2a008c037004604b4008833d0e421c1400f81e5004600dc382801f08260b041ac80f91589007e5a781631689004601b80110046007c585803701f22aea00fc12d158e288c5a784131cc21c8438f800f01761c143538b3100020b047c0835503be2b7a008c03715ee008c0968071002201d43838723067a14ec00f8ac9168e014c1ce808e80eb35e4160835915e5004601b8af7002214ec00f81d9159101c601b8023025a2d3c8408af480ab000c640405180062e0a023c00318cd01160018c1e8047014401b8023008e2c1c02283371f761a4c13a896706de02bc81e4045801e011419f83590e421ccc6ec8b14808f00dc02a80471cc21c84382873300060d640b18dd900f501560118b0680a300dc011805100aa013c7dd8967067e1c843828d791572073c02dc14f15a1013e007804e80ab003c5978af31f762f345a54051806e008c57b80511f32011e001804306b2011a028cb4720d62bca027c04521322bba023c53b08263cbc16040458646049a011cabb004602e47dd8b0b0652011c0118037017200f419d8065005e14ec2098ddf06820004390871f0e0a1a9c02282c0808f008c0018037008e3eec57b80110a76007c0ec80428023000c0138ab90022010a013c32901760d04000802d004e1c7a023c037025e35e43838723001e398456040419f022b9200dc2070416006c2258ead0281008e587802312ce02e401e833700ca011c29983410e421ca46ff86c115fe0cdc176903308be1a4c1be827502f200f4032802f0082103c02790e1215e17b40da8b10809f02bc017818b02d6051c04281df15a6095c7aa404184ea02bc0204047806e2bfc31d853306821c7c35387210e0a00bc05d8bf7058200040b5804586aa))) (q (q (ReplayFast.packedGroup 6 0x56c022400f8326037402e86a11af61a6c387800b003e051471f82eb08e20f6c00d4009800200bc0048007155a00544fa800f1f4e01740688032801f1a6c353800f01d600ca007c02900763c0c018400981be00244fa805c8013003403386a11af6037c71f8dd90012103c1aa8301059d00263508d7b0d36037c00f8e3f1bb20514175840f06aa14b416782fb20a6005c20a8012800321940058009000201a4028854f030e003c21b81e3026d003e7dd80611ca60154078803900de037c01a832f05de061c2a7806900c600a47c780b70d461a6c350805b0dea1a9c35f803f1ad6019c0cc818d0092016400c90d2801321940058009005e06044d182ef086e04cc033801d01ba064c0e181ab00ba04dc35081e11af6007c0224009801600240c38047001e3eec2a780291f4e013c781869b006a010435380571ad63d4c783819901d2012c6ce904d063e085c0cb90df0395002672980091ca61a846bd800705de007c03340099f4e09fc004401f81ba38fc07b8dd8801b007c005c00b00060034011802b1dee017c1778437059a0d5400e818b2082019c03d86a080470034011800311ea00ba011c023008600f401340439d6a017a01ec0230006003406f81790a0a017c0ca8f1d087a20c42359057010e0f4a011c00d000612fc013852f14aa019a006c00d004600ae237806d0005008e4d18006801b000c00680c5001a001c00180710132141403a8031005e00f4033819510ca05e400180dd1df61db40218023081e0d54039906f20e2051c015811d03d23c8c19b81b6807b00f418e819502f2155c3068ccb1d0601dc7c584ff00ca3bec26480cf03ba08b203ac00300e202640ca81790a0a0b44228903f04c60bc423589950e221c5438b802b005e1a7438284e70e3a1abc2318fc5046e17b47a98023021611fc240865e80e3000c2678070801b009c0038f3100620c647d281250075002e03c807d0006009c005805f1dee01b2005c003066a12fc4fa800701be29ac82086a30d361a843ae86a7001a1afc87c800b007600ac011807f00ea00ba03fc5590086133c0c3886505de00640a780311ad606648694053802207ac029407980fa009c00180791ca600ba03ec07d000600bc00584171df60374033407d80fa01fc040831b1fba00f46c88355084e020c08d8f33023e082c05840838006002c0148007007629bc6be905e81033cc403fc07f001600c40018029010101fe556807e810340fc388869d1f1e001a03fc0311f4a00ea03ec07d00060a4c641899d183d01f6001807f08de141479882eb007a01f481a811b00be12fc4ce800914d600ca03fc07f155a0204001806300c20154014903f220a3e3a040c003133a002a03fc00300fe26740308fa5007101fe00b8fa5006501f617d830b081101de237840f1d8a103c03b9057028d01ee6bd8dd880ef103c1dc404981c2012203ac359055e00a425f8191083604f2038c293005d01b603c802e80030004699406b800234c2034c0011555019e0008c6a80c7000462940618002343202fc0011935016e0008d2c80b3000469a4055800234a2029c0011a4901460008ce4809f0004669404b80023382023c00119cd01160008d2a80870004532404180022fea01dc00117d100e60008c0a806f0004606403380022f7a018c001191100be0008c7a8057000464b402780023262011c001193d00860008b86803f000464e401b8002343a00bc0011891004e0008d0a80230004683400f800230f2005c001184500260008c4c800f000464a4003960a0006003800b129a000c0008011000a2e42001c0010006002400380431f4614d439087330e0a003c7278b88801f00440008003008626b4007819502f2001456283590582103c837814708962af482b83b9042a155c567400f80022ddc7e58ab88013001c00480010006010c193802f1f461c8434e800b008e3834806800f00da0d545b28b97145e077a005c001157500260008003008614d41938fa30e421c144d68ab900560754750400780062e0c000c001001600440028013000e3984390869d0071001e00480130002002c0038329002200bc0028e610e4206f434e87051f8a38c406e83551502077c5fc4013801600ca004c011000a002c0b840018002002c008800500060024594400180060044002800b000e2ca45ac8179032a004c01e800116960d647308a0f0e422b94399870502360b042258b1b081e08540a38b6120ae155c1dc40018026000c0058011000a2ca45148007065200bc73087210e3e1c143538017081e0b0416283550002077c020401780220014005831d002600f4003819502f22d64514802f20de3a0c0a3811d08962d840f48b1b0a7e0eac15181210bda39ac7db817505ce0ddc1ff40138022002c002810e8017002c00d846f00f2001c008800b0036005c0118195086215547cb81791c2e395c01d856d14763d3401780032022004c176827500be12ec6f8808102560da40b381cb12e2281405e893e8037002c00d80790016006c0158011000e06540bc8329000a14d476a81091f8e103c067835520de051c225905713ce012c761401b8006320400380110016007c011819502f2003c194802f000a000c73081bd004228cc0cc80f518f2296463f8c7d17ce006c02b806f0db2319c0b48c870aae37ba011c00302850086390871f0d3a) (ReplayFast.packedGroup 2 0x1c033819301ba017434d815b0e1e1a9c029801106760ed411740079e62001a007c027001e019c0c990410d361c3c06f81451c7e11c41ed8030801f0bac0338193003e35f4820400b82f2002c035800f006e004c0228f3100ce006c0c9804c802703b400580f1033e006c35e802d1ec9003e0058067001e)) (q (ReplayFast.packedGroup 1 0xa4c02f8001001200bc005800f000e00440c98066802300ec0268030801f003c01880f10075003e0bc8f65015e00ec076819f0d7a0092005c00b001e) (ReplayFast.packedGroup 0 0x8400680050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27120 : (runProg 6 (evenMask 217) (s27120,get4 s27120 0) p27120).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [4, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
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
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h36 h38 h44 h48 h68 h72 h74 h80 h85 h88 h94 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have u4 := (R u68 Z141 68)
  have u71 := (R u88 (R u72 (R u68 Z385 68) 72) 88)
  have u70 := (R u88 (R u72 (R u68 Z391 68) 72) 88)
  have u10 := (R u74 Z459 74)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27120 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4230,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z1384 91),(R Z5850 u48 48),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),Z7361,(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,Z3181⟩,⟨⟨(R u74 Z497 74),Z4460,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u27 Z1565 27),(R Z6528 u94 94),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2662,(R (R Z7593 u21 21) u85 85),Z2662,Z2662⟩,Z3309⟩,⟨⟨(R (R Z772 u71 71) u80 80),(R Z4666 u48 48),(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨(R u101 Z1892 101),(R (R (R Z6961 u21 21) u70 70) u85 85),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2804,Z7765,Z2804,Z2804⟩,Z3620⟩,⟨⟨(R u68 Z1031 68),Z5190,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R Z2219 u108 108),(R (R (R (R Z7096 u21 21) u71 71) u85 85) u94 94),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u57 Z2948 57),Z3868⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4290,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z1404 27),(R Z6082 u70 70),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2568,(R (R Z7492 u21 21) u85 85),Z2568,Z2568⟩,Z3233⟩,⟨⟨(R u91 Z548 91),(R Z4516 u36 36),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u16 Z1618 16),Z6588,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2685,(R (R Z7618 u21 21) u85 85),Z2685,Z2685⟩,Z3376⟩,⟨⟨Z883,Z4708,Z883,Z883⟩,⟨Z1958,(R Z6995 u70 70),Z1958,Z1958⟩,⟨Z2853,Z7792,Z2853,Z2853⟩,Z3690⟩,⟨⟨(R (R Z1170 u21 21) u24 24),Z5408,(R (R Z1170 u21 21) u24 24),(R (R Z1170 u21 21) u24 24)⟩,⟨(R u37 Z2287 37),(R Z7131 u71 71),(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u121 Z2980 121),Z4050⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4346,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1494 u85 85) u94 94),Z6280,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2588,Z7526,Z2588,Z2588⟩,Z3263⟩,⟨⟨Z656,(R Z4566 u36 36),Z656,Z656⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z6892 u70 70) u71 71),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u37 Z2708 37),(R Z7696 u94 94),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3475⟩,⟨⟨(R Z932 u66 66),(R Z5078 u36 36),(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R Z7013 u70 70) u104 104),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨Z2880,Z7842,Z2880,Z2880⟩,Z3756⟩,⟨⟨(R u88 Z1242 88),Z5529,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R (R Z2350 u38 38) u48 48),(R (R Z7150 u71 71) u104 104),(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,Z3074,Z4120⟩⟩,⟨⟨⟨(R Z321 u8 8),Z4404,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1513,(R (R (R Z6418 u21 21) u85 85) u104 104),Z1513,Z1513⟩,⟨Z2632,Z7559,Z2632,Z2632⟩,Z3291⟩,⟨⟨(R u16 Z687 16),Z4616,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1813,(R Z6928 u70 70),Z1813,Z1813⟩,⟨(R Z2776 u38 38),(R Z7743 u104 104),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3574⟩,⟨⟨Z1004,(R Z5141 u48 48),Z1004,Z1004⟩,⟨(R u74 Z2150 74),(R Z7036 u70 70),(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u57 Z2929 57),Z3824⟩,⟨⟨Z1329,(R Z5737 u48 48),Z1329,Z1329⟩,⟨Z2401,Z7315,Z2401,Z2401⟩,(R u121 Z3138 121),Z4158⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4248,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z1389 91),Z5857,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u121 Z2523 121),(R Z7373 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3195⟩,⟨⟨(R u74 (R Z506 u66 66) 74),(R Z4476 u36 36),(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u91 Z1580 91),Z6550,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2673 u36 36),(R (R (R Z7597 u21 21) u85 85) u104 104),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3314⟩,⟨⟨(R u16 Z778 16),Z4676,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u101 Z1896 101),(R (R (R Z6966 u21 21) u70 70) u85 85),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2810,(R Z7771 u104 104),Z2810,Z2810⟩,Z3637⟩,⟨⟨(R u68 Z1035 68),(R Z5317 u36 36),(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u44 Z2226 44),(R (R (R Z7101 u21 21) u71 71) u85 85),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u57 Z2952 57),Z3879⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4304,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z1423 91),(R Z6096 u70 70),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2574,(R (R Z7497 u21 21) u85 85),Z2574,Z2574⟩,Z3240⟩,⟨⟨(R u91 Z557 91),(R Z4528 u48 48),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u88 Z1650 88),(R Z6618 u104 104),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2690,(R (R Z7623 u21 21) u85 85),Z2690,Z2690⟩,Z3384⟩,⟨⟨Z898,Z4720,Z898,Z898⟩,⟨(R u37 Z1962 37),(R Z6999 u70 70),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2857,(R Z7805 u104 104),Z2857,Z2857⟩,Z3696⟩,⟨⟨(R u88 Z1228 88),Z5432,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u101 Z2304 101),(R Z7135 u71 71),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u57 (R u27 Z3003 27) 57),Z4072⟩⟩,⟨⟨⟨(R u72 (R u68 Z184 68) 72),Z4358,(R u72 (R u68 Z184 68) 72),(R u72 (R u68 Z184 68) 72)⟩,⟨Z1501,Z6362,Z1501,Z1501⟩,⟨Z2592,(R Z7531 u104 104),Z2592,Z2592⟩,Z3268⟩,⟨⟨Z668,(R Z4576 u36 36),Z668,Z668⟩,⟨(R Z1760 u66 66),(R (R Z6897 u70 70) u71 71),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u101 Z2734 101),(R Z7719 u94 94),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3510⟩,⟨⟨Z936,Z5085,Z936,Z936⟩,⟨(R u57 Z2067 57),(R Z7024 u70 70),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2887,Z7847,Z2887,Z2887⟩,Z3780⟩,⟨⟨(R u88 (R u72 Z1247 72) 88),Z5606,(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨Z2367,(R Z7163 u71 71),Z2367,Z2367⟩,Z3100,Z4128⟩⟩,⟨⟨⟨Z406,Z4416,Z406,Z406⟩,⟨Z1517,(R (R Z6426 u21 21) u85 85),Z1517,Z1517⟩,⟨Z2644,(R (R (R Z7579 u21 21) u85 85) u94 94),Z2644,Z2644⟩,Z3297⟩,⟨⟨Z724,Z4628,Z724,Z724⟩,⟨Z1847,(R (R (R Z6946 u21 21) u70 70) u85 85),Z1847,Z1847⟩,⟨Z2784,(R Z7747 u104 104),Z2784,Z2784⟩,Z3587⟩,⟨⟨(R Z1013 u4 4),(R Z5154 u36 36),(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u74 Z2162 74),(R (R Z7060 u71 71) u104 104),(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u121 Z2934 121),Z3833⟩,⟨⟨(R u74 Z1353 74),(R Z5775 u36 36),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2415,(R (R (R Z7324 u21 21) u85 85) u104 104),Z2415,Z2415⟩,(R u121 Z3150 121),Z4166⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4264,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u27 Z1395 27),(R Z6048 u70 70),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2547,Z7385,Z2547,Z2547⟩,Z3205⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4492,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u91 Z1590 91),Z6561,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2677,(R (R Z7603 u21 21) u85 85),Z2677,Z2677⟩,Z3321⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4684,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u101 Z1901 101),(R (R (R Z6970 u21 21) u70 70) u85 85),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2821,(R Z7775 u104 104),Z2821,Z2821⟩,Z3644⟩,⟨⟨Z1114,(R (R Z5375 u36 36) u48 48),Z1114,Z1114⟩,⟨(R (R u44 (R Z2244 u36 36) 44) u48 48),(R (R (R Z7105 u21 21) u71 71) u85 85),(R (R u44 (R Z2244 u36 36) 44) u48 48),(R (R u44 (R Z2244 u36 36) 44) u48 48)⟩,(R u57 Z2956 57),Z3883⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4318,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z1429 91),(R Z6156 u71 71),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2580,(R Z7512 u94 94),Z2580,Z2580⟩,Z3247⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z4540,(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6660,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2694,(R (R Z7628 u21 21) u85 85),Z2694,Z2694⟩,Z3405⟩,⟨⟨Z913,Z4905,Z913,Z913⟩,⟨(R u37 Z1972 37),(R Z7004 u70 70),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2861,(R Z7813 u104 104),Z2861,Z2861⟩,Z3742⟩,⟨⟨(R u88 Z1234 88),Z5443,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u101 Z2313 101),(R Z7140 u71 71),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 (R u91 Z3029 91) 121),Z4092⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4368,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1505,(R Z6371 u104 104),Z1505,Z1505⟩,⟨Z2600,(R Z7542 u104 104),Z2600,Z2600⟩,Z3275⟩,⟨⟨(R u16 Z673 16),(R Z4588 u36 36),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1765,(R Z6918 u70 70),Z1765,Z1765⟩,⟨Z2755,(R Z7728 u94 94),Z2755,Z2755⟩,Z3539⟩,⟨⟨(R u91 Z964 91),(R Z5092 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u121 Z2106 121),(R Z7028 u70 70),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u88 Z2894 88),Z3789⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R Z5636 u48 48),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2376,(R Z7168 u71 71),Z2376,Z2376⟩,Z3105,Z4140⟩⟩,⟨⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4432 u36 36),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1524,(R (R Z6441 u21 21) u85 85),Z1524,Z1524⟩,⟨Z2648,(R (R (R Z7584 u21 21) u85 85) u94 94),Z2648,Z2648⟩,Z3301⟩,⟨⟨(R u16 Z729 16),Z4644,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z6951 u70 70) u104 104),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2794,Z7757,Z2794,Z2794⟩,Z3594⟩,⟨⟨Z1019,(R Z5176 u48 48),Z1019,Z1019⟩,⟨(R u44 Z2172 44),(R Z7085 u71 71),(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u121 Z2939 121),Z3854⟩,⟨⟨(R u27 Z1371 27),(R Z5783 u36 36),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2429,(R Z7343 u94 94),Z2429,Z2429⟩,Z3166,Z4180⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4276 u36 36),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z1399 27),(R Z6062 u70 70),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2558,Z7395,Z2558,Z2558⟩,(R Z3209 u94 94)⟩,⟨⟨(R u27 Z531 27),Z4504,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1597 91),(R Z6570 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2681,(R (R (R Z7608 u21 21) u85 85) u104 104),Z2681,Z2681⟩,Z3341⟩,⟨⟨(R (R u16 (R Z803 u8 8) 16) u48 48),Z4692,(R (R u16 (R Z803 u8 8) 16) u48 48),(R (R u16 (R Z803 u8 8) 16) u48 48)⟩,⟨(R u101 Z1936 101),(R (R Z6988 u70 70) u94 94),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2837,Z7787,Z2837,Z2837⟩,Z3661⟩,⟨⟨Z1148,(R Z5379 u36 36),Z1148,Z1148⟩,⟨(R (R u44 (R Z2249 u36 36) 44) u48 48),(R (R Z7122 u71 71) u94 94),(R (R u44 (R Z2249 u36 36) 44) u48 48),(R (R u44 (R Z2249 u36 36) 44) u48 48)⟩,(R u121 Z2976 121),Z3890⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4330 u36 36),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1468 u21 21),(R Z6250 u94 94),(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2584,(R Z7520 u94 94),Z2584,Z2584⟩,Z3258⟩,⟨⟨Z621,(R Z4556 u36 36),Z621,Z621⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6887 u70 70) u71 71),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2698,(R Z7688 u94 94),Z2698,Z2698⟩,Z3449⟩,⟨⟨Z922,(R Z5022 u48 48),Z922,Z922⟩,⟨(R u101 Z1996 101),(R Z7008 u70 70),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2870,Z7834,Z2870,Z2870⟩,Z3749⟩,⟨⟨(R u88 Z1238 88),Z5462,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u101 Z2322 101),(R Z7144 u71 71),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3052,Z4104⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R Z4384 u36 36),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1509,(R (R Z6412 u21 21) u85 85),Z1509,Z1509⟩,⟨Z2623,Z7552,Z2623,Z2623⟩,(R Z3287 u48 48)⟩,⟨⟨Z680,Z4604,Z680,Z680⟩,⟨Z1799,(R Z6923 u70 70),Z1799,Z1799⟩,⟨Z2766,Z7738,Z2766,Z2766⟩,Z3566⟩,⟨⟨(R u91 Z980 91),(R Z5117 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u44 Z2128 44),(R Z7032 u70 70),(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u88 Z2903 88),Z3811⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R Z5713 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2380,(R Z7309 u94 94),Z2380,Z2380⟩,(R u57 Z3117 57),Z4148⟩⟩,⟨⟨⟨(R u74 Z486 74),Z4446,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u27 Z1558 27),(R Z6495 u94 94),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2654,(R (R Z7588 u21 21) u85 85),Z2654,Z2654⟩,Z3305⟩,⟨⟨Z739,(R Z4656 u48 48),Z739,Z739⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6956 u70 70),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2800,Z7761,Z2800,Z2800⟩,Z3614⟩,⟨⟨(R u88 (R u68 Z1027 68) 88),Z5180,(R u88 (R u68 Z1027 68) 88),(R u88 (R u68 Z1027 68) 88)⟩,⟨Z2209,(R Z7090 u71 71),Z2209,Z2209⟩,(R u121 Z2944 121),Z3861⟩,⟨⟨(R u91 Z1380 91),Z5829,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2464,(R Z7351 u94 94),Z2464,Z2464⟩,Z3175,Z4192⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4232,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u91 Z1385 91),(R Z5851 u48 48),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u57 Z2490 57),Z7367,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3186⟩,⟨⟨(R u74 Z498 74),Z4464,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u27 Z1570 27),Z6536,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2665,(R (R Z7594 u21 21) u85 85),Z2665,Z2665⟩,Z3310⟩,⟨⟨(R Z773 u80 80),(R Z4668 u48 48),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u101 Z1893 101),(R (R (R Z6962 u21 21) u70 70) u85 85),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2805,Z7766,Z2805,Z2805⟩,Z3632⟩,⟨⟨(R u88 (R u68 Z1032 68) 88),Z5192,(R u88 (R u68 Z1032 68) 88),(R u88 (R u68 Z1032 68) 88)⟩,⟨(R Z2220 u108 108),(R (R (R Z7097 u21 21) u71 71) u85 85),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u57 Z2949 57),Z3874⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4292,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1420,(R Z6084 u70 70),Z1420,Z1420⟩,⟨Z2570,(R (R (R Z7493 u21 21) u85 85) u104 104),Z2570,Z2570⟩,Z3234⟩,⟨⟨(R u91 Z550 91),Z4520,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u16 Z1622 16),(R Z6605 u104 104),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2687,(R (R Z7619 u21 21) u85 85),Z2687,Z2687⟩,Z3378⟩,⟨⟨Z888,Z4710,Z888,Z888⟩,⟨(R u37 Z1959 37),(R Z6996 u70 70),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2854,Z7794,Z2854,Z2854⟩,Z3691⟩,⟨⟨(R u88 Z1181 88),Z5409,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u37 Z2290 37),(R Z7132 u71 71),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u121 Z2981 121),Z4052⟩⟩,⟨⟨⟨(R u72 (R u68 Z172 68) 72),Z4348,(R u72 (R u68 Z172 68) 72),(R u72 (R u68 Z172 68) 72)⟩,⟨(R (R Z1495 u85 85) u94 94),Z6282,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2589,Z7528,Z2589,Z2589⟩,Z3264⟩,⟨⟨Z660,(R Z4568 u36 36),Z660,Z660⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R (R Z6893 u70 70) u71 71) u104 104),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2722 u21 21),(R Z7699 u94 94),(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3495⟩,⟨⟨(R Z933 u66 66),Z5082,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u48 48),(R (R Z7015 u70 70) u104 104),(R (R (R Z2035 u8 8) u38 38) u48 48),(R (R (R Z2035 u8 8) u38 38) u48 48)⟩,⟨(R Z2881 u24 24),Z7843,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3757⟩,⟨⟨(R u88 (R u72 Z1243 72) 88),Z5587,(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨(R (R Z2351 u38 38) u48 48),(R Z7159 u71 71),(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,Z3089,Z4122⟩⟩,⟨⟨⟨(R Z322 u8 8),Z4408,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1514,(R (R (R Z6419 u21 21) u85 85) u104 104),Z1514,Z1514⟩,⟨Z2639,Z7564,Z2639,Z2639⟩,Z3293⟩,⟨⟨Z691,Z4620,Z691,Z691⟩,⟨Z1814,(R Z6929 u70 70),Z1814,Z1814⟩,⟨(R Z2777 u38 38),(R Z7744 u104 104),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3575⟩,⟨⟨(R (R Z1010 u4 4) u24 24),(R (R Z5150 u36 36) u48 48),(R (R Z1010 u4 4) u24 24),(R (R Z1010 u4 4) u24 24)⟩,⟨(R u74 Z2152 74),(R Z7054 u71 71),(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R u121 Z2930 121),Z3828⟩,⟨⟨(R Z1330 u10 10),(R (R Z5770 u36 36) u48 48),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2404 u48 48),Z7317,(R Z2404 u48 48),(R Z2404 u48 48)⟩,(R u121 Z3142 121),Z4160⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4250,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z1390 91),Z5863,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u121 Z2529 121),(R Z7374 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3196⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4478,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u91 Z1584 91),Z6554,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2674,(R (R Z7599 u21 21) u85 85),Z2674,Z2674⟩,Z3315⟩,⟨⟨(R u16 Z780 16),Z4678,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u101 Z1897 101),(R (R (R Z6967 u21 21) u70 70) u85 85),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2811,(R Z7772 u104 104),Z2811,Z2811⟩,Z3639⟩,⟨⟨Z1095,(R Z5342 u36 36),Z1095,Z1095⟩,⟨(R u44 Z2227 44),(R (R (R Z7102 u21 21) u71 71) u85 85),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u57 Z2953 57),Z3880⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4308,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z1424 91),(R (R (R Z6117 u21 21) u71 71) u85 85),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2577,(R (R Z7498 u21 21) u85 85),Z2577,Z2577⟩,Z3241⟩,⟨⟨(R u91 Z558 91),Z4530,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z6620 u104 104),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2691,(R (R Z7624 u21 21) u85 85),Z2691,Z2691⟩,Z3385⟩,⟨⟨Z901,Z4724,Z901,Z901⟩,⟨(R u37 Z1969 37),(R Z7000 u70 70),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2858,(R Z7806 u104 104),Z2858,Z2858⟩,Z3710⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),(R Z5433 u36 36),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R u101 Z2307 101),(R Z7136 u71 71),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u57 (R u27 Z3012 27) 57),Z4080⟩⟩,⟨⟨⟨(R u72 (R u68 Z185 68) 72),Z4360,(R u72 (R u68 Z185 68) 72),(R u72 (R u68 Z185 68) 72)⟩,⟨Z1502,Z6364,Z1502,Z1502⟩,⟨Z2593,Z7538,Z2593,Z2593⟩,Z3269⟩,⟨⟨Z669,(R Z4578 u36 36),Z669,Z669⟩,⟨(R Z1761 u66 66),(R (R Z6898 u70 70) u71 71),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u101 Z2738 101),(R Z7720 u94 94),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3512⟩,⟨⟨(R u27 Z941 27),Z5089,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u57 Z2070 57),(R Z7025 u70 70),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u88 Z2889 88),Z7849,(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3784⟩,⟨⟨(R u88 Z1249 88),(R (R Z5610 u36 36) u48 48),(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨Z2368,(R Z7164 u71 71),Z2368,Z2368⟩,(R Z3101 u108 108),Z4130⟩⟩,⟨⟨⟨(R Z429 u10 10),Z4420,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1518,(R (R Z6433 u21 21) u85 85),Z1518,Z1518⟩,⟨Z2645,(R (R (R (R Z7580 u21 21) u85 85) u94 94) u104 104),Z2645,Z2645⟩,Z3298⟩,⟨⟨(R u16 Z725 16),Z4632,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R u68 Z1848 68),(R (R Z6948 u70 70) u94 94),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2790,Z7754,Z2790,Z2790⟩,Z3589⟩,⟨⟨(R (R Z1014 u4 4) u24 24),(R Z5155 u36 36),(R (R Z1014 u4 4) u24 24),(R (R Z1014 u4 4) u24 24)⟩,⟨(R u74 Z2163 74),(R Z7065 u71 71),(R u74 Z2163 74),(R u74 Z2163 74)⟩,(R u121 Z2935 121),Z3835⟩,⟨⟨(R Z1355 u94 94),(R Z5776 u36 36),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2418,(R (R Z7326 u21 21) u85 85),Z2418,Z2418⟩,Z3155,Z4168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4268,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u27 Z1396 27),(R (R (R Z6049 u21 21) u70 70) u85 85),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2553,Z7386,Z2553,Z2553⟩,(R Z3206 u94 94)⟩,⟨⟨Z512,Z4496,Z512,Z512⟩,⟨(R u91 Z1591 91),Z6562,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2678,(R (R Z7604 u21 21) u85 85),Z2678,Z2678⟩,Z3322⟩,⟨⟨(R (R u16 (R Z799 u8 8) 16) u48 48),Z4686,(R (R u16 (R Z799 u8 8) 16) u48 48),(R (R u16 (R Z799 u8 8) 16) u48 48)⟩,⟨(R u101 Z1902 101),(R (R Z6982 u70 70) u94 94),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2824,Z7783,Z2824,Z2824⟩,Z3645⟩,⟨⟨Z1115,(R Z5376 u36 36),Z1115,Z1115⟩,⟨(R (R u44 (R Z2245 u36 36) 44) u48 48),(R (R (R Z7106 u21 21) u71 71) u85 85),(R (R u44 (R Z2245 u36 36) 44) u48 48),(R (R u44 (R Z2245 u36 36) 44) u48 48)⟩,(R u121 Z2973 121),Z3884⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4320,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z1430 91),Z6238,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2581,(R Z7513 u94 94),Z2581,Z2581⟩,Z3251⟩,⟨⟨(R u74 (R u68 Z593 68) 74),Z4544,(R u74 (R u68 Z593 68) 74),(R u74 (R u68 Z593 68) 74)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6662,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2695,(R (R Z7630 u21 21) u85 85),Z2695,Z2695⟩,Z3441⟩,⟨⟨Z914,(R Z4914 u48 48),Z914,Z914⟩,⟨(R u37 Z1973 37),(R Z7005 u70 70),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2862,(R Z7815 u104 104),Z2862,Z2862⟩,Z3743⟩,⟨⟨(R u88 (R u72 Z1235 72) 88),(R Z5444 u36 36),(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R u101 Z2316 101),(R Z7141 u71 71),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 (R u91 Z3038 91) 121),(R Z4096 u48 48)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4372,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1506,Z6382,Z1506,Z1506⟩,⟨Z2604,(R Z7543 u104 104),Z2604,Z2604⟩,Z3277⟩,⟨⟨(R u16 Z674 16),(R Z4596 u48 48),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R Z1786 u36 36),(R (R (R Z6919 u21 21) u70 70) u85 85),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2758,(R Z7733 u104 104),Z2758,Z2758⟩,Z3540⟩,⟨⟨(R u91 Z970 91),Z5100,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z2112,(R Z7029 u70 70),Z2112,Z2112⟩,Z2896,Z3792⟩,⟨⟨(R u57 (R u27 Z1269 27) 57),Z5661,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2377,(R Z7170 u71 71),Z2377,Z2377⟩,(R u57 Z3106 57),Z4142⟩⟩,⟨⟨⟨(R u65 Z443 65),Z4440,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1526,(R (R Z6445 u21 21) u85 85),Z1526,Z1526⟩,⟨Z2649,(R (R (R Z7585 u21 21) u85 85) u94 94),Z2649,Z2649⟩,Z3302⟩,⟨⟨(R u16 Z732 16),Z4648,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u37 Z1879 37),(R Z6953 u70 70),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2796,Z7758,Z2796,Z2796⟩,Z3596⟩,⟨⟨(R u88 (R u68 Z1021 68) 88),(R Z5177 u48 48),(R u88 (R u68 Z1021 68) 88),(R u88 (R u68 Z1021 68) 88)⟩,⟨(R u44 Z2175 44),(R Z7086 u71 71),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2940 121),Z3858⟩,⟨⟨(R u27 Z1377 27),(R Z5789 u48 48),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2430,(R Z7347 u94 94),Z2430,Z2430⟩,Z3172,Z4184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4280,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u27 Z1400 27),(R Z6065 u70 70),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2560,Z7396,Z2560,Z2560⟩,(R Z3210 u94 94)⟩,⟨⟨(R u91 Z541 91),Z4508,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1598 91),(R Z6572 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2682,(R (R (R Z7609 u21 21) u85 85) u104 104),Z2682,Z2682⟩,Z3372⟩,⟨⟨(R u65 Z859 65),Z4696,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1937 101),(R (R Z6990 u70 70) u94 94),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2839,Z7788,Z2839,Z2839⟩,Z3663⟩,⟨⟨Z1167,Z5403,Z1167,Z1167⟩,⟨Z2276,(R (R Z7124 u71 71) u94 94),Z2276,Z2276⟩,(R u121 Z2977 121),Z3891⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4332 u36 36),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1469 u21 21),Z6254,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2585,Z7522,Z2585,Z2585⟩,Z3259⟩,⟨⟨Z639,(R Z4560 u36 36),Z639,Z639⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R (R (R Z6888 u21 21) u70 70) u71 71) u85 85),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2699,(R Z7691 u94 94),Z2699,Z2699⟩,Z3469⟩,⟨⟨Z924,(R Z5029 u48 48),Z924,Z924⟩,⟨(R u101 Z1998 101),(R (R Z7010 u70 70) u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2871,Z7835,Z2871,Z2871⟩,Z3750⟩,⟨⟨(R u88 (R u72 Z1239 72) 88),(R Z5469 u36 36),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨Z2329,(R (R Z7146 u71 71) u104 104),Z2329,Z2329⟩,(R u44 Z3066 44),Z4108⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z4392,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1510,(R (R Z6413 u21 21) u85 85),Z1510,Z1510⟩,⟨Z2626,Z7554,Z2626,Z2626⟩,(R Z3288 u48 48)⟩,⟨⟨Z681,Z4606,Z681,Z681⟩,⟨Z1801,(R (R Z6924 u70 70) u104 104),Z1801,Z1801⟩,⟨Z2768,Z7739,Z2768,Z2768⟩,Z3568⟩,⟨⟨(R u91 Z982 91),Z5127,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u44 Z2131 44),(R Z7033 u70 70),(R u44 Z2131 44),(R u44 Z2131 44)⟩,(R Z2906 u104 104),Z3814⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),(R Z5734 u48 48),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2381,Z7310,Z2381,Z2381⟩,(R u57 Z3118 57),(R Z4150 u36 36)⟩⟩,⟨⟨⟨(R u74 Z488 74),Z4448,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u27 Z1559 27),(R Z6496 u94 94),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2656,(R (R (R Z7589 u21 21) u85 85) u104 104),Z2656,Z2656⟩,Z3306⟩,⟨⟨Z763,(R Z4660 u48 48),Z763,Z763⟩,⟨(R u101 Z1889 101),(R Z6957 u70 70),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2801,Z7762,Z2801,Z2801⟩,Z3615⟩,⟨⟨(R u88 Z1028 88),Z5184,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2211,(R Z7092 u71 71),Z2211,Z2211⟩,(R u121 Z2945 121),Z3862⟩,⟨⟨(R u91 Z1381 91),(R Z5847 u48 48),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),(R Z7354 u104 104),(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,Z3178,Z4204⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4240,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z1387 91),Z5853,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u121 Z2516 121),(R Z7371 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3187⟩,⟨⟨(R u74 Z501 74),Z4468,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u27 Z1571 27),(R Z6538 u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2668 u36 36),(R (R Z7595 u21 21) u85 85),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3311⟩,⟨⟨(R (R Z774 u71 71) u80 80),(R Z4672 u48 48),(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨(R u101 Z1894 101),(R (R (R (R Z6963 u21 21) u70 70) u85 85) u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2806,Z7767,Z2806,Z2806⟩,Z3633⟩,⟨⟨(R u88 Z1033 88),(R Z5294 u48 48),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R Z2221 u108 108),(R (R (R Z7098 u21 21) u71 71) u85 85),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u57 Z2950 57),Z3875⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4296,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z1421 91),(R Z6088 u70 70),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2571,(R (R Z7495 u21 21) u85 85),Z2571,Z2571⟩,Z3236⟩,⟨⟨(R u91 Z554 91),Z4524,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1628 u24 24),(R Z6614 u104 104),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2688,(R (R Z7620 u21 21) u85 85),Z2688,Z2688⟩,Z3380⟩,⟨⟨Z894,Z4712,Z894,Z894⟩,⟨(R u37 Z1960 37),(R Z6997 u70 70),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2855,(R Z7803 u104 104),Z2855,Z2855⟩,Z3692⟩,⟨⟨(R u88 Z1183 88),Z5412,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u37 Z2291 37),(R Z7133 u71 71),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z2982 121),Z4060⟩⟩,⟨⟨⟨(R u72 (R u68 Z174 68) 72),Z4352,(R u72 (R u68 Z174 68) 72),(R u72 (R u68 Z174 68) 72)⟩,⟨(R Z1496 u94 94),(R (R Z6349 u21 21) u85 85),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2590,Z7529,Z2590,Z2590⟩,Z3265⟩,⟨⟨Z665,(R Z4572 u36 36),Z665,Z665⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6895 u70 70) u71 71),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u101 Z2729 101),(R Z7701 u94 94),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3508⟩,⟨⟨(R Z934 u66 66),Z5083,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u48 48),(R Z7022 u70 70),(R (R (R Z2036 u8 8) u36 36) u48 48),(R (R (R Z2036 u8 8) u36 36) u48 48)⟩,⟨(R Z2884 u24 24),Z7844,(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3775⟩,⟨⟨(R u88 (R u72 Z1244 72) 88),Z5594,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R (R Z2353 u38 38) u48 48),(R Z7160 u71 71),(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,Z3096,Z4124⟩⟩,⟨⟨⟨(R Z323 u8 8),Z4410,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1515,(R (R (R Z6420 u21 21) u85 85) u104 104),Z1515,Z1515⟩,⟨Z2641,Z7565,Z2641,Z2641⟩,Z3294⟩,⟨⟨(R u74 Z704 74),(R Z4624 u48 48),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1815,(R Z6930 u70 70),Z1815,Z1815⟩,⟨(R Z2778 u38 38),(R Z7745 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3577⟩,⟨⟨(R Z1011 u24 24),(R Z5151 u36 36),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z2160,(R (R Z7057 u71 71) u94 94),Z2160,Z2160⟩,(R u121 Z2931 121),Z3829⟩,⟨⟨(R Z1331 u10 10),(R (R Z5772 u36 36) u48 48),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R Z2406 u48 48),(R (R (R Z7321 u21 21) u85 85) u94 94),(R Z2406 u48 48),(R Z2406 u48 48)⟩,(R u121 Z3144 121),(R Z4162 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4256,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z1392 91),(R (R Z6032 u70 70) u71 71),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2537,(R Z7375 u104 104),Z2537,Z2537⟩,Z3198⟩,⟨⟨(R u74 (R Z509 u66 66) 74),(R Z4488 u48 48),(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u91 Z1585 91),Z6556,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2675,(R (R Z7601 u21 21) u85 85),Z2675,Z2675⟩,Z3316⟩,⟨⟨(R u16 Z783 16),Z4680,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u101 Z1898 101),(R (R (R Z6968 u21 21) u70 70) u85 85),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2813,(R Z7773 u104 104),Z2813,Z2813⟩,Z3641⟩,⟨⟨Z1112,Z5350,Z1112,Z1112⟩,⟨(R u44 Z2233 44),(R (R (R Z7103 u21 21) u71 71) u85 85),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u57 Z2954 57),Z3881⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4312,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z1426 91),(R (R (R Z6118 u21 21) u71 71) u85 85),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2578,(R (R Z7499 u21 21) u85 85),Z2578,Z2578⟩,Z3245⟩,⟨⟨Z560,Z4532,Z560,Z560⟩,⟨Z1659,Z6654,Z1659,Z1659⟩,⟨Z2692,(R (R Z7625 u21 21) u85 85),Z2692,Z2692⟩,Z3386⟩,⟨⟨Z908,Z4728,Z908,Z908⟩,⟨(R u37 Z1970 37),(R (R Z7001 u70 70) u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2859,(R Z7809 u104 104),Z2859,Z2859⟩,Z3726⟩,⟨⟨(R u88 Z1232 88),Z5439,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u101 Z2310 101),(R (R Z7137 u71 71) u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u57 (R u27 Z3014 27) 57),(R Z4084 u36 36)⟩⟩,⟨⟨⟨(R u72 (R u68 Z186 68) 72),Z4364,(R u72 (R u68 Z186 68) 72),(R u72 (R u68 Z186 68) 72)⟩,⟨Z1503,(R Z6369 u104 104),Z1503,Z1503⟩,⟨Z2594,(R Z7540 u104 104),Z2594,Z2594⟩,Z3271⟩,⟨⟨Z670,(R Z4580 u36 36),Z670,Z670⟩,⟨(R Z1762 u66 66),(R (R Z6899 u70 70) u71 71),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u101 Z2740 101),(R Z7721 u94 94),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3515⟩,⟨⟨(R u27 Z945 27),Z5090,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u121 Z2093 121),(R Z7026 u70 70),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2890,Z7852,Z2890,Z2890⟩,Z3786⟩,⟨⟨Z1254,(R Z5612 u36 36),Z1254,Z1254⟩,⟨Z2371,(R Z7165 u71 71),Z2371,Z2371⟩,(R Z3102 u108 108),Z4132⟩⟩,⟨⟨⟨(R u74 (R u65 Z434 65) 74),Z4424,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1519,(R (R Z6436 u21 21) u85 85),Z1519,Z1519⟩,⟨Z2646,(R (R (R Z7582 u21 21) u85 85) u94 94),Z2646,Z2646⟩,Z3299⟩,⟨⟨(R u16 Z726 16),Z4636,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u68 Z1854 68),(R Z6949 u70 70),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2791,Z7755,Z2791,Z2791⟩,Z3591⟩,⟨⟨(R (R Z1015 u4 4) u24 24),(R Z5165 u48 48),(R (R Z1015 u4 4) u24 24),(R (R Z1015 u4 4) u24 24)⟩,⟨(R Z2164 u108 108),(R (R (R Z7082 u21 21) u71 71) u85 85),(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u121 Z2936 121),Z3837⟩,⟨⟨(R u27 Z1364 27),(R Z5779 u36 36),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2424,(R (R Z7328 u21 21) u85 85),Z2424,Z2424⟩,Z3158,Z4176⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4272,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z1397 27),(R (R (R Z6050 u21 21) u70 70) u85 85),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2554,Z7392,Z2554,Z2554⟩,(R Z3207 u94 94)⟩,⟨⟨(R u27 Z518 27),Z4500,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1592 91),Z6564,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2679,(R (R (R Z7606 u21 21) u85 85) u104 104),Z2679,Z2679⟩,Z3326⟩,⟨⟨(R (R u16 (R Z801 u8 8) 16) u48 48),Z4688,(R (R u16 (R Z801 u8 8) 16) u48 48),(R (R u16 (R Z801 u8 8) 16) u48 48)⟩,⟨(R u101 Z1903 101),(R (R Z6983 u70 70) u94 94),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2827,Z7784,Z2827,Z2827⟩,Z3649⟩,⟨⟨(R u88 Z1134 88),(R Z5377 u36 36),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R (R u44 Z2246 44) u48 48),(R (R Z7118 u71 71) u94 94),(R (R u44 Z2246 44) u48 48),(R (R u44 Z2246 44) u48 48)⟩,(R u121 Z2974 121),Z3886⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4324,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1446,(R (R Z6241 u21 21) u85 85),Z1446,Z1446⟩,⟨Z2582,(R Z7516 u94 94),Z2582,Z2582⟩,Z3253⟩,⟨⟨(R u74 (R u68 Z605 68) 74),Z4548,(R u74 (R u68 Z605 68) 74),(R u74 (R u68 Z605 68) 74)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6696,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2696,(R (R Z7631 u21 21) u85 85),Z2696,Z2696⟩,Z3443⟩,⟨⟨Z918,Z4988,Z918,Z918⟩,⟨(R u37 Z1974 37),(R Z7006 u70 70),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2865,(R Z7816 u104 104),Z2865,Z2865⟩,Z3745⟩,⟨⟨(R u88 Z1236 88),Z5452,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u101 Z2317 101),(R Z7142 u71 71),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 (R u91 Z3040 91) 121),Z4098⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4380,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1507,(R (R (R Z6405 u21 21) u85 85) u94 94),Z1507,Z1507⟩,⟨Z2616,(R Z7544 u104 104),Z2616,Z2616⟩,Z3279⟩,⟨⟨(R u16 Z675 16),Z4598,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R Z1787 u36 36),(R (R Z6921 u70 70) u94 94),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2762,Z7735,Z2762,Z2762⟩,Z3563⟩,⟨⟨(R u91 Z971 91),Z5115,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2117,(R Z7030 u70 70),Z2117,Z2117⟩,(R u88 Z2898 88),Z3799⟩,⟨⟨(R u57 (R u27 Z1270 27) 57),(R Z5667 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2378,(R Z7171 u71 71),Z2378,Z2378⟩,(R u57 Z3110 57),Z4144⟩⟩,⟨⟨⟨(R u65 Z447 65),(R Z4442 u48 48),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1553,(R Z6493 u94 94),Z1553,Z1553⟩,⟨Z2651,(R (R (R Z7586 u21 21) u85 85) u94 94),Z2651,Z2651⟩,Z3303⟩,⟨⟨(R u16 Z733 16),(R Z4650 u48 48),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u37 Z1880 37),(R Z6954 u70 70),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2797,Z7759,Z2797,Z2797⟩,Z3603⟩,⟨⟨(R u88 Z1022 88),Z5178,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z2181,(R (R Z7087 u71 71) u104 104),Z2181,Z2181⟩,(R u121 Z2941 121),Z3859⟩,⟨⟨(R u91 Z1378 91),(R Z5799 u48 48),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2432,(R Z7349 u94 94),Z2432,Z2432⟩,Z3173,Z4186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4284,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u27 Z1401 27),(R Z6067 u70 70),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2563,(R (R (R Z7490 u21 21) u85 85) u94 94),Z2563,Z2563⟩,Z3211⟩,⟨⟨(R u91 Z544 91),Z4510,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1606,Z6578,Z1606,Z1606⟩,⟨Z2683,(R (R (R Z7610 u21 21) u85 85) u104 104),Z2683,Z2683⟩,Z3373⟩,⟨⟨(R u65 Z866 65),Z4700,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1939 101),(R Z6992 u70 70),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2841,Z7789,Z2841,Z2841⟩,Z3665⟩,⟨⟨Z1168,Z5404,Z1168,Z1168⟩,⟨(R u37 Z2278 37),(R Z7128 u71 71),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z2978 121),Z3930⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4334,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1470,(R Z6261 u104 104),Z1470,Z1470⟩,⟨Z2586,(R Z7523 u104 104),Z2586,Z2586⟩,Z3260⟩,⟨⟨Z640,(R (R Z4562 u36 36) u48 48),Z640,Z640⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R (R Z6890 u70 70) u71 71) u94 94),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2700,(R Z7693 u94 94),Z2700,Z2700⟩,Z3470⟩,⟨⟨Z927,(R Z5039 u48 48),Z927,Z927⟩,⟨(R (R (R Z2032 u36 36) u38 38) u48 48),(R (R Z7011 u70 70) u104 104),(R (R (R Z2032 u36 36) u38 38) u48 48),(R (R (R Z2032 u36 36) u38 38) u48 48)⟩,⟨Z2873,Z7838,Z2873,Z2873⟩,Z3752⟩,⟨⟨(R u88 Z1240 88),(R Z5471 u36 36),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2339,(R (R Z7148 u71 71) u104 104),Z2339,Z2339⟩,(R u44 Z3069 44),Z4112⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z4398,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1511,(R (R Z6416 u21 21) u85 85),Z1511,Z1511⟩,⟨Z2627,Z7555,Z2627,Z2627⟩,(R Z3289 u48 48)⟩,⟨⟨(R u16 Z685 16),Z4608,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1811,(R Z6926 u70 70),Z1811,Z1811⟩,⟨Z2771,Z7740,Z2771,Z2771⟩,Z3570⟩,⟨⟨Z985,(R Z5128 u36 36),Z985,Z985⟩,⟨(R Z2142 u10 10),(R Z7034 u70 70),(R Z2142 u10 10),(R Z2142 u10 10)⟩,(R u57 Z2916 57),Z3816⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),(R Z5735 u48 48),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2382,Z7311,Z2382,Z2382⟩,(R u121 Z3132 121),(R Z4152 u36 36)⟩⟩,⟨⟨⟨(R u74 Z489 74),Z4452,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u27 Z1560 27),(R Z6522 u94 94),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2658,(R (R Z7591 u21 21) u85 85),Z2658,Z2658⟩,Z3307⟩,⟨⟨Z766,(R Z4662 u48 48),Z766,Z766⟩,⟨(R u101 Z1890 101),(R Z6958 u70 70),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2802,Z7763,Z2802,Z2802⟩,Z3616⟩,⟨⟨(R u68 Z1029 68),Z5187,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z2214,(R Z7093 u71 71),Z2214,Z2214⟩,Z2946,Z3864⟩,⟨⟨(R u91 Z1382 91),(R Z5848 u48 48),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R Z2485 u80 80) u104 104),Z7356,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3179,Z4206⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4244,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z1388 91),Z5854,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u121 Z2519 121),(R Z7372 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3192⟩,⟨⟨(R u74 Z504 74),Z4472,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u27 Z1572 27),(R Z6540 u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2672 u36 36),(R (R Z7596 u21 21) u85 85),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3312⟩,⟨⟨(R (R Z775 u71 71) u80 80),Z4674,(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨(R u101 Z1895 101),(R (R (R Z6965 u21 21) u70 70) u85 85),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2808,(R Z7770 u104 104),Z2808,Z2808⟩,Z3635⟩,⟨⟨(R u88 (R u68 Z1034 68) 88),(R Z5295 u48 48),(R u88 (R u68 Z1034 68) 88),(R u88 (R u68 Z1034 68) 88)⟩,⟨Z2222,(R (R (R (R Z7099 u21 21) u71 71) u85 85) u104 104),Z2222,Z2222⟩,(R u57 Z2951 57),Z3876⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4300,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u91 Z1422 91),(R Z6092 u70 70),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2573,(R (R Z7496 u21 21) u85 85),Z2573,Z2573⟩,Z3239⟩,⟨⟨(R u91 Z555 91),(R Z4526 u48 48),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u88 Z1641 88),(R Z6616 u104 104),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2689,(R (R Z7621 u21 21) u85 85),Z2689,Z2689⟩,Z3382⟩,⟨⟨Z896,Z4716,Z896,Z896⟩,⟨(R u37 Z1961 37),(R Z6998 u70 70),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2856,(R Z7804 u104 104),Z2856,Z2856⟩,Z3694⟩,⟨⟨(R (R Z1200 u71 71) u85 85),Z5431,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u37 Z2296 37),(R Z7134 u71 71),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z2998,Z4064⟩⟩,⟨⟨⟨(R u68 Z176 68),Z4356,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R (R Z1498 u85 85) u94 94),(R (R Z6350 u21 21) u85 85),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2591,Z7530,Z2591,Z2591⟩,Z3266⟩,⟨⟨Z666,(R Z4574 u36 36),Z666,Z666⟩,⟨(R Z1737 u38 38),(R (R Z6896 u70 70) u71 71),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u101 Z2732 101),(R Z7702 u94 94),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3509⟩,⟨⟨(R Z935 u66 66),Z5084,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48),(R Z7023 u70 70),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48)⟩,⟨Z2886,Z7846,Z2886,Z2886⟩,Z3776⟩,⟨⟨(R u88 (R u72 Z1246 72) 88),Z5596,(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨(R (R Z2355 u38 38) u48 48),(R Z7161 u71 71),(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,(R Z3099 u108 108),Z4126⟩⟩,⟨⟨⟨(R Z324 u8 8),Z4412,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1516,(R (R Z6425 u21 21) u85 85),Z1516,Z1516⟩,⟨Z2642,(R (R (R Z7578 u21 21) u85 85) u94 94),Z2642,Z2642⟩,Z3296⟩,⟨⟨(R (R (R Z721 u70 70) u80 80) u94 94),Z4626,(R (R (R Z721 u70 70) u80 80) u94 94),(R (R (R Z721 u70 70) u80 80) u94 94)⟩,⟨Z1817,(R Z6931 u70 70),Z1817,Z1817⟩,⟨Z2781,(R Z7746 u104 104),Z2781,Z2781⟩,Z3579⟩,⟨⟨(R (R Z1012 u4 4) u24 24),(R Z5153 u36 36),(R (R Z1012 u4 4) u24 24),(R (R Z1012 u4 4) u24 24)⟩,⟨(R u74 Z2161 74),(R Z7058 u71 71),(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R u121 Z2932 121),Z3830⟩,⟨⟨(R u74 Z1347 74),(R Z5774 u36 36),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2414,(R (R Z7322 u21 21) u85 85),Z2414,Z2414⟩,(R u121 Z3149 121),(R Z4164 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4260,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z1393 91),(R Z6038 u70 70),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2541,Z7384,Z2541,Z2541⟩,Z3201⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4490,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u91 Z1586 91),Z6560,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2676,(R (R Z7602 u21 21) u85 85),Z2676,Z2676⟩,Z3317⟩,⟨⟨(R u16 Z789 16),Z4682,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u101 Z1899 101),(R (R (R Z6969 u21 21) u70 70) u85 85),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2815,(R Z7774 u104 104),Z2815,Z2815⟩,Z3642⟩,⟨⟨Z1113,(R Z5363 u36 36),Z1113,Z1113⟩,⟨(R u44 Z2239 44),(R (R (R Z7104 u21 21) u71 71) u85 85),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u57 Z2955 57),Z3882⟩⟩,⟨⟨⟨Z88,Z4316,Z88,Z88⟩,⟨(R u91 Z1427 91),(R (R Z6128 u71 71) u94 94),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2579,(R (R Z7500 u21 21) u85 85),Z2579,Z2579⟩,Z3246⟩,⟨⟨Z565,Z4536,Z565,Z565⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6659,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2693,(R (R Z7627 u21 21) u85 85),Z2693,Z2693⟩,Z3390⟩,⟨⟨Z911,Z4732,Z911,Z911⟩,⟨(R u37 Z1971 37),(R Z7003 u70 70),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2860,(R Z7810 u104 104),Z2860,Z2860⟩,Z3727⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),Z5441,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R u101 Z2311 101),(R Z7139 u71 71),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u57 (R u27 Z3015 27) 57),Z4088⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z4366,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨Z1504,(R Z6370 u104 104),Z1504,Z1504⟩,⟨Z2597,(R Z7541 u104 104),Z2597,Z2597⟩,Z3273⟩,⟨⟨Z671,(R Z4584 u36 36),Z671,Z671⟩,⟨(R Z1763 u66 66),(R (R Z6900 u70 70) u71 71),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2753,(R Z7724 u94 94),Z2753,Z2753⟩,Z3538⟩,⟨⟨(R u27 Z954 27),Z5091,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u121 Z2096 121),(R Z7027 u70 70),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u88 Z2892 88),Z3787⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R Z5613 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2374,(R Z7167 u71 71),Z2374,Z2374⟩,(R Z3103 u108 108),Z4138⟩⟩,⟨⟨⟨(R u74 (R u65 Z437 65) 74),Z4428,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1520,(R (R Z6438 u21 21) u85 85),Z1520,Z1520⟩,⟨Z2647,(R (R (R Z7583 u21 21) u85 85) u94 94),Z2647,Z2647⟩,Z3300⟩,⟨⟨(R u16 Z728 16),Z4640,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u68 Z1860 68),(R Z6950 u70 70),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2792,Z7756,Z2792,Z2792⟩,Z3593⟩,⟨⟨(R u68 Z1018 68),(R Z5174 u48 48),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z2170,(R (R Z7084 u71 71) u94 94),Z2170,Z2170⟩,(R u121 Z2937 121),Z3841⟩,⟨⟨(R u27 Z1368 27),(R Z5780 u36 36),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2427,(R (R Z7329 u21 21) u85 85),Z2427,Z2427⟩,Z3160,Z4178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4274 u36 36),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z1398 27),(R (R (R Z6052 u21 21) u70 70) u85 85),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2557,Z7393,Z2557,Z2557⟩,(R Z3208 u94 94)⟩,⟨⟨(R u27 Z522 27),Z4502,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1596 91),(R Z6569 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2680,(R (R (R Z7607 u21 21) u85 85) u104 104),Z2680,Z2680⟩,Z3339⟩,⟨⟨(R (R u16 (R Z802 u8 8) 16) u48 48),Z4690,(R (R u16 (R Z802 u8 8) 16) u48 48),(R (R u16 (R Z802 u8 8) 16) u48 48)⟩,⟨(R u101 Z1904 101),(R (R Z6986 u70 70) u94 94),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2829,Z7786,Z2829,Z2829⟩,Z3651⟩,⟨⟨(R (R (R Z1146 u70 70) u85 85) u94 94),(R Z5378 u36 36),(R (R (R Z1146 u70 70) u85 85) u94 94),(R (R (R Z1146 u70 70) u85 85) u94 94)⟩,⟨(R (R u44 (R Z2248 u36 36) 44) u48 48),(R (R Z7119 u71 71) u94 94),(R (R u44 (R Z2248 u36 36) 44) u48 48),(R (R u44 (R Z2248 u36 36) 44) u48 48)⟩,(R u121 Z2975 121),Z3887⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4328,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1447,(R (R Z6242 u21 21) u85 85),Z1447,Z1447⟩,⟨Z2583,(R Z7519 u94 94),Z2583,Z2583⟩,Z3257⟩,⟨⟨Z618,Z4552,Z618,Z618⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6885 u70 70) u71 71),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2697,(R (R Z7632 u21 21) u85 85),Z2697,Z2697⟩,Z3446⟩,⟨⟨Z920,(R Z5005 u48 48),Z920,Z920⟩,⟨(R u101 Z1995 101),(R Z7007 u70 70),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2867,Z7833,Z2867,Z2867⟩,Z3746⟩,⟨⟨(R u88 (R u72 Z1237 72) 88),(R Z5454 u36 36),(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨(R u101 Z2320 101),(R Z7143 u71 71),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 (R u91 Z3041 91) 121),Z4100⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4382 u36 36),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1508,(R (R (R Z6408 u21 21) u85 85) u94 94),Z1508,Z1508⟩,⟨Z2621,(R Z7545 u104 104),Z2621,Z2621⟩,Z3282⟩,⟨⟨Z679,Z4600,Z679,Z679⟩,⟨(R Z1788 u36 36),(R Z6922 u70 70),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2764,Z7737,Z2764,Z2764⟩,Z3564⟩,⟨⟨(R u91 Z977 91),Z5116,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u44 Z2119 44),(R Z7031 u70 70),(R u44 Z2119 44),(R u44 Z2119 44)⟩,(R u88 Z2900 88),Z3803⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R Z5691 u48 48),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2379,(R (R Z7307 u21 21) u85 85),Z2379,Z2379⟩,(R u57 Z3112 57),Z4146⟩⟩,⟨⟨⟨(R u65 Z450 65),(R Z4444 u48 48),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1554 27),(R Z6494 u94 94),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2652,(R (R (R Z7587 u21 21) u85 85) u94 94),Z2652,Z2652⟩,Z3304⟩,⟨⟨Z735,(R Z4652 u48 48),Z735,Z735⟩,⟨(R u37 Z1885 37),(R Z6955 u70 70),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2798,Z7760,Z2798,Z2798⟩,Z3613⟩,⟨⟨(R u88 Z1026 88),Z5179,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z2207,(R Z7089 u71 71),Z2207,Z2207⟩,(R u121 Z2942 121),Z3860⟩,⟨⟨(R u91 Z1379 91),(R Z5820 u48 48),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2434,(R Z7350 u94 94),Z2434,Z2434⟩,Z3174,Z4188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4288 u48 48),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u27 Z1403 27),(R Z6068 u70 70),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2565,(R (R Z7491 u21 21) u85 85),Z2565,Z2565⟩,Z3219⟩,⟨⟨(R u91 Z546 91),Z4512,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u16 Z1609 16),Z6584,(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨Z2684,(R (R (R Z7611 u21 21) u85 85) u104 104),Z2684,Z2684⟩,Z3375⟩,⟨⟨(R Z878 u85 85),Z4704,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R (R Z1957 u70 70) u104 104),(R (R Z6993 u70 70) u104 104),(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,⟨Z2850,Z7790,Z2850,Z2850⟩,Z3689⟩,⟨⟨(R (R Z1169 u21 21) u24 24),Z5405,(R (R Z1169 u21 21) u24 24),(R (R Z1169 u21 21) u24 24)⟩,⟨(R u37 Z2285 37),(R (R Z7129 u71 71) u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z2979 121),Z3958⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4336,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1489,Z6270,Z1489,Z1489⟩,⟨Z2587,Z7525,Z2587,Z2587⟩,Z3262⟩,⟨⟨Z643,(R (R Z4564 u36 36) u48 48),Z643,Z643⟩,⟨Z1712,(R (R Z6891 u70 70) u71 71),Z1712,Z1712⟩,⟨(R u37 Z2703 37),(R Z7695 u94 94),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3472⟩,⟨⟨(R Z930 u66 66),(R Z5066 u48 48),(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R (R Z7012 u70 70) u104 104),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48)⟩,⟨Z2876,Z7839,Z2876,Z2876⟩,Z3754⟩,⟨⟨(R u88 (R u72 Z1241 72) 88),(R Z5492 u48 48),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z2348,(R (R Z7149 u71 71) u104 104),Z2348,Z2348⟩,(R u44 Z3072 44),Z4116⟩⟩,⟨⟨⟨(R Z272 u38 38),Z4400,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1512,(R (R (R Z6417 u21 21) u85 85) u104 104),Z1512,Z1512⟩,⟨Z2630,Z7558,Z2630,Z2630⟩,(R Z3290 u48 48)⟩,⟨⟨(R u16 Z686 16),Z4612,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1812,(R Z6927 u70 70),Z1812,Z1812⟩,⟨(R Z2774 u38 38),(R Z7742 u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3572⟩,⟨⟨Z989,(R Z5138 u36 36),Z989,Z989⟩,⟨Z2148,(R Z7035 u70 70),Z2148,Z2148⟩,(R u57 Z2925 57),Z3823⟩,⟨⟨Z1307,(R Z5736 u48 48),Z1307,Z1307⟩,⟨Z2394,(R Z7312 u104 104),Z2394,Z2394⟩,(R u121 Z3136 121),Z4156⟩⟩,⟨⟨⟨(R u74 Z495 74),Z4456,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u27 Z1564 27),(R Z6524 u94 94),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2660,(R (R Z7592 u21 21) u85 85),Z2660,Z2660⟩,Z3308⟩,⟨⟨(R (R Z771 u71 71) u80 80),(R Z4664 u48 48),(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨(R u101 Z1891 101),(R (R (R (R Z6960 u21 21) u70 70) u85 85) u94 94),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2803,Z7764,Z2803,Z2803⟩,Z3619⟩,⟨⟨Z1030,Z5188,Z1030,Z1030⟩,⟨(R Z2217 u108 108),(R Z7094 u71 71),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u57 Z2947 57),Z3866⟩,⟨⟨(R u91 Z1383 91),(R Z5849 u48 48),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),Z7357,(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,Z3180,Z4212⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27120 ok27120)
