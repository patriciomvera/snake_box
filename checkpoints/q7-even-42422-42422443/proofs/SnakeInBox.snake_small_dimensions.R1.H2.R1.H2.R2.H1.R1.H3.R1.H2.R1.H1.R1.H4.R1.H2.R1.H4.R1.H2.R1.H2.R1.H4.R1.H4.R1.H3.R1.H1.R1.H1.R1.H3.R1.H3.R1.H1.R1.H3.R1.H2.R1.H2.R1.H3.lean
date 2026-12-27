import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s11123 : Store4 := (node (node (node (node (node (lf 57349) (lf 14228693124) (lf 711652310450946072) (lf 846764695573987360)) (node (lf 102265185861787) (lf 130307766132933) (lf 16643981408) (lf 102265185861787)) (node (lf 8412526040113757855876) (lf 2023639) (lf 738665111987978248) (lf 8412526040113757855876)) (node (lf 103916265447589) (lf 3178801) (lf 140746078863374) (lf 103916265447589))) (node (node (lf 4630814725) (lf 134155184283844) (lf 756690506821730332) (lf 8707745998485074772004)) (node (lf 121506572230797) (lf 62129454243881) (lf 12013060110) (lf 121506572230797)) (node (lf 92919941079177) (lf 68727329366109) (lf 84671790792716) (lf 92919941079177)) (node (lf 11585104751532957909018) (lf 3293509) (lf 120957017227296) (lf 11585104751532957909018))) (node (node (lf 1188972292462395396) (lf 68725718605853) (lf 864777996316704798) (lf 1188972292462395396)) (node (lf 87971601793174) (lf 138554371768492) (lf 882793492458659872) (lf 87971601793174)) (node (lf 7315234829) (lf 70927023808609) (lf 10737680398) (lf 7315234829)) (node (lf 95507501207548606221221916) (lf 3211615) (lf 127555966140476) (lf 95507501207548606221221916))) (node (node (lf 1319053) (lf 6510338081) (lf 94565516967980) (lf 1319053)) (node (lf 10625756967207516209176) (lf 811059) (lf 87970057289736) (lf 10625756967207516209176)) (node (lf 7449468943) (lf 3260685) (lf 87965628104718) (lf 7449468943)) (node (lf 4362575905) (lf 3309935) (lf 14764851292) (lf 4362575905)))) (node (node (node (lf 548883) (lf 1468229558381068294) (lf 8486258962213521129496) (lf 882793494203629600)) (node (lf 18143888236557) (lf 134706081079461) (lf 116555749523540) (lf 18143888236557)) (node (lf 11342766215) (lf 1121531563521933496) (lf 882780298453483528) (lf 11342766215)) (node (lf 1515699) (lf 3326257) (lf 87971265249306) (lf 1515699))) (node (node (lf 11074117765) (lf 16510541974) (lf 7084324429206577840156) (lf 1044938474622861372)) (node (lf 990879889489084556) (lf 7449976939) (lf 10738393120) (lf 990879889489084556)) (node (lf 1044936279962468488) (lf 141304224653533) (lf 9395814412) (lf 1044936279962468488)) (node (lf 16845856923) (lf 3260743) (lf 10738319392) (lf 16845856923))) (node (node (lf 122891) (lf 139103053717661) (lf 1035914783230836766) (lf 122891)) (node (lf 18144022470681) (lf 13503584177088541573222) (lf 120952453644339) (lf 18144022470681)) (node (lf 12684992677) (lf 141304359002305) (lf 573454) (lf 12684992677)) (node (lf 139100906021045) (lf 3457381) (lf 13153910852) (lf 139100906021045))) (node (node (lf 14161240211) (lf 8657838113) (lf 1144008871808729132) (lf 14161240211)) (node (lf 1368227) (lf 1859795) (lf 9127378952) (lf 1368227)) (node (lf 4362444841) (lf 3211535) (lf 846766893925957646) (lf 4362444841)) (node (lf 869299194305118368) (lf 3473779) (lf 15570157672) (lf 869299194305118368)))) (node (node (node (lf 1335443) (lf 117661972979858) (lf 864774697781821464) (lf 990879885126320160)) (node (lf 51129237069837) (lf 61029942616135) (lf 9127223304) (lf 51129237069837)) (node (lf 15503515783) (lf 16980598971) (lf 74773099495432) (lf 15503515783)) (node (lf 1564839) (lf 3195197) (lf 120956614574106) (lf 1564839))) (node (node (lf 4764803079) (lf 6510272537) (lf 864776896805077020) (lf 4764803079)) (node (lf 18144022454287) (lf 13429734148749317144620) (lf 13153894451) (lf 18144022454287)) (node (lf 12483674284) (lf 9445872513900345000124) (lf 129751768203276) (lf 12483674284)) (node (lf 35738222026781) (lf 3244363) (lf 120957285662756) (lf 35738222026781))) (node (node (lf 1206988890263601156) (lf 69825498701855) (lf 136350717116456) (lf 1206988890263601156)) (node (lf 53328528793625) (lf 70926084202605) (lf 76974940848136) (lf 53328528793625)) (node (lf 15906349229) (lf 3383707) (lf 15838576654) (lf 15906349229)) (node (lf 8523341855) (lf 3178861) (lf 129755526299716) (lf 8523341855))) (node (node (lf 828750302635278472) (lf 1876069) (lf 105560633245760) (lf 828750302635278472)) (node (lf 88255274378863047984037892) (lf 16980549861) (lf 129751499767816) (lf 88255274378863047984037892)) (node (lf 1369155863667114024) (lf 3326223) (lf 1153011673150554126) (lf 1369155863667114024)) (node (lf 581699) (lf 3219847) (lf 738675005982015514) (lf 581699)))) (node (node (node (lf 2483101701) (lf 7852433477) (lf 136349643374616) (lf 990879885260718112)) (node (lf 51131384602653) (lf 135255434215590) (lf 74771488727048) (lf 51131384602653)) (node (lf 2751766537) (lf 68727732019261) (lf 1044909887320735752) (lf 2751766537)) (node (lf 4362543145) (lf 3178821) (lf 90170691190816) (lf 4362543145))) (node (node (lf 10134560903) (lf 1549304248285167640) (lf 1116978477548830748) (lf 10134560903)) (node (lf 52229017165839) (lf 139104127590573) (lf 15570108467) (lf 52229017165839)) (node (lf 3020201997) (lf 1153061709118619838) (lf 8117414146134136815628) (lf 3020201997)) (node (lf 35738221977645) (lf 3227993) (lf 11006754852) (lf 35738221977645))) (node (node (lf 1215988393071165446) (lf 6510338141) (lf 7084387488397454164012) (lf 1215988393071165446)) (node (lf 53330676293657) (lf 8657969263) (lf 720650709317566472) (lf 53330676293657)) (node (lf 130303739076749) (lf 3326217) (lf 990876586591076366) (lf 130303739076749)) (node (lf 17114325179) (lf 3342701) (lf 15838576710) (lf 17114325179))) (node (node (lf 85232590831888008332066826) (lf 59930162274341) (lf 126458199326806) (lf 85232590831888008332066826)) (node (lf 6641602578041397330052) (lf 974935) (lf 693629114103578632) (lf 6641602578041397330052)) (node (lf 417811) (lf 3211553) (lf 107756837699598) (lf 417811)) (node (lf 1459212463387459588) (lf 3441023) (lf 738678304516898848) (lf 1459212463387459588))))) (node (node (node (node (lf 155653) (lf 15302434948) (lf 8486213926217247342616) (lf 8560136014899087638560)) (node (lf 102265051635858) (lf 130307766132901) (lf 15435956326) (lf 102265051635858)) (node (lf 6912548903) (lf 8658034793) (lf 8707601867903835865096) (lf 6912548903)) (node (lf 134702859460773) (lf 3211569) (lf 120952588042254) (lf 134702859460773))) (node (node (lf 9463472261) (lf 6376054855) (lf 9150341751067296202780) (lf 990882084149575716)) (node (lf 121508719730843) (lf 66527500754985) (lf 16576462862) (lf 121508719730843)) (node (lf 128104447385737) (lf 68726792364093) (lf 87970325725196) (lf 128104447385737)) (node (lf 12685107355) (lf 3342661) (lf 10738188320) (lf 12685107355))) (node (node (lf 1188972293469052934) (lf 12839492374438441861204) (lf 1035914782559698974) (lf 1188972293469052934)) (node (lf 104464343359642) (lf 138554371768492) (lf 882793495881351200) (lf 104464343359642)) (node (lf 33538124849165) (lf 70927023743073) (lf 11006148622) (lf 33538124849165)) (node (lf 95509714830349899919687724) (lf 3277151) (lf 129754989428796) (lf 95509714830349899919687724))) (node (node (lf 1319049) (lf 70925010329633) (lf 1116987273641721900) (lf 1319049)) (node (lf 1335331) (lf 111830139851395718072385586) (lf 90169080578056) (lf 1335331)) (node (lf 12752117926) (lf 3293453) (lf 990879885126008846) (lf 12752117926)) (node (lf 8657575997) (lf 3342703) (lf 15838576734) (lf 8657575997)))) (node (node (node (lf 77978150488493595035746308) (lf 1486246157188874250) (lf 756688307798474776) (lf 8560172043696106668064)) (node (lf 33537319477275) (lf 130307497435301) (lf 1144031961552781398) (lf 33537319477275)) (node (lf 15503515811) (lf 8523849851) (lf 8117450172732132589576) (lf 15503515811)) (node (lf 1564857) (lf 3424567) (lf 103364428267546) (lf 1564857))) (node (node (lf 13221601413) (lf 6510272597) (lf 6862999529118679597084) (lf 1062970465587003462)) (node (lf 990895282651873420) (lf 7449960547) (lf 11006271524) (lf 990895282651873420)) (node (lf 1044936279962452104) (lf 141304224653501) (lf 120955675049996) (lf 1044936279962452104)) (node (lf 9224227824150620029082) (lf 3342663) (lf 103365099356196) (lf 9224227824150620029082))) (node (node (lf 221195) (lf 16913244372) (lf 94569274638376) (lf 221195)) (node (lf 35736342749213) (lf 13503521126143666995246) (lf 120954265763910) (lf 35736342749213)) (node (lf 11611185293) (lf 141304291852480) (lf 14764703758) (lf 11611185293)) (node (lf 139100906021021) (lf 3408231) (lf 120959433146436) (lf 139100906021021))) (node (node (lf 1253401) (lf 6913040483) (lf 9372062976718496792620) (lf 1253401)) (node (lf 1859747) (lf 9224480056518695862450) (lf 120955406614536) (lf 1859747)) (node (lf 7583670313) (lf 3244303) (lf 882795691481792526) (lf 7583670313)) (node (lf 1153027620231151776) (lf 3252619) (lf 140753058660456) (lf 1153027620231151776)))) (node (node (node (lf 89070240841860) (lf 1744981) (lf 117657945423896) (lf 87967239028768)) (node (lf 51131384569883) (lf 108203214755541699262988326) (lf 9127780360) (lf 51131384569883)) (node (lf 1384489) (lf 17114816699) (lf 1044909887320539144) (lf 1384489)) (node (lf 1564823) (lf 3309885) (lf 10335535130) (lf 1564823))) (node (node (lf 1543626759) (lf 8120885273) (lf 954848889352650780) (lf 1543626759)) (node (lf 52229017165851) (lf 13429788193594314407980) (lf 13154312260) (lf 52229017165851)) (node (lf 12483657890) (lf 70927023726687) (lf 9396142092) (lf 12483657890)) (node (lf 33539064504365) (lf 3260747) (lf 11006623780) (lf 33539064504365))) (node (node (lf 1206988891270258698) (lf 69825364451359) (lf 92366493712424) (lf 1206988891270258698)) (node (lf 53330676293663) (lf 7584211053) (lf 630578720930889736) (lf 53330676293663)) (node (lf 15906218125) (lf 3178761) (lf 901134) (lf 15906218125)) (node (lf 12953575611) (lf 3195245) (lf 13154238532) (lf 12953575611))) (node (node (lf 87971199107208) (lf 59930162520133) (lf 1135012667535917120) (lf 87971199107208)) (node (lf 88255274414894044026257412) (lf 16443547861) (lf 9127706632) (lf 88255274414894044026257412)) (node (lf 434227) (lf 3162395) (lf 103358791122958) (lf 434227)) (node (lf 680003) (lf 3391869) (lf 8707601877799440515098) (lf 680003)))) (node (node (node (lf 4630585349) (lf 121510330785989) (lf 7084261378811794538524) (lf 7231970443788607258660)) (node (lf 51131384569869) (lf 1908841) (lf 74774777217032) (lf 51131384569869)) (node (lf 7046766629) (lf 70926889492573) (lf 1062924286098653192) (lf 7046766629)) (node (lf 4362543129) (lf 3195205) (lf 103364830920736) (lf 4362543129))) (node (node (lf 1122313) (lf 6376104027) (lf 6346436652957855711262) (lf 1122313)) (node (lf 52228882915343) (lf 16913375460) (lf 15570231400) (lf 52228882915343)) (node (lf 7315234853) (lf 140754603131070) (lf 8560136003903971360780) (lf 7315234853)) (node (lf 35738221977629) (lf 3178845) (lf 107764756545596) (lf 35738221977629))) (node (node (lf 1215997189164187654) (lf 70925010329693) (lf 8486367059599694495788) (lf 1215997189164187654)) (node (lf 10625612834976808796184) (lf 8657969261) (lf 882780298318823432) (lf 10625612834976808796184)) (node (lf 130304812884109) (lf 3178765) (lf 738678302235164686) (lf 130304812884109)) (node (lf 12819226783) (lf 3162479) (lf 901190) (lf 12819226783))) (node (node (lf 85232590957989897477251082) (lf 107598678076773038304280612) (lf 14362214486) (lf 85232590957989897477251082)) (node (lf 8412526040113757855906) (lf 2040055) (lf 6936714436824497684488) (lf 8412526040113757855906)) (node (lf 1482931) (lf 3277089) (lf 1044942872669356046) (lf 1482931)) (node (lf 1459221259480481796) (lf 5829873772398985314328) (lf 738678306127511584) (lf 1459221259480481796))))) (node (node (node (node (lf 286727) (lf 125358554259588) (lf 711652311524687896) (lf 846764698258341920)) (node (lf 102265185853586) (lf 134705812644005) (lf 136354877866086) (lf 102265185853586)) (node (lf 11342766243) (lf 1153058410315284712) (lf 846751501434454024) (lf 11342766243)) (node (lf 1098981675520925874) (lf 3244337) (lf 140746079059982) (lf 1098981675520925874))) (node (node (lf 11074084997) (lf 103367511432038389123694614) (lf 6641602571436743295004) (lf 990882084283973668)) (node (lf 121508719763613) (lf 66528037642281) (lf 10335182874) (lf 121508719763613)) (node (lf 828755251310133384) (lf 114852675792889672658288700) (lf 103363488743436) (lf 828755251310133384)) (node (lf 16845873339) (lf 3162439) (lf 127554087092256) (lf 16845873339))) (node (node (lf 1188972293469052932) (lf 12839366271999406669852) (lf 86868935573534) (lf 1188972293469052932)) (node (lf 104464343359638) (lf 69826572574827) (lf 882795691481915428) (lf 104464343359638)) (node (lf 59926403915789) (lf 70926621089889) (lf 12616957966) (lf 59926403915789)) (node (lf 139101174472891) (lf 3318163) (lf 12617367612) (lf 139101174472891))) (node (node (lf 10738565256) (lf 6510321697) (lf 1144008871808598060) (lf 10738565256)) (node (lf 11208532131) (lf 2007267) (lf 103363220307976) (lf 11208532131)) (node (lf 3154485289) (lf 3326221) (lf 87967238717454) (lf 3154485289)) (node (lf 8657575969) (lf 3482023) (lf 901214) (lf 8657575969)))) (node (node (node (lf 1204357) (lf 14430150867) (lf 9371702677753190219800) (lf 8707745996286051516448)) (node (lf 51129505521691) (lf 134705543946405) (lf 139646433362016) (lf 51129505521691)) (node (lf 11745419399) (lf 8523833435) (lf 8560172030501967134728) (lf 11745419399)) (node (lf 1515687) (lf 3473719) (lf 107762474844186) (lf 1515687))) (node (node (lf 13221798021) (lf 5839167513) (lf 7084360458003596869660) (lf 120953661784134)) (node (lf 990895282853224588) (lf 8255299691) (lf 11006828580) (lf 990895282853224588)) (node (lf 102266259734690) (lf 139104664527069) (lf 9396011020) (lf 102266259734690)) (node (lf 35738222026805) (lf 3162443) (lf 107763145932836) (lf 35738222026805))) (node (node (lf 1155085) (lf 14832795804) (lf 126455112319016) (lf 1155085)) (node (lf 53328528793629) (lf 13503584177088541573166) (lf 129749620408371) (lf 53328528793629)) (node (lf 15906218149) (lf 3162371) (lf 770062) (lf 15906218149)) (node (lf 139101174472861) (lf 3424615) (lf 13154107460) (lf 139101174472861))) (node (node (lf 2214797321) (lf 7181492323) (lf 7084387492795500675124) (lf 2214797321)) (node (lf 1351717) (lf 16980582645) (lf 9127575560) (lf 1351717)) (node (lf 1369155862459154472) (lf 3260687) (lf 990882084149297166) (lf 1369155862459154472)) (node (lf 1153027620096901280) (lf 3449251) (lf 15838593132) (lf 1153027620096901280)))) (node (node (node (lf 1089541) (lf 5704933445) (lf 10201333784) (lf 1062937480237989920)) (node (lf 33537319477261) (lf 135255501365474) (lf 738665109102297096) (lf 33537319477261)) (node (lf 2751782949) (lf 2072701) (lf 1062924286098456584) (lf 2751782949)) (node (lf 1368215) (lf 3350935) (lf 127553684439066) (lf 1368215))) (node (node (lf 2617368583) (lf 8120967193) (lf 1035913683719208988) (lf 2617368583)) (node (lf 18144022421519) (lf 13429788191944845590572) (lf 573491) (lf 18144022421519)) (node (lf 1417261) (lf 115457138711704186634616894) (lf 7231817308207136849932) (lf 1417261)) (node (lf 33539064504349) (lf 3342667) (lf 127554355527716) (lf 33539064504349))) (node (node (lf 9887652997285959254020) (lf 12913288357932669026390) (lf 6862999537914772619308) (lf 9887652997285959254020)) (node (lf 35736342732825) (lf 70926084202601) (lf 8559919828922833928200) (lf 35736342732825)) (node (lf 103915460010125) (lf 3211529) (lf 17180917774) (lf 103915460010125)) (node (lf 17114341567) (lf 3244397) (lf 770118) (lf 17114341567))) (node (node (lf 101165338640520) (lf 57731139018789) (lf 1144019866924875840) (lf 101165338640520)) (node (lf 125905424130181) (lf 1040503) (lf 140746616209416) (lf 125905424130181)) (node (lf 483379) (lf 3277083) (lf 990895278289027086) (lf 483379)) (node (lf 811075) (lf 3416479) (lf 8560172040397571784730) (lf 811075)))) (node (node (node (lf 2483134469) (lf 120960574963908) (lf 711654509474201628) (lf 8117450188125295378468)) (node (lf 103914654638235) (lf 57731273498665) (lf 417806) (lf 103914654638235)) (node (lf 57727112224777) (lf 70926889492541) (lf 8707908112678497615880) (lf 57727112224777)) (node (lf 12953526441) (lf 3227973) (lf 107762877497376) (lf 12953526441))) (node (node (lf 9740061028098481635332) (lf 6241869851) (lf 7084324430306089467934) (lf 9740061028098481635332)) (node (lf 52228882882575) (lf 15906668716) (lf 15838576691) (lf 52228882882575)) (node (lf 4094009357) (lf 140204511772862) (lf 882782499087351820) (lf 4094009357)) (node (lf 35738221912093) (lf 3277149) (lf 120958896275516) (lf 35738221912093))) (node (node (lf 1215997190170861578) (lf 53332690051105) (lf 864785693971841068) (lf 1215997190170861578)) (node (lf 10625756950164884652056) (lf 8657969257) (lf 1044909887320080392) (lf 10625756950164884652056)) (node (lf 1433647) (lf 3195149) (lf 846764694902669326) (lf 1433647)) (node (lf 17114325151) (lf 3211631) (lf 127558113624156) (lf 17114325151))) (node (node (lf 85232590957988797898440714) (lf 130307497681061) (lf 136353804124246) (lf 85232590957988797898440714)) (node (lf 8412490009117514285188) (lf 2089207) (lf 7231862342004387381256) (lf 8412490009117514285188)) (node (lf 1532083) (lf 3195173) (lf 120952453644302) (lf 1532083)) (node (lf 11953940565910645915652) (lf 7084252369413516525592) (lf 738678307201253408) (lf 11953940565910645915652))))) (node (node (node (node (lf 548871) (lf 1468220762288046086) (lf 9371657641756916432920) (lf 882793492593016864)) (node (lf 1286173) (lf 128108474179749) (lf 16643981424) (lf 1286173)) (node (lf 11745435815) (lf 9445854497302812360888) (lf 8560136001704948105224) (lf 11745435815)) (node (lf 93696104730989123072213014) (lf 3309873) (lf 1153051255569743886) (lf 93696104730989123072213014))) (node (node (lf 13221568645) (lf 16510542034) (lf 6862963500321660567580) (lf 8560172059089269456956)) (node (lf 121508719730829) (lf 136904835899561) (lf 10737836064) (lf 121508719730829)) (node (lf 1044928033423917192) (lf 141304224768237) (lf 107761535320076) (lf 1044928033423917192)) (node (lf 12819325083) (lf 3227975) (lf 129753110380576) (lf 12819325083))) (node (node (lf 106507) (lf 12839492374438441861148) (lf 1144001175227203614) (lf 106507)) (node (lf 1318945) (lf 69826572574823) (lf 882795694904606756) (lf 1318945)) (node (lf 59927477723149) (lf 141304359002361) (lf 13153894414) (lf 59927477723149)) (node (lf 103916399665309) (lf 3342687) (lf 140750105870396) (lf 103916399665309))) (node (node (lf 10403111059) (lf 70925010313249) (lf 1116987273641852972) (lf 10403111059)) (node (lf 1351843) (lf 2007251) (lf 107761266884616) (lf 1351843)) (node (lf 7583686701) (lf 3162383) (lf 1153009474127265806) (lf 7583686701)) (node (lf 96718788228421268288241696) (lf 3359091) (lf 129757942218856) (lf 96718788228421268288241696)))) (node (node (node (lf 1335429) (lf 14295916691) (lf 774702706307989528) (lf 882793495277371424)) (node (lf 33537051025421) (lf 9003056068993060733092) (lf 1144050653250650224) (lf 33537051025421)) (node (lf 15503581351) (lf 17114833147) (lf 990866690986786824) (lf 15503581351)) (node (lf 1515671) (lf 3391803) (lf 10335338522) (lf 1515671))) (node (node (lf 1006706695) (lf 8120967255) (lf 7084387479601361141788) (lf 1062977062656868422)) (node (lf 1302559) (lf 1941613) (lf 12616958003) (lf 1302559)) (node (lf 11678351522) (lf 139104127525053) (lf 127552744914956) (lf 11678351522)) (node (lf 35738222026797) (lf 3195211) (lf 11006427172) (lf 35738222026797))) (node (node (lf 1206980094170578948) (lf 16913244316) (lf 11275206696) (lf 1206980094170578948)) (node (lf 35736342749209) (lf 13503584177088541540398) (lf 129749620604979) (lf 35736342749209)) (node (lf 12684992653) (lf 3227907) (lf 15570108430) (lf 12684992653)) (node (lf 139100905971885) (lf 3457383) (lf 127556503011396) (lf 139100905971885))) (node (node (lf 3825475609) (lf 15504023779) (lf 12885688384) (lf 3825475609)) (node (lf 88253503491431971867082756) (lf 16712114405) (lf 127552476479496) (lf 88253503491431971867082756)) (node (lf 1369155863667130412) (lf 3293455) (lf 90166262005774) (lf 1369155863667130412)) (node (lf 565315) (lf 3187075) (lf 7231862351899992031258) (lf 565315)))) (node (node (node (lf 872488965) (lf 6241820741) (lf 10201464856) (lf 1153009474127577120)) (node (lf 51129505521677) (lf 1108013067185963174) (lf 738665113665699848) (lf 51129505521677)) (node (lf 3825541157) (lf 68727732019293) (lf 990866691121184776) (lf 3825541157)) (node (lf 8120639541) (lf 3375425) (lf 129752707727386) (lf 8120639541))) (node (node (lf 4764852231) (lf 1549291054145634328) (lf 9150620974244193681436) (lf 4764852231)) (node (lf 34636831121423) (lf 13429788193594314358828) (lf 14764703795) (lf 34636831121423)) (node (lf 4094009381) (lf 140754603163894) (lf 6936696424625011425292) (lf 4094009381)) (node (lf 33539064438813) (lf 3424599) (lf 129753378816036) (lf 33539064438813))) (node (node (lf 94568470126724) (lf 12913153249393756520478) (lf 7084360466799689891884) (lf 94568470126724)) (node (lf 53328528777241) (lf 7584211049) (lf 9126920200) (lf 53328528777241)) (node (lf 130304812884133) (lf 3227913) (lf 846761396367736846) (lf 130304812884133)) (node (lf 12819325103) (lf 3309933) (lf 15570108486) (lf 12819325103))) (node (node (lf 101165808427144) (lf 64328745918533) (lf 14362083414) (lf 101165808427144)) (node (lf 125906229436549) (lf 974951) (lf 6051225685288554807304) (lf 125906229436549)) (node (lf 417827) (lf 3178785) (lf 1044938474622779406) (lf 417827)) (node (lf 1613893) (lf 3408255) (lf 7231862355198526914592) (lf 1613893)))) (node (node (node (lf 4630618117) (lf 134155184283858) (lf 8486258964412544385052) (lf 882795693226885156)) (node (lf 103914386186381) (lf 66528037642343) (lf 135802302988302) (lf 103914386186381)) (node (lf 7046766601) (lf 70926889361469) (lf 9395355660) (lf 7046766601)) (node (lf 1531963) (lf 3260741) (lf 10737991712) (lf 1531963))) (node (node (lf 1188963496369373188) (lf 1810525) (lf 774706004842872862) (lf 1188963496369373188)) (node (lf 855771900802187414) (lf 16913375404) (lf 17180917811) (lf 855771900802187414)) (node (lf 7315365933) (lf 70927023808625) (lf 10334978062) (lf 7315365933)) (node (lf 33538661785629) (lf 3342685) (lf 12617236540) (lf 33538661785629))) (node (node (lf 1155209) (lf 8657838175) (lf 9371810775139363586092) (lf 1155209)) (node (lf 10625756967207516225564) (lf 811091) (lf 84671522357256) (lf 10625756967207516225564)) (node (lf 7449600047) (lf 3244301) (lf 882793492458504206) (lf 7449600047)) (node (lf 8657575999) (lf 3285391) (lf 129757136912476) (lf 8657575999))) (node (node (lf 86871888846994) (lf 125909316706469) (lf 917600) (lf 86871888846994)) (node (lf 8412526040113556504708) (lf 2023655) (lf 738665110377365512) (lf 8412526040113556504708)) (node (lf 1466515) (lf 3309861) (lf 127550328717326) (lf 1466515)) (node (lf 15302557893) (lf 702645111196188696) (lf 7231970441589584003104) (lf 15302557893))))))
set_option maxRecDepth 524288 in
private def p11123 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xfcc10441218162037c1bb863300b9039609080e501f111560ab842688a30a2413e82ea889b040c13582928853068c09843ab829a19a2156c2a9055a09ea189c3c5006e0c4c1d5442781ce068c099442580e6105a1cfc14100a10936043824c848707e41cf8242848f091c20cc675077d105635c8052837f022402741bd828601520ddc0a700ad06de0168204836b06f40df81b708d906b60dd81b1084a06b421441b1837606c40da845688271214228829f089906ee21384550376116211ac01f00a108ce00f869c845f08d41188415045e1062118c2330462120211ac477082608d423e4435854610d2242c2a50542121235ec01f0cae07e235dc057001e04ca350c6a106c11ae632482448d6f007c1f846b5842e1ace0fc839f04891ac601783c902ca197a02cc36306de014400080588107020c0088132840f00c4103404f803e013a357c195052d074e0e9817c83bb077419c43f1812e013a1a9c3f106a5082e1f7823b04151ab6065816e8d5705b402e86a98c660e02146c01b05191a9e188817c8c87006408040f18c8603c2022c01b042e01141cf81f88ca7194c0fd46a5804209e40fe438d874e0e32350c64700890c4e1b886a08613058402e41d986260764184420b8c8e082a351c25d0d4219de1b883be808b085c022463984f208b21f6c22304ad08b6154863881bb08b406e425d84ba19da080c10100620fb203cc23d01620dd403c46a18172016234fc0590c6a013a1e5c06d07951a76348804e8d3704bc099810703ae058a34cc1590052015a34bc15300ad01061b380408d2b04e4028448f85020bf219dc48f06751a4e148847884eb007c09c82748d23162c0fd448f86d20d7402843038606123a13ac65704e91a3e075828e8d1b03e407e828902f51a2e19482be8d130c54121468787d61a161b3803c8d0718dc02d46818c6e0cea337c13902321984337865e8cff04d4028463d827218f433786608cfb04d415e467b829a0af233cc3290575193e0178040879f00b4145820487670764189833885c70b5c327427b84f60ecc1714187879e061a03ec23d00f919de11d824487df08ec1f7467586ca013a32ac1f90ca70e941cc427584ea07ea31bc15d07bd0fd60eb817c87e70e941a943f18c6601621bac37506da01621bec37d01e10fbe12c824487db088c1a983a5040d0fae017863e876b08ec1da43e9803e0a3610b81f880f708f403d427f84fe0a34175400986e608f403c8009069d0826148820887cb007c0fc43db828219821e5c02f007d0f26017805a878b00dc1dcc223040d0ec6154816105990e56017835b0c66016a192c3cb07620c9217cc0470ca90a4e17b829283f307bc0fc41fd83de07f20fdc1ef03f506860ba81a0844b0be4112433585ea0cd203ec04b00f901ee025807a841307c41044079809601e202ec04900b901660248058840f07c4103404f808e013a029c04700a501560238054869b0fb41a64371872a0dc21c5c3f107150df61f8837c87670f941e443b187ea0fca1c7c3f5071d0e4e1e2839280170fac00543af87d60ee21d3c3eb074d0d3e1f7834e867b0fbc19e43ad87de0f6a171c3e905c5082e1d9820a871b0ec4105438b875e082a1a7c3ad0415061e1c68186869b0e2c0c3400b869e002a19ec34d00150cee024863685fb009c10142e785fa0b9a177c2fb05dd0bfe17f865286730bf419e430985fa0ce2182c2fb06110c0617d8304830b0bf419d417b82f6061214cc2ff05310a5617f8294852f0bfc14b42278602089a114c30104510f7e0a681ec849b084c12643c387be0f0a247c333091d0f861e283e08ce70c440994359872a0d620f4c0310cbd0386036826501c10406018866a81f7040400780fa833b06740f44671823e010a337c35506bb0fc41ae464b83ca171a1dec02d04050e7e1de83df073d0c8e19182b28357192c0b7417d82fa06aa06dc37b01b519b60f0816e8cd701b401f466981ce04ca1e6c3ed07990e261ca8388808b09941224043808a00040214655842e19521dbc3ed076d0de61cd83788ccf00a4333439187e20e42331c02901ce198a1b2c39506c9199e0a5805686f70f7c1bd4665879a0fb41fc4663829603e2330c01700a1197e00b80408103068c040437587be0dd232ec11b0ca1196e0a480e701f918c632d8050828f0c8c0a3809b056618c4029465b8c620aca077c11901dd193e00b811f0c9d0e1e1e2838687af0f141eb436786ce0fbc1a943b5876a082a1abc3eb06ad19661b483d387e20f4a32bc58b00a10e6e1f8839a8cab07bc00f804f03f2162e1b28395074502fe0ca80be866f0e9c1f5836a866302442c6430785f60c1a0c9c2fd061e0cda061c2f106610306060819301850f9e2c580910b790f3e1f283ce86a30d441f382e2860f0bb418343d5812e16221cec09101121682173c30f067107b6073812e80ef085c2a5407380ee063c03941eb83da062c0f5422187aa08761f5839c825708741738220824f049c0c6812a8ca7043c137829685df0bbc1824651803a04e4327c0510c9b05b4325c35d07e20e0a324c3610c8f0f7c1de464582a60af2321c3a106ff0f141bf4641806e18fe0b0805a80a3011c028463d8042046431dc0310081016e024805a874b0fbc1d2463985a60ac231bc03700b518d61ad863387de0d9a1b9c3ef06e518c61eb83c506c5) (ReplayFast.packedGroup 6 0x9342f580f703a600fc168857e807f00541dd8031046200fa07bc0f70322119419f846283a7135409e8506835b1abc114419186860d1423540f788ce11a41a0846081570ca414182ec811f03dc07a827d05160a0c15c8271061e00a4006829f0326077419c83b306560ca41a48085032202ac04781ad03a6189c29d832906560c3c014800d03ba0ecc042808f04650a7e1a3830703160b9a0c8c191052d00061698141053e058400082ac84bb0974291406780ce109c1ca853880cf097429b40398072019a1cac0990a490d9e1b3864e86e702e43554201804e0802121c21704850d4e00f839e83fb084c0fe434f8c660aa41a780070c7d0c4622b847886030cac1b942ff8cfe0afa0cec12503390a7608c8019008109fe0a0822d07a20f6431983650c7e00041cf413b82760464188412981e20afa082c10706a604a207fc287005a196c07f81b705fa083c0828128828700b413f814282eb05040ba85a6834b06942094175826a19f409e8139053a0c040f68283051617fc0ba86090b12182c303855f0182183c17f80bb05ae0a4422443018bee156c14085b50bfa08242fc429d826a19f409e830105060a740ba86030c0215741048604853b166c1388233078e0a7216dc3ab07be1a6414181d705b60b021bbc16106660b3a1a9c18b02c50106017804086230b4c23b423d803e024411e86b2860304e42cc42db83961a9a124c193057d056634c828b079e09240ac425f84be0dda0fec27103f90a961ca86608543005c16d429f82c20efa01bc03706a507f600f865703f9024e14e852b0a460234290408f811e024c29241d383a60a8420f829f08410a86152843483a7108c21c82a1086d024e0478521012614aa084c31103a50416084810485df006c348866085db0c0417782ed0575113605c8308820b04140094355820e058a092c1910316049201fc03f049a0d52218c119023e16d21f3c01f07cd10be1b4835d014510561328414876307c41d8442d80561afa1cec3eb073a0da2174c2d702c21972172c2e905ca087a215c3670ce1036e06d836c882705243344411813606f2198c3310b950fc6114822e87d3075c09943bf88da016a0c1c18306d508761af821d07d1070e0e180970d460efc000836507e10ff60f0863a86a718cc31f432386b618cc1f541b985520b4c19141b385a60cf20aac09f02a906c609e81390c3506be14582fc835b06b40d881b3085606bc21641b3837206cc2174075832a063403a404b805e1a0a010c1190041000e01780b10096000c1a940d185020aea064c3fd01a2032421843fd882203341fe43c38d520cf20adc15b00ad0eee329820687530a040ff437784461b04199825587520f0c12a411d803204741bb438d83e208ec1c686c0837b00740de400980120eea1f3c01d0b59023e1f3808f01361642151c413090e120c151844e884f025c2de40f18ce603c21d0c22304be0ccc24542f9812e0be21c9c09509c9060e1ab818283f30c540fc42b5863a0ad2164c2c9051907260e4813286a700bc1a942d186aa0da435842b585a20e4a120c04707420e641d183d7069e0d9415a824100a90fd61b583a707890f5610b86bc85930f541cc424d86ba0e6c12641f9803e092c1278213010e07e2115c2f505ee0b2206ec22b01b90b6e08f837680fb0b6c03e42ad8c9a0e7a155c2ab05590f561d286c087630aa41a741d585520e2a022c23d008906160ea8184873b0e6c146439385520aca0c0c48509c903fe0738149030203fa033c06700250cf609f866c864704fc1914245847a0912175c0a10ccd09160468244825b039c0d181490259053e0a781a3013e1aea161c27902760ac206fc09501bd0a761ce83d50b2109762d0809b0b3507e602a858b03f1070e04b825c8017002c24e41b5865e0b0a078c13307ea04ba03cc13307561a3a010c02101e1012e04680788013012c00441b1836a06c20c1c01b0cd505e616983b0828f011c0a340ef803203ba072c02501c905de14e844c82eb05242134173805608020a1c2eb030603fa07dc17b01f501f60f2816e801712d400f81ef009205e40bb803700160dac0a1807d0d0212aa0a1c4bd0282007c0f7804902f205dc028835b067a00dc25a40f385a60b2a03ec01f00fa12f413c81450cea1b1a03ec4a5095e050c03e84b7003e05d40bb81730d2a0d8c1bf839301e609c415d83150652070c0f184be894b01f425b8455865e0dce0a882be80fb0fa41cc837300fa12941d18365003e0be404d84af073e1a5425e84550955095e11d82568d43025c35086b68d8f0514363407d812205e40ba807c8d8f05dc0b9801d01e509361f2824d009d1b16015805681df05dc0b980ee8c7304ec31c4209806e0824320465182c21942361c21707dd0ef61cc83a30c660d64358415982b20b02143c28707791b0601883b88d7f0a0410146b980620d6c1d283b881e303c40fd420d841a089a34ec23b069d19d61bf836300a10cd61858334869b00cc01a834c878f0cbc15f410f821e058a104c33704110dc61b883c68c770174354816e87db08ec1f6419982da06640b741bb829e06ea242c0a702a9120605080568147007434a404180820faa040c0a3010111f608c813902e111de1f5816108db1aa40b641558052055222cc1e101c105560aa805686a70d4c01f445784de0a521bbc0310c76)) (q (ReplayFast.packedGroup 6 0x1b042d7411b89c6124c248801d00a213c414083a90576086c194819309da089c27483a109e9034e002818b00c6034c25484a702ea01442d3848f0b3a06442cf40cd8b6e12b42558050817b05d40c88613017a185a053c4c7098a01443104005800a029c2da829d09dd029e002818b00820ba42714041802e10c4020408b8a06125c24a8050800b022c00280630b4a062c10482750c0d001604580630b4a062c00e82fd04e2058416b811b02ea0012045c0630b3101be0c5827b0296017c05a806f011609ac045814f09ce13940f08137014e02e427640a782c2094c31d84f105b204ea037c05f00de022c13580a709be139c058825303aa13c2045c4e3030616b2037c06f04d6022a00cc019005e0464343408b89ca137c0b0813703c2022c066812104d204ee0a9868b09e901be037813b0306186c0c180db0bdd04ee27d80db09ed02d605a8173042600ac1018271085a0a6c0dd816f0276170a0b7c05b0bc613c432185d8816b00ac05a842d090206ec2d58161026a07842db85b305a608ba05ac1730056080c216829b005606ec05a85c30b5604ee09d84e4816b084c13880b5026e033402d8596819b07840b080b101b618ec03682d309e102d603780db0be605c42f8406f80da138a02dc1e102c20aa4169813f02e205bc31d838307020e1405c80b1016e02d41e983910c660eb41d782b700b605e411582cb063a0c6419a803507ee0fe41c783cd076e068414982df05c208941a6806f047208dc0cb80cd0381052e14581b30a9e06cc242805f02961a64050824c82970b5c24280c7052a052c2a8813f0a89052e0a58073081d06ce0ac805f03660a640c184ee85331214286862700da036c17585f481b70784058808b01b506ce02f81590366060c14bc20909d106ce12e84e681b7036c184415980be0a5c0b0829907d60dbc1c3829f090a18a40ac81b30c5d0a7e24281590bce05c42e04299890a141c289815902e2147214bc05f05ae0584242820904ba0564175851509f2141409f80b107f90a2e145854f00be049c2a182d70236031c039840b052b01b426b428b80be0a2c2da826b09dd0a2e1458209053a13a2145c2090b5d060e0178182850b123c032427d84e2080a0c1c18307d509ee28f8529038e14b20e4c0c7039109b629482090a5d09ae01783eb00da006408c868484bb0fac036842a84af0a742754247853a142a0c5c18b048d06261698188848f15040e8c59f038e168a0c5c06100c6147c0c584d0838f0fd4320418b8a52062c19b83ea837f0b5418141b584020bf410683108357071c12e80f882f717040a7859482d318cc0e840e1826a05a4362808701c103ee0a681b505820cb407d416b83561a320b3c21d0cc104560f08114820b06fc058824681fb059c0b58367079103a607482ab07160b34165830d04d609ea074c2f505ee0b3a016c02d07be0a2c0a680e7020a03f204cc09909c902160a8817b034604cc00880e902c6076c04242538c72196418441b985a606e40b083d907120cf20b8c2d302e100ce019857c848309043524251827a05042e140338c560e7c1ad863306c60f841c384c9006618aa028c14104220142123c635061108461b1821106b500ce26580330c5900161df816d000a0df41c1420588ae0a54172820484230e1c1f0863300650626154818883bf085c32a83c483a3092c0bc8253061106ae0c681628333118421f825108d1061e11d8210822f0dc412b410384c211fa019c14105a60aa40b0827f000218fc0bc864106120664165810302ee00cc0e88186822b04f40d540bd82c20b64199800b0cba04e40518651031e0d8c1ad8117022a0e1c1f0863302de091c166830903be0bdc1368293017a061a0d5c1ab04690616246818508e108ce18f8232813b02740414267829a0afa12ec12506a9087609c821c849b05340e94109838a0422125c049069d091e16c83768467026c123409981321382118c35f06ae193a06fc1e101bd08be05c863a8453046c1b9421d827a16aa0dec09b037a19241f741d582a61a5c00781d483fb0aec0fe824a81770874051407b817601ea110c1e504ce11c2108c0970829033e16e80ce840f139404d84ea83c7024426f41dd812a1702085c10b0531062e26886c10a5905ee0a884288247138c24785b680cf0fcc103402381ce052c011812301fa198c142817b00ce062c0b1812e83ab0f1c09441d381ce04a20e7c09908b1055626f815509c906d60a881b4839307ac088846e835b137c0a784e482e319040b083c28223078432540d3803a166205fc1db017e058a03dc37500f5033e0f18170819702ec048869e8193032406980cf01960ffa085c10b0222004a0adc12f03da1a3a04fc09f02b506460b0818f803e0cea0c4c6a504420b0a092c1d70755041e083812502c505fe0a582da81ef07c40ea40f58662149a072c1cf039102ae08f80408107068c0a88082811f0a0c297406982fe01a42284067831a05ec072403f84ba019c04a80990a5500360128029002a0a2c1418271001a13bc29785cf0a9e07ec1de82ee801b00fc145828305e204ac04782fb060a0bb40c78189064e114400682290421023e07a828308ae0a8a01fc0f5015600fc151827d050606b407a80ab007e0a8c012827d05060a5c03a822e807f02ac194832f011e0a2c14182b904e2173c01280290a5e) (ReplayFast.packedGroup 6 0x99410b81f7047e04ac00280190152024c21940198002001400a8265042e07dc11f812b010a02b401f8432801302e4361867700b90006000805f00110006000800309e10026000801500060014004827b020a13c42cb801d0b6e009407380390032020409681db018900661288018803b04e400cc1910bb1002600085df00020074298400180020134004814b00de12140118015000200240a5829b0032000c026818100dd006616982a902c2078409f8171067a18ec1c18381017202dc1e98633075a0acc15a822d0c7e029c0bc8273006a0cd433282928013000402f8009000613aa004c001002a0aa40018265042e06e4004818900be05542714001802a0b4c1548161005608fc13d801f06a609fc0a08001022a18c40c8801906c609dc0538179070e05dc185807d064900ae00a802b04f6007c0a08191006500ae00a81f702560b4c13282170911007617c8015802a0074001805f09cd005600e85cd003a00ac13d801504c202e4226836d06f6037c22a85ba805700ac00e85ca8057007429380370b99005600e827b09621744259827f042201440a0800104e200541f380530226025432d85ba803b0074020805f003a00ac35f80428083007402f80410087000c14b84ee808300740018287016a13ac00e81730056080c10982710536099400184f10552016c00481ac803b010c002828504da00140218285008206bc02482090c8216d41b4801d02720d7402a81dd011202142ca404982c216bc2eb85d502720b5c114404380820bf4138800304f609fc2ec864106d20d7404582870146048a01bc09704ca02e422681c3006e0db41bd80dc806f02e408b844c80330f741f183e106ba0e2402c86ad00a5002e05882450cee0c22001c003000a0584005818a8007060c01b818b00da010c02483eb06d60db41ab837b0796005402580190d32000c2e58485014216ec06d858c800701b400181cf0b76027c2c6401980da006402185ac8097010c036803b000a01cc2e882d3082d012602180370a4d010e0368043009210b412e80190b6a012c0ac85dc8093010c01b825d07d60dac1ab83cb002a1afc29740438092010c143815904ba1774025c3eb00da0db41bd825d0006073c0bd4043809200ac036803700de0fac00c836906d60db41e9835706f6080c02182710b6e16c4070822c809300ec020c00500c900de01d8005009a0192005c1750549002604680b100120912002c0c70082002c002804d006e034c024828d073218cc025404981a6001400f800b00ea08fc10b80410092018c103808503c501d603184ec809310641f74005801602740638041009201840028075005e08fc1d5819f011e068c1ce80f500f614d2047c049008205340308075017a0054055808f057902760638061000a01d401d800b019614f203ac0610092134406880408093031c030809c8017010415780c70316013401b80ed01a6002c024807500c6145c0e3850e80eb031c0c5804d006e010405d8063018e062c026803700ea0102068c02501a202f2069c063018e062c06980c7009a00dc02080050c6e139c1e4836b074e1b042e44075829a0eac1ef80e70d36075c0b18195031a01d407d8289060a0fc2069c0c70316013400285cc81a3055c01280e70d3603e40728266819b009405ec14d07560f7c073869b03ae05aa020c0610082031c01b80ed017a018c0c580cd038e007c08d84cd0091033628d84cf009102f603180bc81970e7426940bd8082031c0c5801f017a0e7c1b1835b07c205a205ec0c7031605840a082a509d90106030804081770a0c33d4049803e07bc0b0804907d602ac15280fd06d20dbc1cd83e103f603a41f240a7855203ca020c0c704f6001403184e707d6005c1b4835d073e1742002c00504f60a1c0208063050e029c05d80170bce12ec25c80508177029c27481c70a31029e10484e9002e02aa045c2090bcd01060d7802c800b001401b809d0116029c05d804101960074066821703be06f43008301017903360908606819718240ba81910c25010604e8005006e022c05d801d014e034c02085a68177029c2fd85f7003e077c2fc40a78c32071c308408b813a029c01b80050b32168405d82810752123c109808b057a06f40a8859a8177001401b809d0b42166405d85a30b4e012415484e1071a167a05dc2fd0176048430a40bb84e209fa053c037013a166417485a4813b00dc2914041842e033201bc005006e09ec020809d00c602ec04e839d0a02071c27f409d82c2018c04e813901460a941ad86330c82142204ec4fd0c3e00bc00b82a50196029c0d8809d0bdd0106068813900820a740c880630a1d0106031804081a318940e38622819b07bc00e82a9028a09e41204041848e187201bc00504f600dc0b08063008204e404580cd0476096405182a506b60d84125864709e20ea4109868901a103360318256811704e40b080a3054a0d6c31986410a2101060b080410502138c33e82a48083022c00b80cc806f09ec0b08063008204e405182e9054a0d6c01b851282770b5c229408b8116140c00a827d04fd010602084e281d3085410c80e8824310bc320411b8a2a126c24c805081a7130c26080510c1900160c580d3000a046c14e83e7019a0c8c22a81668237138c27381610272063c274400581a600140c5811b053a0fac1b583a70b66))) (q (q (ReplayFast.packedGroup 6 0x222004c0330136029a003c2a90025001601c800d0112005405a82a900aa0f6c0238365000a023411f800d01120b4c00a80b502820aa402a83db06c60f5c1588271008e0d6c34e81f3000e07d41f0822b06be0d5c11d83b106fe0e1c00b863106360c5c1908147003600ac0db809f013a021407f81a50011006e14381ff0426061c04a801701de11f408c8351007a05b41cb819b02be079a006c0550112005405a803b0072006c006808b060205441768249054206fc02c400d803600e402a8015016a003400e8051002e020404d800e803b005405a801b001a020401d803900aa017401685b50d721042006c0550112003400d8039024e047c12c813a801b008401d8055002a02d4044801d016e003200ec14d03da057400e4021815a015400a80b500720224010823b04be0212010c25b0476005c119401d827a0b8a00dc03b0072005405a8055008e022400d83a901420834018823b04b2088c1c6847b058a00d200dc055002a02d401d80390476005c12c801b051a090c1d1831506ca0bfa00dc03900aa005405a803b00d200c405d866f0592026200ac0010029003e11d800e8033020c05540158112013401d4013828207e4318401180ce07a2007c2590d69000e0f8820a800302240a98013012e02f4001800f00c2054c02f800103ee10c409382bd057e0bc400e807902b6069c1d98163032a0634038806d081a1024163840a801f025c05e8003029e000400d81530176003c04a8119089604dc062400f82a60afc05d82bd0006053c030805f020e1a6c0ce82a70262003c0d483b309020d2c0614003800601840a982bf00220c0405480ad05b2079422e81cd02121aea008c1530c8a09c40008003012e04a4071802102a600040e9801100c2025c022804e8023000c030809702a6017c00c81d3002201ec051804903c20464058807b00d60304059843b033a10f2008c1530006018434580c103d6092415f80f10022003c075810b002a0444020845d058e116a00ac06f011e0b640cc400380c2054c00a80190006074c011868b03d6044415f81d30d1600fc16c8315005e04dc0144023814604dc024400382a601840098002803311540194015802a0184180815300be0afc021812f02660fa405f81cb03b207140878163032a063403880a90192006401280d70045010e0a982bf0602003c02b81cd015202b416c8220807f171c09b804a802b01840a9812901ce000c04b8001002a054c094800f00ae021c04b8043000100a601f85be800701f409b804e8003017c0008075085a014c03082d70172024a000c0030052018416b805f012a04740004029811a10b404540138052004a000c0730002016a001c6990052054c001409780be0152022c015012d010e02280a4805f012c0218263066600ba026c05f00aa01340c5806d05a6031c02f8424818b021408085be817b018405440b980e6000620b8001052901de0008076816f000424f40b58002147a058c0010ab102b600085548157000429f40a980021502053c0010a8902960008556814700042ba40a18002152204fc0010941027600084a2813300042b54097800215a204ac0010a85024e00084d8811f00042b3408d8002151a045c0010a9d02260008552810b00042b94081800215da03ec0010ab901ee000856280eb000426d406f80021592035c0010b0501a6000857880bb00042bf405b8002158202cc0010b01015600084d680a7000426e4051800215ea027c0010ab5012e0008570809300042b64043800215ba020c24908bd00de01c823f006e040a01fc1e50666098c0c240398002153201bc03300be018c16b82d305b209ec01b803b0002153c2478546806f00e401b803b8002154201bc329006d00e600085870ace161401b8261065e072201bc2bf026a07f201ac22304aa0ee2019c0010a9500be23a819308e500962038405058e100a011c445088e0b1c221401380061a62006c3df075605341338125057a0cac193817d001a01a41ef80e7024a004c0868162802b073c1bc828c8013039c0a482e5028500160f783b4800300540048001006e00bc00282870045001600a8037005e00ec0048005000200b40114009806a00dc00a801700120a341d183590c9e0e6431983d502ca0f22004c037002a002401780010045002600a8037000a002400085e10016171409e863705490056004800100c214ca005c32f014a093a002c033000217b40028015050e002c0008037005e008e33785b8802b009400580150002008c2f44037804a0052002c033001600d401c8037000900e600085ec806f00041a9835b074a0f142ed40358002174a019c061001100ae218865e804b018c004c001001216a2011c01707b6047c118401d85e209bc147401981920fec00c841a80130004004401980d60364200844101aa107200ac00109e5002e00085328013176c18985e4800b1794000c00500020742001c3ab07be039c0d580bc8003005400480030032002c00a804d0002052c0bf806e80170054026800b0012000c00cc05f09d5005600a827b020a00642c981c70b1d006613d80150002000c042801906d20d7402782350726033410e4019889a19042ea400b84f6000403780a10d31002600a800304ca085c00580190012017c26f4009800200640b0801500060014042805f013200242764019802a) (ReplayFast.packedGroup 3 0x80410680270002000c04480a10076088c24782050d26022a001c08904b208ec002820100020bf4179821f041e013405a80470006021c04880a1015603dc03f83c1015e0fb2001c04d016a011c15480050402084c00180a08003000400680a880030284044800705220a6c0638001031600e411182a1036a0152003c0390112031c0c580010446018c02a801101160464143809480030234000800b0076022400f82d3000d002e05a800d0179000600680a900c6000405a80550016022c050863d01760252005c001016a015400680a9023e002c053813d0cc20bbc1b18271070e033c33c80ac801b031c00a8065006e)) (q (ReplayFast.packedGroup 1 0xa341d18365003e000403b803904b2003c1ed823d010e002400c803a800f000c002803904761a8403180a8800b00040194003800200cc01c808d000a) (ReplayFast.packedGroup 0 0x400a80b48003000c0038055000a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11123 : (runProg 5 (evenMask 217) (s11123,get4 s11123 0) p11123).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  intro h8 h10 h24 h36 h38 h44 h72 h74 h85 h102 h103 h104 h108 h117 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u99 := (R u104 (R u103 (R u101 Z1985 101) 103) 104)
  have u111 := (R u104 (R u103 (R u101 Z1986 101) 103) 104)
  have u119 := (R u104 (R u103 (R u101 Z1987 101) 103) 104)
  have u71 := (R u104 (R u103 (R u101 Z1988 101) 103) 104)
  have u100 := (R u104 (R u103 (R u72 Z2044 72) 103) 104)
  have u112 := (R u104 (R u103 (R u72 Z2046 72) 103) 104)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s11123 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z1760 u97 97) u100 100) u102 102),(R Z4930 u112 112),(R Z7435 u99 99)⟩,⟨(R (R Z668 u69 69) u109 109),Z2579,(R (R (R Z5771 u36 36) u100 100) u112 112),(R (R Z668 u69 69) u109 109)⟩,⟨Z935,(R u121 (R u91 Z3041 91) 121),(R Z6801 u111 111),Z935⟩,⟨Z1344,Z3545,(R (R Z7144 u71 71) u99 99),Z1344⟩⟩,⟨⟨(R u1 Z45 1),(R (R Z2169 u74 74) u108 108),(R Z5084 u120 120),Z7528⟩,⟨Z706,Z2654,(R (R Z6134 u71 71) u99 99),Z706⟩,⟨Z1018,Z3175,(R (R Z6901 u10 10) u74 74),Z1018⟩,⟨(R Z1473 u21 21),Z3639,(R (R Z7196 u10 10) u74 74),(R Z1473 u21 21)⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),Z2339,(R Z5261 u112 112),(R (R Z164 u8 8) u36 36)⟩,⟨(R (R Z772 u71 71) u111 111),(R (R Z2804 u102 102) u117 117),Z6309,(R (R Z772 u71 71) u111 111)⟩,⟨(R u24 Z1111 24),Z3270,(R (R (R Z7038 u10 10) u71 71) u74 74),(R u24 Z1111 24)⟩,⟨Z1521,Z3752,(R (R Z7244 u10 10) u74 74),Z1521⟩⟩,⟨⟨(R u104 (R u72 Z394 72) 104),(R u44 Z2442 44),(R (R Z5490 u112 112) u120 120),(R u104 (R u72 Z394 72) 104)⟩,⟨(R Z803 u8 8),(R u57 Z2927 57),(R (R Z6749 u10 10) u74 74),(R Z803 u8 8)⟩,⟨(R u24 Z1158 24),Z3376,(R (R Z7073 u71 71) u99 99),(R u24 Z1158 24)⟩,⟨(R u24 Z1620 24),Z3824,(R (R (R Z7281 u10 10) u74 74) u119 119),(R u24 Z1620 24)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R (R Z1788 u36 36) u39 39),Z4947,(R Z7448 u111 111)⟩,⟨Z673,Z2585,(R (R Z5798 u112 112) u120 120),Z673⟩,⟨(R u91 Z970 91),(R Z3102 u108 108),(R Z6839 u99 99),(R u91 Z970 91)⟩,⟨(R u91 Z1378 91),Z3551,(R (R Z7173 u10 10) u74 74),(R u91 Z1378 91)⟩⟩,⟨⟨(R u65 Z67 65),(R (R (R Z2221 u99 99) u108 108) u111 111),Z5091,(R Z7701 u99 99)⟩,⟨(R Z719 u74 74),(R u37 Z2703 37),(R (R Z6175 u10 10) u74 74),(R Z719 u74 74)⟩,⟨(R Z1040 u88 88),Z3198,(R (R (R Z6908 u10 10) u74 74) u99 99),(R Z1040 u88 88)⟩,⟨(R u85 Z1493 85),Z3647,(R (R (R Z7200 u10 10) u74 74) u119 119),(R u85 Z1493 85)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z2374,(R Z5303 u120 120),(R u37 (R u1 Z207 1) 37)⟩,⟨Z778,(R Z2827 u39 39),(R Z6577 u99 99),Z778⟩,⟨(R u85 Z1126 85),Z3294,(R (R (R (R Z7044 u10 10) u71 71) u74 74) u99 99),(R u85 Z1126 85)⟩,⟨Z1533,Z3780,(R (R (R Z7248 u10 10) u74 74) u99 99),Z1533⟩⟩,⟨⟨(R u65 Z450 65),(R u44 Z2454 44),(R Z5505 u120 120),(R u65 Z450 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u121 Z2942 121),(R (R (R Z6755 u10 10) u74 74) u99 99),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u24 Z1212 24),Z3384,(R Z7084 u71 71),(R u24 Z1212 24)⟩,⟨(R Z1653 u88 88),Z3839,(R (R (R Z7288 u10 10) u74 74) u119 119),(R Z1653 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z2112 u97 97) u109 109),(R Z5005 u112 112),(R Z7455 u99 99)⟩,⟨Z680,Z2600,(R (R Z5961 u10 10) u74 74),Z680⟩,⟨(R u91 Z982 91),(R u121 Z3138 121),(R (R Z6851 u99 99) u111 111),(R u91 Z982 91)⟩,⟨(R u91 Z1387 91),Z3599,(R (R Z7182 u10 10) u74 74),(R u91 Z1387 91)⟩⟩,⟨⟨(R u1 Z92 1),(R u44 Z2230 44),(R Z5141 u112 112),(R u1 Z92 1)⟩,⟨Z726,(R Z2776 u38 38),(R (R Z6193 u10 10) u74 74),Z726⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z3207,(R (R Z6914 u10 10) u74 74),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨Z1503,Z3665,(R (R Z7209 u10 10) u74 74),Z1503⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z2392,(R (R Z5379 u36 36) u100 100),(R (R Z270 u8 8) u38 38)⟩,⟨Z784,Z2861,(R (R Z6714 u10 10) u74 74),Z784⟩,⟨(R u85 Z1130 85),Z3341,(R (R (R Z7050 u10 10) u71 71) u74 74),(R u85 Z1130 85)⟩,⟨(R u27 Z1572 27),Z3810,(R (R Z7254 u10 10) u74 74),(R u27 Z1572 27)⟩⟩,⟨⟨(R Z612 u74 74),Z2541,(R (R Z5734 u112 112) u120 120),(R Z612 u74 74)⟩,⟨Z906,(R u121 Z2977 121),(R (R Z6761 u10 10) u74 74),Z906⟩,⟨(R u24 (R Z1227 u8 8) 24),Z3390,(R Z7094 u71 71),(R u24 (R Z1227 u8 8) 24)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3868,(R Z7311 u99 99),(R u37 (R u1 Z1672 1) 37)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u44 Z2131 44),(R (R Z5018 u36 36) u100 100),(R Z7474 u111 111)⟩,⟨Z687,(R (R Z2646 u99 99) u119 119),(R Z5993 u99 99),Z687⟩,⟨(R u24 Z1001 24),Z3167,(R Z6874 u111 111),(R u24 Z1001 24)⟩,⟨(R u27 Z1399 27),Z3632,(R (R Z7188 u10 10) u74 74),(R u27 Z1399 27)⟩⟩,⟨⟨(R u65 Z116 65),(R u44 (R Z2247 u36 36) 44),(R Z5187 u120 120),(R u65 Z116 65)⟩,⟨Z733,Z2797,(R (R Z6217 u10 10) u74 74),Z733⟩,⟨(R u24 Z1107 24),(R Z3259 u119 119),Z6986,(R u24 Z1107 24)⟩,⟨Z1511,Z3727,(R (R (R Z7213 u10 10) u74 74) u119 119),Z1511⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R u44 Z2436 44),Z5443,(R (R Z322 u8 8) u39 39)⟩,⟨Z796,(R u24 Z2868 24),(R Z6733 u71 71),Z796⟩,⟨Z1140,Z3359,(R Z7062 u71 71),Z1140⟩,⟨(R u91 Z1592 91),Z3817,(R (R (R Z7262 u10 10) u74 74) u99 99),(R u91 Z1592 91)⟩⟩,⟨⟨Z640,Z2560,(R (R Z5763 u36 36) u100 100),Z640⟩,⟨Z930,(R u57 (R u27 Z3015 27) 57),(R Z6770 u99 99),Z930⟩,⟨(R u57 (R u27 Z1270 27) 57),Z3470,(R (R Z7128 u71 71) u99 99),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R Z1734 u36 36) u38 38),Z3883,(R Z7402 u99 99),(R (R Z1734 u36 36) u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z1761 u97 97) u100 100) u102 102),Z4932,Z7440⟩,⟨(R (R Z669 u69 69) u109 109),Z2580,(R (R (R Z5779 u36 36) u100 100) u120 120),(R (R Z669 u69 69) u109 109)⟩,⟨(R u27 Z945 27),(R u44 Z3069 44),Z6803,(R u27 Z945 27)⟩,⟨Z1351,Z3546,(R (R Z7158 u71 71) u111 111),Z1351⟩⟩,⟨⟨(R u65 Z62 65),(R u44 Z2175 44),Z5085,(R Z7533 u99 99)⟩,⟨Z707,Z2656,(R (R Z6136 u71 71) u99 99),Z707⟩,⟨Z1031,Z3178,(R (R Z6902 u10 10) u74 74),Z1031⟩,⟨(R u85 Z1481 85),Z3641,(R (R (R Z7197 u10 10) u74 74) u111 111),(R u85 Z1481 85)⟩⟩,⟨⟨(R (R Z166 u8 8) u36 36),(R Z2350 u38 38),(R Z5293 u112 112),(R (R Z166 u8 8) u36 36)⟩,⟨(R (R Z774 u71 71) u111 111),(R (R Z2805 u102 102) u120 120),Z6311,(R (R Z774 u71 71) u111 111)⟩,⟨Z1112,Z3272,(R (R (R Z7039 u10 10) u71 71) u74 74),Z1112⟩,⟨Z1522,Z3754,(R (R Z7245 u10 10) u74 74),Z1522⟩⟩,⟨⟨(R u104 (R u72 Z397 72) 104),Z2445,(R Z5491 u112 112),(R u104 (R u72 Z397 72) 104)⟩,⟨Z830,(R u57 Z2929 57),(R (R Z6750 u10 10) u74 74),Z830⟩,⟨(R (R (R Z1199 u71 71) u88 88) u119 119),Z3378,(R Z7076 u71 71),(R (R (R Z1199 u71 71) u88 88) u119 119)⟩,⟨(R u24 Z1621 24),Z3825,(R (R (R Z7284 u10 10) u74 74) u111 111),(R u24 Z1621 24)⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),(R (R (R u37 Z1888 37) u38 38) u39 39),(R Z4948 u120 120),Z7449⟩,⟨Z674,Z2586,(R Z5822 u112 112),Z674⟩,⟨(R u91 Z977 91),(R u57 Z3106 57),Z6842,(R u91 Z977 91)⟩,⟨(R u91 Z1379 91),Z3575,(R (R Z7177 u10 10) u74 74),(R u91 Z1379 91)⟩⟩,⟨⟨(R u65 Z68 65),(R u44 Z2224 44),Z5115,(R Z7784 u99 99)⟩,⟨(R Z722 u74 74),(R u37 Z2712 37),(R (R Z6177 u10 10) u74 74),(R Z722 u74 74)⟩,⟨(R Z1041 u88 88),Z3199,(R (R Z6911 u10 10) u74 74),(R Z1041 u88 88)⟩,⟨Z1496,Z3651,(R (R Z7204 u10 10) u74 74),Z1496⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R (R (R Z2376 u102 102) u109 109) u112 112),(R (R Z5317 u36 36) u100 100),(R u37 (R u1 Z212 1) 37)⟩,⟨Z780,(R Z2829 u39 39),(R Z6579 u99 99),Z780⟩,⟨(R u85 Z1127 85),(R (R Z3315 u112 112) u120 120),(R (R (R Z7047 u10 10) u71 71) u74 74),(R u85 Z1127 85)⟩,⟨Z1536,Z3786,(R (R Z7251 u10 10) u74 74),Z1536⟩⟩,⟨⟨Z565,(R u57 Z2490 57),Z5507,Z565⟩,⟨(R u85 (R u65 Z875 65) 85),(R u121 Z2945 121),(R (R Z6758 u10 10) u74 74),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u24 Z1214 24),Z3385,(R Z7085 u71 71),(R u24 Z1214 24)⟩,⟨(R Z1656 u88 88),Z3854,(R (R Z7289 u10 10) u74 74),(R Z1656 u88 88)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z2117,(R (R Z5013 u36 36) u100 100),(R (R Z7456 u99 99) u111 111)⟩,⟨Z681,Z2618,(R (R Z5963 u10 10) u74 74),Z681⟩,⟨Z989,(R u121 Z3144 121),(R Z6852 u99 99),Z989⟩,⟨(R u91 Z1388 91),Z3603,(R (R (R Z7183 u10 10) u74 74) u111 111),(R u91 Z1388 91)⟩⟩,⟨⟨(R u1 Z99 1),(R u44 Z2233 44),(R Z5158 u112 112),(R u1 Z99 1)⟩,⟨Z728,(R Z2777 u38 38),(R (R Z6195 u10 10) u74 74),Z728⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z3219,(R (R (R Z6915 u10 10) u74 74) u119 119),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨Z1505,Z3666,(R (R (R Z7210 u10 10) u74 74) u111 111),Z1505⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z2398,(R (R Z5399 u112 112) u120 120),(R (R Z271 u8 8) u38 38)⟩,⟨Z787,(R u24 Z2863 24),(R Z6726 u111 111),Z787⟩,⟨(R u85 Z1131 85),Z3351,(R (R (R (R Z7051 u10 10) u71 71) u74 74) u119 119),(R u85 Z1131 85)⟩,⟨(R u91 Z1580 91),Z3811,(R (R (R Z7255 u10 10) u74 74) u119 119),(R u91 Z1580 91)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z2547,(R Z5736 u112 112),(R (R Z613 u74 74) u108 108)⟩,⟨Z908,(R u121 Z2980 121),(R (R (R Z6762 u10 10) u74 74) u119 119),Z908⟩,⟨(R u57 (R u27 Z1258 27) 57),Z3441,(R (R Z7119 u71 71) u99 99),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z3874,Z7317,(R u37 (R u1 Z1677 1) 37)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2148,Z5062,Z7512⟩,⟨Z691,Z2647,(R Z5995 u99 99),Z691⟩,⟨(R u24 Z1002 24),Z3172,(R Z6875 u111 111),(R u24 Z1002 24)⟩,⟨(R u27 Z1400 27),Z3633,(R (R Z7191 u10 10) u74 74),(R u27 Z1400 27)⟩⟩,⟨⟨Z141,(R u37 Z2278 37),Z5193,Z141⟩,⟨Z739,(R (R (R Z2800 u102 102) u117 117) u120 120),(R (R Z6219 u10 10) u74 74),Z739⟩,⟨(R u24 Z1108 24),(R (R Z3262 u111 111) u119 119),Z6988,(R u24 Z1108 24)⟩,⟨Z1512,Z3742,(R (R Z7238 u10 10) u74 74),Z1512⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z2438,Z5459,(R (R Z323 u8 8) u39 39)⟩,⟨(R Z798 u8 8),(R u24 Z2874 24),(R Z6738 u71 71),(R Z798 u8 8)⟩,⟨Z1141,Z3372,(R Z7068 u71 71),Z1141⟩,⟨(R u91 Z1596 91),Z3818,(R (R (R (R Z7263 u10 10) u74 74) u99 99) u119 119),(R u91 Z1596 91)⟩⟩,⟨⟨Z642,Z2563,(R (R (R Z5764 u36 36) u100 100) u120 120),Z642⟩,⟨Z931,(R u121 (R u91 Z3029 91) 121),Z6795,Z931⟩,⟨(R u121 (R u91 Z1284 91) 121),Z3472,(R Z7133 u71 71),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z1735 u36 36) u38 38),Z4904,(R Z7406 u111 111),(R (R Z1735 u36 36) u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z1763 u97 97) u102 102),(R Z4933 u120 120),(R Z7442 u119 119)⟩,⟨(R (R Z670 u69 69) u109 109),Z2582,(R (R Z5780 u36 36) u100 100),(R (R Z670 u69 69) u109 109)⟩,⟨(R u91 Z964 91),(R Z3099 u108 108),(R Z6830 u99 99),(R u91 Z964 91)⟩,⟨(R Z1356 u74 74),Z3547,(R (R Z7166 u71 71) u111 111),(R Z1356 u74 74)⟩⟩,⟨⟨(R u65 Z64 65),Z2196,Z5089,(R Z7552 u111 111)⟩,⟨Z713,Z2665,(R (R Z6169 u10 10) u74 74),Z713⟩,⟨(R Z1036 u88 88),Z3181,(R (R Z6906 u10 10) u74 74),(R Z1036 u88 88)⟩,⟨(R u85 Z1482 85),Z3642,(R (R Z7198 u10 10) u74 74),(R u85 Z1482 85)⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),(R Z2351 u38 38),(R (R Z5294 u112 112) u120 120),(R (R Z167 u8 8) u36 36)⟩,⟨(R (R Z775 u71 71) u111 111),Z2808,Z6361,(R (R Z775 u71 71) u111 111)⟩,⟨Z1114,Z3281,(R (R (R Z7042 u10 10) u71 71) u74 74),Z1114⟩,⟨Z1530,Z3756,(R (R (R Z7246 u10 10) u74 74) u119 119),Z1530⟩⟩,⟨⟨(R (R u72 (R Z400 u71 71) 72) u88 88),(R u44 Z2448 44),(R Z5493 u112 112),(R (R u72 (R Z400 u71 71) 72) u88 88)⟩,⟨(R u65 Z859 65),(R u121 Z2932 121),(R (R Z6753 u10 10) u74 74),(R u65 Z859 65)⟩,⟨(R u24 Z1202 24),Z3380,(R (R Z7077 u71 71) u111 111),(R u24 Z1202 24)⟩,⟨(R u24 Z1626 24),Z3830,(R (R (R (R Z7285 u10 10) u74 74) u111 111) u119 119),(R u24 Z1626 24)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u121 Z2093 121),Z4951,Z7450⟩,⟨Z675,Z2587,(R (R Z5849 u112 112) u120 120),Z675⟩,⟨(R u91 Z979 91),(R u57 Z3117 57),Z6844,(R u91 Z979 91)⟩,⟨(R u91 Z1380 91),Z3577,(R (R Z7178 u10 10) u74 74),(R u91 Z1380 91)⟩⟩,⟨⟨(R u65 Z71 65),(R u44 Z2227 44),Z5116,(R (R Z7785 u99 99) u119 119)⟩,⟨(R Z723 u74 74),(R u37 Z2714 37),(R (R Z6179 u10 10) u74 74),(R Z723 u74 74)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z3201,(R (R (R Z6912 u10 10) u74 74) u111 111),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1501,Z3661,(R (R Z7205 u10 10) u74 74),Z1501⟩⟩,⟨⟨Z247,(R (R (R Z2377 u102 102) u109 109) u112 112),(R (R Z5377 u36 36) u100 100),Z247⟩,⟨Z781,(R Z2830 u39 39),(R Z6589 u99 99),Z781⟩,⟨(R u85 Z1128 85),Z3317,(R (R (R (R Z7048 u10 10) u71 71) u74 74) u111 111),(R u85 Z1128 85)⟩,⟨Z1542,Z3787,(R (R (R Z7252 u10 10) u74 74) u111 111),Z1542⟩⟩,⟨⟨(R u44 Z583 44),(R u57 Z2499 57),Z5587,(R u44 Z583 44)⟩,⟨Z883,(R u121 Z2973 121),(R (R (R Z6759 u10 10) u74 74) u111 111),Z883⟩,⟨(R u24 (R Z1224 u8 8) 24),Z3386,(R Z7089 u71 71),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R Z1658 u88 88),Z3861,(R (R (R Z7290 u10 10) u74 74) u119 119),(R Z1658 u88 88)⟩⟩⟩,⟨⟨⟨Z35,(R u44 Z2119 44),(R (R (R Z5014 u36 36) u100 100) u112 112),(R Z7458 u99 99)⟩,⟨Z685,(R (R Z2641 u99 99) u119 119),Z5973,Z685⟩,⟨(R u24 Z990 24),Z3158,(R Z6853 u99 99),(R u24 Z990 24)⟩,⟨(R u91 Z1390 91),Z3613,(R (R Z7184 u10 10) u74 74),(R u91 Z1390 91)⟩⟩,⟨⟨(R u1 Z100 1),(R u44 Z2242 44),(R Z5183 u120 120),(R u1 Z100 1)⟩,⟨Z729,(R Z2778 u38 38),(R (R (R Z6197 u10 10) u74 74) u99 99),Z729⟩,⟨Z1095,Z3234,Z6922,Z1095⟩,⟨Z1506,Z3670,(R (R Z7211 u10 10) u74 74),Z1506⟩⟩,⟨⟨(R Z272 u38 38),(R Z2403 u39 39),Z5431,(R Z272 u38 38)⟩,⟨Z789,Z2864,Z6727,Z789⟩,⟨Z1138,Z3352,(R (R (R Z7052 u10 10) u71 71) u74 74),Z1138⟩,⟨(R u91 Z1586 91),Z3813,(R (R (R (R Z7260 u10 10) u74 74) u99 99) u111 111),(R u91 Z1586 91)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z2557,(R Z5737 u112 112),(R (R Z615 u74 74) u108 108)⟩,⟨Z925,(R u57 (R u27 Z3012 27) 57),(R (R Z6763 u10 10) u74 74),Z925⟩,⟨(R u57 (R u27 Z1267 27) 57),Z3446,(R Z7122 u71 71),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z3875,Z7358,(R u37 (R u1 Z1678 1) 37)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z2165 u74 74) u108 108),(R Z5066 u112 112),Z7525⟩,⟨Z700,Z2651,(R (R (R Z6101 u10 10) u71 71) u74 74),Z700⟩,⟨Z1005,Z3173,Z6878,Z1005⟩,⟨(R u91 Z1425 91),Z3635,(R (R Z7192 u10 10) u74 74),(R u91 Z1425 91)⟩⟩,⟨⟨(R Z162 u8 8),(R u37 Z2285 37),Z5211,(R Z162 u8 8)⟩,⟨Z742,(R (R (R Z2802 u102 102) u117 117) u120 120),(R (R Z6221 u10 10) u74 74),Z742⟩,⟨(R u24 Z1109 24),(R (R Z3263 u111 111) u119 119),(R Z6996 u111 111),(R u24 Z1109 24)⟩,⟨Z1514,Z3746,(R (R Z7242 u10 10) u74 74),Z1514⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z2439,(R Z5460 u120 120),(R (R Z324 u8 8) u39 39)⟩,⟨(R Z799 u8 8),(R u24 Z2877 24),(R Z6744 u71 71),(R Z799 u8 8)⟩,⟨Z1148,Z3373,(R Z7071 u71 71),Z1148⟩,⟨(R u91 Z1598 91),Z3820,(R (R Z7279 u10 10) u74 74),(R u91 Z1598 91)⟩⟩,⟨⟨Z643,Z2574,(R (R Z5765 u36 36) u100 100),Z643⟩,⟨Z932,(R u121 (R u91 Z3038 91) 121),Z6796,Z932⟩,⟨(R u121 (R u91 Z1293 91) 121),Z3489,(R (R Z7139 u71 71) u99 99),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z1737 u38 38),Z4910,(R Z7409 u119 119),(R Z1737 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z1787 u36 36) u39 39),Z4936,(R Z7444 u99 99)⟩,⟨Z671,Z2583,(R (R (R Z5783 u36 36) u100 100) u120 120),Z671⟩,⟨(R u91 Z967 91),Z3100,Z6835,(R u91 Z967 91)⟩,⟨(R u27 Z1377 27),Z3550,(R Z7171 u71 71),(R u27 Z1377 27)⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R Z2217 u99 99) u108 108) u111 111),Z5090,Z7693⟩,⟨Z717,Z2688,(R (R Z6173 u10 10) u74 74),Z717⟩,⟨(R Z1038 u88 88),Z3186,(R (R Z6907 u10 10) u74 74),(R Z1038 u88 88)⟩,⟨(R u85 Z1487 85),Z3645,(R (R Z7199 u10 10) u74 74),(R u85 Z1487 85)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R Z2353 u38 38),(R Z5297 u112 112),(R u37 (R u1 Z201 1) 37)⟩,⟨Z777,Z2811,Z6363,Z777⟩,⟨Z1115,Z3291,(R (R (R Z7043 u10 10) u71 71) u74 74),Z1115⟩,⟨Z1532,Z3757,(R (R Z7247 u10 10) u74 74),Z1532⟩⟩,⟨⟨(R u65 Z443 65),Z2451,(R Z5503 u120 120),(R u65 Z443 65)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u121 Z2933 121),(R (R Z6754 u10 10) u74 74),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u24 Z1205 24),Z3382,(R Z7081 u71 71),(R u24 Z1205 24)⟩,⟨Z1629,Z3833,(R (R Z7287 u10 10) u74 74),Z1629⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u121 Z2100 121),(R Z4962 u120 120),(R Z7451 u119 119)⟩,⟨Z679,Z2591,(R Z5870 u120 120),Z679⟩,⟨(R u91 Z980 91),(R u121 Z3132 121),(R Z6850 u99 99),(R u91 Z980 91)⟩,⟨(R u91 Z1381 91),Z3591,(R (R (R Z7179 u10 10) u74 74) u99 99),(R u91 Z1381 91)⟩⟩,⟨⟨(R u1 Z89 1),(R u44 Z2229 44),Z5127,(R Z7791 u99 99)⟩,⟨Z724,Z2753,(R (R Z6189 u10 10) u74 74),Z724⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z3204,(R (R Z6913 u10 10) u74 74),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨Z1502,Z3663,(R (R (R Z7206 u10 10) u74 74) u99 99),Z1502⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R (R Z2379 u102 102) u109 109) u112 112),(R (R (R Z5378 u36 36) u100 100) u120 120),(R (R Z269 u8 8) u38 38)⟩,⟨Z783,(R Z2831 u39 39),(R Z6677 u111 111),Z783⟩,⟨(R u85 Z1129 85),Z3321,(R (R (R Z7049 u10 10) u71 71) u74 74),(R u85 Z1129 85)⟩,⟨Z1544,Z3789,(R (R Z7253 u10 10) u74 74),Z1544⟩⟩,⟨⟨(R u44 Z584 44),(R u121 Z2516 121),(R (R (R Z5710 u36 36) u100 100) u112 112),(R u44 Z584 44)⟩,⟨Z904,(R u121 Z2974 121),(R (R Z6760 u10 10) u74 74),Z904⟩,⟨(R u24 (R Z1225 u8 8) 24),Z3388,(R (R Z7090 u71 71) u111 111),(R u24 (R Z1225 u8 8) 24)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3866,Z7310,(R u37 (R u1 Z1666 1) 37)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u44 Z2128 44),(R (R (R Z5017 u36 36) u100 100) u120 120),(R Z7460 u99 99)⟩,⟨Z686,(R Z2642 u119 119),Z5975,Z686⟩,⟨(R u24 Z1000 24),Z3166,(R Z6869 u111 111),(R u24 Z1000 24)⟩,⟨(R u27 Z1398 27),Z3614,(R (R Z7185 u10 10) u74 74),(R u27 Z1398 27)⟩⟩,⟨⟨(R u1 Z101 1),(R u44 (R Z2245 u36 36) 44),Z5184,(R u1 Z101 1)⟩,⟨Z732,(R Z2779 u38 38),(R (R Z6209 u10 10) u74 74),Z732⟩,⟨(R u24 Z1106 24),(R (R Z3258 u111 111) u119 119),Z6935,(R u24 Z1106 24)⟩,⟨Z1508,Z3719,(R (R Z7212 u10 10) u74 74),Z1508⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R Z2404 u39 39),Z5432,(R (R Z298 u69 69) u102 102)⟩,⟨Z790,(R u24 Z2866 24),(R (R (R Z6731 u10 10) u71 71) u74 74),Z790⟩,⟨Z1139,Z3353,(R Z7057 u71 71),Z1139⟩,⟨(R u91 Z1590 91),Z3816,(R (R (R Z7261 u10 10) u74 74) u99 99),(R u91 Z1590 91)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z2558,(R (R (R Z5761 u36 36) u100 100) u112 112),(R (R Z617 u74 74) u108 108)⟩,⟨Z929,(R u57 (R u27 Z3014 27) 57),Z6765,Z929⟩,⟨(R u57 (R u27 Z1269 27) 57),Z3469,(R Z7124 u71 71),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z1712,Z3882,Z7401,Z1712⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z2166 u74 74) u108 108),Z5083,(R Z7526 u111 111)⟩,⟨Z705,Z2652,(R Z6128 u71 71),Z705⟩,⟨(R u24 Z1008 24),Z3174,(R (R (R Z6884 u10 10) u71 71) u74 74),(R u24 Z1008 24)⟩,⟨Z1447,Z3637,(R (R (R Z7193 u10 10) u74 74) u99 99),Z1447⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),Z2329,(R Z5218 u120 120),(R (R Z163 u8 8) u36 36)⟩,⟨(R Z771 u71 71),(R (R (R Z2803 u102 102) u117 117) u120 120),(R (R Z6229 u10 10) u74 74),(R Z771 u71 71)⟩,⟨(R u24 Z1110 24),Z3269,(R (R (R Z7037 u10 10) u71 71) u74 74),(R u24 Z1110 24)⟩,⟨Z1517,Z3749,(R (R (R Z7243 u10 10) u74 74) u111 111),Z1517⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),(R u44 Z2441 44),Z5463,(R u104 (R u72 Z392 72) 104)⟩,⟨(R Z801 u8 8),(R u57 Z2926 57),(R (R Z6748 u10 10) u74 74),(R Z801 u8 8)⟩,⟨(R u24 Z1157 24),Z3375,(R Z7072 u71 71),(R u24 Z1157 24)⟩,⟨(R u24 Z1615 24),Z3823,(R (R Z7280 u10 10) u74 74),(R u24 Z1615 24)⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z2577,(R (R (R (R Z5770 u36 36) u100 100) u112 112) u120 120),(R (R Z666 u69 69) u109 109)⟩,⟨Z934,(R u121 (R u91 Z3040 91) 121),(R Z6797 u99 99),Z934⟩,⟨(R u121 (R u91 Z1296 91) 121),Z3495,(R (R Z7141 u71 71) u99 99),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),(R Z4914 u112 112),Z7434,(R (R (R Z1759 u97 97) u100 100) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11123 ok11123)
