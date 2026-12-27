import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s28958 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 107215269789760) (lf 155655) (lf 155655)) (node (lf 101716705222793) (lf 9298194924635115274264) (lf 101716705222793) (lf 101716705222793)) (node (lf 110514207752328) (lf 882780298318823432) (lf 110514207752328) (lf 110514207752328)) (node (lf 139104127639725) (lf 9445732885811436437596) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 96767761850504) (lf 878307492533633076) (lf 96767761850504) (lf 96767761850504)) (node (lf 8855301943827363070096) (lf 1080987067146305576) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 16443416773) (lf 103359462211598) (lf 16443416773) (lf 16443416773)) (lf 16980582645)) (node (node (lf 981871590655615122) (lf 109961364504600) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 68723839311931) (lf 136355549610104) (lf 68723839311931) (lf 68723839311931)) (node (lf 9298167940976811344028) (lf 990876587396923418) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 141304224719037)) (node (node (lf 288248520107065368) (lf 125357748519012) (lf 288248520107065368) (lf 288248520107065368)) (node (lf 70922862567457) (lf 1112510066051481648) (lf 70922862567457) (lf 70922862567457)) (node (lf 15369789603) (lf 9445804919216218685488) (lf 15369789603) (lf 15369789603)) (lf 141303419248833))) (node (node (node (lf 873787397950718084) (lf 131954482806808) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15906250925) (lf 9150395794262824747036) (lf 15906250925) (lf 15906250925)) (node (lf 1925327) (lf 8707583853505326350344) (lf 1925327) (lf 1925327)) (lf 69826438291503)) (node (node (lf 12147957893) (lf 1026927930309902400) (lf 12147957893) (lf 12147957893)) (node (lf 1515699) (lf 139651399909502) (lf 1515699) (lf 1515699)) (node (lf 8120885333) (lf 108858631045134) (lf 8120885333) (lf 8120885333)) (lf 2089207)) (node (node (lf 10805813403) (lf 131951865495580) (lf 10805813403) (lf 10805813403)) (node (lf 103916399665309) (lf 1117024664016584800) (lf 103916399665309) (lf 103916399665309)) (node (lf 123710025162959) (lf 8781532972581023940640) (lf 123710025162959) (lf 123710025162959)) (lf 70927023726655)) (node (node (lf 123708011454621) (lf 136355549151352) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197695665) (lf 135802840023108) (lf 141300197695665) (lf 141300197695665)) (node (lf 1099008066820260036) (lf 990899676335702084) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3391797))) (node (node (node (lf 13356032135) (lf 1135014318951071772) (lf 13356032135) (lf 13356032135)) (node (lf 131404458762415) (lf 9298194926834138529820) (lf 131404458762415) (lf 131404458762415)) (node (lf 5302181903) (lf 8781641045777941495816) (lf 5302181903) (lf 5302181903)) (lf 9372022478413690945710)) (node (node (lf 10671546515) (lf 963886881576763476) (lf 10671546515) (lf 10671546515)) (node (lf 3825639449) (lf 1144050656337707128) (lf 3825639449) (lf 3825639449)) (node (lf 14832853203) (lf 1062971565098647566) (lf 14832853203) (lf 14832853203)) (lf 8523833403)) (node (node (lf 52229017165839) (lf 131952670801960) (lf 52229017165839) (lf 52229017165839)) (node (lf 9298023808194401632412) (lf 74774777298952) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 53332690051153) (lf 8781650066171335786528) (lf 53332690051153) (lf 53332690051153)) (lf 9408965512754617893054)) (node (node (lf 6778331171) (lf 774711505085333528) (lf 6778331171) (lf 6778331171)) (node (lf 1728707) (lf 120954265763920) (lf 1728707) (lf 1728707)) (node (lf 66527500755045) (lf 990900775847329862) (lf 66527500755045) (lf 66527500755045)) (lf 3514795))) (node (node (node (lf 6198790635083801870468) (lf 1135014319756378152) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 132503030849681) (lf 1144046257351671838) (lf 132503030849681) (lf 132503030849681)) (node (lf 14698586323) (lf 891800691847462926) (lf 14698586323) (lf 14698586323)) (lf 2023651)) (node (node (lf 10805780617) (lf 131956697751652) (lf 10805780617) (lf 10805780617)) (node (lf 16711622809) (lf 9298276008120105762874) (lf 16711622809) (lf 16711622809)) (node (lf 558497487125119004) (lf 8781442897289941483546) (lf 558497487125119004) (lf 558497487125119004)) (lf 70926889361469)) (node (node (lf 999887088878043286) (lf 1008905282241953844) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 12953575583) (lf 16576544782) (lf 12953575583) (lf 12953575583)) (node (lf 6510223393) (lf 990888681219424304) (lf 6510223393) (lf 6510223393)) (lf 141304359002337)) (node (node (lf 11745419399) (lf 9150422813661565763608) (lf 11745419399) (lf 11745419399)) (node (lf 459414446226858050) (lf 140749501890640) (lf 459414446226858050) (lf 459414446226858050)) (node (lf 1941739) (lf 120953259130960) (lf 1941739) (lf 1941739)) (lf 3416479)))) (node (node (node (node (lf 548883) (lf 126456924602470) (lf 548883) (lf 548883)) (node (lf 101166412513416) (lf 774711505353768988) (lf 101166412513416) (lf 101166412513416)) (node (lf 13490487432) (lf 999873890375286792) (lf 13490487432) (lf 13490487432)) (node (lf 139104396091565) (lf 9445795936206219739228) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5570256915) (lf 1116999922052169780) (lf 5570256915) (lf 5570256915)) (node (lf 417811) (lf 837768498280611892) (lf 417811) (lf 417811)) (node (lf 6376054855) (lf 1153024867290284046) (lf 6376054855) (lf 6376054855)) (lf 16980549861)) (node (node (lf 1286173) (lf 756690508969213980) (lf 1286173) (lf 1286173)) (node (lf 35738221977629) (lf 8265105231896812109908) (lf 35738221977629) (lf 35738221977629)) (node (lf 1826911) (lf 9445795899922336022554) (lf 1826911) (lf 1826911)) (lf 139104664527069)) (node (node (lf 432380750814478360) (lf 139651399680126) (lf 432380750814478360) (lf 432380750814478360)) (node (lf 96716463925156082222497824) (lf 103359462211635) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7315693667) (lf 9445615774628938547260) (lf 7315693667) (lf 7315693667)) (lf 9482770506746634698944))) (node (node (node (lf 1105927) (lf 94568469520412) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 1080969474154692636) (lf 1433647) (lf 1433647)) (node (lf 1053962173398220994) (lf 846751502105542664) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 132507192090855)) (node (node (lf 810733705035399300) (lf 1116999922857476160) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 2023609) (lf 1144030865128407124) (lf 2023609) (lf 2023609)) (node (lf 8120885273) (lf 120952453726222) (lf 8120885273) (lf 8120885273)) (lf 8121131113)) (node (node (lf 14832345243) (lf 94568604368926) (lf 14832345243) (lf 14832345243)) (node (lf 106115557138605) (lf 1117024664285020260) (lf 106115557138605) (lf 106115557138605)) (node (lf 140202833862815) (lf 990879885126402080) (lf 140202833862815) (lf 140202833862815)) (lf 115457138711701987074490430)) (node (node (lf 123708011454609) (lf 1144050654458658936) (lf 123708011454609) (lf 123708011454609)) (node (lf 9445602264933595545776) (lf 108863664291910) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 61029942616135) (lf 1071964470836330564) (lf 61029942616135) (lf 61029942616135)) (lf 3408183))) (node (node (node (lf 2684428294) (lf 131951999082526) (lf 2684428294) (lf 2684428294)) (node (lf 1450033) (lf 8412471989217083588638) (lf 1450033) (lf 1450033)) (node (lf 14966972615) (lf 1062924286098735112) (lf 14966972615) (lf 14966972615)) (lf 141303419347121)) (node (node (lf 14429642887) (lf 1008923977362178134) (lf 14429642887) (lf 14429642887)) (node (lf 8120705081) (lf 8264979113515059462196) (lf 8120705081) (lf 8120705081)) (node (lf 16846151899) (lf 130849266532366) (lf 16846151899) (lf 16846151899)) (lf 16980598971)) (node (node (lf 52228882882575) (lf 13423181968) (lf 52228882882575) (lf 52228882882575)) (node (lf 4362592315) (lf 1071955126732570632) (lf 4362592315) (lf 4362592315)) (node (lf 8657838175) (lf 9445804910420125663264) (lf 8657838175) (lf 8657838175)) (lf 70927023841345)) (node (node (lf 6711312418) (lf 9150341748868272947224) (lf 6711312418) (lf 6711312418)) (node (lf 5637709890) (lf 122053777408080) (lf 5637709890) (lf 5637709890)) (node (lf 65977744932964) (lf 1071965570347958342) (lf 65977744932964) (lf 65977744932964)) (lf 3482023))) (node (node (node (lf 7379454317793767399558) (lf 13423370412) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 106114751766673) (lf 1116987276863143976) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569875) (lf 1071944679626637326) (lf 14698569875) (lf 14698569875)) (lf 2056371)) (node (node (lf 828750302635278472) (lf 1117019164512288870) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 94905178124558541550665754) (lf 1135039060378615872) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890977949) (lf 8781496940485470027802) (lf 123709890977949) (lf 123709890977949)) (lf 114852675792889672658419804)) (node (node (lf 999903581552459926) (lf 1008908580776837178) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325179) (lf 129754385448974) (lf 17114325179) (lf 17114325179)) (node (lf 123710025212065) (lf 1071953475720052784) (lf 123710025212065) (lf 123710025212065)) (lf 141304358904033)) (node (node (lf 1384489) (lf 1008916277895102488) (lf 1384489) (lf 1384489)) (node (lf 3763523143490421145606) (lf 120953259130931) (lf 3763523143490421145606) (lf 3763523143490421145606)) (node (lf 1925347) (lf 122052770775120) (lf 1925347) (lf 1925347)) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 139651064135806) (lf 1335429) (lf 1335429)) (node (lf 12550791341) (lf 864785696924631068) (lf 12550791341) (lf 12550791341)) (node (lf 876635) (lf 7231817306008113594376) (lf 876635) (lf 876635)) (node (lf 9298240007368016167116) (lf 1153043558988316766) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10403111059) (lf 109964250529850) (lf 10403111059) (lf 10403111059)) (node (lf 1466515) (lf 1135009372222488634) (lf 1466515) (lf 1466515)) (node (lf 118211661586583) (lf 999906875724562446) (lf 118211661586583) (lf 118211661586583)) (lf 16443547829)) (node (node (lf 4093878299) (lf 837755302262030364) (lf 4093878299) (lf 4093878299)) (node (lf 4575080794195117899804) (lf 1117024663211278420) (lf 4575080794195117899804) (lf 4575080794195117899804)) (node (lf 69825364451359) (lf 9445525687243228184608) (lf 69825364451359) (lf 69825364451359)) (lf 9445872513900345131228)) (node (node (lf 123705863954585) (lf 131955757809750) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115691421857) (lf 990895278289027123) (lf 106115691421857) (lf 106115691421857)) (node (lf 7047258181) (lf 103361072988220) (lf 7047258181) (lf 7047258181)) (lf 3383707))) (node (node (node (lf 4764803079) (lf 864776894858919964) (lf 4764803079) (lf 4764803079)) (node (lf 61027123601455) (lf 1117002669220626460) (lf 61027123601455) (lf 61027123601455)) (node (lf 129757137707204) (lf 891787498379329544) (lf 129757137707204) (lf 129757137707204)) (lf 140203907735759)) (node (node (lf 954862087519223940) (lf 117661167542358) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1564839) (lf 1117015864433901664) (lf 1564839) (lf 1564839)) (node (lf 8120967193) (lf 130849266335758) (lf 8120967193) (lf 8120967193)) (lf 140754200477940)) (node (node (lf 121508719763613) (lf 1008893187614048286) (lf 121508719763613) (lf 121508719763613)) (node (lf 139101174472861) (lf 1144052859924365436) (lf 139101174472861) (lf 139101174472861)) (node (lf 9371954918371161194702) (lf 1071944679627030560) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304358887647)) (node (node (lf 8265006124671624773776) (lf 7084252369413516525592) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 9445602263833815416992) (lf 999907975236206643) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 108203214755541699262988326) (lf 8707854102468317904964) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3359035))) (node (node (node (lf 110511187370119) (lf 107213927809064) (lf 110511187370119) (lf 110511187370119)) (node (lf 4295368750) (lf 8264979101420431556638) (lf 4295368750) (lf 4295368750)) (node (lf 6443114574) (lf 9445795890026731372552) (lf 6443114574) (lf 6443114574)) (lf 140753663541424)) (node (node (lf 1677910025) (lf 1144031966183538774) (lf 1677910025) (lf 1677910025)) (node (lf 12416622761) (lf 9150620987438333214772) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956933029675162) (lf 1153052355081388046) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16846119099)) (node (node (lf 88521357615255) (lf 16107536528) (lf 88521357615255) (lf 88521357615255)) (node (lf 4228341807) (lf 107764152565774) (lf 4228341807) (lf 4228341807)) (node (lf 70925010329633) (lf 8117450194722365145136) (lf 70925010329633) (lf 70925010329633)) (lf 70926889590881)) (node (node (lf 6912548903) (lf 1116987275789402136) (lf 6912548903) (lf 6912548903)) (node (lf 117111478853765) (lf 16576741456) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925227) (lf 8781641079862801956934) (lf 1925227) (lf 1925227)) (lf 3539315))) (node (node (node (lf 42882966872070) (lf 16107724972) (lf 42882966872070) (lf 42882966872070)) (node (lf 132504104607913) (lf 9150422822457658785832) (lf 132504104607913) (lf 132504104607913)) (node (lf 6241820741) (lf 96762392346638) (lf 6241820741) (lf 6241820741)) (lf 8389599349)) (node (node (lf 261225272941174802) (lf 138554572824700) (lf 261225272941174802) (lf 261225272941174802)) (node (lf 16845873339) (lf 1117010368754810966) (lf 16845873339) (lf 16845873339)) (node (lf 123709890928797) (lf 891797393983979546) (lf 123709890928797) (lf 123709890928797)) (lf 141304224768237)) (node (node (lf 53328528793629) (lf 963875883037933632) (lf 53328528793629) (lf 53328528793629)) (node (lf 1581121) (lf 846764694902824992) (lf 1581121) (lf 1581121)) (node (lf 123709958095008) (lf 8781641067768174051376) (lf 123709958095008) (lf 123709958095008)) (lf 141304224751841)) (node (node (lf 3288670217) (lf 1080980469002698776) (lf 3288670217) (lf 3288670217)) (node (lf 127007083520135) (lf 122052770775091) (lf 127007083520135) (lf 127007083520135)) (node (lf 68177036656740) (lf 129749620686928) (lf 68177036656740) (lf 68177036656740)) (lf 107212585435160)))) (node (node (node (node (lf 1597575) (lf 109964250251288) (lf 1597575) (lf 1597575)) (node (lf 128655344124076) (lf 1116987276057837596) (lf 128655344124076) (lf 128655344124076)) (node (lf 1794253) (lf 693629116385280008) (lf 1794253) (lf 1794253)) (lf 9298226494919463764140)) (node (node (lf 14295670931) (lf 109964250579008) (lf 14295670931) (lf 14295670931)) (node (lf 12685090997) (lf 1135012670757371968) (lf 12685090997) (lf 12685090997)) (node (lf 1108003719927611542) (lf 1153029265336860686) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1040503)) (node (node (lf 6241394717) (lf 963856091828633628) (lf 6241394717) (lf 6241394717)) (node (lf 106115557187765) (lf 1080990368768245846) (lf 106115557187765) (lf 106115557187765)) (node (lf 4649011904371877330974) (lf 882793493264105504) (lf 4649011904371877330974) (lf 4649011904371877330974)) (lf 9335178535360133824700)) (node (node (lf 88521223381137) (lf 1135030261064368224) (lf 88521223381137) (lf 88521223381137)) (node (lf 106115557105825) (lf 1153024867290284083) (lf 106115557105825) (lf 106115557105825)) (node (lf 1099008066820260036) (lf 891820483728162884) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3440927))) (node (node (node (lf 10134560903) (lf 963877533110681628) (lf 10134560903) (lf 10134560903)) (node (lf 11142328850567594819598) (lf 8486511165991677591580) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7449747535) (lf 1062924286098538504) (lf 7449747535) (lf 7449747535)) (lf 9372026984762366017710)) (node (node (lf 2080563207) (lf 16107765955) (lf 2080563207) (lf 2080563207)) (node (lf 2023575) (lf 136355549380728) (lf 2023575) (lf 2023575)) (node (lf 8255152219) (lf 1062970465587003406) (lf 8255152219) (lf 8255152219)) (lf 140754200477880)) (node (node (lf 18144022454287) (lf 1144001176435408926) (lf 18144022454287) (lf 18144022454287)) (node (lf 139100905906333) (lf 846775145363636232) (lf 139100905906333) (lf 139100905906333)) (node (lf 9371954918370892693662) (lf 8707854082677108604960) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 9445881521099734106334)) (node (node (lf 811043) (lf 9150287705672744402968) (lf 811043) (lf 811043)) (node (lf 680003) (lf 1153030368271532102) (lf 680003) (lf 680003)) (node (lf 1108016365720846534) (lf 8781650085962545086532) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3375425))) (node (node (node (lf 110511187370117) (lf 1026927928699289640) (lf 110511187370117) (lf 110511187370117)) (node (lf 97318524493969) (lf 8486511167091189219358) (lf 97318524493969) (lf 97318524493969)) (node (lf 6443114574) (lf 84667764260878) (lf 6443114574) (lf 6443114574)) (lf 2056437)) (node (node (lf 10330428900450345598984) (lf 1117015865977405536) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12953526425) (lf 1080987068354265146) (lf 12953526425) (lf 12953526425)) (node (lf 68725718556701) (lf 720660609754202138) (lf 68725718556701) (lf 68725718556701)) (lf 68727732019293)) (node (node (lf 122608365609119) (lf 864786795630952494) (lf 122608365609119) (lf 122608365609119)) (node (lf 8523341871) (lf 135802974158862) (lf 8523341871) (lf 8523341871)) (node (lf 70925010313297) (lf 8117459201921619902512) (lf 70925010313297) (lf 70925010313297)) (lf 581033629485826144)) (node (node (lf 11342766215) (lf 8486313005409049673752) (lf 11342766215) (lf 11342766215)) (node (lf 8412634141899923931268) (lf 130853897093200) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449960547) (lf 1071965570348154950) (lf 7449960547) (lf 7449960547)) (lf 3449251))) (node (node (node (lf 97317584773257) (lf 109964250431534) (lf 97317584773257) (lf 97317584773257)) (node (lf 8855301943827497320616) (lf 131954818482216) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14295916741) (lf 1062946276330831886) (lf 14295916741) (lf 14295916741)) (lf 8389566565)) (node (node (lf 405355854314037266) (lf 1144052856904466556) (lf 405355854314037266) (lf 405355854314037266)) (node (lf 9224227824150620029082) (lf 131956697792612) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053717661) (lf 1062934181703188506) (lf 139103053717661) (lf 139103053717661)) (lf 139105067180221)) (node (node (lf 35736342732825) (lf 1135012668878323776) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738222010417) (lf 990879885126164512) (lf 35738222010417) (lf 35738222010417)) (node (lf 6913040483) (lf 8781650074967428808752) (lf 6913040483) (lf 6913040483)) (lf 141304224555201)) (node (node (lf 7046766601) (lf 9150548914451132366872) (lf 7046766601) (lf 7046766601)) (node (lf 8486466154191170060422) (lf 1062971565836959838) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8322392164) (lf 1153051255569743952) (lf 8322392164) (lf 8322392164)) (lf 107213659177000))))) (node (node (node (node (node (lf 286727) (lf 13423370384) (lf 286727) (lf 286727)) (node (lf 828759099802173576) (lf 1117024659184746520) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 110514207752328) (lf 891787497707782152) (lf 110514207752328) (lf 110514207752328)) (node (lf 139104396091621) (lf 1062970465587101788) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 96767761850504) (lf 109964250480692) (lf 96767761850504) (lf 96767761850504)) (node (lf 434227) (lf 1080989266169593896) (lf 434227) (lf 434227)) (node (lf 1098999269653364932) (lf 999902477677985806) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16712114405)) (node (node (lf 981886983952629915) (lf 131951597060120) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 33539064504349) (lf 138554572865660) (lf 33539064504349) (lf 33539064504349)) (node (lf 9298167940976811278492) (lf 9445723842328297963546) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 141304224653533)) (node (node (lf 432363708182921240) (lf 126457260146790) (lf 432363708182921240) (lf 432363708182921240)) (node (lf 35737953509409) (lf 135801498042416) (lf 35737953509409) (lf 35737953509409)) (node (lf 15504007331) (lf 882808886426894396) (lf 15504007331) (lf 15504007331)) (lf 9482770506747171700960))) (node (node (node (lf 1122437) (lf 1116999920173121560) (lf 1122437) (lf 1122437)) (node (lf 15906349229) (lf 8264979100320919928860) (lf 15906349229) (lf 15906349229)) (node (lf 1794243) (lf 8781370829800298774536) (lf 1794243) (lf 1794243)) (lf 499957839600140334)) (node (node (lf 14295670937) (lf 1035935129564659776) (lf 14295670937) (lf 14295670937)) (node (lf 1564857) (lf 1026937274816561236) (lf 1564857) (lf 1564857)) (node (lf 5839167513) (lf 1062958370958917646) (lf 5839167513) (lf 5839167513)) (lf 2023655)) (node (node (lf 103914654638235) (lf 1116978479159509020) (lf 103914654638235) (lf 103914654638235)) (node (lf 139100906021045) (lf 1135039062526099552) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202833862871) (lf 9445615759235775758368) (lf 140202833862871) (lf 140202833862871)) (lf 115457138711704186634747998)) (node (node (lf 106113677861009) (lf 138554572406908) (lf 106113677861009) (lf 106113677861009)) (node (lf 141300197695649) (lf 107764152860740) (lf 141300197695649) (lf 141300197695649)) (node (lf 134156258156740) (lf 999906875724660804) (lf 134156258156740) (lf 134156258156740)) (lf 3424565))) (node (node (node (lf 1122313) (lf 1144021518205829148) (lf 1122313) (lf 1122313)) (node (lf 16040452263) (lf 1117024659453181980) (lf 16040452263) (lf 16040452263)) (node (lf 7449862223) (lf 999873891047030792) (lf 7449862223) (lf 7449862223)) (lf 141303419363565)) (node (node (lf 14429642899) (lf 1008922877850550356) (lf 14429642899) (lf 14429642899)) (node (lf 8120639541) (lf 1144052855360962684) (lf 8120639541) (lf 8120639541)) (node (lf 16846135515) (lf 1071978764487606286) (lf 16846135515) (lf 16846135515)) (lf 17114833147)) (node (node (lf 52228882915351) (lf 1116985076229275688) (lf 52228882915351) (lf 52228882915351)) (node (lf 9298010295745849426076) (lf 135798813491208) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 70925010329693) (lf 9445732852826087604256) (lf 70925010329693) (lf 70925010329693)) (lf 2105473)) (node (node (lf 6778429481) (lf 7822176175558769311768) (lf 6778429481) (lf 6778429481)) (node (lf 1859779) (lf 135804450734160) (lf 1859779) (lf 1859779)) (node (lf 57731273498665) (lf 999907975236288582) (lf 57731273498665) (lf 57731273498665)) (lf 3359079))) (node (node (node (lf 7379382255801213173892) (lf 1144021519011135528) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 106114751766697) (lf 9298275992726942973982) (lf 106114751766697) (lf 106114751766697)) (node (lf 14295916691) (lf 87966299193358) (lf 14295916691) (lf 14295916691)) (lf 2023635)) (node (node (lf 12416458905) (lf 1135032463510175844) (lf 12416458905) (lf 12416458905)) (node (lf 1531963) (lf 131954818678848) (lf 1531963) (lf 1531963)) (node (lf 558499136593887260) (lf 7231970438291049119770) (lf 558499136593887260) (lf 558499136593887260)) (lf 68727329366109)) (node (node (lf 8191210140627843104918) (lf 1144013271063314484) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114341567) (lf 120958292295694) (lf 17114341567) (lf 17114341567)) (node (lf 8657838113) (lf 999895880608383024) (lf 8657838113) (lf 8657838113)) (lf 141304359002305)) (node (node (lf 15503581351) (lf 9297996766251510611992) (lf 15503581351) (lf 15503581351)) (node (lf 387352453672615942) (lf 140746079264848) (lf 387352453672615942) (lf 387352453672615942)) (node (lf 16040943843) (lf 1062970465587003472) (lf 16040943843) (lf 16040943843)) (lf 3441021)))) (node (node (node (node (lf 36286165565446) (lf 16107724944) (lf 36286165565446) (lf 36286165565446)) (node (lf 828759099802173576) (lf 9150341751067296202780) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 647235) (lf 74773770125320) (lf 647235) (lf 647235)) (node (lf 132507057627309) (lf 9445804943405474496604) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1237139) (lf 1135014320561684532) (lf 1237139) (lf 1237139)) (node (lf 1482931) (lf 864790096044884020) (lf 1482931) (lf 1482931)) (node (lf 5839052823) (lf 891820483057057806) (lf 5839052823) (lf 5839052823)) (lf 16980549845)) (node (node (lf 2214830107) (lf 94568470151196) (lf 2214830107) (lf 2214830107)) (node (lf 68723839311925) (lf 1080981572540874836) (lf 68723839311925) (lf 68723839311925)) (node (lf 69825498701911) (lf 7231916398394055458848) (lf 69825498701911) (lf 69825498701911)) (lf 139104664527037)) (node (node (lf 88521357631633) (lf 1026937272937513044) (lf 88521357631633) (lf 88521357631633)) (node (lf 96718788228421268288241712) (lf 103366106153020) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 64328745951333) (lf 891816085681651772) (lf 64328745951333) (lf 64328745951333)) (lf 9482770504547611443392))) (node (node (node (lf 1006706695) (lf 107213927710748) (lf 1006706695) (lf 1006706695)) (node (lf 26941189316623) (lf 954873082634993692) (lf 26941189316623) (lf 26941189316623)) (node (lf 14832738501) (lf 882780299124572168) (lf 14832738501) (lf 14832738501)) (lf 140203907735787)) (node (node (lf 954848893111255172) (lf 1135014321366990912) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 1564851) (lf 131955758039126) (lf 1564851) (lf 1564851)) (node (lf 8120967253) (lf 122052099571726) (lf 8120967253) (lf 8120967253)) (lf 8658034793)) (node (node (lf 121508719730843) (lf 810734804009386014) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115557138589) (lf 1117024664419237990) (lf 106115557138589) (lf 106115557138589)) (node (lf 122610245099679) (lf 999887084515360800) (lf 122610245099679) (lf 122610245099679)) (lf 115457101795695841518534718)) (node (node (lf 7084274890716363292816) (lf 1144052853481914492) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 9445602264933595545760) (lf 108859637760070) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 57731273252903) (lf 1153029265336959044) (lf 57731273252903) (lf 57731273252903)) (lf 3424567))) (node (node (node (lf 2684551177) (lf 131954482855966) (lf 2684551177) (lf 2684551177)) (node (lf 35737416622121) (lf 1116987276192055326) (lf 35737416622121) (lf 35737416622121)) (node (lf 16040714439) (lf 1071931485487693832) (lf 16040714439) (lf 16040714439)) (lf 140753663541484)) (node (node (lf 7895918115861830975622) (lf 1035945575126450262) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120639529) (lf 9150422829054728552500) (lf 8120639529) (lf 8120639529)) (node (lf 14967070875) (lf 140746079141902) (lf 14967070875) (lf 14967070875)) (lf 17114816747)) (node (node (lf 52231030431759) (lf 123156846215264) (lf 52231030431759) (lf 52231030431759)) (node (lf 4362592303) (lf 98417028366350) (lf 4362592303) (lf 4362592303)) (node (lf 6510338081) (lf 7231970450385677025328) (lf 6510338081) (lf 6510338081)) (lf 70927023808609)) (node (node (lf 6711312424) (lf 954857689203769368) (lf 6711312424) (lf 6711312424)) (node (lf 6711451714) (lf 135804584968272) (lf 6711451714) (lf 6711451714)) (node (lf 540489686490841128) (lf 1153030364848586822) (lf 540489686490841128) (lf 540489686490841128)) (lf 3359091))) (node (node (node (lf 7379454317793767399556) (lf 123158389948512) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 132504104607917) (lf 8264925063722461151272) (lf 132504104607917) (lf 132504104607917)) (node (lf 8043744303020015894674) (lf 846773490995822606) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1859795)) (node (node (lf 1269787) (lf 1135033563021803622) (lf 1269787) (lf 1269787)) (node (lf 12819341499) (lf 1144046259633373248) (lf 12819341499) (lf 12819341499)) (node (lf 139103053766869) (lf 882790194729222170) (lf 139103053766869) (lf 139103053766869)) (lf 114852675792889672658419772)) (node (node (lf 1318945) (lf 1144016569598197818) (lf 1318945) (lf 1318945)) (node (lf 12819226783) (lf 98416626106394) (lf 12819226783) (lf 12819226783)) (node (lf 141302345490593) (lf 1153018270220681264) (lf 141302345490593) (lf 141302345490593)) (lf 141304358904001)) (node (node (lf 3288670247) (lf 1117002668952191000) (lf 3288670247) (lf 3288670247)) (node (lf 118211393167559) (lf 1112518865097424988) (lf 118211393167559) (lf 118211393167559)) (node (lf 2056427) (lf 1062971565098647632) (lf 2056427) (lf 2056427)) (lf 3408255)))) (node (node (node (node (lf 1597573) (lf 878287699444989976) (lf 1597573) (lf 1597573)) (node (lf 12550774947) (lf 1026915283510263836) (lf 12550774947) (lf 12550774947)) (node (lf 58280156708930) (lf 693629114774667272) (lf 58280156708930) (lf 58280156708930)) (node (lf 9298240007368016167084) (lf 9445804944504986124382) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14161240211) (lf 131954483085370) (lf 14161240211) (lf 14161240211)) (node (lf 1482805) (lf 1008911881190768704) (lf 1482805) (lf 1482805)) (node (lf 122609976533143) (lf 107759119400974) (lf 122609976533143) (lf 122609976533143)) (lf 16443416757)) (node (node (lf 6241361947) (lf 864776900026302492) (lf 6241361947) (lf 6241361947)) (node (lf 558481542260146204) (lf 1080987070233313366) (lf 558481542260146204) (lf 558481542260146204)) (node (lf 69825364418591) (lf 7231970441589584003104) (lf 69825364418591) (lf 69825364418591)) (lf 9445872513900345131196)) (node (node (lf 106113677910161) (lf 1117010364996714582) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115691323553) (lf 990895284127760444) (lf 106115691323553) (lf 106115691323553)) (node (lf 7315693637) (lf 1062952873400860732) (lf 7315693637) (lf 7315693637)) (lf 3375385))) (node (node (node (lf 1543626759) (lf 878307490923020316) (lf 1543626759) (lf 1543626759)) (node (lf 61026184060943) (lf 8265105201110486532124) (lf 61026184060943) (lf 61026184060943)) (node (lf 1695823) (lf 990866690986868744) (lf 1695823) (lf 1695823)) (lf 140203907735727)) (node (node (lf 954862087519273092) (lf 123158725681248) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1564823) (lf 131956697563236) (lf 1564823) (lf 1564823)) (node (lf 65977140805656) (lf 140746078945294) (lf 65977140805656) (lf 65977140805656)) (lf 1153058410315284664)) (node (node (lf 14832607389) (lf 131951999713310) (lf 14832607389) (lf 14832607389)) (node (lf 103915996946589) (lf 98415417606152) (lf 103915996946589) (lf 103915996946589)) (node (lf 8265145767599913156766) (lf 1153009474127659040) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304358887615)) (node (node (lf 8265006124671624741008) (lf 7895909108658213191704) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1597507) (lf 1112511167039520838) (lf 1597507) (lf 1597507)) (node (lf 108203214782563297027211302) (lf 8781641078763290329156) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3440955))) (node (node (node (lf 110512261111943) (lf 878307491728326696) (lf 110512261111943) (lf 110512261111943)) (node (lf 4295368744) (lf 9150422816960100646942) (lf 4295368744) (lf 4295368744)) (node (lf 6443114574) (lf 720660604922314766) (lf 6443114574) (lf 6443114574)) (lf 140753663525040)) (node (node (lf 2214797321) (lf 1026943873429831776) (lf 2214797321) (lf 2214797321)) (node (lf 12416622745) (lf 9298276004821570879540) (lf 12416622745) (lf 12416622745)) (node (lf 1810525) (lf 6936696432321592819738) (lf 1810525) (lf 1810525)) (lf 9372081034554964132026)) (node (node (lf 105014166282395) (lf 136350985748600) (lf 105014166282395) (lf 105014166282395)) (node (lf 4228341791) (lf 107760126033934) (lf 4228341791) (lf 4228341791)) (node (lf 6510321745) (lf 8707746005082144538672) (lf 6510321745) (lf 6510321745)) (lf 70926889590849)) (node (node (lf 6912598055) (lf 1135001674298916888) (lf 6912598055) (lf 6912598055)) (node (lf 125907571875973) (lf 129754385449040) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449976939) (lf 9445723866517553774662) (lf 7449976939) (lf 7449976939)) (lf 3375481))) (node (node (node (lf 42884040613894) (lf 136352529481848) (lf 42884040613894) (lf 42884040613894)) (node (lf 132503030800529) (lf 963880282695057448) (lf 132503030800529) (lf 132503030800529)) (node (lf 7852499029) (lf 990888681219162126) (lf 7852499029) (lf 7852499029)) (lf 8121131109)) (node (node (lf 405340461017030674) (lf 139654084452478) (lf 405340461017030674) (lf 405340461017030674)) (node (lf 138001394393243) (lf 131956429357152) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103322218701) (lf 990876586591518746) (lf 139103322218701) (lf 139103322218701)) (lf 141304224768221)) (node (node (lf 35736342749209) (lf 1008911879311720512) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738356162593) (lf 891800691847618592) (lf 35738356162593) (lf 35738356162593)) (node (lf 1153045214564941984) (lf 9445723854422925869104) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 141304224751809)) (node (node (lf 7046832169) (lf 9150539907251877609496) (lf 7046832169) (lf 7046832169)) (node (lf 8486466157489772093634) (lf 122053777490014) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315734628) (lf 130849266532432) (lf 7315734628) (lf 7315734628)) (lf 107212853870620)))) (node (node (node (node (lf 1335443) (lf 954870333587488792) (lf 1335443) (lf 1335443)) (node (lf 128655344107682) (lf 1135001674567352348) (lf 128655344107682) (lf 128655344107682)) (node (lf 1925325) (lf 8707556831907562078216) (lf 1925325) (lf 1925325)) (lf 9298240007367613317292)) (node (node (lf 10537345157) (lf 954870336271843392) (lf 10537345157) (lf 10537345157)) (node (lf 16443220149) (lf 1144019870012129344) (lf 16443220149) (lf 16443220149)) (node (lf 1108007568553853078) (lf 108857020432398) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 974951)) (node (node (lf 51131384602653) (lf 1008892088102420508) (lf 51131384602653) (lf 51131384602653)) (node (lf 106115557187757) (lf 1117024663345496150) (lf 106115557187757) (lf 106115557187757)) (node (lf 4649011904371608895518) (lf 8117450185926272122912) (lf 4649011904371608895518) (lf 4649011904371608895518)) (lf 9445872510601273245884)) (node (node (lf 106113677893785) (lf 1144037460319125600) (lf 106113677893785) (lf 106113677893785)) (node (lf 141300197728433) (lf 107757508788275) (lf 141300197728433) (lf 141300197728433)) (node (lf 134156258156770) (lf 891820485338775620) (lf 134156258156770) (lf 134156258156770)) (lf 3490079))) (node (node (node (lf 11208302727) (lf 1008913529384468508) (lf 11208302727) (lf 11208302727)) (node (lf 11879702695) (lf 1080987066340999196) (lf 11879702695) (lf 11879702695)) (node (lf 5436465167) (lf 1071931485487497224) (lf 5436465167) (lf 5436465167)) (lf 8855513644349823500462)) (node (node (lf 5838725143) (lf 136352865214584) (lf 5838725143) (lf 5838725143)) (node (lf 9076653869361316282518) (lf 138554572636284) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6241869851) (lf 1071977664975962126) (lf 6241869851) (lf 6241869851)) (lf 2056315)) (node (node (lf 52229017165851) (lf 94569275457576) (lf 52229017165851) (lf 52229017165851)) (node (lf 7084401006900703232156) (lf 891787497708085256) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9371950412022486253726) (lf 8781641058972081029152) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9445881521099734106302)) (node (node (lf 1368227) (lf 6862900447727854010392) (lf 1368227) (lf 1368227)) (node (lf 811075) (lf 1153057307581481030) (lf 811075) (lf 811075)) (node (lf 1108016365720846502) (lf 1062957271447568452) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3408193))) (node (node (node (lf 110511187435657) (lf 1035935127954047016) (lf 110511187435657) (lf 110511187435657)) (node (lf 132503030849705) (lf 9150593953745941037086) (lf 132503030849705) (lf 132503030849705)) (node (lf 786513) (lf 1153006175592333326) (lf 786513) (lf 786513)) (lf 2007267)) (node (node (lf 10805780631) (lf 1135030264486920288) (lf 10805780631) (lf 10805780631)) (node (lf 16711688377) (lf 9150593969139103825978) (lf 16711688377) (lf 16711688377)) (node (lf 558499136593936468) (lf 7305703371390492999706) (lf 558499136593936468) (lf 558499136593936468)) (lf 68727731888189)) (node (node (lf 122606218076311) (lf 1008901983707070510) (lf 122606218076311) (lf 122606218076311)) (node (lf 8523341855) (lf 5369126926) (lf 8523341855) (lf 8523341855)) (node (lf 53332555735073) (lf 8191246178216592326704) (lf 53332555735073) (lf 53332555735073)) (lf 581032529705566272)) (node (node (lf 15503532199) (lf 9297969744653746339864) (lf 15503532199) (lf 15503532199)) (node (lf 8412670170696942895236) (lf 130849870561360) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040960235) (lf 8781713137456840015942) (lf 16040960235) (lf 16040960235)) (lf 3539321))) (node (node (node (lf 10738606216) (lf 131954482987054) (lf 10738606216) (lf 10738606216)) (node (lf 8855234388183685070992) (lf 1117002670025932840) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 134705007206597) (lf 1071953475719790606) (lf 134705007206597) (lf 134705007206597)) (lf 8389566549)) (node (node (lf 120407194837147) (lf 702645114417414168) (lf 120407194837147) (lf 120407194837147)) (node (lf 1548349) (lf 1117018065336205412) (lf 1548349) (lf 1548349)) (node (lf 139103053652125) (lf 1071941381092147226) (lf 139103053652125) (lf 139103053652125)) (lf 139105067049149)) (node (node (lf 53328528777241) (lf 1144019868133081152) (lf 53328528777241) (lf 53328528777241)) (node (lf 35738222010401) (lf 999887084515123232) (lf 35738222010401) (lf 35738222010401)) (node (lf 7181492323) (lf 9445732861622180626480) (lf 7181492323) (lf 7181492323)) (lf 141303956250849)) (node (node (lf 57728186064937) (lf 8486511163792654336024) (lf 57728186064937) (lf 57728186064937)) (node (lf 8486466157489704943750) (lf 135805524607080) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132507057873125) (lf 1153052355081388112) (lf 132507057873125) (lf 132507057873125)) (lf 13087637648))))) (node (node (node (node (node (lf 548871) (lf 123158389719136) (lf 548871) (lf 548871)) (node (lf 101166882300070) (lf 1080950782456741916) (lf 101166882300070) (lf 101166882300070)) (node (lf 110514207752328) (lf 74772159512584) (lf 110514207752328) (lf 110514207752328)) (node (lf 132507057823949) (lf 1153042459476688988) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1204243) (lf 1008913530995081268) (lf 1204243) (lf 1204243)) (node (lf 483379) (lf 1117024660258488360) (lf 483379) (lf 483379)) (node (lf 1761367) (lf 103361072824334) (lf 1761367) (lf 1761367)) (lf 16712114389)) (node (node (lf 981886983818403986) (lf 1116976280136253464) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 68723570860085) (lf 139654084493438) (lf 68723570860085) (lf 68723570860085)) (node (lf 9298154428528259072156) (lf 999883786651680794) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 141304224653501)) (node (node (lf 432380750814494748) (lf 16107765904) (lf 432380750814494748) (lf 432380750814494748)) (node (lf 70922862534705) (lf 1112518862144634928) (lf 70922862534705) (lf 70922862534705)) (node (lf 8634112179769926238370) (lf 8117450201319434911804) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 9482770506747171700928))) (node (node (node (lf 13221568645) (lf 711654507528044572) (lf 13221568645) (lf 13221568645)) (node (lf 130304812916909) (lf 9150422815860589019164) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925315) (lf 792708306576998408) (lf 1925315) (lf 1925315)) (lf 567514583058202670)) (node (node (lf 14295670941) (lf 131954280783936) (lf 14295670941) (lf 14295670941)) (node (lf 1515687) (lf 131955623821396) (lf 1515687) (lf 1515687)) (node (lf 8120967255) (lf 1071965570347876366) (lf 8120967255) (lf 8120967255)) (lf 2023639)) (node (node (lf 121506840682651) (lf 1134992877669023772) (lf 121506840682651) (lf 121506840682651)) (node (lf 103916399599773) (lf 1144046261780856928) (lf 103916399599773) (lf 103916399599773)) (node (lf 123710025162911) (lf 891800692518862880) (lf 123710025162911) (lf 123710025162911)) (lf 115457138711704186634747966)) (node (node (lf 123705863905425) (lf 139654084034686) (lf 123705863905425) (lf 123705863905425)) (node (lf 141300197630113) (lf 135802840219716) (lf 141300197630113) (lf 141300197630113)) (node (lf 1892455) (lf 107759119499332) (lf 1892455) (lf 1892455)) (lf 3522869))) (node (node (node (lf 21991843241990) (lf 878307491057238046) (lf 21991843241990) (lf 21991843241990)) (node (lf 16040583343) (lf 1135039057962696732) (lf 16040583343) (lf 16040583343)) (node (lf 6375989263) (lf 8707863076682223829000) (lf 6375989263) (lf 6375989263)) (lf 132507192107185)) (node (node (lf 10671546503) (lf 1035944475614822484) (lf 10671546503) (lf 10671546503)) (node (lf 4362543145) (lf 8486313017503677579310) (lf 4362543145) (lf 4362543145)) (node (lf 14832853147) (lf 1153043558988234766) (lf 14832853147) (lf 14832853147)) (lf 16980599019)) (node (node (lf 34636696870927) (lf 98967590404148) (lf 34636696870927) (lf 34636696870927)) (node (lf 9298023808193998979228) (lf 999897532694511624) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 53332690051105) (lf 1062937480238268448) (lf 53332690051105) (lf 53332690051105)) (lf 70927023841401)) (node (node (lf 3489988642) (lf 7895963151853741735960) (lf 3489988642) (lf 3489988642)) (node (lf 1613893) (lf 122052099571763) (lf 1613893) (lf 1613893)) (node (lf 66527500754985) (lf 108858631127110) (lf 66527500754985) (lf 66527500754985)) (lf 3408231))) (node (node (node (lf 7379454313395251101828) (lf 107214464712756) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318390276241) (lf 1035922483570327592) (lf 97318390276241) (lf 97318390276241)) (node (lf 14698602707) (lf 87967909806094) (lf 14698602707) (lf 14698602707)) (lf 2056419)) (node (node (lf 12416393353) (lf 1144039662764933220) (lf 12416393353) (lf 12416393353)) (node (lf 67624059232283) (lf 1080987068756918336) (lf 67624059232283) (lf 67624059232283)) (node (lf 123709890978005) (lf 846761397710192666) (lf 123709890978005) (lf 123709890978005)) (lf 68727329235005)) (node (node (lf 999903581619609754) (lf 864793392700719162) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 12819325103) (lf 6979739662) (lf 12819325103) (lf 12819325103)) (node (lf 70925010214945) (lf 96764003221552) (lf 70925010214945) (lf 70925010214945)) (lf 141304358969585)) (node (node (lf 15503515783) (lf 8265006119719660945432) (lf 15503515783) (lf 15503515783)) (node (lf 459410047710543878) (lf 140754065293392) (lf 459410047710543878) (lf 459410047710543878)) (node (lf 16846282987) (lf 1071977664975962192) (lf 16846282987) (lf 16846282987)) (lf 3539325)))) (node (node (node (node (lf 1106053) (lf 136352529252472) (lf 1106053) (lf 1106053)) (node (lf 101166882300040) (lf 810742501396086812) (lf 101166882300040) (lf 101166882300040)) (node (lf 745551) (lf 1062924286097997832) (lf 745551) (lf 745551)) (node (lf 139104127590573) (lf 1062971565098729566) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1269907) (lf 1144021519816441908) (lf 1269907) (lf 1269907)) (node (lf 1532083) (lf 1135006073687605300) (lf 1532083) (lf 1532083)) (node (lf 122609976631495) (lf 107757508788238) (lf 122609976631495) (lf 122609976631495)) (lf 16980549813)) (node (node (lf 33537319477275) (lf 783712106733486108) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723839311901) (lf 9150548947436481200212) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332690001951) (lf 792721500716531744) (lf 53332690001951) (lf 53332690001951)) (lf 139104664395965)) (node (node (lf 88521357598865) (lf 131955623592020) (lf 88521357598865) (lf 88521357598865)) (node (lf 96718788228421268288241696) (lf 103362079621180) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 59930430971973) (lf 990895278289190972) (lf 59930430971973) (lf 59930430971973)) (lf 9482761497348356702400))) (node (node (node (lf 1543577607) (lf 878300893853155356) (lf 1543577607) (lf 1543577607)) (node (lf 61026184060967) (lf 1026930676673052700) (lf 61026184060967) (lf 61026184060967)) (node (lf 15906480325) (lf 8117450172732132589576) (lf 15906480325) (lf 15906480325)) (lf 140203907735783)) (node (node (lf 954862087519273106) (lf 1144021520621748288) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 1466535) (lf 1026943871886327904) (lf 1466535) (lf 1466535)) (node (lf 6510256153) (lf 6979977230) (lf 6510256153) (lf 6510256153)) (lf 8121032761)) (node (node (lf 12684894365) (lf 864777999537930270) (lf 12684894365) (lf 12684894365)) (node (lf 106115557073053) (lf 1135043461646352504) (lf 106115557073053) (lf 106115557073053)) (node (lf 140202699579599) (lf 87967910199328) (lf 140202699579599) (lf 140202699579599)) (lf 141304358985967)) (node (node (lf 8264866511433774596240) (lf 774704908015468568) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 9445602264933595480224) (lf 135802974240838) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 61029808365639) (lf 8191345268403510935620) (lf 61029808365639) (lf 61029808365639)) (lf 3473719))) (node (node (node (lf 92918464454791) (lf 1116999920575774750) (lf 92918464454791) (lf 92918464454791)) (node (lf 35187660800040) (lf 8486313008707584557086) (lf 35187660800040) (lf 35187660800040)) (node (lf 16040845519) (lf 1152996279988322312) (lf 16040845519) (lf 16040845519)) (lf 132507124990128)) (node (node (lf 1253401) (lf 131955758227542) (lf 1253401) (lf 1253401)) (node (lf 8120639513) (lf 1080969475765305396) (lf 8120639513) (lf 8120639513)) (node (lf 14698569883) (lf 1071986461069115406) (lf 14698569883) (lf 14698569883)) (lf 17114816731)) (node (node (lf 86441664369572614550798358) (lf 125355869470820) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4362592287) (lf 98418102239246) (lf 4362592287) (lf 4362592287)) (node (lf 70925010329681) (lf 846773492338098224) (lf 70925010329681) (lf 70925010329681)) (lf 70927023808577)) (node (node (lf 1368103) (lf 1026915283241828376) (lf 1368103) (lf 1368103)) (node (lf 125907840344261) (lf 6979977267) (lf 125907840344261) (lf 125907840344261)) (node (lf 65977744932904) (lf 8191345269503022563398) (lf 65977744932904) (lf 65977744932904)) (lf 3391859))) (node (node (node (lf 43432789794823) (lf 125357413204068) (lf 43432789794823) (lf 43432789794823)) (node (lf 132503030833297) (lf 8486313014205142695976) (lf 132503030833297) (lf 132503030833297)) (node (lf 1744981) (lf 882802288551657486) (lf 1744981) (lf 1744981)) (lf 1859763)) (node (node (lf 32437673631771) (lf 1144040762276560998) (lf 32437673631771) (lf 32437673631771)) (node (lf 105016045559963) (lf 1008923977697722454) (lf 105016045559963) (lf 105016045559963)) (node (lf 139103053766813) (lf 882790196339834906) (lf 139103053766813) (lf 139103053766813)) (lf 114852675792889672658288700)) (node (node (lf 18144022470681) (lf 109964048859200) (lf 18144022470681) (lf 18144022470681)) (node (lf 17114325167) (lf 135800021450778) (lf 17114325167) (lf 17114325167)) (node (lf 141302345474209) (lf 990888682024828976) (lf 141302345474209) (lf 141302345474209)) (lf 141304358772929)) (node (node (lf 7046766631) (lf 7896161310237346398232) (lf 7046766631) (lf 7046766631)) (node (lf 127008023060679) (lf 1071977669606621276) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941613) (lf 1071978764487606352) (lf 1941613) (lf 1941613)) (lf 3441023)))) (node (node (node (node (lf 1204359) (lf 107213927677976) (lf 1204359) (lf 1204359)) (node (lf 102266259734690) (lf 1035922482765021212) (lf 102266259734690) (lf 102266259734690)) (node (lf 1695949) (lf 8117261021547782684680) (lf 1695949) (lf 1695949)) (lf 8855504637150434525356)) (node (node (lf 10537345171) (lf 1116999922454822970) (lf 10537345171) (lf 10537345171)) (node (lf 4094107701) (lf 131954281644096) (lf 4094107701) (lf 4094107701)) (node (lf 1108007568553951430) (lf 1062957271447273486) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 9298276040562678857908)) (node (node (lf 51131384569883) (lf 109961632940060) (lf 51131384569883) (lf 51131384569883)) (node (lf 558479892791328796) (lf 9150593984532266614870) (lf 558479892791328796) (lf 558479892791328796)) (node (lf 4649011904371877396558) (lf 846764696245076000) (lf 4649011904371877396558) (lf 4649011904371877396558)) (lf 9445872513900345000124)) (node (node (lf 123705863954577) (lf 131956428898400) (lf 123705863954577) (lf 123705863954577)) (node (lf 141300197744817) (lf 1112510066856788028) (lf 141300197744817) (lf 141300197744817)) (node (lf 130307497681093) (lf 1071960072789819452) (lf 130307497681093) (lf 130307497681093)) (lf 3490077))) (node (node (node (lf 2617368583) (lf 109964250284060) (lf 2617368583) (lf 2617368583)) (node (lf 61026049777679) (lf 1080981568782778396) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436465223) (lf 999873890375827464) (lf 5436465223) (lf 5436465223)) (lf 140203773452463)) (node (node (lf 2080579607) (lf 125357748936804) (lf 2080579607) (lf 2080579607)) (node (lf 2023615) (lf 1117018063457157220) (lf 2023615) (lf 2023615)) (node (lf 1794139) (lf 999920069864292366) (lf 1794139) (lf 1794139)) (lf 1153058410315284664)) (node (node (lf 990895282853224602) (lf 1116979578671136798) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 139100905971885) (lf 806229004821676040) (lf 139100905971885) (lf 139100905971885)) (node (lf 9371954918371161194654) (lf 8191345248612301635616) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 140204578824415)) (node (node (lf 8265006124671490523280) (lf 8264843990133075312664) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 565315) (lf 108858631045171) (lf 565315) (lf 565315)) (node (lf 131407143526599) (lf 999906876395864132) (lf 131407143526599) (lf 131407143526599)) (lf 3506491))) (node (node (node (lf 92918464454789) (lf 109964250382376) (lf 92918464454789) (lf 92918464454789)) (node (lf 106114751783085) (lf 1008916278297755678) (lf 106114751783085) (lf 106114751783085)) (node (lf 663630) (lf 846761396367736846) (lf 663630) (lf 663630)) (lf 111830139851395718072385586)) (node (node (lf 3825475609) (lf 1035951072684589152) (lf 3825475609) (lf 3825475609)) (node (lf 16711622837) (lf 1080969476167958586) (lf 16711622837) (lf 16711622837)) (node (lf 68725987057749) (lf 720660608143589402) (lf 68725987057749) (lf 68725987057749)) (lf 2072701)) (node (node (lf 122606352326811) (lf 138550009004156) (lf 122606352326811) (lf 122606352326811)) (node (lf 8523341883) (lf 135802839924750) (lf 8523341883) (lf 8523341883)) (node (lf 8657838173) (lf 9445615768031868780592) (lf 8657838173) (lf 8657838173)) (lf 70926889394241)) (node (node (lf 11342766243) (lf 1144008873553674264) (lf 11342766243) (lf 11342766243)) (node (lf 125908377247941) (lf 135805524607056) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315742819) (lf 999907975907491910) (lf 7315742819) (lf 7315742819)) (lf 3408249))) (node (node (node (lf 42884040736783) (lf 138551552737404) (lf 42884040736783) (lf 42884040736783)) (node (lf 132504104607889) (lf 1026930677478359080) (lf 132504104607889) (lf 132504104607889)) (node (lf 121510330785989) (lf 999895880608120846) (lf 121510330785989) (lf 121510330785989)) (lf 8121131093)) (node (node (lf 405355854314045467) (lf 1135043458626453624) (lf 405355854314045467) (lf 405355854314045467)) (node (lf 12819325083) (lf 1117015866312949856) (lf 12819325083) (lf 12819325083)) (node (lf 139103322218653) (lf 999883785980477466) (lf 139103322218653) (lf 139103322218653)) (lf 141304224768189)) (node (node (lf 53328528793625) (lf 131954281414720) (lf 53328528793625) (lf 53328528793625)) (node (lf 70922862583857) (lf 98417028759584) (lf 70922862583857) (lf 70922862583857)) (node (lf 140752589668512) (lf 999895881279586352) (lf 140752589668512) (lf 140752589668512)) (lf 141304224686305)) (node (node (lf 3825541129) (lf 8265105198911463276568) (lf 3825541129) (lf 3825541129)) (node (lf 7896134315035445444742) (lf 135804585050206) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8322392170) (lf 140746079141968) (lf 8322392170) (lf 8322392170)) (lf 86871082819614)))) (node (node (node (node (lf 1597587) (lf 1008913529116033048) (lf 1597587) (lf 1597587)) (node (lf 128655344124066) (lf 1080959578549895196) (lf 128655344124066) (lf 128655344124066)) (node (lf 1695939) (lf 720650712538939400) (lf 1695939) (lf 1695939)) (lf 1957999)) (node (node (lf 12147990681) (lf 963877535526600768) (lf 12147990681) (lf 12147990681)) (node (lf 1098981675520925874) (lf 16107765932) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 9076798001593970114710) (lf 990900775847247886) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 974935)) (node (node (lf 6241624093) (lf 1026906486611935260) (lf 6241624093) (lf 6241624093)) (node (lf 106115557187741) (lf 1080989269927690336) (lf 106115557187741) (lf 106115557187741)) (node (lf 140202833862875) (lf 882793494874718240) (lf 140202833862875) (lf 140202833862875)) (lf 2089087)) (node (node (lf 106113677893777) (lf 131956697333860) (lf 106113677893777) (lf 106113677893777)) (node (lf 141300197728417) (lf 107764152664132) (lf 141300197728417) (lf 141300197728417)) (node (lf 129757741859012) (lf 8781541999571487998020) (lf 129757741859012) (lf 129757741859012)) (lf 3440943))) (node (node (node (lf 13355786375) (lf 131954482839580) (lf 13355786375) (lf 13355786375)) (node (lf 12819243183) (lf 9150593952646429409308) (lf 12819243183) (lf 12819243183)) (node (lf 6375989319) (lf 1152996279988125704) (lf 6375989319) (lf 6375989319)) (lf 9372026984762365821102)) (node (node (lf 10671562903) (lf 138551888470140) (lf 10671562903) (lf 10671562903)) (node (lf 1515577) (lf 139654084264062) (lf 1515577) (lf 1515577)) (node (lf 6376087579) (lf 1153042459476590606) (lf 6376087579) (lf 6376087579)) (lf 8523849851)) (node (node (lf 18144022421519) (lf 109962438246440) (lf 18144022421519) (lf 18144022421519)) (node (lf 9298023808194401697964) (lf 74772159815688) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1843297) (lf 9445723845626832846880) (lf 1843297) (lf 1843297)) (lf 9445881521099733975230)) (node (node (lf 15235080355) (lf 8264852997332330070040) (lf 15235080355) (lf 15235080355)) (node (lf 1614019) (lf 120952453726259) (lf 1614019) (lf 1614019)) (node (lf 1108012517094375590) (lf 8781713136357328388164) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3522881))) (node (node (node (lf 110512261177481) (lf 131954482937896) (lf 110512261177481) (lf 110512261177481)) (node (lf 106114751783057) (lf 9371954882630858309662) (lf 106114751783057) (lf 106114751783057)) (node (lf 5839167571) (lf 846764694902669326) (lf 5839167571) (lf 5839167571)) (lf 2007251)) (node (node (lf 10268893321) (lf 1144037463741677664) (lf 10268893321) (lf 10268893321)) (node (lf 12416524441) (lf 9298167921729048674362) (lf 12416524441) (lf 12416524441)) (node (lf 432396697558745116) (lf 792718202181648410) (lf 432396697558745116) (lf 432396697558745116)) (lf 70926889492573)) (node (node (lf 122608365592731) (lf 131953073455150) (lf 122608365592731) (lf 122608365592731)) (node (lf 12953575611) (lf 12013142030) (lf 12953575611) (lf 12953575611)) (node (lf 70925010313249) (lf 8707755012281399296048) (lf 70925010313249) (lf 70925010313249)) (lf 141304359002361)) (node (node (lf 11745419427) (lf 8264979098121896673304) (lf 11745419427) (lf 11745419427)) (node (lf 8412670172895966150788) (lf 135805658841168) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906726115) (lf 9445795924111591833670) (lf 15906726115) (lf 15906726115)) (lf 3375485))) (node (node (node (lf 11812348040) (lf 1116999921649516590) (lf 11812348040) (lf 11812348040)) (node (lf 8855301943827497320592) (lf 1080981569588084776) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14832804037) (lf 882808885621522446) (lf 14832804037) (lf 14832804037)) (lf 8389566517)) (node (node (lf 120409073901723) (lf 756688309945958424) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738222026805) (lf 131956832010342) (lf 35738222026805) (lf 35738222026805)) (node (lf 9298167940976811344076) (lf 1153006175592775706) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 141304224719085)) (node (node (lf 53330676293661) (lf 117661167124566) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738221944865) (lf 98418102501424) (lf 35738221944865) (lf 35738221944865)) (node (lf 15504023779) (lf 1153018270220877872) (lf 15504023779) (lf 15504023779)) (lf 141303956250817)) (node (node (lf 57727649128457) (lf 9150593950447406153752) (lf 57727649128457) (lf 57727649128457)) (node (lf 110514274869385) (lf 693629111150690312) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104396091627) (lf 999920070535397468) (lf 139104396091627) (lf 139104396091627)) (lf 107214061830190))))) (node (node (node (node (node (lf 286739) (lf 125357412974692) (lf 286739) (lf 286739)) (node (lf 96768366002312) (lf 9371657643955939688476) (lf 96768366002312) (lf 96768366002312)) (node (lf 13490503816) (lf 990866690986328072) (lf 13490503816) (lf 13490503816)) (node (lf 132507057823917) (lf 8781713149551467921500) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1812127763) (lf 131954483036212) (lf 1812127763) (lf 1812127763)) (node (lf 417827) (lf 131953073684526) (lf 417827) (lf 417827)) (node (lf 5839151175) (lf 1062952873400696846) (lf 5839151175) (lf 5839151175)) (lf 16712114357)) (node (node (lf 981886983952621714) (lf 711654512695427100) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 68723570860061) (lf 1144050658216755320) (lf 68723570860061) (lf 68723570860061)) (node (lf 9298167940976408625308) (lf 1153006175592972314) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 141304224522429)) (node (node (lf 432380750814494744) (lf 136352864796792) (lf 432380750814494744) (lf 432380750814494744)) (node (lf 70922862469153) (lf 891816085010481203) (lf 70922862469153) (lf 70922862469153)) (node (lf 1876069) (lf 882808888037507132) (lf 1876069) (lf 1876069)) (lf 9482770506747171569856))) (node (node (node (lf 1613957) (lf 878288799225069596) (lf 1613957) (lf 1613957)) (node (lf 129754989985965) (lf 8265006121918684200988) (lf 129754989985965) (lf 129754989985965)) (node (lf 1925339) (lf 8117360100739585015816) (lf 1925339) (lf 1925339)) (lf 567514582789767214)) (node (node (lf 14295670917) (lf 131954483134528) (lf 14295670917) (lf 14295670917)) (node (lf 1515671) (lf 1117009267364134996) (lf 1515671) (lf 1515671)) (node (lf 6510272537) (lf 1153030364848504846) (lf 6510272537) (lf 6510272537)) (lf 2039929)) (node (node (lf 12684861595) (lf 1144000076923781148) (lf 12684861595) (lf 12684861595)) (node (lf 139100906021021) (lf 9372063005305799114848) (lf 139100906021021) (lf 139100906021021)) (node (lf 123710025097375) (lf 9445624766435030515744) (lf 123710025097375) (lf 123710025097375)) (lf 115457138711704186634616894)) (node (node (lf 123708011454617) (lf 1135043455203901560) (lf 123708011454617) (lf 123708011454617)) (node (lf 7121298999747529801888) (lf 108857020432435) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 57731273482311) (lf 1062957271447371844) (lf 57731273482311) (lf 57731273482311)) (lf 3359031))) (node (node (node (lf 1610686470) (lf 109964250300446) (lf 1610686470) (lf 1610686470)) (node (lf 1071961176731410598) (lf 9298275991627431346204) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7449731087) (lf 8781650052977196253192) (lf 7449731087) (lf 7449731087)) (lf 141303419363505)) (node (node (lf 14429708439) (lf 1117009268907638868) (lf 14429708439) (lf 14429708439)) (node (lf 4362543129) (lf 8486511175887282241582) (lf 4362543129) (lf 4362543129)) (node (lf 14967070931) (lf 129749620686862) (lf 14967070931) (lf 14967070931)) (lf 16980599003)) (node (node (lf 52228882915343) (lf 105564660170816) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564735) (lf 1112511162878771208) (lf 1564735) (lf 1564735)) (node (lf 6510338129) (lf 1153009474127855648) (lf 6510338129) (lf 6510338129)) (lf 70927023841377)) (node (node (lf 6711214114) (lf 8264898033328603856920) (lf 6711214114) (lf 6711214114)) (node (lf 54981219098690) (lf 122057803939920) (lf 54981219098690) (lf 54981219098690)) (node (lf 66527500738601) (lf 1062958370958999622) (lf 66527500738601) (lf 66527500738601)) (lf 3457383))) (node (node (node (lf 7379454317793297612932) (lf 107215270019136) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 132503030833321) (lf 131952939434024) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430134419) (lf 1062937480237678606) (lf 14430134419) (lf 14430134419)) (lf 2056403)) (node (node (lf 101715631349897) (lf 131956831969382) (lf 101715631349897) (lf 101715631349897)) (node (lf 11585104751533025091634) (lf 1117024661869101120) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 139103322218715) (lf 8117414153830718210074) (lf 139103322218715) (lf 139103322218715)) (lf 68726792364093)) (node (node (lf 999903581619609750) (lf 109963646206010) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 12819325087) (lf 12013338638) (lf 12819325087) (lf 12819325087)) (node (lf 141302345490653) (lf 1062946276331094064) (lf 141302345490653) (lf 141302345490653)) (lf 141304358969537)) (node (node (lf 8486285992611741450374) (lf 963880281621315608) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 459414445757054982) (lf 999920069864292403) (lf 459414445757054982) (lf 459414445757054982)) (node (lf 1958123) (lf 1153042459476590672) (lf 1958123) (lf 1958123)) (lf 3359103)))) (node (node (node (node (lf 1204357) (lf 138551552508028) (lf 1204357) (lf 1204357)) (node (lf 11745468579) (lf 837764099160358940) (lf 11745468579) (lf 11745468579)) (node (lf 876623) (lf 1071931485486956552) (lf 876623) (lf 876623)) (node (lf 139104127393965) (lf 1071978764487688286) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1728659) (lf 878307492936286266) (lf 1728659) (lf 1728659)) (node (lf 1466531) (lf 864793394579767354) (lf 1466531) (lf 1466531)) (node (lf 122609976631447) (lf 990899676335603726) (lf 122609976631447) (lf 122609976631447)) (lf 16443547861)) (node (node (lf 51129505521691) (lf 810733704497758236) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723570810909) (lf 9150593983432754987092) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825498701855) (lf 8707655924293503942688) (lf 69825498701855) (lf 69825498701855)) (lf 139104127525053)) (node (node (lf 106113677910169) (lf 1008923973939626070) (lf 106113677910169) (lf 106113677910169)) (node (lf 96718788228421268288176160) (lf 135802303152188) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7315726437) (lf 999902477678149692) (lf 7315726437) (lf 7315726437)) (lf 3547567))) (node (node (node (lf 2617319431) (lf 878304192388087836) (lf 2617319431) (lf 2617319431)) (node (lf 34637904994319) (lf 131954818383900) (lf 34637904994319) (lf 34637904994319)) (node (lf 15906611405) (lf 9445615746041636225032) (lf 15906611405) (lf 15906611405)) (lf 132507192058031)) (node (node (lf 954862087250788484) (lf 116561655914580) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1466519) (lf 131956429127776) (lf 1466519) (lf 1466519)) (node (lf 8120868889) (lf 129749620490254) (lf 8120868889) (lf 8120868889)) (lf 113643749955258445950943288)) (node (node (lf 14832378013) (lf 109961767157790) (lf 14832378013) (lf 14832378013)) (node (lf 139101174472877) (lf 1144050660901109880) (lf 139101174472877) (lf 139101174472877)) (node (lf 140202699579551) (lf 1062937480238071840) (lf 140202699579551) (lf 140202699579551)) (lf 141304358985951)) (node (node (lf 8265006124671624773784) (lf 6862891440528599253016) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 9445602264933327044768) (lf 990900775847247923) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 108203214782563847118798886) (lf 990899677141106756) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3522871))) (node (node (node (lf 110510650499207) (lf 1144021518340046878) (lf 110510650499207) (lf 110510650499207)) (node (lf 3288711208) (lf 9150395795362336374814) (lf 3288711208) (lf 3288711208)) (node (lf 130856783569094) (lf 8781713103371979554824) (lf 130856783569094) (lf 130856783569094)) (lf 1153054011731837104)) (node (node (lf 2214797335) (lf 1117010368419266646) (lf 2214797335) (lf 2214797335)) (node (lf 12953526453) (lf 1080987067951611956) (lf 12953526453) (lf 12953526453)) (node (lf 16846119067) (lf 1153051255569743886) (lf 16846119067) (lf 16846119067)) (lf 17114816699)) (node (node (lf 86441664369572614550765582) (lf 126455381098598) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8523358271) (lf 107756703342606) (lf 8523358271) (lf 8523358271)) (node (lf 53332689952801) (lf 882802289357127728) (lf 53332689952801) (lf 53332689952801)) (lf 70927023611969)) (node (node (lf 3154452519) (lf 131952939302936) (lf 3154452519) (lf 3154452519)) (node (lf 125908377215173) (lf 12013338704) (lf 125908377215173) (lf 125908377215173)) (node (lf 65977744916520) (lf 8707854103567829532742) (lf 65977744916520) (lf 65977744916520)) (lf 3424627))) (node (node (node (lf 25290780827654) (lf 126456924831846) (lf 25290780827654) (lf 25290780827654)) (node (lf 106114751733905) (lf 8264979106917989695528) (lf 106114751733905) (lf 106114751733905)) (node (lf 6241820755) (lf 891809487940616206) (lf 6241820755) (lf 6241820755)) (lf 9224480056518695862450)) (node (node (lf 50029859659795) (lf 136355549569144) (lf 50029859659795) (lf 50029859659795)) (node (lf 12685107355) (lf 131955758268502) (lf 12685107355) (lf 12685107355)) (node (lf 139103322218709) (lf 8707745992987516633114) (lf 139103322218709) (lf 139103322218709)) (lf 114852565098911132447113276)) (node (node (lf 35736342749213) (lf 954868683783176256) (lf 35736342749213) (lf 35736342749213)) (node (lf 17114325151) (lf 84669375078426) (lf 17114325151) (lf 17114325151)) (node (lf 140752589668572) (lf 8707854091473201627184) (lf 140752589668572) (lf 140752589668572)) (lf 141304224751857)) (node (node (lf 3825606697) (lf 8265096191712208519192) (lf 3825606697) (lf 3825606697)) (node (lf 118210990497927) (lf 1153042459476590643) (lf 118210990497927) (lf 118210990497927)) (node (lf 68726792478821) (lf 1153043558988234832) (lf 68726792478821) (lf 68726792478821)) (lf 3539327)))) (node (node (node (node (lf 1335431) (lf 878307490654584856) (lf 1335431) (lf 1335431)) (node (lf 128654538801314) (lf 131952939335708) (lf 128654538801314) (lf 128654538801314)) (node (lf 1679555) (lf 8191047997842755108872) (lf 1679555) (lf 1679555)) (lf 9298240007368015970476)) (node (node (lf 12147957907) (lf 1144021520219095098) (lf 12147957907) (lf 12147957907)) (node (lf 11363716799950966136882) (lf 1116998272247857216) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1108007568553951382) (lf 1071964470836232206) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 991351)) (node (node (lf 4093911069) (lf 954848892573876252) (lf 4093911069) (lf 4093911069)) (node (lf 558481542260097052) (lf 1080989269256601686) (lf 558481542260097052) (lf 558481542260097052)) (node (lf 3542202753600629358622) (lf 8117414157129253093408) (lf 3542202753600629358622) (lf 3542202753600629358622)) (lf 9445872513899808129212)) (node (node (lf 123708011454623) (lf 1117015862554853472) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197744801) (lf 999902477677985843) (lf 141300197744801) (lf 141300197744801)) (node (lf 134706081079493) (lf 1153024867290447932) (lf 134706081079493) (lf 134706081079493)) (lf 3359007))) (node (node (node (lf 4764852231) (lf 954870333855924252) (lf 4764852231) (lf 4764852231)) (node (lf 61027123585039) (lf 9150548916650155622428) (lf 61027123585039) (lf 61027123585039)) (node (lf 6376005711) (lf 74773770665992) (lf 6376005711) (lf 6376005711)) (lf 9372026984762366017742)) (node (node (lf 5838675991) (lf 126457260564582) (lf 5838675991) (lf 5838675991)) (node (lf 1368215) (lf 1117019162968784998) (lf 1368215) (lf 1368215)) (node (lf 6376104027) (lf 120953259130894) (lf 6376104027) (lf 6376104027)) (lf 136905708437688)) (node (node (lf 1302559) (lf 1134993977180651550) (lf 1302559) (lf 1302559)) (node (lf 139100905971869) (lf 1112473779482869768) (lf 139100905971869) (lf 139100905971869)) (node (lf 9371954918371161129118) (lf 990879885931806752) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 140203773386943)) (node (node (lf 1335331) (lf 1080949682676662296) (lf 1335331) (lf 1335331)) (node (lf 581699) (lf 135802974437446) (lf 581699) (lf 581699)) (node (lf 131407143297191) (lf 8707863109667572662340) (lf 131407143297191) (lf 131407143297191)) (lf 3522875))) (node (node (node (lf 110510650499205) (lf 1008913530189774888) (lf 110510650499205) (lf 110510650499205)) (node (lf 106114751783081) (lf 8265105202209998159902) (lf 106114751783081) (lf 106114751783081)) (node (lf 6443114574) (lf 891797393312530446) (lf 6443114574) (lf 6443114574)) (lf 2023669)) (node (node (lf 3825410057) (lf 131956429316192) (lf 3825410057) (lf 3825410057)) (node (lf 12953526441) (lf 8486511182484352008250) (lf 12953526441) (lf 12953526441)) (node (lf 68725987057693) (lf 8117288053041151606810) (lf 68725987057693) (lf 68725987057693)) (lf 70926889607261)) (node (node (lf 122606352326807) (lf 139649520631934) (lf 122606352326807) (lf 122606352326807)) (node (lf 4228243487) (lf 108863664209934) (lf 4228243487) (lf 4228243487)) (node (lf 6510321697) (lf 891809488611885104) (lf 6510321697) (lf 6510321697)) (lf 70926620958785)) (node (node (lf 11745435815) (lf 6862999526919656341528) (lf 11745435815) (lf 11745435815)) (node (lf 7822338331541218279556) (lf 130849266335795) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8255283307) (lf 8781650087062056714310) (lf 8255283307) (lf 8255283307)) (lf 3424633))) (node (node (node (lf 351306061715726342) (lf 878307492130979886) (lf 351306061715726342) (lf 351306061715726342)) (node (lf 7084346957107568115856) (lf 1035937876733116456) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14832804051) (lf 96764002959374) (lf 14832804051) (lf 14832804051)) (lf 8121131061)) (node (node (lf 405355854179819538) (lf 1144050657881211000) (lf 405355854179819538) (lf 405355854179819538)) (node (lf 16845856923) (lf 1035953272043389028) (lf 16845856923) (lf 16845856923)) (node (lf 121510330736797) (lf 84669375315994) (lf 121510330736797) (lf 121510330736797)) (lf 139105067180253)) (node (node (lf 53330676293663) (lf 1116998270368809024) (lf 53330676293663) (lf 53330676293663)) (node (lf 70922862583841) (lf 135800424103968) (lf 70922862583841) (lf 70922862583841)) (node (lf 140752589652128) (lf 8707863098672456384560) (lf 140752589652128) (lf 140752589652128)) (lf 141304224686273)) (node (node (lf 7046897705) (lf 1080981568514342936) (lf 7046897705) (lf 7046897705)) (node (lf 8486430125394151096454) (lf 1062971565098647603) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68177036656740) (lf 1071986461069115472) (lf 68177036656740) (lf 68177036656740)) (lf 107212988088350)))) (node (node (node (node (lf 1597603) (lf 1035935126880305176) (lf 1597603) (lf 1597603)) (node (lf 12685025453) (lf 8486313007608072929308) (lf 12685025453) (lf 12685025453)) (node (lf 1794255) (lf 720650714149552136) (lf 1794255) (lf 1794255)) (lf 61030076833839)) (node (node (lf 14295474329) (lf 1008913531800387648) (lf 14295474329) (lf 14295474329)) (node (lf 93696104730989123072213014) (lf 136352865026168) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6510272597) (lf 999907975236206606) (lf 6510272597) (lf 6510272597)) (lf 2040055)) (node (node (lf 10478164998020239958042) (lf 1035913685866692636) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 103916399665325) (lf 9150621011627589025888) (lf 103916399665325) (lf 103916399665325)) (node (lf 123710025195679) (lf 8707745996286051516448) (lf 123710025195679) (lf 123710025195679)) (lf 70927023726687)) (node (node (lf 123705863938193) (lf 131956831551590) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115288670369) (lf 107760126132292) (lf 106115288670369) (lf 106115288670369)) (node (lf 134155788370116) (lf 9445624786226239815748) (lf 134155788370116) (lf 134155788370116)) (lf 3375413))) (node (node (node (lf 13355901063) (lf 1116999920441557020) (lf 13355901063) (lf 13355901063)) (node (lf 16040468655) (lf 9150611967044938924060) (lf 16040468655) (lf 16040468655)) (node (lf 7449731143) (lf 990866691792273416) (lf 7449731143) (lf 7449731143)) (lf 9372026984762097385646)) (node (node (lf 14429659287) (lf 139651400097918) (lf 14429659287) (lf 14429659287)) (node (lf 4362543157) (lf 1135043457082949752) (lf 4362543157) (lf 4362543157)) (node (lf 14967087323) (lf 122052770775054) (lf 14967087323) (lf 14967087323)) (lf 8389615675)) (node (node (lf 34636831121423) (lf 1008898685172187176) (lf 34636831121423) (lf 34636831121423)) (node (lf 9298023808194401697948) (lf 98415418146824) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 6510338141) (lf 999887085186564128) (lf 6510338141) (lf 6510338141)) (lf 9445881518900173848766)) (node (node (lf 1859747) (lf 9297870665461944008728) (lf 1859747) (lf 1859747)) (node (lf 1630403) (lf 120958292295760) (lf 1630403) (lf 1630403)) (node (lf 9076870067985174806694) (lf 9445795923012080205892) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3547567))) (node (node (node (lf 110512261243017) (lf 1116999921246863400) (lf 110512261243017) (lf 110512261243017)) (node (lf 132504104607919) (lf 9150611968144450551838) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430150867) (lf 882793492458504206) (lf 14430150867) (lf 14430150867)) (lf 2007219)) (node (node (lf 88520954929289) (lf 1035953271707844708) (lf 88520954929289) (lf 88520954929289)) (node (lf 16711622825) (lf 9150620990736868098106) (lf 16711622825) (lf 16711622825)) (node (lf 558499136593936412) (lf 8707655920994969059354) (lf 558499136593936412) (lf 558499136593936412)) (lf 70926889492541)) (node (node (lf 855771900802187414) (lf 837768496401563700) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12953575599) (lf 7986610190) (lf 12953575599) (lf 12953575599)) (node (lf 8657838161) (lf 9445624775231123537968) (lf 8657838161) (lf 8657838161)) (lf 141304359002353)) (node (node (lf 15503515811) (lf 8486340027006813945880) (lf 15503515811) (lf 15503515811)) (node (lf 1630279) (lf 140746078945331) (lf 1630279) (lf 1630279)) (node (lf 16846266603) (lf 999920069864292432) (lf 16846266603) (lf 16846266603)) (lf 3391869))) (node (node (node (lf 11812470929) (lf 1135014320159031342) (lf 11812470929) (lf 11812470929)) (node (lf 8855301943827497287824) (lf 8486511172588747358248) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 16443482325) (lf 891816085010481166) (lf 16443482325) (lf 16443482325)) (lf 7852564533)) (node (node (lf 837756402579759250) (lf 864774701003046936) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35738222026781) (lf 1117019164847833190) (lf 35738222026781) (lf 35738222026781)) (node (lf 8265136760400524181660) (lf 8191345245313766752282) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 141304224719069)) (node (node (lf 53330676293657) (lf 123158725263456) (lf 53330676293657) (lf 53330676293657)) (node (lf 70922862567473) (lf 135801497845808) (lf 70922862567473) (lf 70922862567473)) (node (lf 15772459235) (lf 9445795912016963928112) (lf 15772459235) (lf 15772459235)) (lf 141303956119745)) (node (node (lf 97318121824393) (lf 1080989265095852056) (lf 97318121824393) (lf 97318121824393)) (node (lf 13490503876) (lf 720650709317566472) (lf 13490503876) (lf 13490503876)) (node (lf 139104127639781) (lf 8781650099156684619868) (lf 139104127639781) (lf 139104127639781)) (lf 107214867136570))))))
set_option maxRecDepth 524288 in
private def p28958 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e74220843504923d442b383ad195e318c03f8cb3022e0df448986df09ea25e27a8c441087a10d4655479d88161e742208435081e32bc72cccb30dbe17d23cec40b088210d472c8cae84730a7c3ce82389cb3103c72c85f49e7b161c2f94e598daa102c21f8441087a10d42198e5916c232ac65884bf1e79396622084350856323472c8cac9e9f155c26e4f4d8ac6061263fc13b0a96034c0c1440b8816362c21d8c7e9e0310ac7804f4b819a06ca7a4c4711d353c6e1be81171e353c061de8f0109f93d1e23d84750bc53d1623e8f43877a3d0a734c0bd1cd139662078e589e87009c1ee4f0188f611d47804e998d4a3a627a0c3c30bd210a279fc1bf00413abe25f8eae9e03178c2144e978d4a3a5a2f1c5e50bc619ba205cf0108163cfc6e386e71b813cfe780840b0876328c3738c9c9e6f0df40c2440b88163cdc6e1844519353cde21d8437193d102e79b8f010daa12fc79f8dc70dbe372c2b384fd08da102c23e83c91b313cfe21d8ca3087610e425f8f371e021b5421986df16b2329465385671e7b3bdc39884fd1d3214c279bc40f08563cf421d8f371b8d3cf6651842b081e322c72c8ca09e77089c4a34f399bae37242218dc29baf10e421b8dd69e6f366479ac5930be53cce09784fe9e6307f40244f2f8996040a796c1bf04393b562b58ed49e571cdc29b4f298cb6199438c4f278e6218f2792c6810e313c8e2b48f21885639b278fc3c30cdd3c7625f8efa9e37152c06981889e330b641d34f178a86137a78ac2d707513c4e07282ba9e1f03840314f019e023c3a788c37104a13c3e7728dc69e1b11b42704f01881e10ec7804f0b81c202aa784c5e7044e0862783c1f100913c162f3863c9e07179c10e801f08513c062fa8ca29dff04542a984de9dfb158422d4efb8bce10a277cc1f104a53bde25f87310ace14da77ac11b09bd3bce2b2845a9de3023438d4eef85c63bb62f3821c9dd7157c22d4ee9811a3b9e26581009dcb103c2fa4ee38d4a1a8429d4ee18d4a1a842984edf81e600040244edd85de040a76dc63d1db3191c1134ed78c8e18f276ac7310a6d3b4e01280668deb1bd4380866e9da300f41fe83f69d9f07cc1274ecd8dce17d2765c39707460aea764c291051e0082763c5530ac234d2762c1fd049d3b0e2a98dfc9d831e3431987869d7f044c5174ebd9d7a3afc2a385531c013afe75e8de70a7e37ba75ec5490abe15546ef4e25877e389415d83f707f20754224802108ce125a75dc027085611f41eb4e4f885e393a75cc1d10b5d14e62ad845a8a6b14e420f85349d6f1b3435087690a3a1ce275ac6310c5610a2759c0c3092d39fe35083691cfd1cf6350873c9d630a9c15181689d5f15a42814ead85aa02a2755c36307513a1e19480a89ccb1a7c73246b98d3e1ae23f3ce870fcd3a0674082968d6b0b8435a4ea986c61dac1d742e9850a03b41744ea7850a0ba2752c2a70546057a751c7e90fcd1ace34f82df0d653a8625e814701e53a7e15983ae9d3b06741d64e9b876a0f2274cc0c71d2f117c24c4e95856e057a3d1c7d90f451ec63f487b09d27076c2de4e918d3e1aca747c69f0d691e96142835301da1a5c16680b50f493a361b083ae9d171a7c16f86b493f30b5c1b1827107511e960a6829f13f21e623c7c78f0f490a5e14182969d131a8436187389d0f1fa43e947d78fb21f5a0b2c6c30e2505860b082b302c93a1613686528f7b1e3c3de47c99a02042c69b47c78f921f1a3e5c69f0d0e0b5435947918f221f2c32a4e838afa16f2740c7bb0f431f843d04e7f8d9e1cf23d3c7910f4e0a7a3e1c7e90f851ee63dc83889aa70a3435086cf0cdd0a76145829c9aa3354c36e8d509cfb0d4473dc6bf05cf0a1417349d18d861cea4e5c9d10956272a38dc4c502011c5e38d86590e2d39e635280bf08be125a73bc69f0d0627ba73ac6890e3239ce332859a9ce31a7c7384e2f8d161c624fac29f1c5e1ee22d1c69f13e9167635181df0b0616ea1d8c59d0cb6168a1d6c3b105460eb2738c2df0d0a1ada737c2dd01d20adc1044b2d95ce2cb43a48b2e9cdb04bc23e84fe9cd705544e3c08d020116663478598938b27144e189c68edb1db41b1873c84170b741054e6985b2063c07443a187420e5415d4e6785620ea2732c2db0d711e763ce89f98fb21eaa1fbc3bf07ed27ce34f82df0d71083632c86670905081e10382a5041927be16f86b6939327bc4f989f9093e27f24e1c4a5093e27244e186850d61398e17086b893eb0b8435b49ef93da27d425089ee93db129425589ec9cc31a0c3584e5f818e14bc1b784970cce1cf272ec23f0c75396e1da858d079539662c685f29caf0ed472ac5930795394e0ef81dd0c7539460fc80489c9f17842144e4d837e19ba725c0e101513926263866e85db0bb40a980fe9c8f08cc0394e45899610a2721c1d5040939060f88e3f8062012235ac6810d6938f60f98591038d38ee11089489c7301940318e3785ba081271ac2d9075d38ce3f087cc9c630a7c3cf8e2f8fd21e9a716c03700e5026e1b786c3013538ae06f82ba9c53163c2f944d589aa19ec376409b8d4214a43b0873c812b025404d80209c4f113431f4e258d46076c15d4e2386d21b3c17c4e2183c616fa70fc1db0b7538760ed83ed0b79386e13282269c3302fc24b4e17807e0fea70ac2bf05fa0e2a2d7c5790b5d) (ReplayFast.packedGroup 6 0xe3a7e0c46d09b9002600484129f7716a41f24f638212364c6ca85d30b1a36342fa86dd1b2e15ac6c784b7082600247508f629e5716346c68d931f7636542e985f50dba365c1d281b1035e01e40668f2a9f7736546c985d30b1a36342f985f50cf21b7436c8d97074a3eec03c80e103653ef60dd81e69f7704246c68b89171a30a40158073046e3d8c7dbc4bb08260eec00483b901ee19543db82e69f3f271c6724f8b87263e2a7b1c12119c939560708f628b1b39542078d930be6161c2c68f4588563d127c6cc2901c700ac03840db81b6038c15d4f3988960fd2795cc291e0300ac0234e5599023ce409b8e550492364c0388075000200dc11482331b1636547848f9f19ca3c047958f8c9f3f092478485e708960efc7dd8d929e030b8c225813717162e3c67282f901f21b4436484111e0217cc2c6c58d1b053ce679c856d1f7a363c72a812f1b2614446ca8fb71f3d3efe04680aa9f3f363c5c780731c5a01d4014802b1b16051c614844b19ca1c6c7598f9f07e93ede6ca8d8f049208a42f38f091cfe3edc22586530c793ce67df8d931caa3ef46c785111b2a04bc5c78f3900e638b403a82510052362c0a38371089633940d881af0e363acc02d83f49e73364c72a8fbd1b1e14446ca8249025e08a47848f391e570b8c79584bd00e2000407c4fbf9caa09240978c2900fa06c41b88f651b213ef60978e550ad212fc7de8fbf04a20dc407081ae9f7f15a425f8d93025e39547df8d95089a14dc12482291e123bc47114fbf897e15a47d885370e3a3ea27dec24900fa06c41b882511f6208cc29b8d9506c61cc47ab4fbb81fa10a42158f9a9f7328ec2868a349f6f362c7dac0371f6712241f145118ba608cc7d4807300ea144400284129f6311342248d951b163ebe1198e2c9f5b051c7508fab800201c27d4c5d30466189279ccef119c93cae09b80eb028e388c6c78569097e113429b4ef783fe080415d4ed5805601ca75cc42b1f4d270e25389c29c2b154c22d4dd7886a11523d2c16d0f4927b62268ed48fd3113479547e18d363ae23efc4b113d916be34d85ae8b631a6c2d845b38d3616ca1e3c3b5078d0f2e1da83ca8d5f1a5c35747278d321c9a394c6990e511c8e34c87228e571a6439547258d321c921f4c3b707d10f861db83e087cf0edc1f343e5876e0f923ecc5c116011f461a48e148f833ce421a8dd68f7f113477b47b78f7e1eda3d6c7d90f591eae3ec87aa8f2b1f043ca47cd8fc21f323e7c7e10fbd1e5e3f487968cab1f4432a47ad8f9e195214fc7ad053d1eae3d5829e8f531ea414f4e2d888238b27d3c02507b11ad634f86b49f4b1df47324e938d463a4a759c4671d65274635089d09d071a8c74149f98ed627e23b6c6a10ed9397e3508e5e9cc71a7c7314e618d3e39824f7c69f13dd0fee1df83fa87e70efc1f94e17877e385a39cc6a10e711d0635087408e771a8439d446b878211aa35bc69f0d6d1ac634f86b087af0ef41eb473f8d421cfa2dec6a30b7938863518e208b7f1a8c2df45b98d4616e270fc6a31c3d16ee35185ba87f30efc1fc43f5877e0fd22c2c3c30b090f761de83dc87b70ef41ed43d9877a0f6270ec6a51c3938663528e18892b1a9424a449d8d4a127224bc6a5092d126e352849a9f431dbc7454e559caa362c6a68fa11f393e8e00d821302093e8603c803d1b26038401180631f3f0ff47cd4f9d9f3232027cdce571b053e66614802b1ca236427cbc44b08513db62618f6c9f2b1aac4d04f93840207fc0a981510575395672a8c808b1b16346c84f91877a101c1ec4ebb877a3aea7c7c58f0bf139b609780e1036939567368e551b053e362b48d8e9eef03847bb4f8b873e3e0272acd93076e39527c4c6c904353e1e02380711f0b033409b81ac9cdb39b47c1c03707c70edc1f14f8180723e0275dc4071d7539b621584891cda363a7c0c03b05753dfe09780e113693dde7bb80aa9efb16a42e44f7b806e0edc1f183e500e2121424485a9026e363c6ca8f79889a12fc2b485329cdb12fc2b48e6c9eef00540304f75877a3aea035c1250e3501a62a68456801b01a4006806a9ee71a243894f718bce08fc10b4f6f8dce137a719c29f0caa38cc3d44f6d898219ba7b5c54b1e6d3ce679c843d087e37b2796c117022233523d7c29f0f7e1eba792c7891e4a1e2a6c4cd89022a046c66a4d899a5204346794d178bd23cb2669ccd3021604646734cd39a2e044c6694b9583fa012a5c9cb93172a0aea6c2cd850dba3622711c28d1c453da625684e099ff044408e8cfe9ecf1b3439e4f6583fa094a7b1c02300c10be6146836705f13d860188e5899af045c08e811119ad3d7e4bd89730e9625da7aec55d09bd3d6e14682f889331a9424c4f518cde178c1e184289dd30df41284e5981a6011a3cec1131dd23392205c40b0f3a10d42208c808f3b1e742058441087a10d46558caf1cb2055462c8111086a110421e8cab087e32c40aa8c59026e103c2fa86df19661cc45b08433081a03d4171830104a208a47a84e598816110421a8caf087e32c421e8cab081e39647668ca89cb310cc2078ef71cb13d662f382189eaf06c40d682d907513d5622f866e9ea707f471f479d881610d4220879d19011f363e686549ea3179c320821d037e06ec2de479d8f3a102c2208435081e32a47668cae8f371f043cd479d8816)) (q (ReplayFast.packedGroup 6 0x36427e7c0251f9d3fee77b80609c4b10bc073c7030c21037e322844b0bb601e401e842d004a0ff47e783d700ca0fd407380df1cf2389439b82410c793fe603c8ff7804a03847e74ff5805601227f9c37103651d063c6878b0d861d027f8c3690d9e1d022ddc57d0b751f1e20a84210c290a7e3e3829e9fdf08a41274fed840e24ea7f5c45f092d3fa62ed86450c291ebe22387ae9fcf021407b4fe5897603da7efcfdf1b053f8e25b84dc9c57039c7154fe18926032a7a5c4b71e953f7e0978f491b193f762c883ca9fb7161c1e54fd98d920e4c1d28f5b024a1c527ebc02b1ca13f561b28f5a9fa710b42cb86190d160f727e8c68b0e293f3e1fe803d00c53f3639885309f971b4417c4fc9818203140104fc7805630a27dfc6dd0bf13ee600a80629f6f094c1b881ae9c8b11347224f8d896a12dc214844d1b1d3d8e1eb8f578d1e166a7a5c53f09b92e3601e802097131b742fa4a059cf20fd24fac587038d2096169829c8f6f3e0403047af8056391a3cecf491b05195603c83a5035517261d280790365163609089c6877711c41e34089811232020fdc6410a6a169424283e8829716941f240899b2602242078fc30be502260a581fb026e16346c68d9317162e3c7c6802301c2022403a8071045200a401b8d8b0bce3c241df844b05c60eec67281130b1712ec07a43bb8242023407e82f7015602a401084290d2606fc218835188f219ba044c1371f1a03840118d8d17162e3c03c80890212044c672815502a6054477b80611f0208fc1cf83b90ade06d2044c1371f1a01e4070802317162e3c41284110baa175c11f808919ca054c0a88121011a3bdc05583b908da365c36e84e0811308fc5c48b8d01ea03cc1718007000202247768077002e0d4403082e703d21ecc0e38d910b161eb21dcc3a50c8e09fa1c7c7b70fdd07ee2c68d8d1b260e3c0fd810902261e746728d8f011a271c25b80ff0846106436884cd05ea0ee42fc8587077614f426d846d08e23d0c6c143bb97162e3c32a84b71b2e3d5c2a1807d09b6008c070846d01550ee66c9814b071e35342c68d8d03f604243ce8d8f096e044c67289c70832109c04680ff0da213341dc816b17162e245c68b8f0dba0eec11485ef0b92008c07080ab01521a4c33781bf044e085a2e4cd4d1852089c0f882170b6706dc0e343b997162e3c2f984130b0e0ed41db8d831b16009c1ee84810cde06fc2da858483f7364c2c68d8d03f614f41dc85f507e3104426f43b983f614f41c78d4d1b26052c30e858d1b1a05ac5c48b8d0dba1b643718d9707760fc42b5822b045e13746c7846f13ea17542f787cd0fd61f143928515091212842d985c91b2107ee1c78d4d1b26052c2c68d8d02d62e245c681fb0bf217d42c3841109be138423687af0e860eec1148f0905c60ee401180e1140a339450ec1211f7d281623680f5028e363c4f6841907ba11c46c147af8b1a36342aa8d9683f70e3c6a68d93029616346c6816b17162e245c68b8f0daa1b7436c86e31b2e0eec1f88229045608bc2f38f0913ea17542f781fb024202344e382f705ea108c26686558772008c07081af015602a41d186931f023cfc33741fb85c62e245c68ce51c4603dc07a8089010e051c32a87af1b1e3ec44f68641099216947ad8d9106ba07ec3c386a70b9527d62c68d8d17122e342098fb719ca048411388289093132c4f643bb80ea01cc1278251006a00cc1a682c513ea0e321dccd4d185201f40158d911eca07f41b88f4b00890e3e0a5858d1b1a364c5c58b8f077210442e8823f071e0424089879d19ca363c04689c701fe107c26682f51f8617e436e84d709b2365c1e386471b0618f431d80270e3a14542448d8b0b6e16d406d8d53090202aa1c7cd8d077208fc2eb85d5082209240b58b89171a3f1c1dd853d09ba137c33d86dd1b2e0e943238a1d140a28a41ab838f08de1ef432a43bb877210447b18ce5138e132c6c788a51ec633944e384cb1b1e13341dc823f0dba21246cb8c291f1a191c1dd84951f713f1e6c683b9047e10440908ce51ec614f40cf81a109be1b742f78d970c8e15ac13f8d8f03d23a847e2c007038d3d8e11f8f6310923f127b1cf8d028e363c7b18fc58bf23f0e2c78d909ec71b5436e8d97074a191c795c7310f11229629f84de909301e45c58b8f0daa1b746cb83a50c8e1e240d9827f0e6620c606f8ef68777112c2e8823f0daa1b742f78d97074a191c3c6863b0d4e16946c881f90b950ee6124816b17122e342f985f50cf21b7436c8d97074a191c1f8841307760ee442488a50caa0d343de838e87e312d425b89ed1b1d052e2c68d8d1b2636541f8814a904b04dc004882519c90fc609b85d317122e341f88d4d1f1a209467281130011209603c8b8b171e05540a981511b1e3bdc25b8413076a0edc6c18d8b0a23009401e83fd00c9002625d800901e5052e6c98d950b1a36345c48b8d029635341f8c2330ba614442fa824f04a23ea4311807300ea1b7436c81d1069a0b1439380330f561fb20a5cd931b2a16346c68f2b1ec6052a1d9c6930539052e12485d302d62e2c5c48b8d171e17cc2fa85870cf21b7436c8d97074a15ac6c784b708260ed41db83bb07660ee46c18d8b0caa1ef40a5811319ca02344e3802701fe106421386d1099a0f741ec84810cde06fc2c283f10041052e41288310296) (ReplayFast.packedGroup 6 0x1c9283fc3bd085610a283ece771ce20f6a4f7c78b0f121a044f747618d861d84388507b86ba3d6a83cc67b09b21bb268fc6bd0e49346e68d86dd1a3d2bfe3af836d0c66274257bc68d0d923d6c151829c871b1d241a7838c94f7196432e8523092e0acc39e4a778c5a1cfa53acaf714f629dc2e08a7495ef2bfc2e385c515ed2bfe57f85c315f541de21d8454a0eb176c30b4f17896e3c5a839c4bf089a10a2838c45520df103c2f9506d88721152835c58f038d389e3988e26a0d300c480250679f963bb2228c55908a140f681e89c6a0cb159c7e6435189020d427e6c44d1f99418e08984bb09b939ae0908e6aa0c31c0c2b68503084e18422eec5df0bba11ec23a866ea0bf0e94140505d8876114a82dc55b08a5416638184fca0af037c3375055877e16042be802107f20fdc2248eb2a0a711241fb5051802a019a827c4cb02cd4136348829ca067000c02444c9899240ca825c4c9098e40d2824c593078d411e01b844100e1411628b848507e9410e11980749c8f111c723504185861aba81fc50309fe1a2c362866e86d31b3c1b4873aa07b0d9c082503b8f9e1baa81cc2f70da540de26784cd206b16542cb866ea06717ac2145031893e0f8a817c02b204132062448aee809b0134640502d897611c47a7502b8b263fca814c3fd1ee9409e011847d1e8a02ac058869101ca0a727f1c4890a2d3f0e063849a9f37192430b4f998d12166a6cac4bf1c9d364e22184129b2312f409d85169b1f11dc8074d8d8946060a233c4670931362e2a28fe29b0704a404681049a2b07e40254ce5811e12342354c2982762e3e25e80f2971716741fd479da01e10a2026cf9919ca013468a8d831b1a04646148d911b161e7401e804d1a2a155c5c58b8f085a00947d383d70b2e11b47a584dd1b1e12d422483f5091a403c8034c299b1a36446c58c290f3933966ca8d8b1f3200f46c18d8d009a34542ab81191b263e6c1df8ce50046023401081b7204e40a409b8183019a019c0f48fc3038d40a66c6804d1a2a155c7cd90290ae2363c0a08a54a0532e2c5c7844909960fd41fb81070926077c17a82baa04f008c072806300ce080403f4ce59f32360c6c6804d1a2a155c08c8ce5026a12ec09c80f309ba060c042846d019a008c05543c9876e0f226cacd831b23364401b8441009a345480e8ce500e240841f183e5026e363c24285a909963654226853b0a663e7e39885769b073e7c6c14fd9877e3f62812c13700e1408e02082baa043111480fc14100e1407601b8441203304e40384ff38ba617ca7cfcf751fe63e7a384c42f0e1211fc2824e458bb639127f9cc291b053e7e7f98d8b006e11047cf4fdf9fbe19ba7f9d0191b153f1e1fe802708fa02ac05880bd05a603a27cdcc291f3539660698f0098530ff47e3804d1a2a0ff472c8c289f3f013468a8ff300e204dc09c8f9ea03300dc220804d1a2a4064038501b8bce391280cc139025233921b2c2170436075c1b28246a02f12ec80ac11301ed16160df85849f6302ac7cec46d1d353a8624490109a9b0b5c102423b8476085a026cc81009a360a1e4c4710791147622282f9828e01d206fc0a90d2602aa044c6c905f101367ce80e1011214747ce842d1f4e165c2c3802507ae36440268b8b171e3dd423c8d8d201e40546a681f3038e001c0e582930152023467281131d42363c7d880dea02b01e400680630402005414e80a8a02715b42815011887e16a41f0500f8bbe1774337500d81520ecc055451d8a3a360a805c1bf0b3d3ede1f282290b4a18ea28ecc811b223e74026808907fa362c2208037201640346a680e103e601c403983e307ca04dc1148233091216942f08d951b1e401c320851d1f6d40368058f9d07fa362c6408d91201e365404486450bb6320401b84412019403e7ce83fd1b163eee01b84411f7540361f285a51cb9402e6c88f9d07fa32046c580370882402c7ce83fd1902362c01b84411f763652805c44d1f66363a804cf6d0cde177c2144d839b063f746c85007877a10b42145005887e3eea801c1f91c7d400626782f702093ff611086149fe712fc2628d8f19ca271622289c49fbf023c2354f8d80fa3e327ecc5db1f2d3e36103893c8167071414980ad8166003c0564f7b8bc2088410b45ff885a16542cb83cf1eda14142ff842894e7133433749c5828e01c206fc3bd07b20f5c21485950b2e1184264866e809b3f7c64080891f3a10b402683fd1f4e36442cb85950b0e00941eb83bd0bc204245c58b8f138a112c06f84291a9a11840f9866f0992133c0e38d8f19ca001c75049c59f3a36446ca8ff91a9a270e1198ece809b32046c580891f3a009421685e11ffa36547ec8d4d1c5a08a47f9819913863e9c1eb85870b2a165c6c881f3038e06dc10b821d0c0e271401d804d1d0618ec31c844d1aa6363c22f848914e5271601283bd00ce008474984631aa618e24e1c199033e02247ce8ffd1b2a3f646a68441006e04240388137085a0ef42f08b8f00ba0f8c6c8848503e63dec2448d8d1b1e3e3429a87311386271425184dc9fe73fcc6c54fff891225f27f9c0891f3a3ff46ca8fd91a9a110401b8071026e38b4114842d077a17841f283e31b22169424481f31b1e113421486410a3a03847f982529fb3009421685e1044208fc03c86451fa6086413e8fd90c2d3ff601b84411f76))) (q (q (ReplayFast.packedGroup 6 0xb3405a87aa8613017c20342ff86120bfc50682fd14210bfe18482ff06062a2a17cc28b05f20e5c546830714190c265078a8906122a3a1cbc2f9060a0c0c50d42f9851a0a2c5488a89061e283a105c28d0516419a101c20315322a3417e8a908407080c54783051515080e180830b1511015610187070dfe082c38184c3098a12fc2138227072e27a415c82a9056a05a402a420b898a109c20f823f0c8e2724060ce230c79015610187030ebe0ec437f870709da3eb402a84c3098a109c113820b03620e5c0dd89e9040a030417c8a7500b601f21cbcb33042d0be65d28e5717f5082e37f870709861314213877720f642d44f4821a840729243af82031f5a109c105839d0f1a1e1c32186a10c5a11fc7b683b10b09082e5248fad162a080c02a84c3098a385c17c83970416190c7e590b50d1e2c34584420b9f5a13142618e17162a3c2431a805505f2068c1cb83710ebe080c0708f090486082c20489831e12090c1148b8301b51d7e23e875f14912c3612180da8ebf1bfc38190bb098613142138419083e1d7c58683dc8ebf1bfc38184c3098a109c20f80110ebe1a8c5998b09042e388c76d4b33847e09141138f5b04352c362cd81bf0afa1d7e3af86370c76388c76c475f8c8e1d7c1138641043609147ad4a49a1763eb402a84c3098a140458a8e1703360be63c68ec10c863c22101c2910516080c097847d004e02c2101c65f051a080c2c389c90452015406682f914923c045ae4a49949210ec76a4a4987962d4217cc65f051a27241148055098a12fc0708b4516662cfc59a843705f1080e32f828d139208fc02a8a49055a0a84070820294eb29d431790ae949301541478427051a086c32f89c9047e3f2c0708423149200a47648227051a04c45864a4980aa0a3432f89c9047e3f2c25f84c5055e0aac0b48a49019a42fa7d6c05505c23eb435b50bf808e41dc5994a4997a62cfc5ce8b5d178e2dac5be81f1028e164c52450bd8486091415d50bb826242e63838500a0cf04c41ce8707067d41860f98a829f971c0c0d64fad8dfe1a1479fc12f0a013b6610d823f044d015609780549c8711147d64e179c4641ec3c34b15874a191c3c64aed8c8641d24c1c983127a17144c349e9851e06fc7b649c981822c22275c5b507f5083e6cd8dd71b490306213841f00af1a8c350864080ab131402b805501823f2c1ce8707068a2bb458a40c180aa12fc26280571d62109c10d801b00222c54806405589d612fc26280571d6201544e4820f0dfe140479f8685036a3b041328e431dd9015675884231f960d9c18d8213043e05a40da82b7018a03041018055004113ae02b84c5097e108c4f48e1709d60d9c1098fc902d113ae70b89e900ae083c37f84eb0a01083e26284bf084642e40b482b9018a0304584820f004113ae02b89e91c2e13ac79f869315e21a1419f81ad1db21e3279fc4c5097e108c1ce8397074a05a415c80c501820084107822716122bc40d64e1793d2015c26284bf084e107c58a8fcb0436086400b828f037e09140b482b9018e3db437f850108f61a1431a8e171d82064c030840113cd2c5626284bf08460e74383834506821404145869306ce05a415c80c501823cfc7b649e9898a015c21380111392086c7e5839d0e0e2bb41a249c98022015c26289c9043e08fc83349c993920e7485b81b49393272420c89e920c2089a586c39d0e0e0cfc576c0a70a01272625f8057098a0044576816905720abc5788f6d0afa107c06389c90982130c21390bb0c7608fc58a9035216e06d458689e70046100a85dc6430c8e2c561d88b15004a01f258acb1503692bc637f868f0a012bb61b583671dd927ae35e8d1f0dda1f3c3f549e98c8e190c11349e793ce2bb44f484a513d52bb625484a715e9279e57689e709622bc285cc2b506d62c2285bc02300f942c601b844100ed27262da8e1680af2724280847f00ad42b62a39041886e11620d6c4270832190c3084057939206bc26284c3073a41ec1d28397074606b48568643216a2c2412180568fcb19dc820478f8f1e1f9202bc643216a106421386110a0211f403e829d083e0814858803d0b3e19b42be82bb07ee0fec02b80c3015142c62cf83ff004619b485850b5884e107c859c6a30d4218da856c1af098a130c1ce907b074a0e8c0d68427215a008c8594b8384a22e0a859c227211e4032856c3a500f92c561ce83a5044d2c3e00a900c961b109c20f87670efa18da584ceed1a2e0a3c7b646358c6a18bc3c149c9835e109c20f84eb0dfe1dcc3b187770c6e42b43efc9c90fbe2c2425384a3161d2c2658684ad16291f7e25787df09522c22858cf8100cd42be53c8af90b8e2c02856c6a3098212fc24b82af1eda16d424a4ed78e623b5a849c123212542ae09b8532a153044c25d80f2a14f0fb43204507806e0f92280c5010832141a07ec42701fa0872852c0c5017a018a28cc71f0a31428e16e8208a14338ac7fd509f8bc2086a84ec43d0912364284dc0e100460e4c1cc839f201a3e040458ffaa133039484bc299015142562a384529ff701e47fd5093883610641779091820a423e00d821a89b711c426d508d80620f8a845c55308a54226046908785de0412842c73f0e720a8c30dc6591d21184e309841b0c351db6291876d0cce3862841c0211d92077415d46c58d8a1b1c214508186b2) (ReplayFast.packedGroup 6 0xa2c14683429c030a4414681048a9f153c2b28e00a1cb131484450db899e29ca866c46d078d3f5610d8fd5042d43162f09174a177006c07f50998bc218625b2c419084e1862036c06d16c9415621c908a95431c7c5504fe1882a108430c4fc78cb219942cf4fb58d4a031c15d43a1874209e27c5c5e12016086a799c42f0e1e04c47574eb38d12167a74bd00b0041364636a861296cb3f745b24cd780f23e2a031c07900c52fbe09090e497d3198482a4be7887a36425e6cfc71ee92ed67448cd69763043c86d4baf88823ed25ccc023213101562b68054807f00fc7f04b97844645725c8c02321992e1e1a791128a0f11042834b7b8b864312275c44b09d52de62b690ba95ef0c8c57b484982aa21223f0c5c30fc116162f4858496e702fc74b4b718d4a3aca5b7c6830d652cee210861680db2cec21785e100da088c3878fdb0c3126ae4d4897b0ea626aa143c42f21fd01b61438b7100da2dbc5eb916f20da2f325b8cf4920ee2ef25b7c42f0bb645bc5b78bb5098a2d1259dcf4922de2fa2144c0bd02cd01b6144828500da044459d8b97028e12f407c4b3b9e9201b40888b91085e04245b88eaf0e062e64026831188761162036cb711e920ed4144828522d2390c07880f7026e01b425a831116762f9c2178bc51f3a43f47218f4917ce0a2414280f7096a3cca59dcf4922f22ef422c8bef13da41b45eb431185120a1407b84b501e204dc72183b522d200ac01b8b711e920a0c5c38baf16762ec4217856901c204bc0d7850306e21b541884b7196e6042c0888b7096e70a1c7a48289050a390c078813916f22dec5b9917988920efc6ca5161898a04942814287850e0ed41449160a2ef178430b517585de423c07f5173811a0bb41cc812121120bbc10f84272252086c19d821902a2005c0088299210545c6236916aa2df0a1c14185910391434e011808d1e1e0384090807900ce02a416882049f17008c78780e10242018c7c590d2a2db08fc85f516b8046038450e516985120a1c0054bd7a0ee2f5a8b3c57d1c3d43ce04690f2a2cb12fc8b1c56909fd458601b800a9de304a4778477187fa3e9a35ac7710d69457e261903490631314095850485db048c1764063a2be018c4188064a2bf00ec01c8e2b1dee00328aec5e105d608628adc489087a145a787c0231e1d456609b822900ed0b861708e90a2af10ec8455155886a114a8a9c4391511454621d8a889b2f11242144c899912365a7c3c02b1f0d453e04b8020a29b139c2144c89a0ee3222899c43722651f7625b84de8f231e443ee86ec9e3f0f0478f514b8d1a20928a4c2071281451e34286b0a28b0edc25b843d0825450e294873c9f23009c7c84e6b899639aa8a0c42d1e8544fe25f8569089a3e0a89ec0311f6544ee25b84e0a273044c26e51378bc2085a822c445208944d601283fd07ad44ce2a78452a263151425b8516a25f0234083512d8876416a895c45f0929364e25b8d928c7f40cc835438f86aa1b04173838f0e4918e631f84210c7144a604680fe9f6710f47d94cd78e7e39fc1b18340852f19fc14b4cd399ae334a893c6730b8e449616586aea247031c0b451218f6239ea88fc67d052d4476346829c8ee71dcc16d8e8ea23704c488151198d021ac288bc6bf1d4d44561b6873ea2271d24393c6bd0e4d44460ab81591ff5443e34185a2a21b001c07b510b8ad206ba881c7070a050b5634382d481e7440c0795109806600d43d5510786c20eaa16ac2d50d6d44162208fb6a207103403851018c921c1430b50ff8e1e185a87ec53d08ad43ee1df83c1161920164028020819303241f78e969d570b6c3b38eaaa1f31a142d150f783c6091a7f1c4b71fc543d612782c504a1421e26290868e1b1c343374edd898a04ac76e50f385de03fa844c127211143c628184ff08521c3437d84771e3d283e2228a0e9e3b0efc78e45e38cde178c1e19072808b0114125806ea1df10943204fe785c63f9a876cda721d741dc64a50e988721142873c4250041261e7318986a1cb02342c684cd0e36037c24180aaa1c7005c2ce83f6a1c300f41fb50df8afa16e286ec2150036041286dc4bb027203d286cc233049d435e1ce90d5825a06d2869c1530355434604881510201433e096839d0689433604580dd015d41062a09040a1970e741cc86509b7310e421b8db8a19300941ed50c78dce17d62e985f4a18b07442bc85b0a1870cbc38b50c18872115a85fc2ef04313e0e2208f829f6f00dc7db8072a15712ec08780f2a0f7046c2a284b71edd411625b85452042050401490449f0700dc7c18071090a42aa833c2ef043517f621784270bfa14121f2c03107c92e0e1c38b82a0b3031c24b50538232137a049c09308d5408e38286129f9712fc2b390589f5b1af43914f97807e408a78ac68705aa0a720c6c18d0a6511662af84589db712fc22485309db309bc78a4ec18222390a70bc031008d2fee00d8011015d2e0e2b1818880d310dc0344b45877e3e5a59ac02f04712cce21d80e2962b15e47194b0d817e1262584c923122e128448c4a9183e2012a547c42b07b92a3613483ac951710d4544c56108a529d62158a49804a0f7250dc4411f05284683b8cce941f051c0714a0d826602b24e4c52913070dbc39f475f8ebe16442c98cc68ebf32542c78c928c6b09d403f43978932414c24b42cd8d2e)) (q (ReplayFast.packedGroup 6 0xa3c1468221213d416e01380209fb310bc7ec4ec9886e416a5c6c28f05220efc5c64e81877e00f476447d1857e0bf474087d0a4e3046448d4ec980463b22937c0ab05a602c268ac0d31a2949b623e8f45085604cc25f8ce520fe14142bf86faa343161c23683da85e7023417991a0a4d71bec27e52699bce15146f7475b843e1d6a87ec1330e1e43f42ffc42d077a04cc3878f7508fa3d142ff9267883e14128f1c42f23c5457e260915ea4cb0b8c0835263811a4682930c4bb021e3d723adc4c502561d6a92fc3bd004a3b2292ec5d31c51496e3558b20a4b319247fe52578abe2c7a432c865038621b292ac0bf0935494e2ba8b24a4a319842cf4eb38786105c21286171d66185284ec54b2139493e36a9182a49b0e942b681b4a45b12fc217856724590a061128280a497167c348868f17f50a063248280a3c71c3c8f1522d8e064792386c525092d1bee37d870c8a9f156c2a752258aba377a8fdc21f042d47d623b808f015543765808afd0b8a29e2855c68f090619ac2cf4f4d87023d32849c46d22c53e2e82781049f130ccc0574f379fba17f271dc1391f5642aa624d0931c7618523adc2ef21b917f662491f50bfa3f6c3ad4e3b8bc23e2a57bc1131c851d6e57b8e9b0eb648b474d91511e6d1d6e3ad922495ef1d6c1e28e9b08da45ac070807900461784110861312922bdc1ff812d007a0184100911d17f627567c48fd48eb7191432490771bea27546968e9b0bc208843ad4aa985262fea3adc4710ac6378421792230c32013436a811707020624257875a93ab41dc1e28aa101c201e45e88bcf1bea37cc09791fb213608041338e6d03561ae42b489c91bd21c7c4ea8ac115361d4c2578ac309de2aa22fecfdb23ea17f4550843b2426114c2a98c3e95433d246f045fd989247d42fe8aa1186e39646964aa1a426454460f45fd9d3611b41e28409085e04bc8b192251c7610bc32286490bfa09b483b8df30c3237d46f48e8915413f7e21787090a0a1bdc7ef51f5a3ea3d2465b51f5989210bc65683cb0b0e47d47fe52498442185a8b1c4bf025e458a923c11d2485491609683990369490e3708f16a483159422951e182763162811c2252045380e21385049a8b10e46614c499892490472b8df11cae10ec8ab90ad22a2114c74d8e031c1a351429e84ad095611b48f0807901c224143b98e6ca483395c66351ff804601e48ff4c499cae331c6248df124273a6c780843b242548fe8a88c20a47b06ec10e523ba15a330291cc555246f1b8427152358036004405440e3888a038a7c5c2ef0c2e1c2c7c55233811a48c609080a8a45f161c7fe5057837e02f482b522d88e237828a5c0b1229602aa915c323016147ee03c80e1004600348fd8060a45308f45cb5227899642223dbc0dd0f6d48962178ffca3eb19148fa52238e1e10bc30c46638cc6120a666d06d19992bde2f080ad15ee086c00d92228a33111c25e81470a31488e00880aaa44305048234fb7888211347db521f824e271a140c39b050139762f38e5ca10f04ac843521d843e485290dce8f1d221a142825219847e3bb290bc7311e0b08fc7825215a112109c85f5213895a114a18bc6df07020c5a611c56118453d7e38e8f5f0e9a1d3c4cb5211851a0a3c10e520f823a0444679520d888a104a905c6dd0be9482610f8f70a40f00f41fc52059f2e124c1fd5203a0ee01328b9d089084645ca900cef119f547fe0978f76a3fb10ec01b845320623a6a8fdc03d07fd47e60aa812305de3cba8fbc75f079547a611f91e8a3eb41b466451f38daa47c638e8788a3df3e745bc51ed8b0e17da8f5c5a50a0d42c609b90b0a3d3087c13e51e782323d728cac10b027646527aec6dd1eb947967ce84fca3c713140958502a32704a48c940b3800602ca8f0c5691e7d477e7ee8df0a3bb125432e845f234e2e44096829ca3b7034c54847e18fc242326c6c49f1b1947662568e9aa3af042c0c147dd8a8a1f728eac1330a0142e609990b8a3a70e7409181ae9ddf022c77751d1870e0622614c10b1851473e34485a0a39b0a341478eeca3970a6405651c9811e120a8e3c569097e1fa28e2c6e7022a137a879c12321e527463b189d084230d14108833ea387075c10251c186be0ea28dfc6e70bf146f61bf8d32a3771b5428051b9826e3bc28dbc5d3087e104a8dac489116146ce24a88b0a36325d44d286f386c61cfa2f1c6f30dfe178a8d7c5850cdd46b62db83fa9ddf02340b14e17866a02b23f0c4a31c2d1f163e687c50fc103e600d808501f104361be810d1dde12b40c051ab93fe2ca42548b16a3530a4414580aea34f008c06e808b0155469607282991419468e07280aea343049c082519f80063eca8cec0bd0575466e06e808b0195466609d8eee9e6f11c469b4eef821a3cda07cceef01f11c6e25d871aa32f174c209471b821e1372048c0bd01221c6a8cac3870aa206128c9c4c50a0944be265912ea3230bbc1a0518f86c20e9a8c6c38704a5462e08b81849b0713146c151898aba461e1c08184a30b44bc09a51838976044c26f518187320d128bfc419084e185a8bec45f0905116621c84589ffb17847fe4d438a8215646a1517b8d460fea8bac3ff00c945be1128286a01310bc8044d8b8232362a8aec42f0c22109c27e4b3b882a2cea846c43f2119444e25d84b719e943fe09d80f4a1fb) (ReplayFast.packedGroup 6 0x3d6641a80209e5b107487747798ef20eb278bc01b04391f663ec8af89d8f10549334e978a8e3b1a739c11d1231387620a84190a6d33fe67f8c829c07395c6da4d878082112c8d64d858836380a6c0cf2d009935fe90383f508961672643cced0222361a635c69f0d421e0a57ecafd1b0a321a57ec6e10dbe36c23ecc7d915f9260e4c188ee942b28642e08a1496133e2c07f4a79803e08724c1c5c710b9248e53c85c315f9247e37383f083cf18ec7f841d983ce16dc8ba40a18142453a0eac1d903a924760eb929c9233013483b8c6a922f03844c14065a52201923f2c04d22a231aa33ac4bb1ed2460a302c5550bf71b748c143ef8dba3c5a1f5d0351e890f4e36a85f487a31c0c2ba43098d623984340861085bb04640c440a79cfe18e204bc23f1eb101664918059123a19cc89386af1212170448a891f03b6025c05383ed123212a447d82dd00be0822053c5830fe60c241ff840711f60f4402984a90042030c48c40979246245c58484af07da387447d866b161901664918059121e1f9404b89090b8a245448f857d014e1a3c1e7859e814f248c02c890f0fca025c48485c5123e15f448a8921122e2c2425584af07da246c47d8b0d24aa16e432e84650a4218a41ff90070b35025e4918921012e245c25788fb122a017c10382671215025e48a87f3079e025c1d890ab11f618142fd84b10952246c48c84e508520fac1ff4097879e017c204405992461a4402c80970146026405383d311f5025e16889230fe6245c58484af11f6245402f8309012e028410483ef03ab075401043d38fe612a448a8919079e032474b40598d22242449089230fe619d42e28915123e15f42cf83d3079e245c25788fb16120b4c1f680591eee101a33ac6af0ce219d449289170c0624541e783b09af73f0c5b8849508ca041a14bc303052d35ce36587389ad7075c12347d58ada1c0c28046778cee1f9481d87d4987f178410c4c27984e35b40f88c3e984f07cc0fc8c269abf164c2c78dae880b0ef42024d558cb239ca0b1c0bd0a52058a688c9ef04fd1e761de904b0f3931fe6b98c7f1aaa344421792c09a2334446c08d5e9a234afc6bd8d7f22c634445458d6a9b034b1c6c0906d1ad54b1e95f8d7b1e3b112478e4d7f98fe3e746aa4c7f98fe35ce6b98e151ad535f62ed844d200d31fe6b58c7f1afe48c46be52c58bce49fa63fd2bf1af635ac1de8b6920da3602087c10f18fd4b0e2169134a583395c6bf52bfa15a35aa95ec10b1c854a6e38b8998a3833e0c2139104a23b0b4488e50c583ae4702598c28b05a20aea596d0c5165a2cc45754065807a0ff40128fcf00ca39e48b39206a533009494c4fcd885a3f328e3c02507fa00f403350c58e3a4a6a813c42b204d404e21790129d670ef4759503d844643126a1c55b1a853ea62238fa8817f0b6c05f4355811a40f2173c35505cd2d2e0118b4a99cb131c67250238c92408a8cdc159238d45b601c919a9fd7179c8b64467818e3faa061c0c308cd2dd64d88b7497a7289c5e950f1826643c20fdc44d03f54aee0d48634a07f109c81f5033a066071a95cc4c5004e11f47788f210322287295bc50d19054ad601b8731089a052c31b4c87809a41dc6435203887642528dbc44508260014810512f876e46da76bc44d1dad05760ae82f5225d28163b890c9082a2812641d20319054ace335859aa5630e1c64452af88e204642ab84e2a55b39848a38f42a087111c8214feb8a4a3faa8b6c21f22d93ee60078fb8a557038409681aaa5531f2c05452a78e3a14523acc6ab0aaa1d62952c1370b194a8e196831d04354a860968226a53f18cc1b6873aa5372cb4598929aa53b0dac1234b318e9a2cc294dc74515d12cc63a98b30a3830dac7da425784ae0b5c8e051c384b6470a4c1c02317dd13fe2a8871f1262260c4cd44cf898a04a427f42f3899e0bca94cc77107fa00f45f49282a52f3db47ef4bcd811a2f32813c025011a04a423e902723bb477441850138e06404a94ad04d0c2117a60128fa707ae1a3c2f45185889a190431d87310ca5177e2ef8421007a44d47e6845f07e93cbe8c28f2e9b2f132c1df8d969e4712fc79152939f8e184283fc5dd20fd4a46224928f807a0fdc8b38064a51b12ec209528b8cde11e423545e98bd2166a944c645242f113490b4f2b8ad63caa943c3bf077a0ffc4014f479e8e49fa942c577075a25ca8f3c70515d92e265c4841123cd4a0e3b88f57226948ae2c382230c2546662a591989f9710bc7e5458383be160c2de43f187e217da8eec133011a48ac6c147c588fa47fa074d1dd093502fe3be8e9080b302fc1f680e908ce16f4028805903be00822bcc69b0af21f12331c6570cc54a063a289789f9b40d43b84e99897e3f3474c87bea4ff0ef4215907285cf1b04173527d885e1c0c57651d18aba474293dc6851d2149e693c907716cd49e651392319c5248462078454a39b008c145829101c248c2725c0231c9546a62268f2696d3176c2179072969703848d44a27a0ee2d2c5b48b4d16ce289c7674b4ba13e2da2513c2290bc248424f2c229239926c677e8b4a82eb1c14308417186fa219a0b6c17102ea05b4513417193ca05c44d84b4983e22d2293bc41109c14866147828d243149d6013904f88fa46a2700c2ab055e0a3414880ff209e3802939c137225d2d2e83b8b4aa13f)))) (q (q (q (ReplayFast.packedGroup 6 0xc3c88f89190f3e0d5c12840b98c561b3413a83630ed649544fc8e9d151a068c0c9926307520af40d48eab0172040c31886f282071b3436186bb02d6142439a8102852f007400980a88207040c32785ed0c0e182c2818297141628fc0e18a20852f0c0c14b8a5b15b627f405a814c86070c1c1818ad2852f322402689fb0ab203b452f8a4f14c619fc14b878f0ddd02e64ec827506c61dac4fc925507520a9431586cd0d961b0c35d86671d3a2a340d1819324c60a9c0d489df0de629042849263020605ac299852d048e1e944f189db1912246405c89bd0ea226fa05cc0ed029a33a462a80b91c8d276e183830313b527ee644804d0ab2339a4f1c9b3094a26d23d2c7a5096212a451947a593c61e9425884a914ad278e0e881d3096229aa299c53308520efc24c49df8d9a18c63198631158a3c0a4ecc27506c61dac1d482a50c56199436686cb14a23a7454681a30326498c0d48eab13b218cc3188ac515a210a24ecc27506c61dac92a8eab13f23a7454681a90346064c1d49263054a18ac33286cd0d9629444ef86c30de6142412389d913c627ec64492570099276652689d914d927ee4f18c89147227ec3a88a00947312c452c8a7f158e2b5c51c4ad191d22354258881e94a318b453b85bf077e11242148a418c16193a4f1c303060a29024ddcad113c51cee5298a51096226ea315c2750ed60d8c74e8a8d03464a7c39d819324c618aa568c751061e3222315c62b06c61dac92a923504392b163058f08943f44843cf49d9958a2b4450f89d915af073c3d249df93be2b7c2588ad6a4c71b3c73f8e230e763b9c265801d1d6a182c1135255859e0ca41d4518f9d4a463a0f1c63703c618f2881c42d07ad3d462c185bd07860082772c55d246d357e23b847f1ea1305e6af8db095370df4129494d8b26253254bca9715352ff611f91fa971b304c5c68c5322a22ff260ac4c30a092e365c68e15182930467728452971b2e3460b846d08fa3a6c6084c17885e458c8568c1698332c84591875315c92e365c68c1297d315b48814b8d983648c460c434585aa088c1a2447b9332265c3a9897288eb10ac89a847508f61dc401e83fd004a107c26183f3171a2fa433752198c5a1e1a8eece61228e2a3a8afc39d1e552d262368b4896cb174c20980051c8d0a1e2f08223050d0fce35286a307e52b0e8af8b64958340d43084abf8c8a41d254cc2a70546059a54bcabf15321d1454b4abf8e9a1d2455f4a9b95862a6c3a98ac09b0b1c3c6c24f899f1202aa8ddc027085611f48ee4aed8e0a088c57651ad8b1e07e4819519da09635f28bac3bf18c2375c63143218642086a8b7c68b090541667ee8c649d4f1be43858f1e8a5714ac82c479b83a618842d7414d86a63a9c0a6879b0f69453e1b08166a29b0dfc128511b824640f284cc325213143be25f911aa1cf04a42628ef106aa059a837c23d1ef501960128064a09f275430b47678ece1cea81dc6bf05d13f36177821b037e29ca7e1c55509bd07760ee82468c4f1114119871f0c4d010602085b707ed3e2e2c38e249eef176c322916e99ab179c8824c5399aa41dc6294f27885a3f3423c91349e1b10b4013872719ca1e72725c5db0ae215dc5f6c44d0c863c9a279c4f322992f1e16d8e90977f0dac8ce4b938d0a0b825b3c02503aa3b4a5abcd731d12185a26dc4110a7e136a5a8c3a51e552d262c383c685f313c424142ad89de120a148c5d3088e104a146cb4d1e6e025493c8b9c812b2d341568051a4f201445df8025012a2dac25d909f24322e345e98bd9225e2ea204acb5d004a0a348e68b8d16ea2ea417c904724e62f1a028c025077a0a3c14582911eea11f482780b100a2025217cc2f92041150625b854109bd0ab61569279179d2ce63988f248cdb1b5478642ad855a2d3232fc10b0272241a156d279055a0a84104820b0cda197c59f81f9213e2f4c2cd8a838b1e2a0a4a2c4891635082e93c820b213e2f4c4a285d31c522f3a4d8c229043925165a88719a4f22f6217cc02924bd082e5b38b57041607cc5e7420b96ce2d5c5a889b1144e17b43278719025e26c45a88a270bda193c5ab8b670e32082c4d88b7d16a2289c2f6864f16ce2d5c146828b044e2ce417f877705f11c664d882ad05560a841578719128a04b470a8b92928b1c644d88b7d128a2d225bec28b0522392a4a2ca2713622ce41e98944967307c459c4945851a0a2c1ce833e8e331c645138bed05f617b44d88669051e2df476681210ba2089c7ea47198cd2197c51385ed05f61c644d8828d05162df47f982270386080c0ce894496fb19a432f82fb0e32089c17c4b6796a22d9a5abcb5116ae2d9e5b38b7c96af2d445ab8b67944e17b43264b5796a22f6486c8b5c96a33ddc7c58b5d16ce375c5ab803d144e396c92f8b509f173f0c83b8bcf13ca3b3a7bbcfc31f16289c7bb8bcf13ca3b127c5cfc31f162f3c4f28ec5167d3e2e83b84551f1641ba7e1d219169b2d345be4f8b8b1e2d9a7bbca27167d2d3683b8b4c9ed30f1c23691bb0bf10d5e1ab80b50f4d1e762cb879c95b72b6c0768a5a8da71b4c78f4d859b0a0a1a1afc35f04ba0eba66cc35f04be0eba10ac3630ece0eba0f0ccd90376078410a4a73a4c60bcc5394cd98376439c10d47c98f923da408c8cd89ed3044c3e44727885a0f72174c35305d1143e287835b0e4d) (ReplayFast.packedGroup 6 0x2396123821691c70f0c1df862f1c41237e46f88f90e9e236a46fc7550e92237246ac7550eae23d2462c24311ea1d5c46d42ad8d160ab2451c8f70e9223d2437c17104861d4c3a489c911ed216e40f8d4b070e344a40fc37f0702342a403c19f1019090e3a9875511b107661ae821c817f201c05f81d90c1221cc40381d90c12090c4ef83c3077e207c2e3885b10de16e631685b890b7082c0b888c50e9a228c46a885b11be3cb432848df85ae470a46ac3c3077e1a8c2de8ea711970a9473348c587860efc4768e9310c5228e1e183bf11463a4c429481f8c06082c0b883c3077e237c35185b90b7a18b475382a5056223941d4874d1141076605f88070486277c0b883c3077a0efc40f81e9118a16e42de862f0c5a232c511840303b2171c471874511c9076615882a502e20ef400f8013003223d447b87490e8e22a446c83af03520762465c425003e0efc1e18243100e23142dc862f0c0e085a462c3bd077e0ffc45b481f817e201c12189df02e2207c47489f911d6216c3a2875105ae23b446a8ea90352202240fc3c3077e16e41e183bf1d2618b442f88610e8a218a05fc3c3077e02fc2de82a50d7102fe4038243017e182443740bf848605c447580bf11da1d2473288a2817f090c4758807084a105c40f88a3017e186405c8808903f05c41e083bf0eaa23547319147103e231425188cb1467148c24a480784860f0c1df88e70b7a0a945198806947328e447742438486109420b8309149d29462e1885c949f090c403c8ef0d5605c23fcc6a10d863c7a121c9df0ff2081c1218a4f149a017440385c110191c36212841d0e1a0b5c66c8640949b293445a4a4f93e61fe612183bd077e293a121c24314821fe41218a4107860ef4009801d077e167c348868f14a221dc201805b015d29460b886ab10bd21de2e288ba8487277c43b83bd0786167c34786910c0e109400f8013003a085c1218e37015d288e45d88bd0e8a22fa43bc9df0ca119fe33f887693fb27f443047f994461fe2520c3c3077a1a0c2cf49df9482007c4ef82611ef5293e52783ff1169293e1de83bf0b860ffc42a4a4d8b8222ea520c2211d6528fe47788e71473171442e4a33884a105c7478e910d061842512c6451ff927e64fc88ea93fb214c3a9885e93f323a43a988a293c3226445d8753117921b60e18886902b23c44778753114d156e2ad88d68ff7203c0cf88da8ab723c43a888ee886b22143a7888c880b23cc3a488f082e30ef44f08fdd02e2101463f89fd1c823132202c435080a22e221ac4050bfa0efc21a89fd0786156c32285b9116e16a46eb8dfa8ab7375c6fc4405877e05c4202443593fa05c44fc83bd1cae348c7b08c2e82e310d41de83bf0ff6367c0b88ddd0b260ec44364171877e1fec4fc8d27077a367c40a817117762ee421a8425082e3a9c30c8587078e11b46e5855b08b520561df87fb077a3cdc6cf417198fe10d44fc817119111fee51284350026007443487fb1d36016c2368815015e12bc3e58872944b0ef44fc8d23151636aa0b8c3ad02e1288645d89e3894a22c24dec819096222ea418c41707860f0437d88308ab70efc5dd8bb90846105c1e183c10a7a156c9358dd2886b278c21a8423082e0f0c1e083bf137a2ee45dd8ca71b9610ec5108dd30df6114c29e91e494430efc4de8ca71b9644b451049bd937a278c21a82231cae333a4deca2113c610d480e9047026e26f41118e571a1126f621189bc944327e45108d32944717144064a1f897644ba21aca1f14420efc21a9151194d10d650f8435151228864fc83bd077e349c69191fd22e9287e1de8dab13f234cc50f8f3718fd287e64489f904920df41d6807f10012806193821a93f327e479b89e293f3278c4fc89fd23fa27f44f18a01025e0f246f34a019402278c009801d1f61280694380e100f927f61df8dcb20ee27e24fdd11d015d27e61df8ca71bae32ca4f1c3bd13c30efc6cf8dd71b55277e11087fa93bb0efc1de83fe93b722c487d88189183230c463881b87820efc25884a510362c3446049d99066223c18388aa81e7001c00180f28f3b10b43ce43a19dee0e8201cc03d007212624ebc2a71d3d17a620d85e8939713147ec49bf8ad239b24dec01d02020c9408349bb85de088c84849af815a472405440f3827203ca491c1e31d0618da43fcab9157a1d2c557487da33a10b41ec47e3815e3e2478a47a592462be23c7cf1702091d7612285e7043a085c17582268e771b0c340875d0e251c3616b82711d511bbe3a286bd20f11bb64e584ad09622a9a365c2a3054a0a8415482a7214119fe43f875310f918d623084828c6302d41a687a68c5704bc6b0460b818e1c32299c4f91c5d0e9e1678329074d14b65b78612817f1a0c05f4297a22e047c3ca87b481730d8c05c82970ed61b3494f842704ea0af4196831b24aa42dc78b80a88a07287c16043578d0a2f1a14bc27506c61dac92a80b9065a18d414b90cb06ae194a0a6c0ed02990d5e3058eb485830b0488f429784ea0d8c3b582bd052d0c0e00d8eec857b068c71a41038dda1f8c3d1911e817309d41b1876b24aa0dc454683a91d5627e474e81a90346064c15e92630c561b0c4ec869b01720c0c39d83571592288c53789dd02062b721abc357096226ba1abc4b11376275a181c69b159627845388a53144a2b84081c28303a2)) (q (ReplayFast.packedGroup 6 0x1a2c1de83c10905027604d8109034605c4009801d1152059404e84ef016205c404d81a31152059427780bf06460424009801d064202aa191c68d0d920c8c389432185a61a3417ec29d0487109400f826c813b0ef41e0916f017e1c5c04d8425003e0274364824304db0cd410d42438212004c00e80b0813b02fc04d81090026007404e871082cb0424009801d0cd2236435086c309f2082c78f868b013b1a34058409b8486026c136809d02663c5204ec26d013a090c04d81a3017e05c4212801f05fa1d4c3a68165102a16e43fd88f882cb05c427a833702c90bf6136809d0486026c05f817105fa0c8427a81658d1a059433442fd884a007c17e432182e20ef40d18815013a231404d8425003e20340cf832110b6098410b426d813a090c04d81a302e20f0c1e0826d0b0e105c21a8815118a13c434a833d1112228c6a98873038627f4212801f0e750cf620b826d0b0e10d404d824302e2027446284f10d2a068c40a80bf07860f043a9874d111623e46a986fb0fc60cf239dc26710591bee0e18861105e21d221ac417013a090c04d817109ea10d446b84f98eae23ba21ac171013a105c04d824309ea19a435084f904da02fc1e183c104161bec39d87571112070c21a8873105f099c113473b9186236425784a1103a43ec46446698cd223743a688d88cd31d5c3a788f6886b215c3ab885e882f0274121809b017e05c420b84f50d0210d4334873b0d66215c3a788628cd31a7c12183c307821bec1508e8e886b105c340809b048613d41368587013a02fc0b884350cd21c4c19c8864886b1a7c1e183c10df61cec0e18434882f105c40fc9dd1179105e136809d02e21d5420b886d103e209e0e18884903f026c409c9dd10d20c84401441793e6277442a426d84da277445a4321833e1f92136c3bd017e0ec204ec0bf077a0ec4121809b03462284136809d115613d427c889f1136105c4298fa10641105e0d188a1013a22ac04d88130672105c432481383460274455809b048613d444f8813034602fc0b8868d1e2a1c4c45486c30e9622b204ec26d0486026c0d1817110ce207c45487450ea222b444f84f11136209c42981c3110202742578816904f026c212801f04ce209c192882d843a0db43198d6a904f068c05f8e1b1001207e0d182430136207c4f98852903f04cc78a88138386220220bc33310cd0c8625588a88487026c121842503460c8440988aa8643068c05f8171077a0ec44508c170dba43b217ec333064109b60d188a68487026c1de8171017e0bf457e881f06660c9420b881f077a05c405f87530daa068c40a82431aa209b4406424382e202fc1de875304860e1c4038d1a882f02fc20b882711c2221c0e189f310b920ae1e083bf1465209e05f841702e20ef487686dd104e305c42c80bf077a004c00c8e851b5e398c0fc80611859209e212826705be08148e1923c903f109400f881f104e0b7c43891c3042d209e05f841710a21f2c432481f82e21d4c36a81a3084a007c40a87fb11450bf621282fd0136204e05f87170672007c50042fd85fa026c0b888f50e9a23e40d18815084a007c3f187fb8ff6085a407c6910b411fee212801f253e1b3c10d47e382e2068c40a87e3101e1f96136807e8fc723543fd45b991aa236c40a83330b721f8c0cf880e8b730e1c1c085b90fc91f8e1de8d13103e16e6136880e85fb0bf473183bd078216e43b0c685090516e6009801d0fc5105e1e183bd0d06168217ec875013602fc212801f0e2e1a0438886c90672086a04dc2fd105a026c3e5883e85fb004c00e82930152026c731883e8137026c0d18833017e05c43a987570e9a210441d88430ec21a2c41b84af102615dc41d81a50fe5026e0d1883302e2108c1e183bd078200741af8417107e1d5c3a6883b108620f427786a101361b0c10588370202209c37d8f1f1c461a34417882d05fa338c63e84af0272204c3f981a51a25105e0d1883306be02fc0b883c307821a7c20b883b0e9e20f4421820b0df61cea20bc1a310660d7c35a881309de20dc211841707820efc90d82a70932128c41c435f82e2108c20b8013003a21042828753107e2e4c954434382e2004c00e80a90162069c5c9855a84bf007c7b841d98a5239fa0d1c1a303b2095e1358425003e097c10b420f87860efc2dc41d9817e194c0d1c80b07860efc0d1820f04d2232c2de80bf077a0d0c4738e9d107a00742118a8d03260404212801f190e0d7c12b81d91db10d7e5288a3911c21a0c5e3434384d2194a107c0bf10e209d432941a3884a007c951820f017e004c00e81a304ea09bc1a1835f0f962f1c34280b086bf260c4704343877a0ec20d1c82b0346083c212801f068620c4476835f042d23b61e183bf054a0b5c2de8a3e906302fc32943438f960b6c747834306ba0eba415c0bf04d20074197832900263a1447880a902e2398c15e88ef06c61d1447941a3802600740ce81a31d0e004c212801f003a23a4054420f884a108c20b83bd083a00745d28ba3041e06740c981a30352040467688311056044c8788dae9063004c00e8e86841f083c47680bf10623a1441e48ed905620c61de8d1d17462e94085811919da36bc179883108fe3c7a107c425003e4a8a05fc3bd017e0efc10748eb91d623b446e874511b523b63a5875111f123ae47a88f70e8e2362474c3190435) (ReplayFast.packedGroup 6 0xd8c4e840a38daa028a0c8c4412569058e224926c829b106c2ef411f854e4812082c41b207d04062b38e9881db160492540bb8236462205cd1cd19ad028e4ee80a2816f109400f8269042d028e45c80bf0146200c05c88688147028c5118170814702fc051816305b602dc4ee88bf1d5209d440140b7817e0b6c0518163016e0eac1b188f2816f02fc16d80a302c6109400f8e910cb223cc1b1821517fa1d9a05ac14718a5028e05b80a3016a02ec44f8e63102e451c256889a817702d405b80a30176058c456882b113a0bf444d84a3102d02d605180b5034202ec00e8013034e02aa05ac0a302c6108c1e0841d077e02d415982ab06c60d841ae81910722237444b884f0a6e1a1c24e888d11a20c1495b40b5816a3e9405140b5816a028c16d83a9084a007c076821b063a109400f88e9068503b605a80a305b60ea41969255068502d60b1825711e60e4c05182db016a186c3b340b5884a097c12a8a7902c6095c479839908460ef400f8013003200741df8e231cfe0da40aa8f71020209a4131819b00c2100c45c40a382e2068c3a88163016e02d4456889f014639fc291889d09520bf440b40a382e2068c3a880b7016a227c05181951001028e05b80b502e2068c3a8889f02d6028c0cf8800814702dc422888f0d7e20cc4ec82e901da1ecc3da87a30f2a047c26c889b020a205c05188810586447a082c353050a058c05b88ad02e2205408282cc816b05c40d1875102c6007c0098019003a02d4475855b100a02e443540b582e21d44106810902d6108c00e81970352069c080880b0fee20443f880b5039e1ffa05ac0b506c6202c14286bf060e0d4c174814d0f66142416686f314ee18cc40481d30ff9083610681a103521fca106c01f0026006400e883b033a20120e7c20d1c4507361ae82cf06320ea20d1c163016e109400f88a911ee0d8c0e782cf0346495447483a8834702dc4548171034607342ad41cf816e22a40e7826d034602dc1a188a8839f222405b88a9039e0c3c14141cf816e22a444481cd039e090c1608822850720fc136c19d1019090e0b8855b11b202dc454816311ee0d8c0b582d9031e066c1d4884d107e135c106889506a60a2a106c425003e08320e7c171016e22a40b188f7039a156c1b18425003e1e7c3d881cf10460b640c7819b0752213441f903b112a0836367831b253e085a0e7c0cd016e22a4009801d101a067405441cd835220320d1c275101906462128423056a0d74369416382c605c438e89dd1445059645980bb115d058e73280bf816e277444c40b782e202dc3a4881e816f02dc40f40bb802600745c9927b03223ab205bc1710eaa02ec0b180bf016e237c0b2929f0cb21acc0e740b7817e02ec0b1820d1482068c4ee88e3117e20ac94f86590d761b3c17086b310aa22bc45a88191162224445b82c503a219ec05b869d08ba0a141a48b14834729040e688e0817f02ec0b181a3048608344f980bf13ba22fa05fc82b03b2272405f86bb13ba290430e88b910aa22bc45a88b1112218b433d845d050a15e445b424382e21d5412141a38176058c0b887550346090e4f981cf839e290446941cf90ae1f2c41341a38176068c0e7420d877a0f04342819106be120a0e7c16302e20f0c1e0840510f6212c415834b119a1a740e688e116de1a0c42e82e11aa60b140e7824b1042224c0b98285060218c43dc41cd93e621743e5886c834702ec4ee8813106906461de83c109e21d820bcc3c3077e22dc749885482c705c43a98371107e20544628873100e1f944064105820a18b431989f903a619fa082c1cd02e220541e183bf0b7e27e40e981d10cfe27f41b6825b048d02ee0b8875306e2004c00e8109061a083440a88c50486041405d80a91046037c055826d02f222541a48163109a0dbc2948a770345058e1de83c101da0a5c2698482817704240b8820d118a090c0828371102a0c343a983bf02c621340b782d3069a028c5b988890322233c14182bf223e225434e80bb0f3e1e843678e7f0f4e1e5c3dd929f0a12053c1c4822b0cfd0b4e0b7830d0212004c00e80b1118e09b426c889506920a2e0768296841b0424009801d041a2e4c3e580b0841b0424009801d2551068e4fc81a30d3604240b888c5048604141b88815061a1d4c1e183c109a611fc6a98895050a0d240c880a310460b1c0bc829701da213443784670c66233c33f80b703a61eac3d98e7c83230c340848013003a222405482bf223e1e7c3d8903b109a058e1b7819102c5068e34d8171048623141b888150ea60ef41e08483041a1a4c53d929f1112233c33f8283057e447c1a581d30f3e1e9c05d884d017f0dbc8a1409d894622c204dc0bf013a026c0848013003a02c45c980a882cb23c43aa88d6817f1f2c04ec1a3017e05c40b2809d102a21cc742880c82cb05940b881a3077a0efc1ff89e084db0f0c1e08e230536354a082c423003a04140ec81008487228c3a9874d11f1027604e816582ca02fc191809b034605c413682430e2d09b6145868d0ff200740848425003e004c16988ad0e96227c27780ab04da209217ec1a510010b4e145868d0ff2007408480130cd213bc05582d305f9059604d8109034605c4009801d077e02c4054868b16e6059427783210eae19a446b86a10d86082c78f4321913a129444f416581360424009801d0162))) (q (q (ReplayFast.packedGroup 6 0x392418343bd8daa1f721d5cfd31f990ea601489c4855b375c1564391889a0c321c4c64507110e367cf853a8717088493e4389844a1be483a436d8e6215dc7c1436385e208620fdc137045207ea1afd2311a6d004e00984f286bb004c7e4435980262d9a0eac01303a9028600980a0869f004c722434d802640221a4c0131b290d0e0098efa867b004c80d432180261b1218cc01320e50c3e0099082861b004c264430b8026393a183c01308510086009802085fb1cc42b842f9953e01744a942e99a8634f2170c5a50b863fbc31d42d980262da2169c647242d06462ed86430321091e1b58e95048d077610d836b03b90a2e2c781f305150b362f0904e8507004c141901b1c450b2e83b8c66859312fc83242c386fe094a15ec11d1edd0ab683b8c60852f0d2c163802d16690a2e2fc81cb0616094a141c44d1e0909d6009808d20b509b62f0821c82ef076c74141738e0610bc8f283cb084e3e2a0b7cf631f4d05b60b6817702e605bc4da425d8d1e3d5212acdc10a7e370a107c7490e9a269a0f2c509028213fa0efc3fd029a365a0d2c01306d22da473f41a385a24132081c67d0205068600981df03ca00820bfc01502fd063690c878c82ff2e647c0417985de048c0b8d0bb043905960f881f91ae902de10e831f042d027e15f82c2813b402c10b409b873a1e3200fc10b19d50076205845480333ebc646401393ba22e400f809b02fe00643be8012803322e41e183bf013a3a4c00c8275055a027445c81e900320f0c1df8e9304ea22ec0bf88bf02f2007c04d8743117a1af400e87810342226204ec09d003222e400f809b0e860efc42a88bb10ee171c45b88b511c6083c86f8879117e18743218359016e22f435e81651a3d027645c801f01361df404e80138ef6004a00cc09f031a007c1de83c1077e125412a80191172007c04d856111661dd43bd876902e1063604f801f077a06920b8c781003e026c3a1817082ff22e400f817f0135027e45c801f0136027c0bfc7650ed2007204fc5091172007c04d8743013e1dd43bd878102e322fc45e88bb113219c40b8401982fe068c00f809b0ad622e49438423078210741df809f0eca0064586818c834b368c1e083bf092a069212ad1b51b35069600f83bd077e46d46cc41a382fe22e400f809b250e068c24282550ef6069414b881884ab068c24288b9003e026c4598a210efa027400941a3877e0f048d9417f803e0ef468e417185921abc3f38b86817f371c5d78cae803f277400f40b787860ef48e740a5825a3c52051cd890099027e211841d051614c204ec20b013d007e45c820b01460274009801f013f1d9416980be803f027400ec01d1165004e44c88b3117e004c00ec8bb137a22cc1df84ab115e2dcc4f14019937a22ca009c74f02e21dbc45e801305f60c2c78a888280271d3c0b8876f117a02943f787bd0fd61f3c35e801f0026006400e84d5115e02dc1c6817d02fe3d6404f8818816f0b1c87c8818814b2e1c0d185090a16211c14188b08147027494380a3014a02dc1b18763057a22e410582550ff102de051809d116622fc45c877702e21d2c3b988ba814b4a1c12e80b6814722f405180a50ed622e205bc0b7250d029645e80a3013a22cc1458a210efa22e204ec8b9013a21540bc82cd117602943a187810eea1da444c88bd117e1af416581a182ca09b40d08878814b027442a82cd1176082c0b880a3117a029444c874d117e1fe434582e8859b1dec4f9416581461d0c33883c3077a0f043f587cf02ca22bc34784830b32134c2f686e883430d3c35e80a30e864a1c1e083bf170e068439242cb869e1af416480a30e861a9c94383c1077e22d452682d90fa61f0c751879b170e1c9443c81a18a12187424a81a11162144c42340a58eea0f0c1df8e93250e09cc0d483ad0aee1c34387864e813b4a1c04e88bb014a0b2c16688bd0eea05c417092bb11310b863a6824b117e2bfc43c42cd813a22ec45a83c1077e028c3a187810ed2449c44c88bf0fa6092c3e18ea310f22e1c4718509116e12548da8b7a85970ab445e80a30ce21d0c3c08769113222fc12586bd069e21e443488e30c0e22dc16685c51106449418586770fa63cd475185d30e49029604e88bb0596007c0098019003a029415688bd01461e043b48899117e0b847ac82e9077a0f0434782f885c30d3c35e80a30e8619c41e183bd061a0e2c3dd87cf0dde1bac45785ed0b310ab634482e0814b027445d88b505fa029415688bc814b0b2c00f80130032007405187430f021da48938899117e1f6c0e1834f0f7a220c1c580a5061a3d6217ec09d11760ba64578165894212bc4ed409d8a7a0f041df877b02ca028c45e86b51d1e2064153849901390b861e183bd0c06168212ac68b0d02095216cc6730b821aba169c6810ff10ab61de83c105590b3e6b28d570b5235a2166c3c3077a203a162c69f0d421e12161c30b223d0a5e45d84a9116109564608255095e12b446c4255903a0954411428b88460f0420e83bf092a1264063853685070f041df80c7093909d652688b684db1884840425f9a9e164c6b340bd817a453a12bcb7d2135047e157811e84ab12ac40d40f3821603ca121c5e1137508560988be8841b191c5a841d3844a44020e7c56721dd069e01e8d7e83471d1c28741a184b224720cdc4650a5501062258040832f) (ReplayFast.packedGroup 6 0x407c8018c1c870b3f5c61a42199bae064661286bd1fe9041e109805b066e064432281070c7600dc6eb83851c5a314c4e282291a56392c30d4107866e10b41a7821300b6064404a8baf011a191401b84410bb6375c5e58071026e44147168a1b0a0e107c11484850b4a041c31c82191cfd06462168dd71aca1cac66e8113203a12ec5d78d0d1ac603840c88c7f255a155435584df0dc2013450d84dd025a128c4dc472b9bae0d3c38acbaf1ac51bee2168f910b2a009c2ed844d2166248c39a83510d8f101c88143858bb63edc35043379bae0cdc36383851bae3f748018c2a8d5b19142ed86ac8d8f0cdc6eb86c707091b4e67b89c51bd11b1e19b805b07be18c47ee8dd71a32191401b85db220a40842268da28d4300dc6eb9021203a33d21c2c5fd1b490cde6eb82131a9e0be67ee8d6480b7375c656805b1bae0cda02dc2f9070a375c02d8213012a0884216804d16c20094322811d0bb63fa455f8fd30b2a1b5435086f1206a0d4404786c718c601e407089fb20bd1b1e2ab87dd23061b4a350c04d19661c5492386c71afa32aa02dc21305f2025421685db1bae0e1432281d30712089483a86150e1616545b0866f004e0d44047910300b60cde8018c0480b7009c65986b10d56016c0968f0a80b732cc2aa8c630aee04644cb8a3d00b60cdc05745858aaa460a1c2c2131bae31c217ccdd70e8e32b2109cdd7042637841c2872b03e60be402686a10b0a33ca350cdd70222390c1618ddf0322379a2c2cdd7064f10b41a78baf1bbd0be61098dd707be0e146f081f3085a088c5768de7255a1aac17c8407153d084e1c2872b0426375c5e78bd11c5a08a40138327009a04745d78de90a1e35f48ce8df5096a1c9c2aa8fc0864f009c6eb8bcf17a200dc2ed83df044648547e9821719ee160c4e286e91bd10c0e6fa86431281084e1248dd707be084c136c4070df5084e39583850492375c01281f31c5a08a44f28327009a0b0c2c285db085a38b411486430dae143c28391050b4a107c31c86a10e5a2ebc1098e231a2e09b41a881b70eed084e6eb9047026e38b4114858d060601fc7258d2b0426155c13a893f00a625fa36bc2170c2a06dc4fa4585885a2f945d785070b0a37ba193c42d0bb6375c1ef822315da48547e98217187e1ac40db8583037e0bc40e385870e4e0c9c1a88a1502262db22c2c5a5089a0c348ce858506a21c9a1c2cdd7070a19e66d0853b9fba37821c2cdd70ea21cac6eb8fdd173e2e6c0f98e2d208e286c2838baf045208bc1158137090a121c24585a50b4e368c29d81910e3a36ac355875904a6173c33c86d7070a38ca37dc07d0df51cae6eb8cad0eaa10b439585db1bae32a40f98f53180a1d9c576804d023a1dac6be8cab1f663d2c3bec00308da1dde0e3858722811dae21684b50ed62924336c66d0c211dae6eb8b6116ba161c82581c7233e32aa3b3ccb306121aac58089a10ec3017454247559bae1d1c6f087519e9236923a3cdd70df11cee7ee8da08e57375c65686431bae32cc37c81f3085a3d4c1618c05009a088c17c472588da1c3608c8f4e8df7081c35e893c8df33f7464646ef9fba07cc6d5918d1a311bae047808d09a10be63a192ad0d560be453446e9885a35f48ce8391098e46ba369ccab069e3162367d037060d1b16367804c8d7b1af43628c368d9f0f048de8d0c8d8b1af40f98c248d7b07c40fc8d648d6b044c5c646b39dce15c448d41fb884e07ea357c00f015d16fe07085be8d5b4414823841f25491aa604680208d4f11fc6c7469d8bb6190c31b4695880e020c4c240e7885e190c073469386021382347c4bb23891a2e25f907e8d0f11cc23787cc85eb06847a84219844217847bd821903760bd48b683a089671ea406a84b28cff1ab43548e328cf7178433bc223217d19ce2b680551e4119a68ee8f948a77113429d84270c810db650d8485208e04dc226836c8bbf01e42ef4659885e176c322823f04423ff489b8abf24fa1a242c181bf014d18ee1ef86308bbb1c3c21686490736074c6c282c50bb90e8e1d186b68c67165c2ca92968c6301e431840a7847e025c1df80a68c63191411f82211ee2025c13e858307260e9472e8639089a1b3c39e46219586141230dc44d2381180e72689d48bbf04bc12b89be801304dc00445c5825a06ba2e1c47d16f108562628214837306e40e445bf85921efc09791f502ae12621e1c12d078516e6381856d1e7d168679182ac8b3341dc63b4579a0ee31e22add07718d914de37392771d9914c624489908a5712149534529825e404a287c5db17d9142e2ac905c83f700dc03981fb208d119e1f484670a2913fe113895088cf169423344f98fda1caa279cee11e8d13c602a821489b341b463d44d787222ce226ac2e3187d0c9e1939098899f057415d44c989761b9c77f44ab9f0638b42838577045216943238e26893b10c419e448385720ad40af8ee288cf1c7431c4435885610d222ec4c508b90f4621783d088cb1784111922287a3464c1e884ce88bb04ac12140e78bb6039a21ac4bf068510a62f3831887830f0463f83811231109625a908886db0db429d4303a08e38b409b82290606041a211c44f060d10763738ef4882f1a6c34e83e0880b113485a8ee0801f003c82843bf889a0c841df440382363b921e1d1a7057603948e543c186fa4ac21dfc44d2166)) (q (ReplayFast.packedGroup 6 0x1dc41fe90071e720fcc230903716e2386424b8135054e4032232c42d0d9e1dc21deca99220d0d3601f846500b634946e28c9b077a355c03f81f309d60134111834d00b637142ed842d004a479c7e98dcb0d621aac4a944eb80b60df408b82c3049a372c114850f1b8605047b543bd80b62ea43228659047e08846e08f7b0232160c72e844d16760ef46e14465807e0efe77e82ac87274544156434d87fe2522150cd8d2261054e0db822320cd029e6f08df5248e37a201fc7ad054200f4053803f02a63ddc399839302623ccc4e5844b007a3f745e78cad17a237d467b8de9088a152425e8147004603848fa851d0a2e08a424280f909d6037c1a643939b4a353c0f9824f04520384111846501da44da0a9c2a1007e272c3d6844b014e054c3da8393009a3f746568cf70222390c396424183e6094a0a9c2a1048200fe3d680a704f600fc3d682a1014e0efc31c81531fba37846fa84710aaa47e48318cf68c731d440a9cfdd179e37846f48471096e14fc26e811302a633da1dfc03f0f5a029c2ed8da5174236845ce83bf1b56155431c8d4f03e63b3c1148677172e088c6758217022612ec0db81bb09ba0714715846d15510efe05387ad173a368401f82a10ea2368c0a98af719d500fe3d680a7007e09ee37c8cac807f1eb402682a1014e0efc01f83931fba09ea1c9c04d1b4a353c3cb8daa807f0924146803e84f737846fa811d08e248e201fc44b0bb619148598079047e088404b8f051cba1e547bd827b0726388c2db815500363bdc715803e877f1eb41df860f9fba2a821dfc0a705421eb402687770896176c32190b31b4a353c6d08b9d03e604743dc8ceb1c86368c2b5850f0e6208a434e81e3049a16d41b882451e5627bc71586d50dfa0efc33a860f13811ee64248da322e23d2a3dbd0ad19211eb683b82a10f5a112c05387b50f6e3bac66547b79fba3bac64c47338e1e04c479989cb01ce190c2b6839d15e21e243c6859f0b461ccc2759123035d1ed602a830a84830b644e5844b04821e522e4c157007d090632280e70ada1c0c1d282410f1a0a9c34186b6848301e432280e70ada1c0c1d282410f1a05a434185a30b911eb605390770f361e8e70a87a282a7048c01180e117de48cc8b5808d01be054c0a882990cc645f46c382ba89ab08a426a47a39fba32da3cdce15191d1e5e0f982c28f2b191411080971cfe3c123bbc0790eed18e603c83990c711dde1d286398c8a08fc110827c8543016c05382a100b6029c31c805b1fba19b683b8ca08c7341dc64542a19b8a3f746cc40a7814e0a8423ac4751fb10a86053805b05422ea45d6846685430a8483b8b58854317b45138466814f029c31c83fd008219b407082a1040a471a3b5ce790e4f471c10282a7092d19b6216913507fa00f479c844b07e6117c020802501c2471c10282a710fa125a31cc05b014e1d9c6ab8c9b1b82016c6e281f3004a10b431c8dc3069e33c425d81130cda372c95682c30d5601340968223143119b6226842d0bb6190c39889230cda1c9a31ccbad1752038431c811d022601346789233011a0a4c14c82ed038a06dc7c086a88ecf016c70a8763a0ee32723acc3fd1f9e14440208e368c73390c7a5917119e1029e0288079004a3fe4322842d0bb608fc1108f711fa62afc13e8583037e029c3b186388483090439983951a210e4e120839304f91d5608e8f4a8caf39ac62c44738cae49421d9c0e11e8a11f409787c5034602b2100c20103460ecc393446f88e611bc3d647518c861c148af473b845242c429a46e99cd612ec62c46a18e4e1204374460983aa0812233cf230c6501ae01187b680b701ac02d43d1986612dc452426d8912119a0d2c551230d01ae0358249051a0f7c32c40b5828202d2035c73b07a209b402d8dd707be01ac0d28c8d16c22d7431941a584da016c1e8873b00d60f7c0d284c5024a4344809849b0046038495c8a1d17de0ffc3509147032a279a0d2cdd707be04bc5be81a50b5e2f2c3198da28b5f00dc4e241a5825e2df46758b6d0c6501ae3a8842f0bb63a6c1e58e2d0b5e11b42c38229098a049428280e70f1e411c28381a5026e169403586390036182489b47519bae1b4e7ee8cac8b5f00dc6eb8fdd0da50a5634d81c5038e0a5414f85ae8e8f10bc3088b4909f91a866eb83df07fe3ffc6d143d180b610bc6eb85db07a2318c18c8baf1a550f4639d83d104da016c6eb86a10e8e00dc8108dd7204e368a3a3d02719191a866eb86a11956427462c4735995a1aac65943d18e6a14247ee805b1bae3a6c2368d2d213a0f4467b473b85b2016a39acfdd00b6375c396c2d91bd118ce01280e1025e47d423e8f45092a18ca395cbaf18e11bee08986748d5b3f7461b426d9bae0f7c136424384863d0a31dcf491a9d18c67358cdc864f088c193455d9a3240846d143859e92323219bc08d02424032193d24700990c860ac87e884870c841a842199956362c6314213870e15740c241918246090a02dcdd700b637840c890031865064602d8dd70426358410c8cf319520f7c80e81908433016c6eb8ca91bc20c9c6eb873a832318c469441079f6e377a02dc2131bae0f7c02d8037066e025408382190322191437d86d3006e375c1c289c52006304a10cc2190d5a10b41a780370882375c31d8de9203e34b231dc42d069e00dc2208dd7070a) (ReplayFast.packedGroup 6 0x25da1f5c9a9126a144c4c943d1807a112c3168e5f07f50e46352917a864f273c55c84a915550c0e2af85531c090ba6907804c85b30dbc1b5863c84cb322408e81111a05090e398856b0f1508665928b210e9a2b92106cbfb17223c4a0a9cfb51f2e3ce202dc54f05d100fe2af8c7e803f016c0a9803f003e30c46e281f91fea326a0d6c7430add039e31d8d60807f06b40a9801f007e3ddc35e8207060500fe0d689cb0722112c0a9801f009a00fc35e820700fa0b647ec84c3098208641218111121213b4274820d0586099432180e718d61ed42c39035038e2d740798b7484cb32cc7218dee841b2dfc106424393962dac5b683ea843333ac6468ec11b4500fe01f81ac841b2d341f541ad803e083410381530d7a01f4132821907a2176c225801f041a054c35e804d035a2cfc5a18c33184a30146098115004e0b0c61a8c3d233a1a8432185b5048506b60d68ff5195106b602685db0896401c25a842d023a0c9c16184751e8611b427086d5035a3fd465944758b0e0d3e0e380031e0d090e21682430c210c9e7fa8c7084330f4400f820d040e054c35e807d085a0d3c10c8c33186a250449d8643064e30f210cc01f041a081c0a986bd0432007c181c07d04c9086600f820d040e054c35e807d009a08646b089410c860b0c6f34219841a007c103807d02a61af402683d1023a24241818153024210b41a78218860710b41a78de9248e0c0a232c6e10b090f46106839102a6007c61586bd08c908361c88153003e08346158c05085a112c2ed86452166092414683d1186a467451243d198660f4457b8c1287a310b4619844b0bb619148598249051a1b3c7f48611044a1b54026811d07a108361c88153041a11d421681f90c8a3944001922f038d08660fc8ff51ca232a43be821888eb07e4232cff5191908366d28de1195a00ac216844b1e02119467b8113138a37a472c86751a5a1b541068abf1bea0894370804c88cb10b42ed86452166092414686cf069e401c7f486111bd212d411286d5009a047426f84ad22750e4600f84651fba054c1c889cb19ee32b4507872c88cb054c35643f3844601321c8c1530c1d0e2e37080bb070204dc9328312871341dc60141a58282045c0d24265844624ea0a9c26502a6007c85682d920ee30220a9d0ad02a5071683b8c6e82a70714132805b05b2054a0e2d0ad04ca00fc0e2838905b207e422a90330876161c0738eeb19890e26225842f0bb60c1c16c84c309822fd41c441c585b23f740b281c4871317b45138db5206a039c7758e10838b35d45488f0707963a6c06680030b0e11b40e280e705263844506825306fe320a01fc2d9007d099600f8e1504ca0d3683b8c0684cb42b483b8e150ece007c132830903f2081c03e845b1282190c2af8cbc8613385465b4265996e3f740fc844b0bb6191485985ed144e32d4647842d251232f418486ab150a26848ce82651fd109be08984bb1dbd045608a8e4284bb1aac184856f164108061b8824c82a741dc64f40a39fba37a2037c37123e1007e03782d9003e13ac369834d00de272c00f815309d63f7467b92bd1bd100fe225838b0f29007e037801f05b2028a00fc153069a01bc4e584eb007e36047bb807f0eb2007a051c4eb0402028c6464201869a01bc4e584eb014633ac7218da282a700fc275834d1a5a2dd403789cb02a636041c4839082a70d34037844b069200fc275834d00de272c6298c631c8634aa051c34d08ea01be03784eb0a763d24037c0a309d60d3422585db00de2f3c5e88de11b4a10b489a846508da33dc25d870c80df028c275803f02a608046468ceb1b4204e401181190542368c8548085000201bc2ab822923061c6c0c181850a1e392c36a846d019a0dc46d580af0dde0b546a78645183108061a6803d0402497c1c44201869a10b489a803d07fa3ce422f844b07e601043b8803f026a080473c825d00fe18e212ec0510f390806275804d069a112c1fe83f3007a3ce421687710b2a44d4012803f1f9e471c03f820104ca09bc0288abf05fe1b2412e41538bb60d34225851709d6368464680a30542368c2e38d4f03e646346d586430a1e08a4126837d009a1c149158153038d171e7f5864509d6176c1a6844b0a2e36840518c8d0542368c08c8ba1173a00f4026869d0cb2394c33b81b705263c540e285c704422ae234ec4eb0bb60d342258517009a19146d080a3191a0a846d1811917422e7401e8659036e394c0e482930cef19dc2368ee5242e36aa33bcbfb1722039426742a18232050422282a11b15145e01e842d24be145c80343919fba3462051c4eb007e028c68c8fdd1a59028e01f84eb1a522dd45bb834d089600f42ed842d226a1dc41fe846508da165479c83890146314c12e84bb09ba14fc1c88d2a8a2f1dc41fe83f3206d13ae1a6803f09d641dc28b905908963f748998349197d145e1a6844b09d60d2483b834d09d600fc33b85172266324233bd02918bd03c607880012031145e1a6847509d741dc3d1834d09d641dc2f68a270a2e1e6a275d077007e13ac62f8c8f1d923242275c5ed144e0d3401f838909d5196601186a889d717b451384ea85030a0473b878487130d34225803d007e10b489a877107fa165479c804107e609741c4807f1f9e18e671b85108a2f112c01283fd07e621f2275c44b007a176c2168025226a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c7c2a480f6845b3af407b416d8a92028c216801f02da45da109c2250a2601320d4c42d0ee2019496141438e862c8c07b81430e8a06a459041eb8e862c8c07b81430e8a399459041a986ae2f1c2cb915c81ef1d0c59286f31d1203da0a1c743028505b63a1899504d2050e27680f7a10a3062051c143014601b43a1816d1a56358c1c380f7050e0eb40d2c07f12e903de051816d00da34ac0a18d63070e007c6f6874300b615cc6ef80f705622b9408c872114760cc4195831d16462b3c56c85030311050e0a180a300da05b469581a919060e040f58563034907ae051816d00da34ac0d48c83022e33d47a68d2b027232aa0b6c0a300da007c779816c83530a1c0a1416d88b235020a1c06d0e8615cc02d80a3028605b40f58ddf023206a464186e109be12d4046838a83d701b43a1805b0146007c86080d8835304640938a3a82db01b4051801f1a8234ac82a8d34828701b43a1857300b6028c0a18cff026a28ea0a1c06d0e8615cc02d8225155d036670a8dfe814701a403680a301b2050c0b682870e860f0438f8551003e15d4158416d803e35a48ca8cfb070e15443a1816d009a06968dc918a8287007c03480a301b201b4143804d034a1c7c1c085510e860ac40d48221085e007c5ab91b9028506a600f8287009a069438f87431b02157c0b08221085e2d5c50384f522ed06961c08551231604dc09d920082db15d48f140d9814601a406c804d02da0694654416d8236490a06cc069014601b43a1857301b2007c0b6871f0aa215ec592416d8aa2007c6f28d69096e046482986d5232a084c8e88cfb026e0334093808d243e05b407f831b22fd036603687430ae6028c2a88069003e089406c871f1bca12dc38f8551023228ec26f8749024e061409d8cfa81b31d0c1588b2506e23a2488a8c190a5a09e2051c06900da1d0c00f8d310e3e06a421780d91a1a0a1c02683ad0d8a2bac39f8ff11ae6028a06cc06d00d21d0c00f8d310e3e06a42a48221085e03620d4c7430ae6016c00f8d310e3e0ac4592873f1fe23a2488a8ad916460c045cb804c832735cc39c86cd060d036600f80d8828729841de8aea81ef0eb41e08ae481b32d5c92940a7824e246a051ce8905464a542614087a22612f4679406d803e028c321806d1bda32ac6b18233010e4534641408785f6190c0368743003e37b40518d63195608cc5e28bc921b207bc14380a70446377c67a8a8704a2391c8898113222a0dd40009109157a03dc3d982e680db190c3a181a90e3e115c03681eb050e01341bf8625045208c41168287009a178400f8ef904a607bc0438c59024a1314778878f06d226940c98aea810f044406c8143010e2e3a06ccc0516b62d7c0b587a70f26036409780e1136d189614385b1a29a0132036c63908ae06a432185b1009a01b49238ca88b6306a438f8743003e088c55e857b8e7e44545cb41eb8c72115c0d4806d8466110c38f806d1d9e436471681ef03d60944313862520860dd434d857b0b62052414f46398352115c3218c8d0466453428e804d014e33aa22bc1a90c86028c22b828712322dfc638828d0886007c2f08ec119ba0494262830b089e18e401e8ef1026e01d4114878f05ee45ac38484771c9a196231ccc711d82337461291b901c5115e051864318e23584923804d014e2bdc66e41a98c86028c00f8da91ad232c422281a9050e01347608cfb1de204dc03880031c7a37ca0d4c01f1bca06a402680a715ee33ea158cb250de62b92053c2230bc23122051c2b10c86028c3a180a70c86007c1588667085e18e422b4667803e19167ee8df28563029c321842f1b46007c6d4871f0e8618e41584643803e01a48369077198518e66b987391d124a4a2b2d07718f9153683b8c968a271b842b244578e3e0ac61108abc835318e46f240a78e8606a4158804d014e3f7422b42b1803e3cdc15844579b42144c6d186e1096e1592158c2b11b72115a0d4c01f03523a241cc864503521c2c35842b18c8615342ac8fdd1bf906a600f82b10de639940d4850e8b3f01f4275c2070d7a2502158c01f09d6167c15890851d7a1a72158c42d003e13a4596807d0e7e35cc39c82b10546184433386cd0b760814803844f07fa471c70c92068d3b15bc276459f885a08948bb44eb803e13ac2cf84e90de6143a275c01f0b3e088c3098fc70e722cb40d4c1a91d7a13aa2cfc69d0446007c30986830b3e3a442c0857f054a0a8c472469d803e08941cc86131f8e1ce47308b2c8433086434e87570e9e2cba34ec21915d61d2c573445189be1034228467795c62c043a68b048ceb37942a18dec8c8b3af42b782188c8715642a68dac8c73491c6f645db928225d4125895c831f26544d0874b1349047e224811e817b063c05e45c7803e4612281c3050a050d6601d835880cb0f3c032414d87fa05321aec35d02d116160ab81b28acb047426f453b855a3492234c46909a1145e7398d5889870dfc2614491892219ba02dc05b0a2e14ec9128d2a8abf02d48f08c628a9f112c01e8391008238ac03344eb964213ac591405b80b649a4699453b8aa2150c69445178aca350c2a68d348a2736842a18da28a1f26844d28745134513b65928b230e922b9217ec78d05fa1e12275c745164913a64d189a10ea625d2261cad5159a0c1457441538082054a23ac53d035d083e4d5820f2502) (ReplayFast.packedGroup 6 0x40bc68c4297a2ce3b42143c39d025a0a1c0ca90f2850f1e2c3a0836f035d08462c78cb684070e8c3c141a7850e38120d0cbcd1de100ee01d80bfa15a0592037c6d500dd020e01e846308be069c010403b8076059405f80830342371c6978df10406378c2a5848917ce409c67c420383e610f46c5846d228a17441018587149210542448ea107c20b846fb4203887a071c001901f195d06860418dc71a5e3d8461c4083834240a404141a19a5e378c6c5846d0342009401e83fd2192161c6f881f3038e001c0db8c290042023467c41a19a5e30e48178cae817f00ec6fc8165017e06846f141e78ada04c41ce809b16f243e40da41a18342371c65785af257233e20d0d029187207c410392b908fa04bc67c8b79009a089c0888a08817f02fc0d08caf0a7e37c40f983fd0bd2111401e84b7049e436411492991bee105479c852b0c79068661c81f1195e01f4222802b138a038c76a87af19f204dc1148df70bce05e41138fec807700ec2cf419da25612541538a74807700ec0bbc3fd007a009494c841507ea3b445b881a102ee117c15390c882ef386439340b78d461a7c0ce8bd0807700ec14b8165016e03a40bb81e7056237120f3c2b103af2ebc656409b8ada1c1c04d417780be01740bb8e710a6237142c791aa833b2c6c2e08b1882ef00941ee841b02ee2a944e784a3155505de1138f89025a006c05682d103ad02de01d8025052e0f3c1e680e1054e12540b280b702ee06746fa8dc516f212241138aaa833b079c1138b791b9612240f98a7c82ef0a9c24a80b71aaa05dc16a86830d6e0b6c151916b015a04b402682271cea06720bbc2a7092a35540b280a503ce089c7c48b4b22d605dc04586eb05ce1a4414c833506520c7c2cd82c51a2e3d0485e844e83cf07cc53340b79cee05dc34882d10346166c10285810afe02da0bbc327254202b2052cdc5091227dc58d84af161502665338a8704962a5201dc025052e026486480a501c244ac0b28067001e00ec0bb85bd0cb619940f382d50d6e0b6c91980a90546080a0f3d0af015d05de0b287a5015d029614b80e1004a41f40b28099219244ac14b846d1d72074425b80af0fb2076c10282d105ae0c9c919822704223ac4096831c813305940f3866b0cb615f424a8099014a168c0bb40a58132079c33584950afa196c14b8165001a003c0bb82d50d6e0b6c1518f751aaa009405292330152080e0968533009a089c0cecf5b040505de86e80af99023712052c02522d602bc05582e7014a067c096819d1cea1e3204ccf75052e0384012907d03ce16043358d550bd20a5c0bb846d07aa0cac04c82d106b20812195c49502ca0c9c9198227010e0b9c2688211073a04b4183844f0eba0d7418ec47522720742108cc8119e105de012829720fa079c33584950b0217a41eb817705a2068c0ebc205016f075c05b417782ee02b419383391ce9079e2f48025052e05bc7ab859b1f3210ac32e86910d0612540bb80e1004a1aba0bbc17701c20c9c11389e7082a15bc1ce878503ce067c4c241e7867e08440f342e79bce32cc57b8cfc846308c457742b18b1e418214bc2970107020c2754297852e40a414b83fd02ca15c4579854b0a7e34a214bc695052e11f414b802500fe2a3c4c682b11322128c2508903221e2682158c495054f1974959429782ca15c403f81d10a7e2652059c1f11522012406680b284bb08a409b8178847305842af893080b7016c4ca42318912326a0e8cdc1175e32a2074c49b054e03a20b6c2ef1af505960b681651aee48c46ba416582da07440b282311c0607cc12e416582da05941188c451c1a41dc5fc8bf71d9e2a447838f6520da0a5a016c02d005e0d2c11c4269a4223b320b2c23102da48c462181652066161c70a8f451bf908c613482b104623832158c16d04d248c4701426982da09a40e8429fa2ce03848e342699bae48c413442878876417476782190a7a08a400181b7042e08740388227064a04dc18d81ae84d3375465f8bf117e641740c78e0f08963b442da928308563b0a12ec3b1040e2a0a118cfdd1b6d08660f9906a83a341dc660406580ca44d20c7c5d30466111c7f990d91c8e3ea47d7904321ea188c0e88b7b00660d6c14f416d9bd205b46d18e5b1bd505b66f5816d031e37b20b6c16d1ac637a46f78219190607cc54d86731a5508b6225805580aa0d0a10ccdeb1ac605b421584d31bd22f145e482fb03e6163c6558e290b3e175c2ea92990bf2072c6e1867d1436121c3c8416d82da37ac0c7d25d1bd105b60c78ded1bbe37ac6f4816d1cea163c1138ab284273b3420885570839063e6f68ddf1bd6063c64186e703d7089c55d418f9bd6377c0b6cd631bd2050e2c781f3038e3b3c00381b704523bb417182ef202e33d207bc01f046205b407b80690a92007c6f98d690146050c387804d06fe2b943b9925a82db007c3a1822d003e01a433a816d003e19d46f980a3085a1d0c557860104b905b600f81ea81ef007c3a1816d1d1201a40518213031e1c7c2a4801f01ed063e2a4870f009a007c0c78d31070208643068f44843321fc3b98a92831f08643b9818f04d221fa109c01f0e86084c116c71f0459084e00f874302da3a240348de50cea12dc109801f1bca1b5414390531a610a1e10c877310fd086600f8df30e8608644ca8e8b00f22a040fc8c3a8463)) (q (ReplayFast.packedGroup 6 0x522101c1130cad08062b591f9073a0cc413d813701c2171200ccda9003236620b7cdc9174e2eac0c74149829232c464d83b7087e1ba48cb4149809a08e46e48037088204747668537082240c415e40c1815e11340a480c11bc6080c6f8816f1fba369a0b7c02507fa3b4421585b502dd03060a480af0e6215ac10080c1073a090c79589ef0e0e1c042d18e57238e3682060c149015e080412288490e6215ac202844d058a00f492f80c0848b0f1472d82951bc108061008ca90407008c2df42018ad60804101844d03f610d46e0420383f63662100ce5b0c3637120a4c0af0e6215ac1018201073a090c79589ef0e02168c8e381491e92369a0a4cf4902910806057820310921cc42b58405089a0b5c5e98f491b4e03062f380c103c608a41228e2b238e07a410089ee85af013426980af10920ba43738203007a1cc42b58405089a179c06081e3045209141b484bb09c211b41ba802507fa44d492f8f390a9e387486282d713dd0dd62188f1109ad0da65b58cf71c56396c1278ceb03d2471a101c84904060e7479586d506d207ec67884bb02261bec270846d01c204b470b89ac86df038486a43699092316408984bb073a3cac36a87310ad6101422685e72352078c12284e116ba11b41e1420389a61cc4226856b0bce18dc0f1820286b31cc42b5844d0bce18dc2d28358840716f432d86651e52080c792435989761b9c15e84e108da127c1f383e10002103c85485f7026e161c70e8a4883f71cc42b58441208e04dc0fd89ec86af47e467e43318bea1b543c4871d1f52326c50f8c58816f33ec05b8cf084f737248238cb08473431c6578faf1b8d08c66e58e2d196503062f380c11e11068e8a085870b9e128425489f081b303840d140af81b203f405782310bda289c6eb8f4501c211f4814812f0c6602b4154869f1776026c826423181fa036405790ad02e7375c00f80e1034605ca0b3c903132212a425189a11ce22632057c0fd01b202bc7a280e108fa40a493a812f0b2e119c05682a90d3e2f9404d829c815f03f406c80af1ac6007c6b48d6501c2068c7508d56815f03f406c801f01c2068c0578ded1b863ebc65540af81fa03640b3801f01c2068c11c80af024b0a1c65440af803e03840d180af0249068e21683fd226a1dc48e3803d08f2165470f83f9072e0adc3b5412581d204940bacdc51386326a092c53f09122c4c05b8113146a067c4c840b79f5e3162057c0e1085a009400f923305aa02bc7e78771238e04940d140af81d245ac23c8481239a048429f84b7085a02bc1e780b709122eb413d40b7946a2c5c08e80b7009a403c0ba40af815e270c1184167803e37ec6f284b70a7e007c6f28bd917ba059c13dc42d22d611b4240847909ba403c08e804d0e0a0bcc56041738f82422c6e640d984f603f406c801f067e03f4856817306610d2e21d8d448663007c8368e1282e715b40b940d984f603f400f833101b10cfe6dc845481b341b406c4331a15a09ee07e801f04f631fc6fd8def196608cc821851d026e245c67e427b84f6353c31d8d61064f15b438182e19f3a3cfa13dc01f064e0b8413d8331067e368a198c2330ada10bc381916113860cc219fc5e11fb63892198c51d19ed0c9e193832b870a32a2193c01f05c208cc1938ecf1bd10c9e00f82e104660c9c7678de0864f03840118af7208604dc5f78f4919d50b863228da8850f3ebc6e042399bea007c6fd89c31965059e6588cfb1bca2bdc6f640198032353a0b2c12905c103f607e803b02ca42b46b3412b9ace375c6ae40fd82ca42b407e412581c20a1a07ec0fd02ca00ec092812b184a0cc4686412b80fe08e4686828d18e24af466e812b098a008c778808d153218240b342399a1a358408c85450ae2246c093823886273f1485440fd80760c9c01d812518fe0594189817701fa31c2189c31316f211b48248d4e8627353c6388d6108e212dc1da83c7241a17bc26d41258076059409290ad06250c7e35183f886270c4c6a7831f1a1a0cac6128331a05e31c2195cd0d18e2050482390291aad0c9e6b28c250d7a18fa18fcc7112323b0495c8cdc862742b448c8d61053312dc29f82bc84bb089c094890a824b0594856803b1cb6359207ecbaf1aad02fe6eb89191ab2145c37385408077059401d825d017e42b46d340bf817e0c4c0b2803b01fa09746d58c2b191a01f414c8445141e15b467581251f0d0c4e05f8312863b129c51a431384ba00ec162cda50762163c15882c51339097605f81651cae03f4657831319f2051c222825c862732bc2228ef1026e0976038800304b90b9e2d7853a82cf2a641aa816700d70ae403542e1938e0d548d3816685b72de4151c46d20910a562c983b11566089c8668b7881fb00ec0b280fd052a369c8208db0852b03f40b28f491972480c6f1425d9c7a37c20e8c717134505261d882a281fb02fc07e816503a23d2407e803b02ca36846cc8c8d006e15746cc843d191a00dc25b8b9b228a44bc12e8e2d208e17446d4804d044e08a4117822b0292047437382bd1e12085c28682e3036e0fa4189821904960a5212ecaf7228a38b48238ceb0ba2097207ec165215a03f2162c05d15f103f60b2803b1cae10c46d084b7191a11145b28af71b5233ac2f38b451b4a0864767828b000606dc114804d0aba03f40bc42a38562369214ccc2b191a) (ReplayFast.packedGroup 6 0x26479180331bae039c6e98e09197a471c0f490d91c16179c0d340e781920ff40968e6b22ae3afc62d40c99bae039a019c0331bae03842b5812d073a06bc79180c10ec500ce070856b025a0e740d78e6b0066030601e844907fa471c1fa852f13dd00ce6eb803281373eac8544099803a002405780990182026c0cf8e090ad2032204dc009015e007404c809b018315ac060409980120264508819fa0ee326472d8cca81cf41dc653409b88aa10ec7a48c988133002400e80af0132026c1ce824d0e0e2de4795846d1d3636ec64a89c31b7902de83b8ca2813703842b5812d073a06bc05b803d089241dc073870716f2026c795878908fe1adc29782a507f616ec3af8b1d162e129c4ff40e7991e396c65b40b79bae41dc64e91ef1915026626980af01c215ac00e812d073a06bc0ac802301ce00f422480b70f1a1e2c12187010a5e26bc1fa83fb066a017487b809881cf0024057856b003a04b46eb8e6b0067039c0898553147500760578e6b01c2002400e8c891bae067c791871704ca068c0198fcf04d23772019c03322ae333a0cfc01d1912002450881ef09a6067c37381d083df00746448009015e39ac07081a3025e41dc64c8c5b08b6044474d84ad136d068e83b8cbc833f0024057801d033e3d246df419f9cd6134c1328717191200ce3738a45033e154c591401d801202bc0d18f2301c2375c019801d17a6373c5f58cb9238e0b5c0f490d91c0d00760198009015e068c791801d007a11241c8907716c60b5c65d82111fe5068e0d180af0ad603260708903132a12c425384ad130a26844c8898d1ce2032472a41a3815e15ac07080090346159411381ee834700cc05781a30461093683b8cb8846339ac113823119de36c4088812f142d08c62b580e103df2abc8ec89ce834700cc0578009034615ac0708111044e2abc4e78a17095a04bc83b8e9b191d068e2b58e6b01c2089c55789cf095a2a7474d805d19da0ec4158401d803a0022073d07718ad00ce00480af0ad6089c2a98aae801302bc004803318fe039c26984bf0c56404a073c0e7029310b4638801f01c205246ab84491da21dc48e385951c3d05266b2801f1f7635a2092c4491da20a7c3b84033801202bc0198109024a3ccc25f804d20260522092c033001202bc14381251bce044c1ab4125850e04242b58705073a0d143c640b78046038416a80ad0d0a26ba019c009015e00cc05b801f1bf632cc1199179046102de25f85288067002400f8033196637ec4e18df4806702bc01980090e0a15ac1ce878d05aa088c86740359bca37241e48da88067002405780331bce007c6fd8cb31f5e372c2248be117ca3d246d5842d061a3c9a019c0af0ad60134004801f01c239ac019842d006a112476891c722ce1dc201ac01f016e00d4092806f80de12ec0a28c9b195a16a40f985cd07c2128425284dc828b3ebc4e18dc4806b007c5ee8bd9196237246f980370882411c09b8073143607cc11484850a6a1cbc7118d1706a2068a019ce6b003e183c6d08c8d1b522e6c6758b9f097608cc2238e47208600040028035006605147f2841305ca17640f787a90d0e138412681f31b4907be1bc81ee849b08cc723824d00020c047f241ef83de0932037c447087e326a004c0af00de31fc00482951ac20c740268b79039e11b42158d4f04be0f1a18ec1110c610a560898630801302bc0378c7f1ace0a540048d69097e31fc2b58f211a9e3a6c23683d31e7d00266388d69088e359c2e9856b1ac20c741ce80e11cd604b466e8009035d0c760268d67218e35a20aac56b02aa03848e942e1858a31c216dc3b725190a565bf8d67169a0b6c14a8d610f7e04dc63890471aad0a566b38b7f169a0a5416dcd6505ae396c6a742d781c2080a14ac56b18e2355c14a839d058b110401b80e1025a40940d742959aae212466e8d67009a3d241ac8d4e850f39ac17442038e6200f42b583fd238e3ce402089ef09263b2a060c39d06dd01be057806f1bf203047358cfd0226379c25f85691e4236ac72d8df4829304447358cfc818301bc6fc80c1029237d472d8dab07fa04b45174149815e01bc5ef8cb31bf22f8c0c78dfb089a33546e540c180de37e4026828b1be901be05780c100de0524026839d0ad632bc6fb80e1025a06bc0b7c137208505260a481111cd633e20a4cdf70292371c0b78de3195e08cc070812f208604dc788910a82df37dc6578e4700021124119802301c239ac67c84bb1fca3d246d383fd1da2471c8b381e907b60934236869282933ebc657406f818202bc0a4816f00de32a4658856b0bea1b548148f3f1f3a3232037c0af018205240b7856b040608cc2fa8fa900de0942101cde5205236a472d8df282df0a1c658816f040601341ce856b0bea1b543c480e1025a06bc4db8a3b0a5e0c72143c16f009a0e742b591f9050e17d48f98fa8850f05bc026839d0ad633ec070812d035e04dc8548007043237ca0b7c449023a1b9c8638e6b19f612ec270846d08e236a407083fd1da243248b391c6829305240b7804d050e32a45bc81cf08da10ac74d8c8c850f0e742b582450e0e073c3c4842b0e3a3ea416d8da8848b0a1c6f2416f82de32a42b584bf196217d436a82e11e4232320b7c16f022208e673580b682df15ac0b78faf1bca12fc1008f210031080650d8e9b0946127c7bf41498402))) (q (q (ReplayFast.packedGroup 6 0x41dc26c40df81be00647ee859881bf006417c40a5886e0d2a00cc009003202940bc80df033219348bc833e8333375c6458d9d1386366a0cad08f200105e605280df1b5232341198ecf1b49037e0528019001201b4193864c814b007c05280df020743b483b819e81bf006400f8009014a43b4269806d1b4a1d0c0f9858f1c520a2c12981cb0bf2175c15f8102814b007c052817923bd029600c801f0b260024036856d01be02940988f6881bf007c06f8179a0ee47da06fc0090032007c06f806d076215b40ca813102f2477a0cac00900da15b42258055003e477c113859302f22ab40cc84f7139a12b455141798b263da206fc019003e037c8728e57195e33e46e385af227e37aa06fc0090032013400f80df02f215a422684bf1cae32bc7c18dc682f3395c6578cf91d8237aa06fc023025e03848fa820b1cd60cdc48b808d246603a4154819501be400478a866f037e196402789e68033068c0bc80191b5e323c4e18db2838b193400440198032068c0bc801f21da48c46d741a79bae1d8a0d1c1790032068c00f90770339068e72b824c833b41b465d41799c2a0062052c22707622532039c0df0c6a02aa036c653003e194200cc0191b4a3234036801f138636a2036c0191b4a36846d38c8d1c523b3c10c840f082217441148003000e06dc10e821700e20b8c113813702f2405467540199e9219e2007cde305163782004c19d0032003c004806d08920d24052800900e638541888c7280e70024052800f00da35842aa8d4f08e20a541e3858700e6138c1118d90814b02940cec019001e10b43b8801f020f038406c91c708920a5a052c0091dd60064007800900da11241a48009020e003c03680a5065502be2c883ba814b02bc33c91f904663b3c6d280a519ed041e007801f0cce36a2039c04d050e48da00cc107003201ca083c01918e200646ab800f003e0b3c2834035885e424c74d4019806a0064007801f0193375c8368ca4806b41dc00cc035001e002400c842d0192013465681f3049e178411182290dad03263cb8cac806b003c0048019028a00d2057c2330b6100d6216801f1be607cc76782290bc20b0c1f986d6803300247758009001e01b400c8f33009a0dfc25f8569003e00d464685e10e8e1b542b480e1025e08e408880ae806b0024007806d00323ccc026837f006a08cc12840359e6601342b4801f1b52372401b844100e204dc7788cfb0222080200cc0191bae0024007801f006a32748748ca4806b41dc00cc00f001201b400f832b1cd600d412280191f5e33c4052c113097611c42aa84dc807f17841118364801f032405290290012003c01f8d671ade156482e8c78814b003c095803f80123bac01f80c92052032401f800f0012378c2aa8caf07fa00f46f892990bd205dc76789c3082a08a46fb83f5014a18f201fc009007e003c6eb8311194500fe0078dc7007e041c00780c9004a00243a186691be1041e0078dc7007e032400480250e8637c48ee81f30d561d84580403f801e378c0048555195e00dc2208e2d1f5e08a46fb85e7020e3edc6f5400f8192003c814819c803b375c0e2400f803a003c0048743007e417463986dd1821067600e800f00e700243a1803f20ba375c637401d819201cc00e80c188564a6200ec009001e00740048d610dba032401287430c0a0302039c00f019201cc2158d57004a00243a181a31aca477435581d115720f3c113813122ca358c0ce8944834701cc7ba80c880e7003c6ab80731ac1030666e80e1018101ce0048555241618146b48cdd18e2110401b80730452041c7358d62820f12dc136400f8346003a052c52315e5003e07080c9001e0094004874303de0ff408391dd034e04c423e874323ba10ac54782a722ca125405286ab14062c442518b1a814b02946f441d18d56163c59441a7809a089c36f89cf15722aec25884af155e13bc55241078e863784355820313e6069a007c1ef0012032454e82271eea2f045de80e1025a003c654818f1bca179c0e88dc1175e041a0f7c0e10012134c00e80c90dba134c0128743018207ba101c1f30562398454241ef8aaa1b747df91830b1e33da007c0250e862a7458190c3066a02a4056800f09021c443618e8b0ced07ae012907c83a3471c22590e103d237842d282530b1e1d4c2e5401d8e86013436f801c834f01744d040c98192068e7758008833f48c464940c98192353c72b8d66824b2ebc6f540c98192477c6d340c99cae00243a18da50762163c35582b113e62ca2060c12d1cd602341798ebd0ade037c3888b22815f29144db8a290ee628ec2588a42803b1c5c0f54009801202bc00e80c1003e0324224834920ee334482a8cbc818302bc00e801f0182067c2168124833f002400e80c1015e039e00f8dd71e4641b465291571ba103060578009003a007c83b906d192e48b404cce151975007600480af003a026479180c11ade48c46b640c1801202bc04c801d18fe039c070856b073a04b40d781371cd603046eb8c6f19b610ec04d40e7813200745a68c7f015e39ac0708023001239cc0738b8519be375c25d8d5d08920ff476891c70406459c2a98fc107b5039e00e80af0012026463f8e6b01c2375c48c86e7169a17d4073803d08920e4410184c919c1039e2648cda813300740048579006741dc72b8c6c803b038400480af003a) (ReplayFast.packedGroup 6 0x1c3c0988620833b3bf469d40c99c2a05d40ce81af019239642d0419d82ea38540e29077033a45e466641c5a0ee41b49188cc8835f375c8368dd0835b3b74843823d1ddd068e352831e83174ae40c5419b9fe22ed43828340832b18647f08391201d064623e91d4831b1c3c2ff847d1d8e0e420bbc5e1085a11f40bb418b8bc210b423e812f02ef03e400d8fd513aa30520bac0a508a903a62f0822101d105ce9188c7682ab03f40d6899482a730340a4d2311815026e904821f012e006c00881bb037e0bc4175812d0135048e0e990230b2e403a05fc1230732087c17780bf06761a340a4415185de17840c8911b0436107c0cd80171715052638885eb0329050e397903882571b54083c5e1249103e6013914124de413405840e98c3218543248fd081cf11e467240d9a1b6163205fc123232102de01386c68137036c1a880aa8113156436e8450810f32fc1698cca80b7329400f8ca2809f319c00f8c68807f12dc8db4039844230fa00ec06d0ae6016a007c4cb1e5d002625d8290800f0024036800f003a193438280190346002400e864d0032022400380190012007432680e70032002400e864d000e1f0484a8172803b0064007800900da007c06c8039007a112c1c8801c8073001c6eb801f0ec6375c05b8dd72116103c21d8e29194100762258ed10b6a18b41fe803d1e720e74012820b02ee4a0c2b5848d0832387437a832102a6063416f854e800f001c00480190072355c05f80070072355c00c844b1da216d4004862d003e359c6b28c7100da003c0bb92830ad6212400e8e1d1c5233746b08137081e026a01cc0090072193400c8007011205d46e44039801e0024036801901b2003c01f8087009e00240368731109215ac00f8007003207cc01c8c9b195e32a462c92990b1e387409b83128073013c2f3844d001201b439888490ad6007c003800f073a0064012820b1d9e08a42e38057007205640748dc1007a0ff479c85b50a9e123437a81fa81d304dc0048ecf0452007c00c800f041603a4206840f1c52371c67c83fd0eb2054c07c818b173100e6398856b004a27b470e8535098e4a64061803905e903a604d807119f2000c10c404f889a002403687310ad6007c003800f073a0064012820b1b8a2f4401e83fd1e724a64768848d083216d419086f503f6153a01fc01f000e0064007850902ee371464d8dc71c52174476782190452000c0db89c5043a0bbc6784007801e0024036839d009e001c6b1856b05c1007621581ce800f013c0078009000e193400e8f3319563ebc6f6401d801201b400780070c9a1c1400c842d003a32b465885a907be07cc2f082230c32161c86f81c714ca06dc01f401d8012001c326801d00da00640078705085a0f7c1ce8025058a1784111856b01d2108a00ec04f001201b40078155003a358a027c04f020e33742d78c70820f00240368019001e170c004806d001e001c3268705009e0e7400c850907be113c01285e10446401c074c0e1025a0d0417884d10dd611840554007801e00240368019000e036621584f0809f1cac00ec019001e0024036801d02460e74003864d0e0a088c8c8401d88560852003c00f001201b41ce80e1025a007406c80870ad606bc09b801f009e411c6578ca9000e3162027ccad0882013a043c01f010d036600f8155010f37ac6f481431bbd0076007800900da0074083853d0ef6142409680e107be03a42448509010e03642d78ca9022626cc51b84af09b904960a3809a820f0074007812d001201b4070801f073a06bc09b843d009e03642d78caf1952001e10c8007215103665d78c58809f32b46f0809b19ed007600c800f001201b400f839d0416007429e90f3026e10948ad401d81c2009491982d522d60234176812d17320f7c28480e905e60dbc0d7815103ae279c0278275036e00741a881bd0575007610c8bd4801f006400e8009001e02fe3268089885a041c3b8400f801201b400c801d001e007c2258ed10c5a080c48c401d801e022400e80090c9a31c46ab801902921c52044c01901120024339806c8113003c00f812b0112375c48c82691ab10226004806d003e003c0448731109215ac6388d611aae337422082db0ba20492044c00f025602fc0078dd7011102fe48c8d611ace0a646b14089817e356a007c019001e0ff401e808901b20712044c019001e002400f844b00da3b44316862f07fa00f40708ed303d60104869844b1da216d40bb92831a9a15ac70e818d01123c22101c3fd007a038476981eb0082434c787844b1da216d40bb822725063534102856b1c3a0634168818b01120bfa100c449061907ee0f5878681b310b43b880e101b2165476984491c3e3b420f7c55500df3b3420882bc801f01bc0079077019101be00c8009001e1934036806f0e06068e2b6814588fa3cfa037c04d001e05146548cb1193632b408e806f18b239ac7508caa828b0064004800f00da0384105814517ba372413d8441006e38b409b8fb307c608a46f684850ad639ac29a87650e5e388c3ef8d1706a104962838a1b0b4a121439d85c6801f007c2058455001201b400c8673003e0134004806d044e007c007811d024a3b343738537082211b415e84ad01c21bb43b789d2824b007c6578dc703f604920cfc11d237e468429b40df9c2a35ba00cc01901be06662ad8d4e82f3)) (q (ReplayFast.packedGroup 6 0x1c0a680c10ac20d7a041c3fd004a0a9c04190c882a711bc3f6414d80a2053401640f188560c647a385d11e7a29d2034d15100d102264cd838f12d101a60168051000e0ab4031c033005a0144003807f0eb101460288033003e01a403180890a72319a065c07907324aac09680e102b205fc8884089805a01e47fb803300c601a430e81d680d3455c028c063005a00cc00f80511972375c0608ca280a301440318033003e00b403480c122a234e2034c39300a3018c01680510066007c03c90771972085c0a98089198201a466740898c8e079a043c13923ad018e065802d00a200cc00f8025043e3fac9048191012e005c171923104220ff406081a300c61f240788cb718ca44cc044808681e31f24225843b01e2142c0cf8e3b208a341c1698d04833f314c6a38e43045903c66808d37027203c2065c0cb040600b410883fd004a08540cf8c84845b0b4c69f40cb842a080c065853918ba08763738f8e842b080c10880cb043a142c82e82151911087613482028197032c10842038422080c9188cb7087648c40198211005a112c01e83fd1e72121400f80c11ff234dc9208e050c8e0b4c10a8f051bfa1c740a0851a842b00b4019801f01820b4c74b42119bae48c433641a783223bda065cff90059015e11f85e7089a015c0654191843e0bac04b40cb889a0e6403c85e7043e08fc904809704ee006c00b858303760bac77b86411c56055c06585230365054e215844d097e054c2b484f2806700b40198007034e0efa019c0330422375c0c84211834e41b410e82ad1bae454465240338066375c1084033a0da375c016821500650846836802d00660304108421d8066085e1d9802c842b03046ec4211a462376a0b4cf3307324ae423382b9056a05a4955419180663d142cb802d204e11f40d385ed144e10ac3878225026646940c885050bba36148d386b7098212fc5618eb7177612642ba8bb3056a2edc355807902d20faa101d0290059069e01690290065053600383be806700cc0d38033029a17b4836915703af375c02d40b981c2009419b82a90171067636a8f9a817310b48b580b9011a04841e7900101d1066e0bc856e82eb19241d041738d0e1ea20a6c0331bae41546ed8dd724623762064c3fd085a3e9c2cb859503524b0c01e81a3029a00941108083019219bc9038e791da6096413980390d92041a0a4c6f1020d00ce019802d07fa00f400380791e1d03262ce823b0b75029601e83fd140900ce22a84391c2a0672016c0a5006600b40a4404b85de3bb2016c0a5006603240b981fd1eca41dc7628f3120da012c1638b53169e00b20b9c033014a41dc64940a582e648c40524173814a05cc83b8308820b182c08240b38dca1f32052cdd7014a41b483b805a814b0294059907718190296059817522f2007c0cd80b302ea029401980c9046645e4901803301923b3c62140a5803e45e40529095181105d6059801f006603241248e15180e309c86c8c40816705d405981d70bce084493f8202842302cc83b8e151971075e01980c9049201f4059864d031b09240f8914882eb02cc01990ea8167007c059917902e902ce00f845508b6154c0eb4033a0ee06340198e571819013e2048f38806741dc72b906d006602cc8ed804e8167395c0c680331c2a32e474d846d025e02ca0fdc1392085063600f818d20da41dc607419ba15a311a0c6c18d20da007c2f690770336013c8998cc3245a3bcc668419ba0ee3a6c236906d085e007c856916319850636836801f1e92484c65d4179844a066c38286490502408a0a2c4bf089a120c2b382c90f7e191c3988493091a057c2f181fa81bf04445c640358bc210bc25f812f22c61c2475784770dee180a019c18d02f2037c0c6803318fe032401a8e571de6343a06fc0c9006a063403e80df0ad2395c63c8b33025e3e147804033831a05e406f81450f7e04dc0c680c9006a0f140198b3318f107ee1b0878882f307ec22a4145831a05e201ac18d003e00d40a28454806b00d406f818d019245e4156922d1de631fa01ac0df006a03220fdc43b086e31d20a2c439086e35e206fc0c91e92063406f801f0289037e0c680c91cae037a0e7c42f039d075e21d84391975063679b80c882e73d142c39070819303240c6801f20ee05cc63c418d819205e20a9c13122c905168368d70819305140648149a0ee30020a2c0c9028a375c1c44145819238540a4801f028a054c00f923f087648c45448c1e828b0514605801f246230320a2c34d003e3d146aa844b085608fc2f3822d0686015c82e853d028a1a2438989e92411052614680c91c2a0d340c6814903ae07ec604913317fd07ee8bc8c4f22a630820a4c18d0291075e0c68f23215a30220c6c18d20da308c82e418d83ae3c8c09792b908fa07ec10f8b79042243f40c68b4707522cda108cc4f1836311462885470a3107ee0bb906d189d05de09792b9044205da0c5c221035e062a0f9c59501f23db45b88fde834304a40d041d7a46241b462540c98192075c00f810283af385406481d71d76069a0ebc01f03e607ec0eb8203a0ee48ea0f5c42b03d507ee0f981d7246241dc8568cbe83e7007c12681f3246232dc9018dfc83e748c465b843b08a60b4c1814055885601520f5c1311e8e45920ebc42b1e39073e38181c58c92041a064c0c920da15320d7c42b044a) (ReplayFast.packedGroup 6 0x11c11a8237082e121c24584a70b5a07d426e84e30f5212e40594077806e013408e8027088e0384140817906fe10b411080b905a212ec2328077028e0a1c00b829482f30edc22385d305b6364c1688e6b0529041e7eb80270c3a3eec136825f01c201e40838399025a032c922856f02f249741ba410781c2097c013804d218e0dd421680b9054a11941288649002e041c12a924e81df02740ca8f370639002e015844700e2174c1db8e3f225e17cc07781c1001506560ca8197849e00ac7288344832b038403c8fcf04d200dc802834482d310b4112812d23020a6c807879d0c31048e216812282af009c11285e11fa610b40738201206a19bc7fe81bf226e096c53440a181420d740d540f589c240c426f407780ee135407a40e9885a039c2248201206a03a47864017844201e41d2856b0c9206cc16680172221028e37386fb008d02760b4809d008610240518103879a3e32051cfd7072900d61108f331cd600d204ec169013a0f74145409d82d2027400380a2813b0924146809d01470cac7ee8296813b04bc30e80e100f249340bb82e90206065c131839500f200f472a812f01c249340bb8023014602748d380ab00360652051c61d0d56028c38f8549132e09c40ab89a8872b17f41844195872a41bc7fd409d88fe01e401e8e55085e04bc070924d004647d41ca802d0d4e13bc1108107032a096c04e4263825e038403c924d02ee008c8fa83ff089e12547dc89e7015613941854197852a3f741884103885e01e409780e1249a3ccc2b489bf0bbe040c7578271032e098c43f839485d318741ed83b10c963cdc18681d121d905de3e59147015905a60b481770086062e1e68ff482ef05a40bb82e9048905de0038243079a43620b4c249051a05a40bb8fd7051505de215847d22c64ae41ef83f3031605dc0d78a0f0771062e23e842b22c60e240c543f39fae0dfa1efc02b24ba0a544e282d082d309241468169048a0a2c81483de82d311f430e83f302d20eec0c5416982d20eca1f9cf450b0e18740098ff306f1004e23e842b22c604bc7a290290f8a038403c83b3089e39dc9228a0d249a0e640c9864b0536166c2bf8013165a09445d7833a87d70de472b832a87d33eec13643e79e6e0f8692e90ec85d3187416b807f1f5e0ba429d43df9f7614ea1eecfdd060505a603c82e902d10f6e1848e5706fd0f5e0a082b087ab04e415243d39f760992182c3052219047e08f82ba87a313140b2406580ca1dc2174c1a90181003600682e8879b003435e43c9801a444a1e3c00d0e6909560068254878700345ed43c1801a2cf21dfc00d1bed0ef60068df2877700345a143b9801a2db21dac00d17a90ea60068bc2809b003402643a3801a2f021d0c00d17790e7e0068d30872f00345af4395801a2f921c9c00d17b90e260068bca870b00345bb4381801a2d821bfc00d1be10de60068c3886eb00346e34369801a37aa1b2c00d1bf10d7e0068d2e86b300346b34357801a35a21a6c00d1ac10d2e0068de2868b00346f04341801a379a19fc00d1bbd0cee0068dee866b00346954331801a30d2195c00d18550c9e0068b9a864300345cf431f801a366218ec00d1b410c460068da2861b00346d54309801a3692181c00d1a310c060068c8c85ff00345d042f9801a36a2178c00d1bd90bae0068c3a85cb00346f242e1801a37ea16fc00d1ac50b5e0068d0c85a3003467b42cf801a34ca165c00d1a510b1e0068cea858b003462c42c3801a33e215fc00d19f50ac60068cf4855b003467942a9801a33f2152c00d19e10a7e0068cdc853300346b24297801a30da14ac00d1bd10a2e0068d2c850f00346fa4281801a2f4213dc00d1b9109ce0068dc284db0034618426b801a3712134c00d1b8109960068d5684bf00345d64251801a372a127c00d186509360068c3c848b003460e4243801a309211cc00d168108c60068cb0845b00346314217801a32aa10ac00d195908460068ca8840700345ae41ff801a2d6a0f3c00d1935075e0068c0482ff00346574099801a32ca019c00d18e100b609781d6801b41dc836800d003e026477e81e7005a0924003906d001a007c0198d2102fe3bac6a441e783ce00348369077003e3cdc63d41e7a0da41dc006801f0066325a0edc21b1fce00820ebc2571cd9067e066808682ff003400f90ad245a35020acc395047a09e20abc9c90355040e03c802301c2177c0978e5505522c3a006c103001a055c7ee8cc682af10ec544802d02ae0924003800d0595055e00685791e6e040e0198102801b395c00640198bc6357c27e400d9dfa41dc0ab800d0066317a006c033076241dc3af8ff3192e1edc0168033003241dc1698c99001a3efc6474157a0ee0ab40198c8b22aa00cc016801916aa151c2a98c910bbe323a0a6c23f077101a601e8e5480c70fdc0ed8e3880b70ffc4c0405784920a3402b405184920a3401180ca801b466c01e8449072209241468051001a0e7c1358af91cba16dc1f682bb02ae3de2006d19b007a11241c88249051a15a403c800d03fe3bdc7158584801b08fc2f3919b007a11241c88249051a01e413f800d1c5616dc7de400d889215a400681b307a2429c76d4051807a11241c88249051a3dc400d801103761b2c71585c9057500ce6eb805100d200cc30e806300b5014622d855308b601440168033003e)))) (q (q (q (ReplayFast.packedGroup 6 0x176005805d0485040e78c83a7015103b6076810703f6040c161816f1de1041e08180631e920d2a081d02b00c503fe913857081ef3e0432c40ef9e92018a076c00b00c6395c1ac40bb9dd20132031c0bb00c603b44e1830881db002c0d0807f00ba187407681a913863ebc13540ed93860a5a064c08d024e0bbc7008a7305720ad458440638176018c87683270642063a031c00b034201fc02e80ef00c6041c30e8f45205219342c390df1fe6267c1ba85a906fd018e2ab84d3001601740778027034201fc06480e701da00f41fe85110892018a076cfaf07aa410a073c57102c224c406cc13907ad032630e800b034201fc2ab84d30c9a0324026908909960552064c61d0c9a0bec27f40bb8176017400581a10c3a090c0cc807f03520f4c14c40bb80160d6492e82988173034c2ab82dc80df087c1779089024e109c700821b002201ba04ac1ad0eb501be10f808d21124874179812705de109c266823d161244a410d82b920ad017672c80088017002472c800a807f087c1b1403984d2488419f400f80de0132005c05d001e0a5c1ca83450012111c71d82d1050209241468025007e0dfc2f082211fa6066c05d800b011a09ac02680371c5a407c114829500723dec265815d05ee06fc0bc928b0cde0a1c2478174807f00242238e3b05a2174c01f829509964224073405d801e17f402e800f06110176007805d20520a5a02ec009001e0174136901d208e46e45c6405d8012409c02e407786ea4074161405d84d64074168400f9fba025400780b9044217840cd909f00ba00240d084470c3a0bfc195831d007a38ec1638023011a19642ce8077009a48a4177812721122e6408f80ff051201ca03bc03d0012111c71d82c70cb206fc30e859d036e023408c82ff044217840cd909f00ee1924064858701da071c06e80e503d2056415d40c985fe1f1c30983fb0daa1bf437887dd0cde1234188407780120c3403b84cb02f1025605c805d001e45e40e78fdd00ef06842ba80090c3a0c44186854b02820544355871f01ee098401c8ff1164e297454c86b880bb0364007c249012a02e40048447015e003c02e80bb0776093c03b82250bc238ec7e68b8c817710b412480950c3a4b0c1fe803d0ee211e40d1903500eb10b412480950191017600780b9085a00240d09029032a2e3409c81cf22f20934956857502c2158c3558a5a801f02e41f481e503ea02bc013842d0492025400481a1088e18747dd825f04d204642ab85e104423f34026800f22060f642368479206e040c2718403206a113c36a814304a1003e057825f049202542f082211f9a01340cd8269011a009c216805d026e050413984cb02ba003c0bc82e305ee094432492590c2e16541e790350daa4a2c247831505760a4c8d1405d830a01d405d837104520944324827d00ba09e20fac009088e3eec1528e3b04d10796057842d04920254004861d1e8a3dd42ca8407204e3eec12f82a51eda04e411081cf06164ab4128844f0ac61aac55885271495076e203890081733cdc1f0800903b6111c30e80b920520ff401e81c121c609d492e834b1c760b0a0edd25d1f760dd20e0c415253106ae003832a834305ac004418d808606320a8c74302a100b603c802c833b10f47f1406b855e01aa0bbce6302ed00ee124803a81ef142407b419b837608ea0cad2b90341024e266809282f3046c1c541698d2e19fa0a8c61d03c9051e147820c820710b436740af8b2e12048a0409d934244644d140098012027416b89c305150276004809d015e0a2a073d0c7009902be0578fd7048902be16580e7020602bc181410396ea0e1430e842d1f7614ec79380c984020322073d25d06bd002600480e7020504561ac8e570331041e1d083a3069a063c1a54103800e0f3486c829881df08e41e0818f06f1039e00383cd13863fd412140b3880e040a004c09d04920a340778009072a039c1f381071fae02cc17f84730cc60eec238859100f2262a059c12d0c3a032c204832b08e216440598a2d215628aa065c12d0732008c03c80cb03360dba083c61d009a04747ee82ff1fae0cac2f082210046038403c803d0d960cdc16384bb08ca076c186801b037e03b42ce83a50c92184c13e87c70dfa1bc411e830f09220fea06ccfdd01b1039e79b80d99f760c7a004c0ef04920a3404e844700123fe40838147085a0a0414b802b0bc2036400581d30976044c4e28287052a1554073844909be1b540b440d9804e08842f08fd31ff20a5c0158281085a0134074829500e2491c08a8137050e0b4406c859524b1051e0a38151050245ca0a8c37f043e04b40bc8151052105e6414811305a1054625d82d0828f0134863837e820f3f5c7fc8077020e18747fc8225085a04b40a885e10d6a074c12692ad0d562862083cfd7017349741bc40b3a2e61ad203bc04d023a431c7eb83bb06f210b411080e90bc20cc425b853f248e137c0ce824c80130924146810700ee09ac0598009052e02e4005c225004e178414083ab05a100261db80090172002c1da91730585002e005913d1cd60e248b940b9876e111c25d85070826187c76a400b80160b42004c3bb06f245cc0048b8c816704b41cc8027088e038403c92ab036a0a0409b853d01963f8c14a407784920a34083826b009a01dc14b8037076e45a408e84471daa42341f280490fc2) (ReplayFast.packedGroup 6 0x6405480c700da24ca063c139018b39645c640a9801600541248081009e018400c8ea51d1a056a00cc4bf089a120c124808100121d0c2b382c90f7e1cc4249848d02be0aac1b5836106ce00640ca864080c3013c0058249002a02040308077070e43941d68f3a80ef396412640619de204a42b38409122a25fc0bd817d120239a44b6404f8016092400a808109a605440058249002a02040948ef121ce024406280c7009e1004079890112fa128c74d4015802a10ac214902908fa134c1e8800b049201fc0ac4015820a02a403b800b028e041405480b1049201fc06e8185070e008c06a825303d2018400a8e9b079611b40e180ab021204cc18b804c81ab0b1c80e831e819f06141c38509049201fc004813702be03941a3836b06c20d9c39b80cf01aa25644b2897b04560a1436086990f5613e2058c2c90f7e031c05840dd828e02a4082800b019a0374058817501ca158c0c2c2a9203a09420bac1390203395c16340e581ca0e1c0c340e5a08e0942058c2490ace04043df90b902be0dac1b38f08815304140a3800b049201fc0118129011a03940548563016202ac236810102e902c6094808d01620612072cef1026e411c1ba40a99b063bc404681290046092407280ab015211b408087cb039a0c8c0ba820f03b211ea0bace9b0619039609484bf06aa023412480e501620ebc0adc24900da06141c38974816303940118567020242e428080b10dfe0a72082c147001604148768fdd06fd0416124807f020a113401e839102ea158c0c282c909260662082c44d007a0e44011810502b601820ccc5630a7a092400482c90f7e1cc4246815f05560dac1b083670032171c0cac3ed031f259c4c4818f12d9006625f844d0836179400c4175889a00f41c8824900fe008c004817500c2056c0ca806d13e606141c3897502ce26544a883ad065e148c28741958592124c0ca415b897e04a40468ef106aa02a40ea815b166105d601e824900fe002406e810502ea3ce40ca806d1cc606141c38975132a25441d6832f0eda143a0cac7430ace1efc398815f13360d841b3897312d2063e1be838e82eb092403f805f02ea01b47318179030a24cc4d081390d560b420c2c30d1cb60a1a0bcc15f06d60d842ed41758ace1efc49f815f06d60d840b7c95b049625ca082c0e501ba113401e8391097e008c094808d1de20d5432c8e8105760c3c2db8d87037a171c246810482bb0da45d7837482b303640a2854b208e09ca0a3c00b049201fc269814702a305142a5814382860da20a3cef11b06439c54c836700d70adc102806a828b058406c800b001224c42ba8743023e00ea0a1c3111cb60a5208fc74301b20584498877b0eea1e043b48935126e24b449c867106fa0dcc4f541158a96155c19f40f386222ebc18f409d8dba1aac04e40ed87fa125c0638a5480df163c189406781a6021a005c00b078a3cdc08a40418012010415f403f9fd60132005c00b007e0d648768009077e008c0378067069603042158375175e10a41b44067858600241df84d30aae021c03b80cd07fa070401e90451f9e019c2f483690e36096483e8ed7095e15dc57a406fa04e0d2c00483bf00de0dd45d78369099602ea037d027069602341fe81c1253241142f4823f00de10641b48ed7009a05e41b240bb89a60db2020c0090aae407413d819f238d00fe0058023051a002401f82f903320bfc1d883090b1e010418e80bb058e042c09c901d01e6390c18f81c703920c4422581f703da03b41868647028a0b243df87310836124c75282d903c60aea076c321064e158c7a68183030a17e406782c106ee38c205dc02302523bc42628137208e0c7c01e86a921ca3e8c026811714250106184858f0332002417c84d30aae04641f8891f0daa1b74371804d061a02ec323839b058e0bf4046812705aa02a487c80b0807f002401f835700fe1d641328441006e2ebc80e807107c60b7c14f8137090a11342658f83204e0e3201fc28d01da00fc0209027018210ac214811f203a4af4139411f854a2ebc1584041868a163c1d4811f055a40740798269038e0ff402081e90286471c02680dd01ca064415d41438272045c7608f4d067e0b4c1a0411f8752047c1348039089a132c255411f87fa070401e83f50082020c13a81b7038e07a48e380dd01ca133c70c403f81da0a342f3823f04260134904806f043e064401f81b7037606fc04b82e317620b441dc858f06a20724149814681db00241de858f01da0b9481380c1020f0afc80e827a81db00242ab811907e2247c36e86e3009a02ec03782be8177046409c8bb101e606143e881c880bb01bc026400b80c6002c72c832a801701742038f751cb20de414b824f0b1e002a031c2431fae0a6202ec0091cb20bac1bc82970bce163c005824f032a49fc5c692bd0661002e00482eb047e179c03d84d30aae04641f8891f0dba01341268feb1dae039a004c0090016018c02e81fb1fba0b42005c0ed00161874083805d046602ea083c12701df178411182ef0cf6077481e405d81da018c005805d01de041c08f8023078a02340938b99024e02345a6822321ca0bbc844867b207a2e040f08bbf00e5041e07780ed0016041c08fc34d053e4af480e82df22f20992083c0ef0016246408b805d0342111c03f834d098a3bc4094813700e200a432c8fa31215)) (q (ReplayFast.packedGroup 6 0xc207822900cd0106030800b00820b2c00f835f05160b4c167806b8b1e3efa033c14b0b8d018600580410596007c1af83350a7e111425b8061048a00ac15e89c5009a314c0938ed50452179c17780e3026e05c2030c00b00820b2c19a84b70a7e15c401d801f06be018403f82bd009a1d6429d8037091227144c7816d18a501860058041059600ec19a84b70a7e15c400f835f175e14ec225803d07fa0fd415e804d1fd602d404180ec809f112c01e83fd1f9e0fd405282a71c3101060058009073e01040278fd700160a2a027c00b04890106020842b0016013c2148334809f002c0278c53008240a4173404f808210ac19e804100160cd400f80c1175e14ea020c00b0077007c1818e5706bd002e005804e80730ef47eb82ea801701ac030800b007200ec2168009057e0b940338041203a09ec1fe87710892459c870406b80c200e401d80092052041a030c039001600ec0308009057e0be4085901d04f640b48bc82e480c300e401d8009057e4af4178403b8076013e01c804e8077002c01d803900c201ac265800917ae0e4c1e18719077a0b9402f8557023209ec2208037011a02bc038806f026e04fc09e846d243e45041f18507009a165424284a30b56169c94581890d760dec0b9406f806e110408c855700e204dc09f813d243e0f8c28384e3009a121c2d585a70db61b940b487cd096501ae030803b001600e4033c00905e20b945d78d8b04f611b49614061a04e00ea02fc42d03bd00ee01c803b009f002472c82ea807700ec01c800905f23d24172403b8072002c004842f007610cc2108ef1026e131417c8071006e09ec6cb8f9d02c900ee262830b001500e600f800a802b02340938b991c020bbc06491290cc206fc68b836b01ed002e00a800900160b9401c83bf0426013200ec4c5011a0d54081400b80120054005803b009a0074124807f022e097415f918f0272089c494403b803a0dc400480150016092403f813321ca0afc09c810b0cbe242c1238361074e0cbc18d890d121e24944888181045e140a00ec01d009a002400a83bf0076084c172403b80120054005801d009a0df4124807f022e244c09482bf027204344b7847d1d360be200ec015001609240048039003a193c1708387034900e6004801505ca00e415f8009002a155c005824900fe40740438f4900ce09ec06682f91f9e0baa01cc009002a0b9400480150542489c178401d8072007400a800921ca0afc38c8393077e407413d816321720a8c17c4039a1ca134c3a18009002a002c12482f10076152c03f811e803b4394269800b049214f42b3807f028900661d6918f0f7d0056005801d009a0df400c8015009e017c00e8019009a0054109804e803b006400a804f0aae007406a800b002a0064027801d0aae0924062813900ce0a5c1e6806e803b002c00a8019009e155c1248119024e020407f891a8033005400e801919a60134005824900fe04d403b890702720ab410982c28033007400c80150016092403f80390aae01841618087203a03347e7837480c3002c00e8015049201fc00c80390aae039c22680270eb2179c030901d17120aa43988e2d045247ac32040618aae0bec00482a51712021c09c84bb04a20334854870d0e6202142368bb11f120e3c4ab403984920ab480e875904d1007600c800b049201fc00e804d06fa00e42ab811b00c20a841b48189099603347e780bb06e90186026837d049201fc3738227128e252c3bc89548073002c00e804d049201fc00c801506fa09247748253045207a428885e704d200e48f585c6803b002c00a8019049201fc093801d0aae4224265857124e1007612487592112132c01c4019802a006400e804f0aae3d241958067058d007600c8015003a0134005837d009e02e41bc832b0dce4aba00ec1270016092400c8081002a10c402785570232007448d405f81720de2027ce59049d007619e85708033002c124807f00be006400a801d0aae01cc09c89310aee013c09c89310f0224ca027c04f0e62017c005801900e604e449c8743002a018409a8509001224b41b987290fd61e844948339066624dc04f892a80bf0064752804f00460054005800900d61d0c398805f07fe42940af836106ce063a035c01d0aae09242bb8e8d12e6056c1c3836480bf013c226803d0016005400e85570032018409a82fb086200243a1873100d60acc1b380890a4a147c79c83fb00be18a4183405f8a4a05e402f816680d7002c00c8ea5049201ac0af40a991fe25c4251896e80c3013c00c801500c101de124804d19a6463c1be891280c310c400e85570232246c0308907027201ce08082c280c3113428f8342809f006400a800b049203640b08571022a01fc49840198032005424e401d863a0d2c72d834480330054005824900fe0064124801c80330054218800b049201fc2b887430076050c2a5801907fe25fa00cc20b0ae2152c0a08931153200f432c844b072202340118249068606ec07d860900e624fc05e8bbf02dd00562698015003210ac02784290016092404081450a963964198404f8856009c23e8129011a46ec8a591928033002c12480150102013c0308019080202c403b83870ac625b44eb84010492020406780c7125d0066030804f0016005400c80770ac602a406ac2c300ce0de2054c00b002a0924040804f00c2) (ReplayFast.packedGroup 6 0x2c7fc81e7042a0384162802704060e04108842d019601347508465042e005c04c400b801600560bf925d0429002e0eb8211058a044c1018381085a002c096821503f2005423c8123255a02641e38555147a28c42b78157080d005610a81f9044a0e04101812d085a009c2f092290336074c06d92ad078e02b40558a0b01162cc2005c1d7058a002c236804d0422080c1c08755042e03a40f390690429002e026842d03ae084425d8203070202dc10a81f901d2002c10b400584223d24180400180660844118800103ce3d24180800500fe08b401c802f03ae00540bf85d31d9a01349139145042d005611680af042a00dc00a804c807308c4108800103ce0b1425d8039225e05fa01cc231042200cc00081e7000a08b408c855700fe08542d480391d9e08a411191370b3a253a01cc04d026a0df448d892112261e0494240058066001c72081d6800300cc1088f490602009c000807f045a0014162802f03ae00f41fe80650cb21054871402f811a04642ab80d301720df40268183024e04dc3594005897600140eb83fd00ca10549478725219100160698b950429000610880330462001c0eb807d00020b147358121042e14fc002864d02a900160eb803301de085402681fd040e0474484400182d60e5c0ff8215022607f45ca826f0092035c06886fb000200140178fe506a61afc3d487ab0f32053c6c98f4b0bb21a1a010d0a30042082201bc37d0481004e0f8834e8017044429f8755230611b47a1858703960c140e34009843e025a001c0090016000c01c400d815e3c8c23e8f45025e06bc0f940038012002c38c8393001a000c0038079002610b47fc846704f60b9406583b7088200dc026811d175e0bc473582bf0976119420980f505c2174436a86490ad60e943c6805b0c21004e17c8fdd07790036004800b00720034005800300120efc003801305ca3fe41de827b0b1e110401b803f009a1b9c08e85f7082203d201fc003000e002c004839300a22ebc17840138006001c006800b00250036004800b077e395c17c400b803e0034001837f0016001c1ac804106f1002e006837f076a00fc001800b06963f5c1bc82d306ca39ac161805108ca0132015c1130dba3f0a006c03f001a010c027807d001600ac0368045031a0a62022c06d00820d3404e8c7e805700ac001856b1092011c14c834505a2044c051804d073a04b40da81b11226033409b8044808f00ac0018041069a0a7c02380a3019a435c026404f8016013c0338053068a0a1c30282d080a73f5c006404f85a600fa006c003009e014c027803f0006002c006824f1cd62e341698054801b00fc169806700ae01340068345050e0b442aa868e801b00fc169806700ae013400680630dce07bc12882a9088200dc25d80f480af015c0014067800639ac01f406386821b7c7c74061889a12fc2b48ee104920a340f5400b80164b1401f404f807e002c001804f000e01f4962824f1cd61ad410383cd12764a84484404f8006002c01f92c51cd60b4c0278ff9171a0156302824c809f3fe4127403f809e00fc1f9404f807e0de401f80030016001c027815c809712dc15e403f809600fc0018053800e02ca025c003007e001c02582df052a0104198404b800600fc0038063007e012c03680fd0a92000c005800700fa05540c6842b052e1aac033404b8006002c01f800700fa014c25b853f057a013402a818b052e04b41e682071d9e08644848229036e012c35a40558006001c03140538006001c225806300a6010402a834480a70154127403f80a6002c01f829500c20f24158806f0226000c03c804f04e6110401b860501ea0cec37383a50c8e01c68f4804c80c300fc14a806100df3f5c1984061807e014c1c484d3000601e4070812104ae06d4037856e807f014c25b853f007e00ac4e282bd009a3fac030403f80a614fc269800b000600fc040807900e615bc03880e1248a01da038c4d30ade000c03c80e1024206d4038825681032ebc13640738c8e000c1d2853f00f201cc8f48077896e134c026800d1edd01ce001806f00e32ebc12f406f81c2048432a807904920a347c9814c807f000c0278445007e04945c6403f8a7e12dc15e803e809f01e40274069892a2c6a033d2ad1341014e0058053032e0cfc0018079009e2ebc134405380a6019c0348fd7141e0b42033c067001501a67eb829480c33f5c1684053801610ac001806100a60cc414b824d0a921aac7ba8f45025e4ae49568407089635541a1806909ce3dcc10f8ab080d30934034804d01be1b7c52340698732087c0c88f67152d014e033800300f200947ba847d076604bc07091ff00d202ac056839900a60ad400d80a080d3000c124828d08fa0ecc09791ff234e069a033d2b90005018600586730005016e00186831cee168c13f91590365008609690968017002c7eb83da8017000c00580070356395c1bc400b87d60f6c0018f3721da01e4010858f076210c402d85e700f200f45a28e55001607a42d94021a1da163c1d8807901c204bc926830d02ee1aac57d81d1156a0ffc1338068801708fc2f380231ee23bb48fd86590042099c368828308d1000e004800b00060e7a020c1fd1fe900ee36e85f08007002c001824500560a2c0208f3105ad000e005804105ae01fc030803b003e0d7c14585e70eb208647148ecf0a76))) (q (q (ReplayFast.packedGroup 6 0xe6410f801b002206ec0108276808712ec2698029003e0af400a4031802e134c014801f002a00c429e856b001e1b747359183005d00c600b84d30052007c00a8031001e1b742aa8043005e47e494d4043801e00d62aa84d30052007c2fd80148063005c2698029003e0054000802710921cc40178031009a1b9c37d8a9080631d0c2698029073a0bec30e812d0362044c09b8927071e162a00bc00b0002009c0228449002e00c40218015006a3c1c003404586920054021ce571e4600ca01ac019006e00d2020c6810e2100fe000807a807b134c014403b8002009a01cc47d1f3a00ca001c003078d00de00183808067000c180402f80060b12016c00304610096001822c8047000c10b401d8006085200cc0030405005e00181e6802b000c0bf400f80060262003c003006500060018015000e00cc116807f002e084400085570232187400f817f171202640078019058a1c6c8c1846d0db2007428487310046009448589270e461fb43eb802d070601643bd8920805b062448980cd065202b2012c003002a001c03f822d002e08442ab81190002187400f817f1712003c00c82c523061b6400e850901321cc40118f490602009438d846d005a062406684af1f9e00bc1968f89018602a2017c9470efe254a016c003002e084400a8007045a000400f817f1712026403f8019003a1cc42848557058a460c36c871b0c3a0e5c0ff802d12ae1c8c3f587a10d0e027c2c481b8805b000c00b8211002a00cc003822d0002007c0bf8b89013201fc00c801d0e6214242ab82c52306003c17d861d064a0ccc016809f12be0e3c4b1402d86e61e7c3d88ea31f5a39ec4b540239236252c4cd8333065a1c8c4b089730fd61e8404f401d80060b1411682110aae085c2b88161027624c200cc003045a08442ab8001003e003c08c807f244e15c4053400f80060844007817e802f000c00a800700fe08b40198017009a0df408b8019058a008c0948913003a242a00cc003002a001c1168017009a045c019837d00fe03ac01683012332085c25f802f02fe40ac1188019089a244c74d8343021a13ec09b89790f7e1b7c04c402f80060134019822d022e466410b837d06923a6c916846d01320eb42b18b8312e6033429080a8805b000c00a8007045a40a40f3909d042e000c215902908fa3d1410a81e70b0e00b40bf801f1f9608c41e38f7c802f000c00a8007045a4394162810b00fe04cc00b817f1cae0c0421590291e8a079c2c3909d005a085a00bc22312150056001801702fe00bc10a801f0462000481481e70b520054813847d1e8a0b1486f909d042e3f2c73083c71656181c55b402f80060c042fe80031fba0c0200bc003002e00e2016c0031fe610a411840178006005c0168f75042100b60018017002a0464016804d0dce41ec10b802f04620b4c04c84031eba11b420891ed219100be00184d30c3a0002016c00309a60004001801502323fac00482c524c20262004c0031fd6002416982c507920b8c87f8216802f000c00a8f37060208541fe81e7005e013401b8017042210ac016925d046100b60018feb0bce0c6401640178006163c1cb81ff09a60464000925d002e085c169803b013100de00185d10ba608c47f582c5213a085c169927f01324984108402f80063cdc18082150b1e0ff40f3801524ba08c42fc80030702080c373821101e2409c016c217213a0b1200ac003045a01e40168099005e05fc00f8015006e0e64112870f02623ccc5da918105aa083a01bc003005e05fc00a83b300060c047ee8214805f000c04c802f006d00e672b8300806f000c108806b042900be0018e5706020ecc0018e5706020e0401780510006085c01285ed042a03048ee83c70b1e079c5948489054e01a2017c0031cae0c042f6802f00c2192a017c5ed0c96000c1cc8e57060200942f68099042a47741e3858f0012087c9048e7f156a06fc7cc8a96805b000c1168003074a01e41c0802d042200bc29e856b0002085c00f864702fe012c038402f80060e04016821101c20e9403c839703fe49140da804d021200540bf8e5706023f3c86381e700020b4c00b8216805b15b4016402980060002013c00303ad005e21e84890a7e12dc8a2819d0a2a17542eb8f4b07de137c1ad81531a3d0056001801f0001002e0018210800b46c44d283711d12421427440018002002c00a805d042208c400290c702fd001600a800b000a00041188211002e0854216808d045a04642ab8027005e079c2d49005202200a424282f50072192401b846d0256138a01bc649085a080c1c091410126052481a402f84060e04961805f08da3d2c10b4017845a075c68a8214802b08c400a800b058a08441168557002e11b48314017801608b41628211000a0e040178203000208542ab8231002e00dc0f3909d042e16a4216914121be412c01c8123011e11ac2429010807315dc95683c7163d00de101838100ea3c9a017c00b058a084425d822d0aae013401782bd02fd00be0008005001608441168557085a460c23286d5038a026200bc211045a155c0eb8f61021e1c6c0f3821708da0054224820307023c32005c00b1cd6085c10884b70a7e00041c0801702fe0af48b9804c802f08440058e6b042e0484046800500020e048b9804d01f211b43aa400b84620854005925d02fd002e1188001000a) (ReplayFast.packedGroup 4 0x1fd48cb8015044224a200ec0090016009408b803f0076439c094809101a623ea008c025004600ec0088f1b0099004600880150012002c22e801b807e00940118009001600bc0b0813b021604cc4834017803e004e00a8011807646b400e40098022003c000803d002e004c01281190076002400381f10bce006c01f801f002a0074103821912763b140db83251361006e01d8013004a0464000803f002e0044007803d0012001c0f882071211004e00d8007007600f400f8015003a163c009401b802e00f400c80371e6e026c0194017803a00f400f8015043a0132008c011006a00ba008c017004a00443a184d30ade02340118543096e000401e801f002a1b7415e804d05e60bb439e801b00fa252c4cc899b0082430c7af401b802e00940088023096e150c01e801f002a0af4026874309a602fa00bc03d003e2e2400a4003805a0074001925d0029000e01e8011007e002c00e8011004a009c06980170066102491689010006261a00bc011004e005c057847d0b4639bc7e581f90006250a00bc011004a009c0698019006e076c224868b1f96000c0fc890513e623f2008c001002201f400b8e6b005e12ec2698029003e0054169802b001d004600b84d3005200c400382d3001e15540088e6b005d00462698029047e0004021804d2412)) (q (ReplayFast.packedGroup 2 0x6401b8001000a003409780330faa17f400786ab0e3e05dc2048011160d001600980070012002c2dc80230002005c016807d001e1c7c03680048023064c7448ec6800f00240058011000e0054026801b012a00ba00dc015009a03ac00d40158022001c00b802d007e00940118443003a00bc0b084bd0276) (ReplayFast.packedGroup 0 0x4002801700050016004800b007200240058013085e001c00b802d0046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28958 : (runProg 6 (evenMask 217) (s28958,get4 s28958 0) p28958).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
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
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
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
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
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
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6679 := (m.poolC false [46, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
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
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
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
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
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
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h18 h22 h36 h38 h44 h56 h71 h74 h82 h85 h104 h108 h116
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u18 (R u6 (R u1 Z41 1) 6) 18)
  have u70 := (R u6 Z247 6)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u134 := (R (R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u22 22) u38 38)
  have u194 := (R u134 Z3372 134)
  have u195 := (R u134 Z3373 134)
  have u198 := (R u134 Z3375 134)
  have u199 := (R u134 Z3376 134)
  have u201 := (R u134 Z3378 134)
  have u203 := (R u134 Z3380 134)
  have u204 := (R u203 Z3613 203)
  have u162 := (R Z3641 u204 204)
  have u163 := (R Z3651 u204 204)
  have u165 := (R Z3670 u204 204)
  have u168 := (R Z3696 u204 204)
  have u172 := (R Z3732 u204 204)
  have u174 := (R Z3749 u204 204)
  have u202 := (R u201 Z3756 201)
  have u175 := (R Z3757 u204 204)
  have u180 := (R Z3799 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u197 := (R u198 Z3854 198)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u192 := (R Z3888 u196 196)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u135 := (R Z3382 u193 193)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3470 u196 196)
  have u146 := (R Z3491 u197 197)
  have u152 := (R Z3546 u196 196)
  have u158 := (R Z3602 u200 200)
  have good : Claims4 f s28958 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4008 u8 8),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1032,Z5049,Z1032,Z1032⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z6738 u71 71),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2788,Z7836,Z2788,Z2788⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),Z4428,(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨Z1253,(R Z5399 u56 56),Z1253,Z1253⟩,⟨(R u74 Z2163 74),(R (R Z7120 u71 71) u104 104),(R u74 Z2163 74),(R u74 Z2163 74)⟩,(R u121 Z2973 121)⟩,⟨⟨(R Z666 u69 69),(R (R Z4741 u8 8) u36 36),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1504,(R (R Z5783 u36 36) u56 56),Z1504,Z1504⟩,⟨Z2378,(R Z7384 u116 116),Z2378,Z2378⟩,Z3197⟩,⟨⟨(R (R Z798 u8 8) u144 144),(R (R Z4862 u8 8) u36 36),(R (R Z798 u8 8) u144 144),(R (R Z798 u8 8) u144 144)⟩,⟨Z1622,Z6472,Z1622,Z1622⟩,⟨(R u121 Z2523 121),Z7687,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3310⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4108 u56 56),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 Z1125 85),Z5124,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1896 101),Z6790,(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2824⟩,⟨⟨(R u74 Z499 74),Z4532,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u91 Z1378 91),(R (R Z5472 u22 22) u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2226 44),(R (R Z7141 u71 71) u116 116),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u74 Z698 74),(R (R Z4764 u8 8) u56 56),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1532,(R Z5847 u56 56),Z1532,Z1532⟩,⟨Z2413,Z7451,Z2413,Z2413⟩,Z3220⟩,⟨⟨Z819,(R (R Z4898 u8 8) u56 56),Z819,Z819⟩,⟨Z1650,(R Z6540 u104 104),Z1650,Z1650⟩,⟨(R Z2592 u82 82),(R Z7742 u104 104),(R Z2592 u82 82),(R Z2592 u82 82)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4184,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1183,Z5185,Z1183,Z1183⟩,⟨(R u37 Z1971 37),Z6872,(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2858⟩,⟨⟨(R u91 Z550 91),Z4592,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1397 27),(R Z5507 u22 22),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2307 101),(R Z7164 u71 71),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u57 Z3118 57)⟩,⟨⟨Z733,(R (R Z4795 u8 8) u56 56),Z733,Z733⟩,⟨Z1550,(R Z5999 u104 104),Z1550,Z1550⟩,⟨Z2437,Z7481,Z2437,Z2437⟩,Z3263⟩,⟨⟨(R u18 Z887 18),(R Z4937 u22 22),(R u18 Z887 18),(R u18 Z887 18)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6607 u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2649,(R Z7770 u104 104),Z2649,Z2649⟩,Z3763⟩⟩,⟨⟨⟨Z188,Z4308,Z188,Z188⟩,⟨Z1237,(R Z5309 u56 56),Z1237,Z1237⟩,⟨(R u121 Z2096 121),(R Z7073 u71 71),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u74 Z602 74),(R Z4680 u56 56),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1430 91),Z5705,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2354 u38 38) u174 174),Z7341,(R (R Z2354 u38 38) u174 174),(R (R Z2354 u38 38) u174 174)⟩,Z3174⟩,⟨⟨(R Z772 u71 71),(R Z4831 u8 8),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u91 Z1585 91),(R (R Z6140 u71 71) u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u44 Z2453 44),(R Z7661 u104 104),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3293⟩,⟨⟨(R u91 Z979 91),Z4999,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z1786 u36 36) u163 163),(R Z6626 u104 104),(R (R Z1786 u36 36) u163 163),(R (R Z1786 u36 36) u163 163)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z7804 u104 104) u116 116),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4032 u8 8),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1039 u82 82) u116 116),(R Z5073 u22 22),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R Z6743 u71 71),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨Z2794,Z7841,Z2794,Z2794⟩⟩,⟨⟨(R u1 Z424 1),Z4460,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5431 u22 22),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2175 44),(R Z7127 u71 71),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2977 121)⟩,⟨⟨Z671,(R Z4752 u8 8),Z671,Z671⟩,⟨Z1512,Z5789,Z1512,Z1512⟩,⟨Z2382,Z7396,Z2382,Z2382⟩,Z3201⟩,⟨⟨(R (R Z803 u8 8) u144 144),(R (R Z4867 u8 8) u36 36),(R (R Z803 u8 8) u144 144),(R (R Z803 u8 8) u144 144)⟩,⟨Z1627,(R Z6501 u104 104),Z1627,Z1627⟩,⟨(R u18 Z2548 18),Z7696,(R u18 Z2548 18),(R u18 Z2548 18)⟩,Z3314⟩⟩,⟨⟨⟨Z88,(R Z4131 u22 22),Z88,Z88⟩,⟨Z1148,(R Z5144 u56 56),Z1148,Z1148⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z6831 u104 104),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,Z2833⟩,⟨⟨(R u74 Z506 74),Z4544,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u91 Z1382 91),(R Z5480 u22 22),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 Z2233 44),(R (R Z7146 u71 71) u104 104),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u44 Z3066 44)⟩,⟨⟨(R u74 Z704 74),(R (R Z4769 u8 8) u22 22),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1537,(R Z5857 u56 56),Z1537,Z1537⟩,⟨Z2418,(R Z7462 u104 104),Z2418,Z2418⟩,Z3236⟩,⟨⟨Z823,(R Z4902 u8 8),Z823,Z823⟩,⟨Z1654,(R Z6570 u104 104),Z1654,Z1654⟩,⟨Z2600,(R Z7746 u104 104),Z2600,Z2600⟩,Z3574⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R Z4239 u56 56),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132)⟩,⟨Z1201,Z5202,Z1201,Z1201⟩,⟨(R u101 Z1995 101),(R Z6878 u116 116),(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2900⟩,⟨⟨(R u91 Z558 91),Z4624,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1401 27),Z5591,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2316 101),(R (R Z7168 u71 71) u116 116),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z3138 121)⟩,⟨⟨Z742,(R (R (R Z4803 u8 8) u22 22) u36 36),Z742,Z742⟩,⟨(R u27 Z1554 27),Z6022,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u44 Z2441 44),Z7488,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3268⟩,⟨⟨(R (R (R u18 (R Z908 u2 2) 18) u22 22) u146 146),Z4949,(R (R (R u18 (R Z908 u2 2) 18) u22 22) u146 146),(R (R (R u18 (R Z908 u2 2) 18) u22 22) u146 146)⟩,⟨(R (R (R (R Z1734 u2 2) u36 36) u38 38) u162 162),(R Z6611 u104 104),(R (R (R (R Z1734 u2 2) u36 36) u38 38) u162 162),(R (R (R (R Z1734 u2 2) u36 36) u38 38) u162 162)⟩,⟨(R (R (R Z2668 u36 36) u56 56) u180 180),(R Z7774 u104 104),(R (R (R Z2668 u36 36) u56 56) u180 180),(R (R (R Z2668 u36 36) u56 56) u180 180)⟩,Z3830⟩⟩,⟨⟨⟨Z192,(R (R Z4332 u22 22) u36 36),Z192,Z192⟩,⟨Z1241,(R Z5324 u22 22),Z1241,Z1241⟩,⟨(R u121 Z2109 121),(R Z7080 u71 71),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2941 121)⟩,⟨⟨(R Z616 u108 108),Z4700,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1470,(R Z5748 u56 56),Z1470,Z1470⟩,⟨Z2359,Z7351,Z2359,Z2359⟩,Z3179⟩,⟨⟨(R Z776 u71 71),(R Z4842 u8 8),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u91 Z1592 91),(R Z6158 u71 71),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2465,(R Z7665 u104 104),Z2465,Z2465⟩,Z3298⟩,⟨⟨Z989,(R Z5014 u36 36),Z989,Z989⟩,⟨(R Z1791 u163 163),(R Z6657 u116 116),(R Z1791 u163 163),(R Z1791 u163 163)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7808 u104 104) u116 116),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4048 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 Z1070 85),(R Z5091 u22 22),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1885 37),Z6769,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2800,(R Z7845 u116 116),Z2800,Z2800⟩⟩,⟨⟨(R u65 Z443 65),(R Z4476 u36 36),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5452 u22 22),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2211,(R Z7132 u71 71),Z2211,Z2211⟩,(R u121 Z2981 121)⟩,⟨⟨(R u6 Z679 6),(R Z4756 u8 8),(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R Z1523 u158 158),(R Z5811 u56 56),(R Z1523 u158 158),(R Z1523 u158 158)⟩,⟨Z2398,Z7433,Z2398,Z2398⟩,Z3205⟩,⟨⟨Z810,(R (R Z4879 u8 8) u56 56),Z810,Z810⟩,⟨Z1635,Z6509,Z1635,Z1635⟩,⟨(R u18 Z2557 18),(R (R Z7708 u104 104) u116 116),(R u18 Z2557 18),(R u18 Z2557 18)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4147,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1157,(R Z5154 u36 36),Z1157,Z1157⟩,⟨(R (R Z1957 u70 70) u104 104),(R Z6848 u104 104),(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,Z2840⟩,⟨⟨(R u74 Z510 74),(R Z4560 u36 36),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u91 Z1387 91),(R Z5491 u22 22),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2242 44),(R (R Z7150 u71 71) u104 104),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R (R Z3099 u108 108) u116 116)⟩,⟨⟨Z713,(R Z4777 u8 8),Z713,Z713⟩,⟨Z1542,(R Z5871 u56 56),Z1542,Z1542⟩,⟨Z2429,(R Z7466 u104 104),Z2429,Z2429⟩,Z3245⟩,⟨⟨Z827,Z4910,Z827,Z827⟩,⟨Z1658,Z6581,Z1658,Z1658⟩,⟨Z2618,Z7756,Z2618,Z2618⟩,Z3589⟩⟩,⟨⟨⟨Z176,(R Z4256 u22 22),Z176,Z176⟩,⟨(R (R (R (R Z1225 u8 8) u22 22) u56 56) u152 152),Z5251,(R (R (R (R Z1225 u8 8) u22 22) u56 56) u152 152),(R (R (R (R Z1225 u8 8) u22 22) u56 56) u152 152)⟩,⟨(R (R (R (R Z2032 u36 36) u38 38) u56 56) u168 168),Z6882,(R (R (R (R Z2032 u36 36) u38 38) u56 56) u168 168),(R (R (R (R Z2032 u36 36) u38 38) u56 56) u168 168)⟩,(R (R Z2910 u104 104) u116 116)⟩,⟨⟨(R u44 Z574 44),Z4648,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1422 91),Z5644,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2325,(R Z7172 u71 71),Z2325,Z2325⟩,(R u121 Z3150 121)⟩,⟨⟨Z751,(R (R (R Z4809 u8 8) u22 22) u56 56),Z751,Z751⟩,⟨(R u27 Z1564 27),(R Z6130 u71 71),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2445,Z7646,Z2445,Z2445⟩,Z3276⟩,⟨⟨(R u27 Z945 27),(R Z4963 u22 22),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1753,(R (R Z6616 u104 104) u116 116),Z1753,Z1753⟩,⟨Z2700,Z7785,Z2700,Z2700⟩,Z3841⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u135 135),(R (R Z4356 u22 22) u56 56),(R (R (R Z322 u5 5) u8 8) u135 135),(R (R (R Z322 u5 5) u8 8) u135 135)⟩,⟨Z1245,Z5360,Z1245,Z1245⟩,⟨(R u44 Z2128 44),(R (R Z7110 u71 71) u104 104),(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u57 Z2947 57)⟩,⟨⟨(R (R Z639 u5 5) u141 141),(R Z4716 u56 56),(R (R Z639 u5 5) u141 141),(R (R Z639 u5 5) u141 141)⟩,⟨(R u85 Z1482 85),(R Z5765 u36 36),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2368,(R Z7362 u104 104),Z2368,Z2368⟩,Z3186⟩,⟨⟨Z781,(R Z4851 u8 8),Z781,Z781⟩,⟨Z1606,Z6305,Z1606,Z1606⟩,⟨(R (R Z2483 u104 104) u108 108),Z7676,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3302⟩,⟨⟨(R u18 Z1001 18),(R Z5025 u56 56),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨Z1801,(R Z6673 u116 116),Z1801,Z1801⟩,⟨(R (R (R Z2774 u38 38) u56 56) u182 182),(R (R Z7812 u104 104) u116 116),(R (R (R Z2774 u38 38) u56 56) u182 182),(R (R (R Z2774 u38 38) u56 56) u182 182)⟩,(R Z3976 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4084 u36 36),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z5099 u22 22),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1891 101),(R Z6775 u116 116),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2804⟩,⟨⟨(R u74 Z495 74),(R Z4516 u36 36),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u74 Z1345 74),(R Z5462 u22 22),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R Z2220 u108 108),(R Z7136 u71 71),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u6 Z686 6),(R Z4760 u8 8),(R u6 Z686 6),(R u6 Z686 6)⟩,⟨Z1527,(R Z5828 u56 56),Z1527,Z1527⟩,⟨(R Z2406 u175 175),(R Z7445 u104 104),(R Z2406 u175 175),(R Z2406 u175 175)⟩,Z3209⟩,⟨⟨Z814,(R Z4887 u8 8),Z814,Z814⟩,⟨Z1646,Z6529,Z1646,Z1646⟩,⟨(R Z2588 u116 116),(R Z7733 u104 104),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4160,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1174 u21 21),Z5173,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u37 Z1961 37),(R Z6860 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2854⟩,⟨⟨(R u27 Z529 27),(R (R Z4576 u36 36) u56 56),(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R u91 Z1392 91),(R (R Z5503 u22 22) u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2284 37),(R Z7160 u71 71),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R (R Z3103 u108 108) u116 116)⟩,⟨⟨Z726,(R Z4783 u8 8),Z726,Z726⟩,⟨Z1546,Z5986,Z1546,Z1546⟩,⟨Z2433,Z7476,Z2433,Z2433⟩,Z3258⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4918,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6598,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2641 u116 116),Z7761,(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3614⟩⟩,⟨⟨⟨Z182,Z4292,Z182,Z182⟩,⟨Z1233,Z5293,Z1233,Z1233⟩,⟨(R (R (R (R Z2036 u8 8) u36 36) u56 56) u168 168),(R (R Z7060 u71 71) u104 104),(R (R (R (R Z2036 u8 8) u36 36) u56 56) u168 168),(R (R (R (R Z2036 u8 8) u36 36) u56 56) u168 168)⟩,(R u121 Z2931 121)⟩,⟨⟨(R Z586 u10 10),Z4664,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u91 Z1426 91),(R Z5689 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2348,(R Z7303 u116 116),Z2348,Z2348⟩,Z3166⟩,⟨⟨Z760,(R Z4815 u8 8),Z760,Z760⟩,⟨(R u27 Z1571 27),(R Z6136 u71 71),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2449,Z7654,Z2449,Z2449⟩,(R (R Z3285 u56 56) u192 192)⟩,⟨⟨(R u91 Z970 91),Z4986,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1761,(R Z6622 u104 104),Z1761,Z1761⟩,⟨(R u37 Z2712 37),(R Z7792 u116 116),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3861⟩⟩,⟨⟨⟨Z396,(R Z4384 u36 36),Z396,Z396⟩,⟨Z1249,(R (R Z5378 u36 36) u56 56),Z1249,Z1249⟩,⟨(R u74 Z2152 74),(R Z7115 u71 71),(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R u57 Z2951 57)⟩,⟨⟨(R (R Z644 u5 5) u141 141),Z4732,(R (R Z644 u5 5) u141 141),(R (R Z644 u5 5) u141 141)⟩,⟨Z1496,(R (R Z5775 u36 36) u56 56),Z1496,Z1496⟩,⟨Z2374,(R Z7374 u104 104),Z2374,Z2374⟩,Z3193⟩,⟨⟨Z789,(R Z4857 u8 8),Z789,Z789⟩,⟨Z1617,Z6325,Z1617,Z1617⟩,⟨(R u57 Z2490 57),Z7680,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3306⟩,⟨⟨(R u18 Z1005 18),Z5033,(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨Z1815,Z6679,Z1815,Z1815⟩,⟨(R (R (R (R Z2779 u22 22) u38 38) u56 56) u182 182),(R Z7816 u104 104),(R (R (R (R Z2779 u22 22) u38 38) u56 56) u182 182),(R (R (R (R Z2779 u22 22) u38 38) u56 56) u182 182)⟩,(R Z3988 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4012 u8 8) u36 36),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1036 u82 82),(R Z5051 u56 56),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6739 u71 71),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2790,(R Z7837 u116 116),Z2790,Z2790⟩⟩,⟨⟨(R (R Z405 u70 70) u104 104),(R Z4432 u36 36),(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5404 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2164 u108 108),(R Z7123 u71 71),(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u121 Z2974 121)⟩,⟨⟨(R Z668 u69 69),(R (R Z4747 u8 8) u56 56),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1506,(R (R Z5784 u36 36) u56 56),Z1506,Z1506⟩,⟨Z2379,Z7387,Z2379,Z2379⟩,Z3198⟩,⟨⟨(R (R Z799 u8 8) u144 144),(R (R Z4863 u8 8) u36 36),(R (R Z799 u8 8) u144 144),(R (R Z799 u8 8) u144 144)⟩,⟨Z1623,(R Z6480 u116 116),Z1623,Z1623⟩,⟨(R u121 Z2529 121),(R Z7689 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3311⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4112,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u85 Z1130 85),Z5131,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z1898 101),Z6791,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R (R Z2829 u56 56) u183 183)⟩,⟨⟨(R u74 Z501 74),Z4536,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1379 91),(R Z5475 u22 22),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2227 44),(R Z7142 u71 71),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z700,(R Z4765 u8 8),Z700,Z700⟩,⟨Z1533,(R Z5848 u56 56),Z1533,Z1533⟩,⟨Z2414,Z7452,Z2414,Z2414⟩,Z3232⟩,⟨⟨Z820,(R (R Z4899 u8 8) u56 56),Z820,Z820⟩,⟨Z1651,(R Z6554 u116 116),Z1651,Z1651⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z7743 u104 104),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3566⟩⟩,⟨⟨⟨Z141,Z4188,Z141,Z141⟩,⟨(R u85 Z1187 85),(R Z5187 u56 56),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z1972 37),(R Z6874 u116 116),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2887⟩,⟨⟨(R u91 Z554 91),Z4596,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1398 27),(R Z5508 u22 22),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2310 101),(R Z7165 u71 71),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3132 121)⟩,⟨⟨Z737,(R Z4796 u8 8),Z737,Z737⟩,⟨Z1551,(R Z6000 u104 104),Z1551,Z1551⟩,⟨Z2438,Z7482,Z2438,Z2438⟩,Z3264⟩,⟨⟨(R u18 Z898 18),Z4943,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6608 u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2651,(R Z7771 u104 104),Z2651,Z2651⟩,Z3784⟩⟩,⟨⟨⟨Z189,Z4312,Z189,Z189⟩,⟨Z1238,Z5310,Z1238,Z1238⟩,⟨(R u121 Z2100 121),(R (R Z7074 u71 71) u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u74 Z603 74),Z4688,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1447,(R (R Z5713 u36 36) u56 56),Z1447,Z1447⟩,⟨(R (R Z2355 u38 38) u174 174),Z7343,(R (R Z2355 u38 38) u174 174),(R (R Z2355 u38 38) u174 174)⟩,Z3175⟩,⟨⟨Z773,(R Z4837 u8 8),Z773,Z773⟩,⟨(R u91 Z1586 91),(R Z6146 u71 71),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u44 Z2454 44),(R Z7662 u104 104),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3294⟩,⟨⟨(R u91 Z980 91),Z5000,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1787 u36 36) u163 163),(R Z6627 u104 104),(R (R Z1787 u36 36) u163 163),(R (R Z1787 u36 36) u163 163)⟩,⟨(R u101 Z2738 101),(R Z7805 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129),(R (R Z4036 u8 8) u56 56),(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129),(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129)⟩,⟨(R Z1040 u116 116),Z5085,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 Z1878 37),(R (R Z6744 u71 71) u116 116),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2795,Z7842,Z2795,Z2795⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4464,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5432 u22 22),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2179 44),(R Z7128 u71 71),(R u44 Z2179 44),(R u44 Z2179 44)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u6 Z673 6),(R (R Z4753 u8 8) u22 22),(R u6 Z673 6),(R u6 Z673 6)⟩,⟨Z1513,(R Z5792 u56 56),Z1513,Z1513⟩,⟨Z2388,Z7424,Z2388,Z2388⟩,Z3202⟩,⟨⟨Z805,(R Z4870 u8 8),Z805,Z805⟩,⟨Z1628,(R Z6502 u104 104),Z1628,Z1628⟩,⟨Z2552,(R Z7697 u104 104),Z2552,Z2552⟩,Z3315⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4132 u22 22),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1154,(R Z5148 u36 36),Z1154,Z1154⟩,⟨(R u101 Z1936 101),(R Z6840 u104 104),(R u101 Z1936 101),(R u101 Z1936 101)⟩,Z2834⟩,⟨⟨(R u74 Z507 74),Z4548,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u91 Z1383 91),(R (R Z5484 u22 22) u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2235 44),(R (R Z7147 u71 71) u104 104),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u44 Z3069 44)⟩,⟨⟨Z707,(R Z4771 u8 8),Z707,Z707⟩,⟨Z1538,(R Z5863 u56 56),Z1538,Z1538⟩,⟨Z2421,(R Z7463 u104 104),Z2421,Z2421⟩,Z3237⟩,⟨⟨Z824,(R Z4903 u8 8),Z824,Z824⟩,⟨Z1655,(R Z6571 u104 104),Z1655,Z1655⟩,⟨Z2604,(R Z7747 u104 104),Z2604,Z2604⟩,Z3575⟩⟩,⟨⟨⟨(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R Z4240 u56 56),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132)⟩,⟨Z1206,(R Z5219 u22 22),Z1206,Z1206⟩,⟨(R u101 Z1996 101),(R Z6879 u116 116),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R (R Z2906 u104 104) u116 116)⟩,⟨⟨Z560,Z4632,Z560,Z560⟩,⟨(R u27 Z1403 27),Z5595,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2317 101),(R (R Z7169 u71 71) u116 116),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z3142 121)⟩,⟨⟨Z744,(R (R Z4806 u8 8) u22 22),Z744,Z744⟩,⟨(R u27 Z1558 27),(R Z6110 u71 71),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u44 Z2442 44),Z7633,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3270⟩,⟨⟨(R (R (R u18 (R Z909 u2 2) 18) u22 22) u146 146),(R Z4957 u22 22),(R (R (R u18 (R Z909 u2 2) 18) u22 22) u146 146),(R (R (R u18 (R Z909 u2 2) 18) u22 22) u146 146)⟩,⟨(R (R (R (R Z1735 u2 2) u36 36) u38 38) u162 162),(R Z6612 u104 104),(R (R (R (R Z1735 u2 2) u36 36) u38 38) u162 162),(R (R (R (R Z1735 u2 2) u36 36) u38 38) u162 162)⟩,⟨(R (R Z2669 u56 56) u180 180),(R Z7775 u104 104),(R (R Z2669 u56 56) u180 180),(R (R Z2669 u56 56) u180 180)⟩,Z3833⟩⟩,⟨⟨⟨Z193,(R Z4344 u22 22),Z193,Z193⟩,⟨Z1242,Z5333,Z1242,Z1242⟩,⟨Z2112,(R Z7107 u71 71),Z2112,Z2112⟩,(R u121 Z2942 121)⟩,⟨⟨Z618,Z4704,Z618,Z618⟩,⟨(R u85 Z1475 85),(R Z5749 u56 56),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2361,(R Z7354 u104 104),Z2361,Z2361⟩,Z3180⟩,⟨⟨Z777,(R Z4848 u8 8),Z777,Z777⟩,⟨(R u91 Z1596 91),(R Z6262 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2471,(R Z7666 u104 104),Z2471,Z2471⟩,Z3299⟩,⟨⟨(R u18 Z990 18),(R Z5018 u36 36),(R u18 Z990 18),(R u18 Z990 18)⟩,⟨Z1796,Z6664,Z1796,Z1796⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7809 u104 104),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4052,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 Z1073 85),(R Z5096 u22 22),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165),(R Z6771 u104 104),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165)⟩,⟨Z2801,Z7848,Z2801,Z2801⟩⟩,⟨⟨(R u65 Z450 65),(R Z4500 u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1307,(R Z5457 u22 22),Z1307,Z1307⟩,⟨Z2214,(R (R Z7133 u71 71) u116 116),Z2214,Z2214⟩,(R u121 Z2982 121)⟩,⟨⟨(R u6 Z680 6),(R Z4757 u8 8),(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R (R Z1524 u22 22) u158 158),(R Z5819 u56 56),(R (R Z1524 u22 22) u158 158),(R (R Z1524 u22 22) u158 158)⟩,⟨Z2401,Z7434,Z2401,Z2401⟩,Z3206⟩,⟨⟨Z811,(R Z4880 u8 8),Z811,Z811⟩,⟨Z1640,Z6510,Z1640,Z1640⟩,⟨(R u18 Z2560 18),(R Z7709 u104 104),(R u18 Z2560 18),(R u18 Z2560 18)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4148,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1158,Z5165,Z1158,Z1158⟩,⟨Z1958,(R Z6857 u104 104),Z1958,Z1958⟩,Z2841⟩,⟨⟨(R u74 Z511 74),(R Z4564 u36 36),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u91 Z1388 91),(R (R Z5495 u22 22) u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R u44 (R Z2249 u36 36) 44) u172 172),(R (R Z7151 u71 71) u104 104),(R (R u44 (R Z2249 u36 36) 44) u172 172),(R (R u44 (R Z2249 u36 36) 44) u172 172)⟩,(R Z3100 u116 116)⟩,⟨⟨(R u74 Z716 74),(R (R Z4780 u8 8) u56 56),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1543,(R Z5958 u71 71),Z1543,Z1543⟩,⟨Z2430,(R Z7467 u104 104),Z2430,Z2430⟩,Z3246⟩,⟨⟨Z828,Z4913,Z828,Z828⟩,⟨Z1659,Z6584,Z1659,Z1659⟩,⟨Z2620,Z7757,Z2620,Z2620⟩,Z3593⟩⟩,⟨⟨⟨Z177,Z4272,Z177,Z177⟩,⟨(R (R (R (R Z1227 u8 8) u22 22) u56 56) u152 152),Z5255,(R (R (R (R Z1227 u8 8) u22 22) u56 56) u152 152),(R (R (R (R Z1227 u8 8) u22 22) u56 56) u152 152)⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),(R Z7053 u71 71),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168)⟩,(R (R Z2911 u104 104) u116 116)⟩,⟨⟨(R u44 Z583 44),Z4652,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1423 91),Z5650,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2329,Z7296,Z2329,Z2329⟩,Z3155⟩,⟨⟨Z753,(R (R Z4810 u8 8) u22 22),Z753,Z753⟩,⟨(R u27 Z1565 27),(R Z6131 u71 71),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u44 Z2446 44),Z7649,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3277⟩,⟨⟨(R u27 Z954 27),(R Z4964 u22 22),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1754,(R Z6618 u104 104),Z1754,Z1754⟩,⟨(R u37 Z2703 37),Z7786,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3858⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u135 135),(R Z4360 u22 22),(R (R (R Z323 u5 5) u8 8) u135 135),(R (R (R Z323 u5 5) u8 8) u135 135)⟩,⟨Z1246,(R Z5374 u36 36),Z1246,Z1246⟩,⟨(R u44 Z2129 44),(R Z7112 u71 71),(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R u57 Z2948 57)⟩,⟨⟨(R (R Z640 u5 5) u141 141),(R Z4720 u56 56),(R (R Z640 u5 5) u141 141),(R (R Z640 u5 5) u141 141)⟩,⟨Z1483,(R (R Z5770 u36 36) u56 56),Z1483,Z1483⟩,⟨Z2369,(R Z7371 u104 104),Z2369,Z2369⟩,Z3187⟩,⟨⟨Z783,(R Z4852 u8 8),Z783,Z783⟩,⟨Z1614,Z6313,Z1614,Z1614⟩,⟨(R Z2485 u104 104),Z7677,(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3303⟩,⟨⟨(R u18 Z1002 18),Z5026,(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨Z1812,(R Z6675 u116 116),Z1812,Z1812⟩,⟨(R (R (R (R Z2776 u22 22) u38 38) u56 56) u182 182),(R (R Z7813 u104 104) u116 116),(R (R (R (R Z2776 u22 22) u38 38) u56 56) u182 182),(R (R (R (R Z2776 u22 22) u38 38) u56 56) u182 182)⟩,(R Z3980 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4088,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z5100 u22 22),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1892 101),Z6776,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2805⟩,⟨⟨(R u74 Z496 74),Z4520,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u74 Z1352 74),(R Z5463 u22 22),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R Z2221 u108 108),(R (R Z7137 u71 71) u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z687,(R Z4761 u8 8),Z687,Z687⟩,⟨Z1528,(R Z5832 u56 56),Z1528,Z1528⟩,⟨(R Z2407 u175 175),Z7447,(R Z2407 u175 175),(R Z2407 u175 175)⟩,Z3210⟩,⟨⟨Z815,(R Z4888 u8 8),Z815,Z815⟩,⟨Z1647,(R Z6537 u104 104),Z1647,Z1647⟩,⟨(R (R Z2589 u82 82) u116 116),(R Z7737 u116 116),(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4164,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1175 85),(R Z5174 u56 56),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1962 37),(R Z6861 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z2855⟩,⟨⟨(R u27 Z531 27),(R Z4580 u36 36),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1393 91),(R (R Z5504 u22 22) u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2285 37),(R Z7161 u71 71),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3105⟩,⟨⟨Z728,(R (R Z4784 u8 8) u22 22),Z728,Z728⟩,⟨Z1547,Z5993,Z1547,Z1547⟩,⟨Z2434,Z7477,Z2434,Z2434⟩,Z3259⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4925,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6600,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2642 u116 116),(R Z7763 u116 116),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3615⟩⟩,⟨⟨⟨Z185,Z4296,Z185,Z185⟩,⟨Z1234,Z5295,Z1234,Z1234⟩,⟨(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56) u168 168),(R Z7067 u71 71),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56) u168 168),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56) u168 168)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u74 Z592 74),Z4668,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1427 91),Z5690,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2350 u38 38) u174 174),Z7334,(R (R Z2350 u38 38) u174 174),(R (R Z2350 u38 38) u174 174)⟩,Z3168⟩,⟨⟨Z763,(R Z4819 u8 8),Z763,Z763⟩,⟨(R u27 Z1572 27),(R (R Z6137 u71 71) u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2450,Z7655,Z2450,Z2450⟩,(R (R Z3290 u56 56) u192 192)⟩,⟨⟨(R u91 Z971 91),Z4989,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1762,(R Z6623 u104 104),Z1762,Z1762⟩,⟨(R u101 Z2729 101),Z7794,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3864⟩⟩,⟨⟨⟨(R (R (R Z401 u70 70) u71 71) u104 104),(R Z4408 u56 56),(R (R (R Z401 u70 70) u71 71) u104 104),(R (R (R Z401 u70 70) u71 71) u104 104)⟩,⟨Z1250,(R Z5379 u36 36),Z1250,Z1250⟩,⟨Z2160,(R Z7116 u71 71),Z2160,Z2160⟩,(R u57 Z2952 57)⟩,⟨⟨Z648,(R Z4733 u8 8),Z648,Z648⟩,⟨Z1500,(R Z5776 u36 36),Z1500,Z1500⟩,⟨Z2375,(R Z7375 u104 104),Z2375,Z2375⟩,Z3194⟩,⟨⟨Z790,(R Z4858 u8 8),Z790,Z790⟩,⟨Z1618,Z6329,Z1618,Z1618⟩,⟨(R u57 Z2499 57),Z7681,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3307⟩,⟨⟨Z1007,Z5037,Z1007,Z1007⟩,⟨Z1817,(R Z6692 u116 116),Z1817,Z1817⟩,⟨Z2780,(R Z7817 u104 104),Z2780,Z2780⟩,(R (R Z3992 u8 8) u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4024 u8 8),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1037 u82 82) u116 116),(R Z5069 u56 56),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R Z6740 u71 71) u104 104),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2791,(R Z7839 u116 116),Z2791,Z2791⟩⟩,⟨⟨Z406,Z4444,Z406,Z406⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5412 u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2170,(R (R Z7124 u71 71) u116 116),Z2170,Z2170⟩,(R u121 Z2975 121)⟩,⟨⟨(R Z669 u69 69),(R Z4748 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1507,(R (R Z5785 u36 36) u56 56),Z1507,Z1507⟩,⟨Z2380,(R Z7388 u116 116),Z2380,Z2380⟩,Z3199⟩,⟨⟨(R (R Z801 u8 8) u144 144),(R (R (R Z4864 u8 8) u36 36) u56 56),(R (R Z801 u8 8) u144 144),(R (R Z801 u8 8) u144 144)⟩,⟨Z1624,Z6484,Z1624,Z1624⟩,⟨Z2537,Z7691,Z2537,Z2537⟩,Z3312⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4123,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1136,Z5135,Z1136,Z1136⟩,⟨(R u101 Z1899 101),(R Z6821 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R (R Z2830 u56 56) u183 183)⟩,⟨⟨(R u74 Z504 74),(R Z4539 u56 56),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1380 91),(R (R Z5477 u22 22) u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2229 44),(R Z7143 u71 71),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z701,(R Z4766 u8 8),Z701,Z701⟩,⟨Z1534,(R Z5849 u56 56),Z1534,Z1534⟩,⟨Z2415,(R Z7453 u104 104),Z2415,Z2415⟩,Z3233⟩,⟨⟨Z821,(R (R Z4900 u8 8) u56 56),Z821,Z821⟩,⟨Z1652,(R Z6556 u116 116),Z1652,Z1652⟩,⟨Z2594,(R (R Z7744 u104 104) u116 116),Z2594,Z2594⟩,Z3570⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u132 132),Z4212,(R (R (R Z162 u2 2) u8 8) u132 132),(R (R (R Z162 u2 2) u8 8) u132 132)⟩,⟨(R u85 Z1189 85),(R Z5188 u56 56),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u37 Z1973 37),Z6875,(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2889⟩,⟨⟨(R u91 Z555 91),Z4604,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1399 27),Z5516,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2311 101),(R Z7166 u71 71),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z3136 121)⟩,⟨⟨Z738,(R (R Z4800 u8 8) u22 22),Z738,Z738⟩,⟨Z1552,Z6010,Z1552,Z1552⟩,⟨Z2439,(R Z7483 u116 116),Z2439,Z2439⟩,Z3265⟩,⟨⟨(R (R (R u18 (R Z904 u2 2) 18) u22 22) u146 146),Z4944,(R (R (R u18 (R Z904 u2 2) 18) u22 22) u146 146),(R (R (R u18 (R Z904 u2 2) 18) u22 22) u146 146)⟩,⟨Z1712,(R Z6609 u104 104),Z1712,Z1712⟩,⟨Z2656,(R (R Z7772 u104 104) u116 116),Z2656,Z2656⟩,Z3786⟩⟩,⟨⟨⟨Z190,(R Z4320 u22 22),Z190,Z190⟩,⟨Z1239,(R Z5322 u22 22),Z1239,Z1239⟩,⟨(R u121 Z2102 121),(R (R Z7078 u71 71) u116 116),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u74 Z605 74),Z4692,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1457,(R Z5734 u56 56),Z1457,Z1457⟩,⟨Z2356,(R Z7345 u104 104),Z2356,Z2356⟩,Z3177⟩,⟨⟨(R Z774 u71 71),(R Z4838 u8 8),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u91 Z1590 91),(R (R Z6153 u71 71) u116 116),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2455,(R (R Z7663 u104 104) u116 116),Z2455,Z2455⟩,Z3295⟩,⟨⟨(R u91 Z982 91),Z5005,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z1788 u36 36) u163 163),(R Z6628 u104 104),(R (R Z1788 u36 36) u163 163),(R (R Z1788 u36 36) u163 163)⟩,⟨(R u101 Z2740 101),(R Z7806 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4040 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1041 u82 82) u116 116),(R Z5089 u22 22),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u37 Z1879 37),(R Z6745 u71 71),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2797,(R Z7843 u116 116),Z2797,Z2797⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4468,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5441 u22 22),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2207,(R (R Z7129 u71 71) u104 104),Z2207,Z2207⟩,(R u121 Z2979 121)⟩,⟨⟨Z674,(R Z4754 u8 8),Z674,Z674⟩,⟨Z1516,Z5793,Z1516,Z1516⟩,⟨Z2389,(R Z7426 u104 104),Z2389,Z2389⟩,Z3203⟩,⟨⟨Z808,(R (R Z4872 u8 8) u56 56),Z808,Z808⟩,⟨Z1629,(R Z6503 u104 104),Z1629,Z1629⟩,⟨Z2553,(R Z7706 u104 104),Z2553,Z2553⟩,Z3316⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4140,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1155,(R Z5151 u36 36),Z1155,Z1155⟩,⟨(R u101 Z1937 101),Z6842,(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z2837⟩,⟨⟨(R u74 Z508 74),Z4552,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u91 Z1384 91),(R Z5488 u22 22),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2236 44),(R (R (R Z7148 u71 71) u104 104) u116 116),(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u44 Z3072 44)⟩,⟨⟨(R u74 Z709 74),(R Z4773 u8 8),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1540,(R Z5869 u56 56),Z1540,Z1540⟩,⟨Z2425,(R (R Z7464 u104 104) u116 116),Z2425,Z2425⟩,Z3239⟩,⟨⟨Z825,(R Z4906 u22 22),Z825,Z825⟩,⟨Z1656,(R Z6572 u104 104),Z1656,Z1656⟩,⟨Z2606,Z7754,Z2606,Z2606⟩,Z3577⟩⟩,⟨⟨⟨Z173,Z4244,Z173,Z173⟩,⟨(R (R (R Z1222 u8 8) u22 22) u152 152),Z5242,(R (R (R Z1222 u8 8) u22 22) u152 152),(R (R (R Z1222 u8 8) u22 22) u152 152)⟩,⟨(R u101 Z1998 101),(R Z6880 u116 116),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R (R Z2908 u104 104) u116 116)⟩,⟨⟨Z565,(R Z4636 u56 56),Z565,Z565⟩,⟨(R u27 Z1404 27),(R Z5604 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2320 101),(R Z7170 u71 71),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3143 121)⟩,⟨⟨Z747,(R (R Z4807 u8 8) u22 22),Z747,Z747⟩,⟨(R u27 Z1559 27),(R Z6122 u71 71),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2443,(R Z7635 u104 104),Z2443,Z2443⟩,Z3271⟩,⟨⟨Z936,(R Z4960 u22 22),Z936,Z936⟩,⟨Z1750,(R (R Z6613 u104 104) u116 116),Z1750,Z1750⟩,⟨(R (R (R Z2672 u36 36) u56 56) u180 180),Z7782,(R (R (R Z2672 u36 36) u56 56) u180 180),(R (R (R Z2672 u36 36) u56 56) u180 180)⟩,Z3835⟩⟩,⟨⟨⟨Z318,(R Z4348 u22 22),Z318,Z318⟩,⟨Z1243,Z5347,Z1243,Z1243⟩,⟨Z2117,(R Z7108 u71 71),Z2117,Z2117⟩,(R u121 Z2943 121)⟩,⟨⟨Z621,Z4708,Z621,Z621⟩,⟨Z1476,(R Z5761 u36 36),Z1476,Z1476⟩,⟨Z2365,(R Z7358 u116 116),Z2365,Z2365⟩,Z3181⟩,⟨⟨Z778,(R (R Z4849 u8 8) u36 36),Z778,Z778⟩,⟨(R u91 Z1597 91),(R Z6264 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2477,(R Z7674 u116 116),Z2477,Z2477⟩,Z3300⟩,⟨⟨(R u18 Z993 18),Z5021,(R u18 Z993 18),(R u18 Z993 18)⟩,⟨Z1799,Z6666,Z1799,Z1799⟩,⟨Z2753,(R Z7810 u104 104),Z2753,Z2753⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4064 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z5097 u22 22),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1889 101),Z6773,(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2802⟩,⟨⟨(R u74 Z486 74),Z4504,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u18 Z1318 18),(R (R Z5460 u22 22) u56 56),(R u18 Z1318 18),(R u18 Z1318 18)⟩,⟨(R Z2217 u108 108),(R Z7134 u71 71),(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z2998⟩,⟨⟨Z681,(R (R Z4758 u8 8) u36 36),Z681,Z681⟩,⟨(R (R Z1525 u22 22) u158 158),Z5820,(R (R Z1525 u22 22) u158 158),(R (R Z1525 u22 22) u158 158)⟩,⟨(R Z2403 u175 175),(R Z7436 u104 104),(R Z2403 u175 175),(R Z2403 u175 175)⟩,Z3207⟩,⟨⟨Z812,(R (R Z4885 u8 8) u56 56),Z812,Z812⟩,⟨Z1641,Z6512,Z1641,Z1641⟩,⟨Z2573,(R Z7710 u104 104),Z2573,Z2573⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4152 u36 36),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1167,(R Z5168 u56 56),Z1167,Z1167⟩,⟨(R u37 Z1959 37),(R Z6858 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2850⟩,⟨⟨(R u27 Z518 27),(R Z4568 u36 36),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1389 91),(R Z5496 u22 22),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2276,(R Z7158 u71 71),Z2276,Z2276⟩,(R Z3101 u108 108)⟩,⟨⟨(R Z721 u70 70),(R Z4781 u8 8),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1544,Z5966,Z1544,Z1544⟩,⟨Z2431,Z7474,Z2431,Z2431⟩,Z3251⟩,⟨⟨Z829,Z4914,Z829,Z829⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6585 u116 116),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2632,(R Z7759 u116 116),Z2632,Z2632⟩,Z3595⟩⟩,⟨⟨⟨Z179,(R Z4276 u36 36),Z179,Z179⟩,⟨Z1229,(R Z5270 u36 36),Z1229,Z1229⟩,⟨(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56) u168 168),(R Z7057 u71 71),(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56) u168 168),(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56) u168 168)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u44 Z584 44),Z4656,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u91 Z1424 91),(R Z5659 u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2341,(R Z7299 u104 104),Z2341,Z2341⟩,Z3158⟩,⟨⟨Z754,(R (R Z4811 u8 8) u22 22),Z754,Z754⟩,⟨(R u27 Z1566 27),(R Z6132 u71 71),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u44 Z2447 44),Z7651,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3280⟩,⟨⟨(R u91 Z964 91),(R Z4965 u22 22),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1755,(R Z6620 u104 104),Z1755,Z1755⟩,⟨(R u37 Z2706 37),(R Z7787 u116 116),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3859⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u135 135),(R Z4364 u22 22),(R (R (R Z324 u5 5) u8 8) u135 135),(R (R (R Z324 u5 5) u8 8) u135 135)⟩,⟨Z1247,(R Z5376 u36 36),Z1247,Z1247⟩,⟨Z2148,(R Z7113 u71 71),Z2148,Z2148⟩,(R u57 Z2949 57)⟩,⟨⟨(R (R Z642 u5 5) u141 141),Z4724,(R (R Z642 u5 5) u141 141),(R (R Z642 u5 5) u141 141)⟩,⟨(R u85 Z1487 85),(R Z5771 u36 36),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2371,(R Z7372 u104 104),Z2371,Z2371⟩,Z3188⟩,⟨⟨Z784,(R (R Z4855 u8 8) u56 56),Z784,Z784⟩,⟨Z1615,(R Z6318 u104 104),Z1615,Z1615⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z7678 u116 116),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3304⟩,⟨⟨(R u18 Z1003 18),Z5029,(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨Z1813,(R Z6676 u116 116),Z1813,Z1813⟩,⟨(R (R (R (R Z2777 u22 22) u38 38) u56 56) u182 182),(R (R Z7814 u104 104) u116 116),(R (R (R (R Z2777 u22 22) u38 38) u56 56) u182 182),(R (R (R (R Z2777 u22 22) u38 38) u56 56) u182 182)⟩,(R Z3983 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4096,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z5111 u56 56),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1894 101),(R Z6785 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2806⟩,⟨⟨(R u74 Z497 74),Z4524,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R Z1355 u82 82),(R (R (R Z5469 u22 22) u36 36) u56 56),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2222,(R Z7139 u71 71),Z2222,Z2222⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u6 Z691 6),(R Z4762 u8 8),(R u6 Z691 6),(R u6 Z691 6)⟩,⟨Z1529,(R Z5839 u56 56),Z1529,Z1529⟩,⟨Z2411,(R Z7449 u116 116),Z2411,Z2411⟩,Z3211⟩,⟨⟨Z817,(R (R Z4890 u8 8) u56 56),Z817,Z817⟩,⟨Z1648,(R Z6538 u104 104),Z1648,Z1648⟩,⟨(R (R Z2590 u82 82) u116 116),Z7739,(R (R Z2590 u82 82) u116 116),(R (R Z2590 u82 82) u116 116)⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4176 u56 56),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1176 85),Z5175,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1969 37),(R Z6862 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2856⟩,⟨⟨(R u91 Z544 91),(R Z4584 u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1394,(R (R Z5505 u22 22) u56 56),Z1394,Z1394⟩,⟨(R u37 Z2291 37),(R Z7162 u71 71),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u57 Z3106 57)⟩,⟨⟨Z729,(R (R Z4789 u8 8) u36 36),Z729,Z729⟩,⟨Z1548,(R Z5997 u104 104),Z1548,Z1548⟩,⟨Z2435,Z7478,Z2435,Z2435⟩,Z3260⟩,⟨⟨(R u65 Z872 65),Z4930,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6605 u104 104),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2644 u116 116),Z7766,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3619⟩⟩,⟨⟨⟨Z186,(R Z4300 u56 56),Z186,Z186⟩,⟨Z1235,Z5297,Z1235,Z1235⟩,⟨(R u57 Z2067 57),(R Z7071 u71 71),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u74 Z593 74),Z4672,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1428 91),Z5691,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R Z2351 u38 38) u174 174),(R Z7335 u104 104),(R (R Z2351 u38 38) u174 174),(R (R Z2351 u38 38) u174 174)⟩,Z3172⟩,⟨⟨Z766,(R (R Z4822 u8 8) u56 56),Z766,Z766⟩,⟨(R u91 Z1580 91),(R (R Z6138 u71 71) u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2451,Z7657,Z2451,Z2451⟩,Z3291⟩,⟨⟨(R u91 Z973 91),Z4995,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1763,(R Z6624 u104 104),Z1763,Z1763⟩,⟨(R u101 Z2732 101),Z7795,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3873⟩⟩,⟨⟨⟨(R (R (R Z402 u70 70) u71 71) u104 104),Z4412,(R (R (R Z402 u70 70) u71 71) u104 104),(R (R (R Z402 u70 70) u71 71) u104 104)⟩,⟨Z1251,(R Z5393 u56 56),Z1251,Z1251⟩,⟨(R u74 Z2161 74),(R Z7118 u71 71),(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R u57 Z2953 57)⟩,⟨⟨Z660,(R Z4735 u8 8),Z660,Z660⟩,⟨Z1501,(R (R Z5779 u36 36) u56 56),Z1501,Z1501⟩,⟨Z2376,(R Z7376 u104 104),Z2376,Z2376⟩,Z3195⟩,⟨⟨Z793,(R (R Z4860 u8 8) u36 36),Z793,Z793⟩,⟨Z1620,(R Z6462 u104 104),Z1620,Z1620⟩,⟨(R u121 Z2516 121),(R Z7684 u116 116),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3308⟩,⟨⟨Z1008,Z5039,Z1008,Z1008⟩,⟨Z1848,(R Z6732 u71 71),Z1848,Z1848⟩,⟨Z2781,(R Z7833 u116 116),Z2781,Z2781⟩,(R Z3996 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4028 u8 8),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1038 u82 82) u116 116),Z5072,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R Z6742 u71 71),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨Z2792,Z7840,Z2792,Z2792⟩⟩,⟨⟨(R u1 Z417 1),(R Z4456 u56 56),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z5427 u22 22) u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2172 44),(R Z7125 u71 71),(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u121 Z2976 121)⟩,⟨⟨(R Z670 u69 69),(R Z4751 u8 8),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1510,(R Z5787 u36 36),Z1510,Z1510⟩,⟨Z2381,(R Z7394 u116 116),Z2381,Z2381⟩,Z3200⟩,⟨⟨(R (R Z802 u8 8) u144 144),(R (R Z4865 u8 8) u36 36),(R (R Z802 u8 8) u144 144),(R (R Z802 u8 8) u144 144)⟩,⟨Z1626,Z6497,Z1626,Z1626⟩,⟨Z2541,(R Z7693 u116 116),Z2541,Z2541⟩,Z3313⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4124,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R (R Z1147 u70 70) u82 82),Z5141,(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨(R u101 Z1901 101),Z6823,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R (R Z2831 u56 56) u183 183)⟩,⟨⟨(R u74 Z505 74),(R Z4540 u56 56),(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u91 Z1381 91),(R Z5478 u22 22),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2230 44),(R Z7144 u71 71),(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3052⟩,⟨⟨(R u74 Z703 74),(R Z4767 u8 8),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1536,Z5851,Z1536,Z1536⟩,⟨Z2417,Z7460,Z2417,Z2417⟩,Z3234⟩,⟨⟨Z822,(R Z4901 u8 8),Z822,Z822⟩,⟨Z1653,(R Z6569 u104 104),Z1653,Z1653⟩,⟨Z2597,(R Z7745 u104 104),Z2597,Z2597⟩,Z3572⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R Z4216 u36 36),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R Z1199 u71 71),Z5190,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u37 Z1974 37),Z6876,(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2894⟩,⟨⟨(R u91 Z557 91),Z4612,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1400 27),Z5567,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2313 101),(R (R Z7167 u71 71) u116 116),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z3137 121)⟩,⟨⟨Z739,(R (R Z4802 u8 8) u22 22),Z739,Z739⟩,⟨Z1553,Z6012,Z1553,Z1553⟩,⟨(R u44 Z2440 44),(R Z7485 u116 116),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3267⟩,⟨⟨(R (R (R u18 (R Z906 u2 2) 18) u22 22) u146 146),Z4945,(R (R (R u18 (R Z906 u2 2) 18) u22 22) u146 146),(R (R (R u18 (R Z906 u2 2) 18) u22 22) u146 146)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u162 162),(R Z6610 u104 104),(R (R (R Z1733 u36 36) u38 38) u162 162),(R (R (R Z1733 u36 36) u38 38) u162 162)⟩,⟨Z2662,(R Z7773 u104 104),Z2662,Z2662⟩,Z3789⟩⟩,⟨⟨⟨Z191,(R Z4328 u22 22),Z191,Z191⟩,⟨Z1240,(R (R Z5323 u22 22) u56 56),Z1240,Z1240⟩,⟨(R u121 Z2106 121),(R Z7079 u71 71),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2940 121)⟩,⟨⟨Z608,(R Z4696 u56 56),Z608,Z608⟩,⟨(R Z1469 u21 21),(R Z5747 u56 56),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2358,Z7347,Z2358,Z2358⟩,Z3178⟩,⟨⟨(R Z775 u71 71),(R (R Z4839 u8 8) u36 36),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u91 Z1591 91),(R (R Z6154 u71 71) u116 116),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2464,(R Z7664 u104 104),Z2464,Z2464⟩,Z3297⟩,⟨⟨Z985,(R Z5013 u36 36),Z985,Z985⟩,⟨(R (R Z1789 u36 36) u163 163),Z6653,(R (R Z1789 u36 36) u163 163),(R (R Z1789 u36 36) u163 163)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7807 u104 104),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4044 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 Z1069 85),(R Z5090 u22 22),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u37 Z1880 37),(R Z6746 u71 71),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2799,(R Z7844 u116 116),Z2799,Z2799⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4472,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5443 u22 22),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2209,(R Z7131 u71 71),Z2209,Z2209⟩,(R u121 Z2980 121)⟩,⟨⟨Z675,(R Z4755 u8 8),Z675,Z675⟩,⟨Z1519,Z5799,Z1519,Z1519⟩,⟨Z2392,Z7431,Z2392,Z2392⟩,Z3204⟩,⟨⟨Z809,(R Z4876 u8 8),Z809,Z809⟩,⟨Z1630,(R Z6504 u104 104),Z1630,Z1630⟩,⟨(R u18 Z2554 18),(R Z7707 u104 104),(R u18 Z2554 18),(R u18 Z2554 18)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4144,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1156,(R (R Z5153 u36 36) u56 56),Z1156,Z1156⟩,⟨(R u101 Z1939 101),Z6847,(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2839⟩,⟨⟨(R u74 Z509 74),(R Z4556 u36 36),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u91 Z1385 91),(R (R Z5490 u22 22) u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2239 44),(R (R Z7149 u71 71) u104 104),(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3074⟩,⟨⟨(R u74 Z710 74),(R (R Z4774 u8 8) u36 36),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1541,(R Z5870 u56 56),Z1541,Z1541⟩,⟨Z2427,(R Z7465 u104 104),Z2427,Z2427⟩,Z3240⟩,⟨⟨Z826,Z4909,Z826,Z826⟩,⟨Z1657,Z6577,Z1657,Z1657⟩,⟨Z2616,(R Z7755 u116 116),Z2616,Z2616⟩,Z3579⟩⟩,⟨⟨⟨Z174,Z4252,Z174,Z174⟩,⟨(R (R (R (R Z1224 u8 8) u22 22) u56 56) u152 152),Z5244,(R (R (R (R Z1224 u8 8) u22 22) u56 56) u152 152),(R (R (R (R Z1224 u8 8) u22 22) u56 56) u152 152)⟩,⟨(R (R Z2009 u71 71) u104 104),Z6881,(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,(R Z2909 u104 104)⟩,⟨⟨(R u44 Z572 44),Z4640,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u91 Z1421 91),(R Z5634 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2322 101),(R Z7171 u71 71),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3144 121)⟩,⟨⟨Z749,(R (R Z4808 u8 8) u22 22),Z749,Z749⟩,⟨(R u27 Z1560 27),(R Z6129 u71 71),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2444,(R Z7644 u104 104),Z2444,Z2444⟩,Z3274⟩,⟨⟨(R u27 Z941 27),(R (R Z4962 u22 22) u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1752,(R (R Z6614 u104 104) u116 116),Z1752,Z1752⟩,⟨(R (R (R Z2673 u36 36) u56 56) u180 180),Z7784,(R (R (R Z2673 u36 36) u56 56) u180 180),(R (R (R Z2673 u36 36) u56 56) u180 180)⟩,Z3837⟩⟩,⟨⟨⟨(R (R (R Z321 u5 5) u8 8) u135 135),(R Z4352 u22 22),(R (R (R Z321 u5 5) u8 8) u135 135),(R (R (R Z321 u5 5) u8 8) u135 135)⟩,⟨Z1244,Z5356,Z1244,Z1244⟩,⟨(R u44 Z2118 44),(R Z7109 u71 71),(R u44 Z2118 44),(R u44 Z2118 44)⟩,(R u121 Z2945 121)⟩,⟨⟨Z631,(R Z4712 u56 56),Z631,Z631⟩,⟨(R u85 Z1481 85),(R (R Z5764 u36 36) u56 56),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2367,Z7359,Z2367,Z2367⟩,Z3183⟩,⟨⟨Z780,(R Z4850 u8 8),Z780,Z780⟩,⟨(R u91 Z1598 91),(R Z6277 u116 116),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2482 u104 104) u108 108),Z7675,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3301⟩,⟨⟨(R u18 Z1000 18),Z5022,(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨Z1800,Z6669,Z1800,Z1800⟩,⟨Z2758,(R Z7811 u104 104),Z2758,Z2758⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4080,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R (R Z5098 u22 22) u56 56),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1890 101),Z6774,(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2803⟩,⟨⟨(R u74 Z488 74),Z4512,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R Z1330 u10 10),(R Z5461 u22 22),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2219 u108 108),(R Z7135 u71 71),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u6 Z685 6),(R Z4759 u8 8),(R u6 Z685 6),(R u6 Z685 6)⟩,⟨(R (R Z1526 u22 22) u158 158),(R Z5824 u56 56),(R (R Z1526 u22 22) u158 158),(R (R Z1526 u22 22) u158 158)⟩,⟨(R Z2404 u175 175),Z7438,(R Z2404 u175 175),(R Z2404 u175 175)⟩,Z3208⟩,⟨⟨Z813,(R Z4886 u8 8),Z813,Z813⟩,⟨Z1642,Z6513,Z1642,Z1642⟩,⟨Z2584,(R Z7711 u104 104),Z2584,Z2584⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4156,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1168,Z5169,Z1168,Z1168⟩,⟨(R u37 Z1960 37),(R (R Z6859 u104 104) u116 116),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2853⟩,⟨⟨(R u27 Z522 27),(R Z4572 u36 36),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1390 91),(R Z5500 u22 22),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2278 37),(R (R Z7159 u71 71) u116 116),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R (R Z3102 u108 108) u116 116)⟩,⟨⟨Z724,(R Z4782 u8 8),Z724,Z724⟩,⟨Z1545,Z5968,Z1545,Z1545⟩,⟨Z2432,(R Z7475 u116 116),Z2432,Z2432⟩,Z3257⟩,⟨⟨Z830,(R Z4917 u56 56),Z830,Z830⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6588 u116 116),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2639,Z7760,Z2639,Z2639⟩,Z3596⟩⟩,⟨⟨⟨Z180,Z4288,Z180,Z180⟩,⟨Z1232,Z5285,Z1232,Z1232⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u56 56) u168 168),(R Z7059 u71 71),(R (R (R (R Z2035 u8 8) u38 38) u56 56) u168 168),(R (R (R (R Z2035 u8 8) u38 38) u56 56) u168 168)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u44 Z585 44),(R Z4660 u56 56),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1425 91),Z5688,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2345,Z7301,Z2345,Z2345⟩,Z3161⟩,⟨⟨Z757,(R (R Z4812 u8 8) u22 22),Z757,Z757⟩,⟨(R u27 Z1570 27),(R Z6134 u71 71),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u44 Z2448 44),(R Z7652 u104 104),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3283⟩,⟨⟨(R u91 Z967 91),Z4979,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1760,(R Z6621 u104 104),Z1760,Z1760⟩,⟨(R u37 Z2708 37),Z7789,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3860⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u135 135),Z4380,(R (R Z326 u5 5) u135 135),(R (R Z326 u5 5) u135 135)⟩,⟨Z1248,(R Z5377 u36 36),Z1248,Z1248⟩,⟨(R u74 Z2150 74),(R (R Z7114 u71 71) u116 116),(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u57 Z2950 57)⟩,⟨⟨(R (R Z643 u5 5) u141 141),Z4728,(R (R Z643 u5 5) u141 141),(R (R Z643 u5 5) u141 141)⟩,⟨(R u85 Z1493 85),(R Z5774 u36 36),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2373,(R (R Z7373 u104 104) u116 116),Z2373,Z2373⟩,Z3192⟩,⟨⟨Z787,(R Z4856 u8 8),Z787,Z787⟩,⟨Z1616,(R Z6320 u104 104),Z1616,Z1616⟩,⟨(R (R Z2487 u104 104) u108 108),Z7679,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3305⟩,⟨⟨(R u18 Z1004 18),(R Z5032 u56 56),(R u18 Z1004 18),(R u18 Z1004 18)⟩,⟨Z1814,Z6677,Z1814,Z1814⟩,⟨(R (R (R Z2778 u22 22) u38 38) u182 182),(R Z7815 u104 104),(R (R (R Z2778 u22 22) u38 38) u182 182),(R (R (R Z2778 u22 22) u38 38) u182 182)⟩,(R Z3984 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4104,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u85 Z1123 85),Z5122,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 Z1895 101),(R Z6789 u116 116),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2819⟩,⟨⟨(R u74 Z498 74),Z4528,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u27 Z1377 27),(R (R Z5470 u22 22) u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2224 44),(R Z7140 u71 71),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R Z694 u10 10),(R Z4763 u8 8),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1531,Z5844,Z1531,Z1531⟩,⟨Z2412,Z7450,Z2412,Z2412⟩,Z3219⟩,⟨⟨Z818,(R (R Z4894 u8 8) u56 56),Z818,Z818⟩,⟨Z1649,(R Z6539 u104 104),Z1649,Z1649⟩,⟨(R (R Z2591 u82 82) u116 116),Z7740,(R (R Z2591 u82 82) u116 116),(R (R Z2591 u82 82) u116 116)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4180,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1178 85),Z5180,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1970 37),(R Z6870 u116 116),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2857⟩,⟨⟨(R u91 Z548 91),(R Z4588 u36 36),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1395 27),(R Z5506 u22 22),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2304 101),(R (R Z7163 u71 71) u116 116),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u57 Z3112 57)⟩,⟨⟨Z732,(R Z4792 u8 8),Z732,Z732⟩,⟨Z1549,(R Z5998 u104 104),Z1549,Z1549⟩,⟨(R u44 Z2436 44),(R Z7479 u116 116),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3262⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4935,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6606 u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2646,Z7767,Z2646,Z2646⟩,Z3620⟩⟩,⟨⟨⟨Z187,Z4304,Z187,Z187⟩,⟨Z1236,Z5300,Z1236,Z1236⟩,⟨(R u121 Z2093 121),(R Z7072 u71 71),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2934 121)⟩,⟨⟨Z596,Z4676,Z596,Z596⟩,⟨(R u91 Z1429 91),Z5699,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2353 u38 38) u174 174),Z7340,(R (R Z2353 u38 38) u174 174),(R (R Z2353 u38 38) u174 174)⟩,Z3173⟩,⟨⟨(R Z771 u71 71),(R Z4826 u8 8),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u91 Z1584 91),(R (R Z6139 u71 71) u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u44 Z2452 44),Z7659,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3292⟩,⟨⟨(R u91 Z977 91),Z4997,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1765,(R Z6625 u104 104),Z1765,Z1765⟩,⟨(R u101 Z2734 101),(R Z7803 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3874⟩⟩,⟨⟨⟨(R (R (R Z403 u70 70) u71 71) u104 104),Z4416,(R (R (R Z403 u70 70) u71 71) u104 104),(R (R (R Z403 u70 70) u71 71) u104 104)⟩,⟨Z1252,Z5398,Z1252,Z1252⟩,⟨(R u74 Z2162 74),(R Z7119 u71 71),(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u57 Z2955 57)⟩,⟨⟨(R Z665 u69 69),(R Z4740 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1503,(R Z5780 u36 36),Z1503,Z1503⟩,⟨Z2377,Z7383,Z2377,Z2377⟩,Z3196⟩,⟨⟨Z796,(R (R Z4861 u8 8) u36 36),Z796,Z796⟩,⟨Z1621,(R Z6464 u104 104),Z1621,Z1621⟩,⟨(R u121 Z2519 121),Z7686,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3309⟩,⟨⟨Z1021,(R Z5043 u56 56),Z1021,Z1021⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R Z6733 u71 71),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨Z2784,Z7835,Z2784,Z2784⟩,(R Z4004 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28958 ok28958)
